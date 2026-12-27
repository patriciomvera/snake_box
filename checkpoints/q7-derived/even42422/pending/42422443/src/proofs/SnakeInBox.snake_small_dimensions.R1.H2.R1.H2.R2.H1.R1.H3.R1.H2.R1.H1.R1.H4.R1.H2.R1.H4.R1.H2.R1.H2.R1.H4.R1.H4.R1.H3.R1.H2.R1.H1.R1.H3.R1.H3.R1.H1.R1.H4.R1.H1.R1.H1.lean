import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s30550 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 7453376426261984362564) (lf 57349)) (node (lf 1564827) (lf 1080977171206242382) (lf 1564827) (lf 1564827)) (node (lf 59928551710789) (lf 119859250413626) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194343) (lf 15839518828) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885787659) (lf 3252619) (lf 2885787659) (lf 2885787659)) (node (lf 8633913991695749628042) (lf 837753097467297816) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605361377491) (lf 136355548954736) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114405) (lf 1044949469739343952) (lf 16712114405) (lf 16712114405))) (node (node (lf 114909770817673) (lf 10940022812) (lf 114909770817673) (lf 114909770817673)) (node (lf 135801968418967) (lf 8043600157037493141532) (lf 135801968418967) (lf 135801968418967)) (node (lf 16980336853) (lf 1062924286098661384) (lf 16980336853) (lf 16980336853)) (node (lf 141304224653501) (lf 8707773006888699510796) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10330428900450345598984) (lf 981891933365026870) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 96718788228421268288241696) (lf 113254932774956) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274535) (lf 107758515421220) (lf 7047274535) (lf 7047274535)) (node (lf 3457297) (lf 134151828045866) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597579) (lf 3457359) (lf 1597579) (lf 1597579)) (node (lf 6510092321) (lf 1135026963804553306) (lf 6510092321) (lf 6510092321)) (node (lf 131405532717255) (lf 9298276008120105762874) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192107241) (lf 114355585286200) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 24740957921293) (lf 10939293740) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026049810471) (lf 8043600154838469885976) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443416787) (lf 1080977167783559246) (lf 16443416787) (lf 16443416787)) (node (lf 16577781975) (lf 909801896485879816) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 1135014318951071772) (lf 14161191059) (lf 14161191059)) (node (lf 94902964506261946789871642) (lf 10469605404) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827023) (lf 882782499154460684) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 134150351650836) (lf 2105583) (lf 2105583))) (node (node (lf 14698127515) (lf 102265520914490) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 9297996778346138517550) (lf 1728707) (lf 1728707)) (node (lf 1621361843598311524) (lf 12819152934) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3359007) (lf 14093533240) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000343173) (lf 3490139) (lf 10000343173) (lf 10000343173)) (node (lf 1315075282931302404) (lf 819734300642869264) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 62128917192781) (lf 9150512907644345892928) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986896979) (lf 936856487451033668) (lf 7986896979) (lf 7986896979))) (node (node (lf 85771370446980) (lf 107212048007184) (lf 85771370446980) (lf 85771370446980)) (node (lf 11289920815357025861650) (lf 113259898847256) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1761367) (lf 105012756471820) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284712) (lf 909804095509135372) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 86321931657363) (lf 116561319460908) (lf 86321931657363) (lf 86321931657363)) (node (lf 35738222026781) (lf 11677319212) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876131) (lf 747678908379611156) (lf 1876131) (lf 1876131)) (node (lf 8658067521) (lf 13153894436) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361557) (lf 1080969474624847936) (lf 10537361557) (lf 10537361557)) (node (lf 12027664488512300269574) (lf 9150422830154240180278) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906726059) (lf 882798991828877354) (lf 15906726059) (lf 15906726059)) (node (lf 3391789) (lf 129755526299716) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355835527) (lf 3309929) (lf 13355835527) (lf 13355835527)) (node (lf 1900710) (lf 138548129792016) (lf 1900710) (lf 1900710)) (node (lf 50033618231379) (lf 13825212494) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306159701) (lf 1044943972181205062) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13892968591) (lf 864780748853870616) (lf 13892968591) (lf 13892968591)) (node (lf 134153036513428) (lf 819740897712635932) (lf 134153036513428) (lf 134153036513428)) (node (lf 14363033752) (lf 12818907144) (lf 14363033752) (lf 14363033752)) (node (lf 16846119099) (lf 127552744914956) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268893331) (lf 13087653934) (lf 10268893331) (lf 10268893331)) (node (lf 16980123837) (lf 1116994970222805036) (lf 16980123837) (lf 16980123837)) (node (lf 7852630117) (lf 945837291984273428) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 1062960569982205988) (lf 3219847) (lf 3219847))) (node (node (lf 270359) (lf 16913031292) (lf 270359) (lf 270359)) (node (lf 99740291233317385855918146) (lf 1080963973643862070) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 110016824881924623227781164) (lf 13289119814) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3391803) (lf 134156257230956) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 9002920942854914785348) (lf 77978150488493595035746308)) (node (lf 1826967) (lf 981901277938794580) (lf 1826967) (lf 1826967)) (node (lf 44535388872717) (lf 138550948364346) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943791) (lf 1004411580500721714) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722763) (lf 3219847) (lf 9597722763) (lf 9597722763)) (node (lf 33538124898317) (lf 927825091356885016) (lf 33538124898317) (lf 33538124898317)) (node (lf 8929206034056162730178) (lf 1117005965339246668) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9298276040563618513108) (lf 1044950569250971730) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 936836693155233932) (lf 927831143905607708) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1107989974220161174) (lf 102265050841116) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16913219796) (lf 666609717040283660) (lf 16913219796) (lf 16913219796)) (node (lf 16980549821) (lf 9932406804) (lf 16980549821) (lf 16980549821))) (node (node (lf 10268876937) (lf 1116992774085738550) (lf 10268876937) (lf 10268876937)) (node (lf 140750441922748) (lf 131948912148524) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638257863) (lf 122608834625572) (lf 15638257863) (lf 15638257863)) (node (lf 3195157) (lf 7231970447087142141994) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3244369) (lf 1089541) (lf 1089541)) (node (lf 10805780625) (lf 136352529055840) (lf 10805780625) (lf 10805780625)) (node (lf 8781650092566125297862) (lf 117660629778496) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057856721) (lf 134155384815672) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 42333143932933) (lf 734172510832263184) (lf 42333143932933) (lf 42333143932933)) (node (lf 11142328850567594852366) (lf 837753100017549336) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14295916693) (lf 963886874932985940) (lf 14295916693) (lf 14295916693)) (node (lf 2039929) (lf 114358336749576) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 102265520603180) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648923) (lf 131951865233436) (lf 103916399648923) (lf 103916399648923)) (node (lf 12987084341976450596896) (lf 936825694683004940) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056431) (lf 1098959680723943444) (lf 2056431) (lf 2056431))) (node (node (lf 14698111115) (lf 1116999922454822970) (lf 14698111115) (lf 14698111115)) (node (lf 11953940565911115702338) (lf 11677564974) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 136905372803301) (lf 909818390569893926) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490079) (lf 107764756545596) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (node (lf 10773348923200854310916) (lf 1116971880478507024) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12396716473473078771788) (lf 1080969471202164800) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16577896691) (lf 945863680263340100) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973575) (lf 981891930814890000) (lf 1140973575) (lf 1140973575)) (node (lf 12550824083) (lf 138548666662936) (lf 12550824083) (lf 12550824083)) (node (lf 16577650899) (lf 115461539487826) (lf 16577650899) (lf 16577650899)) (node (lf 8255332443) (lf 7674593209172499939340) (lf 8255332443) (lf 8255332443))) (node (node (lf 86321931657349) (lf 119859854393388) (lf 86321931657349) (lf 86321931657349)) (node (lf 68723570860061) (lf 864791188308672556) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892515) (lf 14966489108) (lf 1892515) (lf 1892515)) (node (lf 8657969249) (lf 14093533220) (lf 8657969249) (lf 8657969249))) (node (node (lf 88521223348365) (lf 1335372) (lf 88521223348365) (lf 88521223348365)) (node (lf 127008023109831) (lf 8043645207327418089526) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250155) (lf 1062942977796333610) (lf 16846250155) (lf 16846250155)) (node (lf 3440943) (lf 114362765934666) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1122313) (lf 3342701) (lf 1122313) (lf 1122313)) (node (lf 1900680) (lf 702645107706527768) (lf 1900680) (lf 1900680)) (node (lf 50033618214931) (lf 14227865684) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724918087124272316500) (lf 1099000917913403462) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10035172900632860393480) (lf 107212584878104) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1499191) (lf 927827290380140572) (lf 1499191) (lf 1499191)) (node (lf 16644735128) (lf 1004410478170505224) (lf 16644735128) (lf 16644735128)) (node (lf 114852675792889672658419772) (lf 909804095509299212) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12282159251) (lf 963877534318641198) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 981890277923356716) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 1062954525352886292) (lf 7852564517) (lf 7852564517)) (node (lf 3482023) (lf 11140530214) (lf 3482023) (lf 3482023))) (node (node (lf 221199) (lf 119859854393420) (lf 221199) (lf 221199)) (node (lf 99740291233317385788735498) (lf 9298140897932261146678) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1135039063399416036) (lf 13556768842) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522875) (lf 936856480001851448) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 9003074065242245660740) (lf 1335429)) (node (lf 2214830097) (lf 1080980471888609364) (lf 2214830097) (lf 2214830097)) (node (lf 44535523139655) (lf 963872581281824826) (lf 44535523139655) (lf 44535523139655)) (node (lf 8855513644349823500462) (lf 1044932977064927282) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476787339) (lf 3441021) (lf 11476787339) (lf 11476787339)) (node (lf 59927477723173) (lf 1116976278525018136) (lf 59927477723173) (lf 59927477723173)) (node (lf 8929206034056095482002) (lf 119853210615884) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986798647) (lf 1098993770618060882) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 981874339434151964) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023607) (lf 8855274910680699322396) (lf 66524816023607) (lf 66524816023607)) (node (lf 16913170588) (lf 765688908842614796) (lf 16913170588) (lf 16913170588)) (node (lf 1056879) (lf 9932570644) (lf 1056879) (lf 1056879))) (node (node (lf 3959660571) (lf 864793393975787578) (lf 3959660571) (lf 3959660571)) (node (lf 1597507) (lf 119853210615852) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 115461539381284) (lf 16577781959) (lf 16577781959)) (node (lf 3424537) (lf 103366038880306) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630585349) (lf 3277139) (lf 4630585349) (lf 4630585349)) (node (lf 1335331) (lf 1135039060579942512) (lf 1335331) (lf 1335331)) (node (lf 8781650092016033906830) (lf 136352327729216) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153054011731837160) (lf 945859282216828988) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 81000834017453136196747268) (lf 878297594512916496) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 131403384971407) (lf 105563317338136) (lf 131403384971407) (lf 131403384971407)) (node (lf 1745045) (lf 1135024762163822678) (lf 1745045) (lf 1745045)) (node (lf 13872528070710259417144) (lf 81373255860236) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 15944596496403) (lf 1335340) (lf 15944596496403) (lf 15944596496403)) (node (lf 138001260109995) (lf 9150512887853136592924) (lf 138001260109995) (lf 138001260109995)) (node (lf 942181) (lf 1044912086343999500) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 8707773011286746021908) (lf 2023615) (lf 2023615))) (node (node (lf 33537050976269) (lf 12886237248) (lf 33537050976269) (lf 33537050976269)) (node (lf 125358554259650) (lf 138550143057966) (lf 125358554259650) (lf 125358554259650)) (node (lf 1117024664621465828) (lf 1062940778773078054) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3227941) (lf 127555966140476) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3539297) (lf 4764803079) (lf 4764803079)) (node (lf 12282355879) (lf 105562780467216) (lf 12282355879) (lf 12282355879)) (node (lf 132505178595473) (lf 9298276011418640646208) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577880275) (lf 1062957277017636932) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956875) (lf 1080971122617221136) (lf 9731956875) (lf 9731956875)) (node (lf 133603213598867) (lf 1134990677303197720) (lf 133603213598867) (lf 133603213598867)) (node (lf 16577650839) (lf 630578720997998600) (lf 16577650839) (lf 16577650839)) (node (lf 16980599027) (lf 765688906225369100) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537312389) (lf 131954482479148) (lf 10537312389) (lf 10537312389)) (node (lf 68723570745373) (lf 1116992771199516716) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990851) (lf 1004410478975811604) (lf 1990851) (lf 1990851)) (node (lf 17249050865) (lf 111055640920100) (lf 17249050865) (lf 17249050865))) (node (node (lf 10805813389) (lf 14228676692) (lf 10805813389) (lf 10805813389)) (node (lf 1035941177349128326) (lf 113261912113206) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129722712141) (lf 14966734898) (lf 62129722712141) (lf 62129722712141)) (node (lf 3162419) (lf 134153975529546) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1188963496839159812) (lf 3457393) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 90068884532266470469812234) (lf 7084252369413516525592) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438002440724053245970) (lf 131955757547606) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905641320661) (lf 1044946171204460618) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10035389081661512728584) (lf 1135014318682636312) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 30239992635415) (lf 95667980976156) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696389844702937114) (lf 909801897895477256) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 139105067245805) (lf 7453331359479384997900) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14429905047) (lf 1135014320159031342) (lf 14429905047) (lf 14429905047)) (node (lf 516143) (lf 1135012667535654956) (lf 516143) (lf 516143)) (node (lf 15638241477) (lf 122606686879780) (lf 15638241477) (lf 15638241477)) (node (lf 3293449) (lf 11408965674) (lf 3293449) (lf 3293449))) (node (node (lf 86441664369572614215221262) (lf 136352529055820) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053962173398212802) (lf 9298276005921082507318) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 138554573168868) (lf 14094426194) (lf 138554573168868) (lf 138554573168868)) (node (lf 3440961) (lf 936859778536783928) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335431) (lf 3260747) (lf 9002956974950468698186) (lf 1335431)) (node (lf 4362346521) (lf 1135024766928781398) (lf 4362346521) (lf 4362346521)) (node (lf 131405666967755) (lf 1080966172667281466) (lf 131405666967755) (lf 131405666967755)) (node (lf 111225898279995991999184976) (lf 107758515421240) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13624500363) (lf 3408255) (lf 13624500363) (lf 13624500363)) (node (lf 11068532865973856059428) (lf 783709903146827800) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 64327135158293) (lf 1117024657037197388) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130775) (lf 1099005865245966440) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570453523) (lf 1080971123422527516) (lf 5570453523) (lf 5570453523)) (node (lf 33539064487979) (lf 7600923335263932383260) (lf 33539064487979) (lf 33539064487979)) (node (lf 778327) (lf 860285394758287372) (lf 778327) (lf 778327)) (node (lf 909407) (lf 114359142055956) (lf 909407) (lf 909407))) (node (node (lf 6107389979) (lf 107214866579514) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 1117024657037197356) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 129755190755364) (lf 1908841) (lf 1908841)) (node (lf 3440925) (lf 13153894456) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483200005) (lf 3490135) (lf 2483200005) (lf 2483200005)) (node (lf 417827) (lf 7084234350616960499728) (lf 417827) (lf 417827)) (node (lf 44535523155985) (lf 105559559340096) (lf 44535523155985) (lf 44535523155985)) (node (lf 1153054011597586640) (lf 891820491177246788) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 702640716170477700) (lf 864780748316999696) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664227982) (lf 8855301930079440338968) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443416773) (lf 1117024657037197408) (lf 16443416773) (lf 16443416773)) (node (lf 141303956283625) (lf 8707529812508821061644) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10182981046451145187346) (lf 13086851116) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 9224227824150619963546) (lf 1116978477548699676) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892581) (lf 1098983321835044876) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 936842186350477348) (lf 2105473) (lf 2105473))) (node (node (lf 10478020865789331144716) (lf 927847087293972544) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1026937276495052932) (lf 1116988373153349678) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7181262891) (lf 11409285162) (lf 7181262891) (lf 7181262891)) (node (lf 3162407) (lf 111063828348996) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3309923) (lf 10134560903) (lf 10134560903)) (node (lf 15503646887) (lf 116557896908816) (lf 15503646887) (lf 15503646887)) (node (lf 131955422773392) (lf 786508) (lf 131955422773392) (lf 131955422773392)) (node (lf 16309182643) (lf 909835982755938374) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222795) (lf 878287699444989976) (lf 11745222795) (lf 11745222795)) (node (lf 16443138197) (lf 1116976278525444120) (lf 16443138197) (lf 16443138197)) (node (lf 14430150809) (lf 105012487553032) (lf 14430150809) (lf 14430150809)) (node (lf 16846315739) (lf 103363488743436) (lf 16846315739) (lf 16846315739))) (node (node (lf 1677910035) (lf 138551552344108) (lf 1677910035) (lf 1677910035)) (node (lf 12685107357) (lf 102259682132012) (lf 12685107357) (lf 12685107357)) (node (lf 7315726437) (lf 909808494965243924) (lf 7315726437) (lf 7315726437)) (node (lf 17248952513) (lf 1062957271447273508) (lf 17248952513) (lf 17248952513))) (node (node (lf 12684861589) (lf 1597536) (lf 12684861589) (lf 12684861589)) (node (lf 50033081294923) (lf 136351656640566) (lf 50033081294923) (lf 50033081294923)) (node (lf 68726792233005) (lf 12617244732) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359031) (lf 134154378182736) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10268778629) (lf 3178869) (lf 10268778629) (lf 10268778629)) (node (lf 837765199679471754) (lf 9150287705672744402968) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 118211795902611) (lf 138553095848026) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104933028069) (lf 1098989372571549770) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 114908697059465) (lf 878301993364799516) (lf 114908697059465) (lf 114908697059465)) (node (lf 93696104730989123407757334) (lf 6863008536317934354460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16846119115) (lf 945830694914506760) (lf 16846119115) (lf 16846119115)) (node (lf 16980598973) (lf 7674728317161321299980) (lf 16980598973) (lf 16980598973))) (node (node (lf 31337759285257) (lf 13087719478) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564847) (lf 786476) (lf 1564847) (lf 1564847)) (node (lf 1099008067021611204) (lf 1564708) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3293453) (lf 111062083518506) (lf 3293453) (lf 3293453))) (node (node (lf 1564833) (lf 963883583041880142) (lf 1564833) (lf 1564833)) (node (lf 8634058124478159274122) (lf 864793389479493690) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960495) (lf 15570108511) (lf 7449960495) (lf 7449960495)) (node (lf 3547567) (lf 7453367414664683094076) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 7674755369545411149892) (lf 90117)) (node (lf 1826971) (lf 1080977173353726030) (lf 1826971) (lf 1826971)) (node (lf 42336231399437) (lf 12483035194) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194319) (lf 16376127604) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033271307) (lf 3424633) (lf 5033271307) (lf 5033271307)) (node (lf 33538124898341) (lf 864774695634173976) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410953375891) (lf 138554572243056) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712114389) (lf 1062963868517261392) (lf 16712114389) (lf 16712114389))) (node (node (lf 720655664502898824) (lf 13087506460) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968320663) (lf 8855256896282189807644) (lf 135801968320663) (lf 135801968320663)) (node (lf 14698586269) (lf 1098983321566609416) (lf 14698586269) (lf 14698586269)) (node (lf 17249050813) (lf 9002920912068589207564) (lf 17249050813) (lf 17249050813))) (node (node (lf 10268893333) (lf 100066497658934) (lf 10268893333) (lf 10268893333)) (node (lf 11806492703664705601568) (lf 117653516156972) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6912794663) (lf 122608700391460) (lf 6912794663) (lf 6912794663)) (node (lf 3490065) (lf 801734195918815274) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335443) (lf 3490127) (lf 1335443) (lf 1335443)) (node (lf 10805813401) (lf 1135026965952036954) (lf 10805813401) (lf 10805813401)) (node (lf 113813078204559) (lf 12885524544) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192107217) (lf 122609640030264) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 42333143965709) (lf 107214597963811) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026049777679) (lf 7084387477402337886232) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916693) (lf 1117005965339394126) (lf 14295916693) (lf 14295916693)) (node (lf 16577781943) (lf 93467615510536) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 107214061027372) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 113260167282716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1585337444088922192) (lf 891789698409218060) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 2105567) (lf 882786895388934164) (lf 2105567) (lf 2105567))) (node (node (lf 12550627475) (lf 107214866743354) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 105564793733166) (lf 1613893) (lf 1613893)) (node (lf 136905372803303) (lf 122606687027238) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408159) (lf 15570108472) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 1315106069726666786) (lf 864770297587662864) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 53331750395921) (lf 954868680561950784) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986896947) (lf 936856481008582724) (lf 7986896947) (lf 7986896947))) (node (node (lf 85771571798148) (lf 927831143100301328) (lf 85771571798148) (lf 85771571798148)) (node (lf 12550856883) (lf 10201333784) (lf 12550856883) (lf 12550856883)) (node (lf 12618104422856248672278) (lf 105013293342740) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056315) (lf 1062926485121433612) (lf 2056315) (lf 2056315))) (node (node (lf 10268876947) (lf 117658683621420) (lf 10268876947) (lf 10268876947)) (node (lf 68723839311931) (lf 95662612267052) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925351) (lf 1004393986301149204) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 13288128548) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914386186381) (lf 1116998271643877440) (lf 103914386186381) (lf 103914386186381)) (node (lf 12027736546106338197510) (lf 9297996782744185028662) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943819) (lf 909820589593149482) (lf 16040943819) (lf 16040943819)) (node (lf 3457325) (lf 134153572876356) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208417415) (lf 3342697) (lf 11208417415) (lf 11208417415)) (node (lf 15570616456) (lf 1116971880478769168) (lf 15570616456) (lf 15570616456)) (node (lf 63227757764691) (lf 131955220676686) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727597867109) (lf 1062958370959122502) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 7600842263877932630150) (lf 878307490654584856) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16376021140) (lf 864776894657429532) (lf 16376021140) (lf 16376021140)) (node (lf 136353804877976) (lf 9127583752) (lf 136353804877976) (lf 136353804877976)) (node (lf 9298289549712696230074) (lf 129751768203276) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10268893319) (lf 107214061273134) (lf 10268893319) (lf 10268893319)) (node (lf 139101174472861) (lf 12885426220) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315693637) (lf 1004418175557320724) (lf 7315693637) (lf 7315693637)) (node (lf 3260675) (lf 1099008059235991588) (lf 3260675) (lf 3260675))) (node (node (lf 270351) (lf 113262784528460) (lf 270351) (lf 270351)) (node (lf 99739700883462732043010058) (lf 1116992771199696950) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 139104396091627) (lf 13288333382) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440955) (lf 7674755359649806499890) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 8707800059272789360708) (lf 1106053)) (node (lf 1564815) (lf 981901280086278228) (lf 1564815) (lf 1564815)) (node (lf 59928820162573) (lf 102261024456762) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911055) (lf 936846585403932722) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403029131) (lf 3375485) (lf 10403029131) (lf 10403029131)) (node (lf 59927477723179) (lf 963853888912719896) (lf 59927477723179) (lf 59927477723179)) (node (lf 8043744303020015894674) (lf 963886874261880908) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023543) (lf 1062964973599031378) (lf 2023543) (lf 2023543))) (node (node (lf 936836693155233928) (lf 927848736091652124) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1107989974220062870) (lf 837755297698627612) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14631469212) (lf 1004384090159480844) (lf 14631469212) (lf 14631469212)) (node (lf 16980484285) (lf 93468420816916) (lf 16980484285) (lf 16980484285))) (node (node (lf 10805780617) (lf 1116999922186387510) (lf 10805780617) (lf 10805780617)) (node (lf 1153027620231151776) (lf 136347495530540) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15638257831) (lf 111063492804644) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 7748479281151949111338) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 3162451) (lf 872488965) (lf 872488965)) (node (lf 12953329817) (lf 138549404860512) (lf 12953329817) (lf 12953329817)) (node (lf 8191291231262545068174) (lf 119859653066816) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303419347153) (lf 882810542942093372) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 42334217805837) (lf 878287698908119056) (lf 42334217805837) (lf 42334217805837)) (node (lf 11142328850567594819598) (lf 8855274908481676066840) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 134704470319253) (lf 981901273442500692) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528440295481) (lf 127552476479496) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14161436819) (lf 107214866432044) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393267) (lf 136349911810076) (lf 138001394393267) (lf 138001394393267)) (node (lf 12987084341976450596896) (lf 945860934504169484) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056383) (lf 7453367392674450538516) (lf 2056383) (lf 2056383))) (node (node (lf 14698373275) (lf 1135009371618508858) (lf 14698373275) (lf 14698373275)) (node (lf 11953940561512599404548) (lf 11677728814) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175145189) (lf 936839988334166054) (lf 16175145189) (lf 16175145189)) (node (lf 3522847) (lf 108864268189756) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3473761) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 95667175669776) (lf 1368103) (lf 1368103)) (node (lf 12396644407632502292496) (lf 1116998268757999680) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16846332147) (lf 1004418178778546244) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154255887) (lf 89619862126608) (lf 3154255887) (lf 3154255887)) (node (lf 16308986035) (lf 83569326784536) (lf 16308986035) (lf 16308986035)) (node (lf 14430134423) (lf 129755190755423) (lf 14430134423) (lf 14430134423)) (node (lf 8255332411) (lf 8707610877302113878028) (lf 8255332411) (lf 8255332411))) (node (node (lf 10537345173) (lf 10939531308) (lf 10537345173) (lf 10537345173)) (node (lf 35738221912093) (lf 12214255660) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990891) (lf 122605479067668) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 15570108452) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914654638229) (lf 1597516) (lf 103914654638229) (lf 103914654638229)) (node (lf 118211393151111) (lf 8855301946572114755638) (lf 118211393151111) (lf 118211393151111)) (node (lf 15772246187) (lf 1062972119015325738) (lf 15772246187) (lf 15772246187)) (node (lf 3457327) (lf 115462277578826) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9739988966106397196292) (lf 3285391) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 6420169582758764707864) (lf 1400875) (lf 1400875)) (node (lf 63227757748243) (lf 131955623329876) (lf 63227757748243) (lf 63227757748243)) (node (lf 13724936101522781798484) (lf 936859779543466058) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 82209907356971112272592904) (lf 107212585041944) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 31339772796967) (lf 85768349777948) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 891817738707189768) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227619388) (lf 936825693676175372) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14429642899) (lf 981891932828155950) (lf 14429642899) (lf 14429642899)) (node (lf 532543) (lf 105559559241772) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 1062930883168428052) (lf 6778560549) (lf 6778560549)) (node (lf 3383707) (lf 103365233573926) (lf 3383707) (lf 3383707))) (node (node (lf 188431) (lf 10939531340) (lf 188431) (lf 188431)) (node (lf 129207314800843) (lf 1080963973644025910) (lf 129207314800843) (lf 129207314800843)) (node (lf 131957302051044) (lf 14966931530) (lf 131957302051044) (lf 131957302051044)) (node (lf 3350935) (lf 945863679390810168) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 7748569370736682729546) (lf 1597573)) (node (lf 4362346525) (lf 981902379597906006) (lf 4362346525) (lf 4362346525)) (node (lf 100949364644900102929465358) (lf 981886979791339578) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 1062947375842844722) (lf 1974385) (lf 1974385))) (node (node (lf 13624270987) (lf 3539325) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 1134990677302935576) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 131948912312396) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 1099000918718709842) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111379) (lf 981891931620196380) (lf 1812111379) (lf 1812111379)) (node (lf 66524279136281) (lf 9150422815860589019164) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826911) (lf 12818939916) (lf 1826911) (lf 1826911)) (node (lf 1056863) (lf 103364025614356) (lf 1056863) (lf 1056863))) (node (node (lf 6107144219) (lf 12483584058) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 131948912312364) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 115455096930340) (lf 16577781927) (lf 16577781927)) (node (lf 3490073) (lf 111062620389426) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409392645) (lf 3342675) (lf 1409392645) (lf 1409392645)) (node (lf 303139) (lf 1135043456478969976) (lf 303139) (lf 303139)) (node (lf 1712209) (lf 138551351017536) (lf 1712209) (lf 1712209)) (node (lf 1085498367919587536) (lf 1044940129527726140) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 81000834017453136398098436) (lf 878301992559493136) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 855780147877691534) (lf 864774696439644184) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443416773) (lf 1080983764853325914) (lf 16443416773) (lf 16443416773)) (node (lf 136905775554793) (lf 666609714423037964) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 46731190509587) (lf 548908) (lf 46731190509587) (lf 46731190509587)) (node (lf 7010609527555859234970) (lf 981870487116922908) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942183) (lf 1062954524816015372) (lf 942183) (lf 942183)) (node (lf 1958111) (lf 9002920916466635718676) (lf 1958111) (lf 1958111))) (node (node (lf 10477894764999764770828) (lf 12885450816) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 116561454579844) (lf 95663954690094) (lf 116561454579844) (lf 116561454579844)) (node (lf 1925227) (lf 1062972118746890278) (lf 1925227) (lf 1925227)) (node (lf 3260709) (lf 129754989428796) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764852231) (lf 3162467) (lf 4764852231) (lf 4764852231)) (node (lf 11745419399) (lf 864770299735310352) (lf 11745419399) (lf 11745419399)) (node (lf 16107839694) (lf 13825065036) (lf 16107839694) (lf 16107839694)) (node (lf 16577880243) (lf 1062957271447494724) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956871) (lf 1116999919636250640) (lf 9731956871) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 981868288093667352) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116164807) (lf 860268901815189512) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599019) (lf 6936741460621285212172) (lf 16980599019) (lf 16980599019))) (node (node (lf 14295474325) (lf 136350381572140) (lf 14295474325) (lf 14295474325)) (node (lf 12953559227) (lf 1135007169977434156) (lf 12953559227) (lf 12953559227)) (node (lf 1990819) (lf 891817739512496148) (lf 1990819) (lf 1990819)) (node (lf 17249050817) (lf 1062952873400696868) (lf 17249050817) (lf 17249050817))) (node (node (lf 12684894365) (lf 14362894422) (lf 12684894365) (lf 12684894365)) (node (lf 1035945575395639430) (lf 116560447045686) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930637) (lf 1564728) (lf 68727060930637) (lf 68727060930637)) (node (lf 3277107) (lf 115462680232016) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9731907719) (lf 3482023) (lf 9731907719) (lf 9731907719)) (node (lf 102816082649227) (lf 85772107743256) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020455122562727954) (lf 14630518874) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712114419) (lf 1062960575552520266) (lf 16712114419) (lf 16712114419))) (node (node (lf 10035389081661512712200) (lf 89620667007004) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 65424633258023) (lf 783712102170083356) (lf 65424633258023) (lf 65424633258023)) (node (lf 14698569931) (lf 936853734980976648) (lf 14698569931) (lf 14698569931)) (node (lf 16980599029) (lf 8560136003903971360780) (lf 16980599029) (lf 16980599029))) (node (node (lf 7896026202252887867526) (lf 878304194132918326) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1581247) (lf 622636) (lf 1581247) (lf 1581247)) (node (lf 16443613413) (lf 105014769303588) (lf 16443613413) (lf 16443613413)) (node (lf 3326217) (lf 103365502009386) (lf 3326217) (lf 3326217))) (node (node (lf 1319067) (lf 138549404860492) (lf 1319067) (lf 1319067)) (node (lf 981897982089117834) (lf 105565599039546) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1957999) (lf 14093639762) (lf 1957999) (lf 1957999)) (node (lf 3473729) (lf 1062960569982206008) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597575) (lf 3342667) (lf 9003074068540780544074) (lf 1597575)) (node (lf 6509830169) (lf 119857706958938) (lf 6509830169) (lf 6509830169)) (node (lf 114912858300559) (lf 1116994970223116346) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380161132323242088) (lf 122608700391480) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11068532865973856059404) (lf 783709904489005080) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 64327135043605) (lf 1135039055815114828) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 1099008064269221996) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 1116982328255512604) (lf 10134659219) (lf 10134659219)) (node (lf 67624059232299) (lf 864776896805077020) (lf 67624059232299) (lf 67624059232299)) (node (lf 778319) (lf 105012756152332) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 115458653700116) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537361555) (lf 927843788759089210) (lf 10537361555) (lf 10537361555)) (node (lf 1614019) (lf 1135043453861691436) (lf 1614019) (lf 1614019)) (node (lf 66528037642341) (lf 129749620613156) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473693) (lf 13288128568) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 4630683653) (lf 4630683653)) (node (lf 1368227) (lf 83572547584016) (lf 1368227) (lf 1368227)) (node (lf 62128917192783) (lf 1080969471202000960) (lf 62128917192783) (lf 62128917192783)) (node (lf 1990771) (lf 891820484734795844) (lf 1990771) (lf 1990771))) (node (node (lf 702640716170477700) (lf 10939924496) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8781505959233624260750) (lf 9150449835259330035736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295802005) (lf 1135039055815114848) (lf 14295802005) (lf 14295802005)) (node (lf 17249018101) (lf 9395535884) (lf 17249018101) (lf 17249018101))) (node (node (lf 10182981044251920580612) (lf 113260637044780) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227823600260169882) (lf 9150666010240467468316) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 1099000914021089292) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 11945787428) (lf 8658067577) (lf 8658067577))) (node (node (lf 10478020867438799912972) (lf 954868685058244672) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1630279) (lf 9298239972726016966702) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 14966669354) (lf 16040960235) (lf 16040960235)) (node (lf 3309863) (lf 114362363281476) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208302727) (lf 3342691) (lf 11208302727) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 9664462864) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131955422773392) (lf 16107044940) (lf 131955422773392) (lf 131955422773392)) (node (lf 9224480056519836713138) (lf 945864786217418822) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706443) (lf 89620398571544) (lf 13892706443) (lf 13892706443)) (node (lf 16443220117) (lf 9150666008041444212760) (lf 16443220117) (lf 16443220117)) (node (lf 16711868569) (lf 74773166325768) (lf 16711868569) (lf 16711868569)) (node (lf 16846315707) (lf 107761535320076) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691192343) (lf 878301994572759086) (lf 3691192343) (lf 3691192343)) (node (lf 16980091067) (lf 927843783054671916) (lf 16980091067) (lf 16980091067)) (node (lf 7852597349) (lf 936830092729516052) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 1098986069003108388) (lf 3162371) (lf 3162371))) (node (node (lf 12684861581) (lf 16107462768) (lf 12684861581) (lf 12684861581)) (node (lf 58829979623499) (lf 138550679928886) (lf 58829979623499) (lf 58829979623499)) (node (lf 110016382146554406048989228) (lf 13154902084) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3424567) (lf 129756465823826) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10268844169) (lf 3277173) (lf 10268844169) (lf 10268844169)) (node (lf 1053944579064422562) (lf 9297861658262689251352) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 133605361361107) (lf 16107044960) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028053) (lf 1099000918181838922) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 88520417976457) (lf 837759151358033948) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730988573316399126) (lf 7084369465202851627036) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14698504347) (lf 1004418174752014344) (lf 14698504347) (lf 14698504347)) (node (lf 141304224719085) (lf 8707745985290935238668) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 31338296188937) (lf 107214598144054) (lf 31338296188937) (lf 31338296188937)) (node (lf 1581121) (lf 16107044908) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 778276) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 114360618450986) (lf 3326221) (lf 3326221))) (node (node (lf 1826977) (lf 981897981551394894) (lf 1826977) (lf 1826977)) (node (lf 44535388921925) (lf 8855301948771138011194) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927727) (lf 15571083368) (lf 7449927727) (lf 7449927727)) (node (lf 3178821) (lf 8707746011679214305340) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 7748542345840383574084) (lf 155653)) (node (lf 1237135) (lf 1135020366734786638) (lf 1237135) (lf 1237135)) (node (lf 59928551710733) (lf 131953878499386) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194287) (lf 16375513183) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885902347) (lf 3449251) (lf 2885902347) (lf 2885902347)) (node (lf 24741897609229) (lf 10200907800) (lf 24741897609229) (lf 24741897609229)) (node (lf 133605092909203) (lf 138555109113976) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980549861) (lf 1099000918584492112) (lf 16980549861) (lf 16980549861))) (node (node (lf 7674566190327676371080) (lf 89620667269148) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 855784546461073558) (lf 9150404801462079504412) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16980336797) (lf 1099000913752653832) (lf 16980336797) (lf 16980336797)) (node (lf 16980549869) (lf 8707800028486463782924) (lf 16980549869) (lf 16980549869))) (node (node (lf 10268893321) (lf 107214598307894) (lf 10268893321) (lf 10268893321)) (node (lf 11806492703664705568800) (lf 119852807847980) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040927463) (lf 108864469516324) (lf 16040927463) (lf 16040927463)) (node (lf 3522833) (lf 882798990016839722) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (node (lf 10805813393) (lf 131952334995552) (lf 10805813393) (lf 10805813393)) (node (lf 131405532717199) (lf 113262583201856) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192074449) (lf 127550328922168) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 42334217707533) (lf 138549404860483) (lf 42334217707533) (lf 42334217707533)) (node (lf 11142112669538808283150) (lf 102264782405656) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14295916741) (lf 1135020364117311566) (lf 14295916741) (lf 14295916741)) (node (lf 16577650871) (lf 103363220307976) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161207443) (lf 100066497314860) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550600218) (lf 119857237147676) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1585320401457250336) (lf 909832137485139980) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 2105535) (lf 945837291111645204) (lf 2105535) (lf 2105535))) (node (node (lf 14698111123) (lf 1080966176089964602) (lf 14698111123) (lf 14698111123)) (node (lf 55531042086981) (lf 864786791067549742) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175145191) (lf 882796792805621798) (lf 16175145191) (lf 16175145191)) (node (lf 3440927) (lf 15838576696) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 10000375941) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 9664036880) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 62127843418129) (lf 981890278326222912) (lf 62127843418129) (lf 62127843418129)) (node (lf 8255332403) (lf 1004417079266902084) (lf 8255332403) (lf 8255332403))) (node (node (lf 1171471) (lf 927848735286345744) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 131951596797976) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248573974) (lf 12818571300) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615707) (lf 6272640659568023879692) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537312403) (lf 117660831105068) (lf 10537312403) (lf 10537312403)) (node (lf 33539064438813) (lf 1116988373152940076) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990887) (lf 12819005460) (lf 1990887) (lf 1990887)) (node (lf 8658034785) (lf 13556596772) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537361549) (lf 1116999922857476160) (lf 10537361549) (lf 10537361549)) (node (lf 12027736550504384708614) (lf 105565330604086) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943787) (lf 936842187357421610) (lf 16040943787) (lf 16040943787)) (node (lf 3359023) (lf 114362497499206) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355901063) (lf 3178861) (lf 13355901063) (lf 13355901063)) (node (lf 15570616456) (lf 1116971880478933008) (lf 15570616456) (lf 15570616456)) (node (lf 47834460741651) (lf 136353267253326) (lf 47834460741651) (lf 47834460741651)) (node (lf 68727597867093) (lf 1062972120894373958) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1187857) (lf 13087473688) (lf 1187857) (lf 1187857)) (node (lf 134153036513428) (lf 10469343260) (lf 134153036513428) (lf 134153036513428)) (node (lf 136353804877976) (lf 882810539452432392) (lf 136353804877976) (lf 136353804877976)) (node (lf 2072701) (lf 134149814779916) (lf 2072701) (lf 2072701))) (node (node (lf 12282175639) (lf 927848737299611694) (lf 12282175639) (lf 12282175639)) (node (lf 16980091037) (lf 105558217064492) (lf 16980091037) (lf 16980091037)) (node (lf 7315693605) (lf 1044940126843371540) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 6567806593440074252326) (lf 3285391) (lf 3285391))) (node (node (lf 778273) (lf 116561319460940) (lf 778273) (lf 778273)) (node (lf 99740291179273090748661770) (lf 1135007169977614390) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104396091621) (lf 14966898758) (lf 139104396091621) (lf 139104396091621)) (node (lf 3473723) (lf 8707773027779420438578) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 8707908145663846449220) (lf 1138821)) (node (lf 8191210140627507527822) (lf 116559172075604) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59928551661581) (lf 1080966172667117626) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 1004417078058942514) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476770955) (lf 3391869) (lf 11476770955) (lf 11476770955)) (node (lf 59926403964941) (lf 83569326522392) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929188018558074372242) (lf 116554675683404) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147479) (lf 1062964968028889170) (lf 8121147479) (lf 8121147479))) (node (node (lf 936836693155217544) (lf 954870333855924252) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9076653868811560468630) (lf 7600896313666168111132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16913219740) (lf 105012755988492) (lf 16913219740) (lf 16913219740)) (node (lf 9445872513900345131196) (lf 765693304271880212) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 720660063086346376) (lf 1135007172595253302) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1153027620231151776) (lf 138546787221548) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040911047) (lf 111057050353700) (lf 16040911047) (lf 16040911047)) (node (lf 3293461) (lf 8707709972986590625834) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409359877) (lf 3195219) (lf 1409359877) (lf 1409359877)) (node (lf 12953329809) (lf 138551552344160) (lf 12953329809) (lf 12953329809)) (node (lf 8781650092566125297806) (lf 12885688384) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419314385) (lf 882808887433527356) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 81000834017446539126980612) (lf 89619861700624) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96218744414351) (lf 9150422813661565763608) (lf 96218744414351) (lf 96218744414351)) (node (lf 1745093) (lf 9298276022413756923988) (lf 1745093) (lf 1745093)) (node (lf 66528306077753) (lf 129751499767816) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7748434236364146507923) (lf 105564055535660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399583387) (lf 138548935098396) (lf 103916399583387) (lf 103916399583387)) (node (lf 843877) (lf 945832893937762316) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 8707745989688981749780) (lf 2023663) (lf 2023663))) (node (node (lf 1286173) (lf 1135014320964337722) (lf 1286173) (lf 1286173)) (node (lf 11953940565910645915652) (lf 131953073193006) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712016101) (lf 1004418176765280294) (lf 16712016101) (lf 16712016101)) (node (lf 3178789) (lf 111063291478076) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3490145) (lf 1006706695) (lf 1006706695)) (node (lf 10847144907794593103878) (lf 100065222246416) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 101553901350691461298487312) (lf 9150666030031676768320) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16443662547) (lf 1044942878508122180) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301739535) (lf 107212048171024) (lf 5301739535) (lf 5301739535)) (node (lf 16308920467) (lf 1080947480969445400) (lf 16308920467) (lf 16308920467)) (node (lf 16577650887) (lf 134153237332063) (lf 16577650887) (lf 16577650887)) (node (lf 8255266907) (lf 93467883945996) (lf 8255266907) (lf 8255266907))) (node (node (lf 10268876933) (lf 13087014956) (lf 10268876933) (lf 10268876933)) (node (lf 68723839311917) (lf 100060658843692) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925315) (lf 882810540257738772) (lf 1925315) (lf 1925315)) (node (lf 8657838145) (lf 15838576676) (lf 8657838145) (lf 8657838145))) (node (node (lf 10805813397) (lf 13825761358) (lf 10805813397) (lf 10805813397)) (node (lf 1035945575865442498) (lf 9298023804341949300790) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9224444023324234301610) (lf 1098983323848310826) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506479) (lf 127556905664586) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1188959098322862084) (lf 3375473) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 32438747504683) (lf 6715317487938654404632) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438020456222141603906) (lf 136353669906516) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936103172250566740) (lf 945866978798223434) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10035389073414974177288) (lf 1116982327987077144) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339772796951) (lf 1080949679992438812) (lf 31339772796951) (lf 31339772796951)) (node (lf 67626072629275) (lf 1004411577682149384) (lf 67626072629275) (lf 67626072629275)) (node (lf 14020102025499227553852) (lf 1062926485121597452) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 12282159239) (lf 107214061436974) (lf 12282159239) (lf 12282159239)) (node (lf 516155) (lf 1080969471201902636) (lf 516155) (lf 516155)) (node (lf 15906709733) (lf 1062972117538930708) (lf 15906709733) (lf 15906709733)) (node (lf 3178761) (lf 114360350015526) (lf 3178761) (lf 3178761))) (node (node (lf 516119) (lf 13087014988) (lf 516119) (lf 516119)) (node (lf 120410416439435) (lf 1116992771199860790) (lf 120410416439435) (lf 120410416439435)) (node (lf 138554573168874) (lf 13960208464) (lf 138554573168874) (lf 138554573168874)) (node (lf 3375425) (lf 1062957271447273528) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3195211) (lf 8707800062571324244042) (lf 1138823)) (node (lf 6509830173) (lf 117660831187030) (lf 6509830173) (lf 6509830173)) (node (lf 100949364644900102929432590) (lf 8855419042361449857082) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856946281) (lf 1062972119552196658) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476885643) (lf 3359103) (lf 11476885643) (lf 11476885643)) (node (lf 59927477723149) (lf 7084333434206809341976) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327135158341) (lf 136347495694412) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130803) (lf 1062977068226936936) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422724115) (lf 89620667432988) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023577) (lf 105563585773596) (lf 66524816023577) (lf 66524816023577)) (node (lf 794719) (lf 9396019212) (lf 794719) (lf 794719)) (node (lf 1007735) (lf 107762072190996) (lf 1007735) (lf 1007735))) (node (node (lf 3959644179) (lf 13087752250) (lf 3959644179) (lf 3959644179)) (node (lf 581699) (lf 136347495694380) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 127556167467044) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 114361155321906) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3408215) (lf 2483134469) (lf 2483134469)) (node (lf 319523) (lf 1135043458626453624) (lf 319523) (lf 319523)) (node (lf 53331750412365) (lf 927847081589702720) (lf 53331750412365) (lf 53331750412365)) (node (lf 1153054011731837136) (lf 1044938474623066172) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 86321394720907) (lf 837759150552727568) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664260774) (lf 8043645190834743672856) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14295802005) (lf 1117012562409160794) (lf 14295802005) (lf 14295802005)) (node (lf 16712130805) (lf 7231790286609372577804) (lf 16712130805) (lf 16712130805))) (node (node (lf 46731190542357) (lf 1597484) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150620029098) (lf 9150566931048665137180) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942187) (lf 1062926485121916940) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 11408850980) (lf 1958079) (lf 1958079))) (node (node (lf 10478020867438799962132) (lf 13087801408) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 125357547602052) (lf 1135002771931103278) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315742795) (lf 1099000915765919782) (lf 7315742795) (lf 7315742795)) (node (lf 3309861) (lf 134153036005436) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3195235) (lf 4765048839) (lf 4765048839)) (node (lf 15503581351) (lf 9664299024) (lf 15503581351) (lf 15503581351)) (node (lf 14027440272) (lf 14227767372) (lf 14027440272) (lf 14027440272)) (node (lf 16846315731) (lf 1098986074036666436) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745239183) (lf 1134996725959720976) (lf 11745239183) (lf 11745239183)) (node (lf 12685041813) (lf 9298140881439586730008) (lf 12685041813) (lf 12685041813)) (node (lf 9076798001593970114710) (lf 666607518017028104) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 8707628891700623392780) (lf 16980599003) (lf 16980599003))) (node (node (lf 7822122132367603810436) (lf 136352529055788) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106115557187741) (lf 864793387331960876) (lf 106115557187741) (lf 106115557187741)) (node (lf 8929278100447367282850) (lf 891794096455729172) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018097) (lf 891820483057057828) (lf 17249018097) (lf 17249018097))) (node (node (lf 103914386137229) (lf 14631329882) (lf 103914386137229) (lf 103914386137229)) (node (lf 8486466157489704943750) (lf 12214599734) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930605) (lf 778296) (lf 68727060930605) (lf 68727060930605)) (node (lf 3309875) (lf 127557308317776) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10268778631) (lf 3506545) (lf 10268778631) (lf 10268778631)) (node (lf 129205167055019) (lf 702645111196188696) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020456222074355730) (lf 131956025983066) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980549875) (lf 1062960569982378058) (lf 16980549875) (lf 16980549875))) (node (node (lf 79724190736521) (lf 107212853051420) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633258007) (lf 783712103512260636) (lf 65424633258007) (lf 65424633258007)) (node (lf 16846119123) (lf 936823495659749384) (lf 16846119123) (lf 16846119123)) (node (lf 16980599021) (lf 8707709956493916209164) (lf 16980599021) (lf 16980599021))) (node (node (lf 1253401) (lf 864791194952532022) (lf 1253401) (lf 1253401)) (node (lf 1564859) (lf 13825065004) (lf 1564859) (lf 1564859)) (node (lf 15906676933) (lf 122606955348004) (lf 15906676933) (lf 15906676933)) (node (lf 3178765) (lf 107763548586026) (lf 3178765) (lf 3178765))) (node (node (lf 1319063) (lf 138551552344140) (lf 1319063) (lf 1319063)) (node (lf 1053955576127045770) (lf 864793388137316410) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211023) (lf 14966997074) (lf 7584211023) (lf 7584211023)) (node (lf 3506497) (lf 1062963868517138488) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 9003074085033454960744) (lf 1204363)) (node (lf 4362346513) (lf 119859854442586) (lf 4362346513) (lf 4362346513)) (node (lf 131405666967751) (lf 9150666026733141884986) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577380161132323242064) (lf 108864469516344) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1155085) (lf 3539327) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 100065759117336) (lf 1433647) (lf 1433647)) (node (lf 1745107) (lf 1135043453861691468) (lf 1745107) (lf 1745107)) (node (lf 16577880279) (lf 1099008066416705644) (lf 16577880279) (lf 16577880279))) (node (node (lf 10403094675) (lf 1116999920441557020) (lf 10403094675) (lf 10403094675)) (node (lf 32439015923739) (lf 8855301932278463594524) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827035) (lf 846753702135431180) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 127553281785876) (lf 2105595) (lf 2105595))) (node (node (lf 10537361547) (lf 927848738104918074) (lf 10537361547) (lf 10537361547)) (node (lf 1630403) (lf 819750794793762862) (lf 1630403) (lf 1630403)) (node (lf 13282196226605860044900) (lf 129757338239012) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490077) (lf 13556596792) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 4630814725) (lf 4630814725)) (node (lf 1400995) (lf 684626314640162832) (lf 1400995) (lf 1400995)) (node (lf 53331750412305) (lf 1116998268757835840) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679251) (lf 1004411581708681284) (lf 7852679251) (lf 7852679251))) (node (node (lf 79174300680324) (lf 13087408144) (lf 79174300680324) (lf 79174300680324)) (node (lf 1466419) (lf 9298023787849274884120) (lf 1466419) (lf 1466419)) (node (lf 16443416725) (lf 1135043453861691488) (lf 16443416725) (lf 16443416725)) (node (lf 16712114409) (lf 846753699786424332) (lf 16712114409) (lf 16712114409))) (node (node (lf 10182981046450943836164) (lf 113262784528428) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1548349) (lf 9298239962830412316700) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 105013292859412) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 458788) (lf 8658067569) (lf 8658067569))) (node (node (lf 86322065875085) (lf 981890282822516800) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834057990151) (lf 102266795671606) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846266603) (lf 105014769418282) (lf 16846266603) (lf 16846266603)) (node (lf 3162411) (lf 115461874925636) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355786375) (lf 3178857) (lf 13355786375) (lf 13355786375)) (node (lf 15637733513) (lf 131951059927056) (lf 15637733513) (lf 15637733513)) (node (lf 16107839632) (lf 16643981388) (lf 16107839632) (lf 16107839632)) (node (lf 2007157) (lf 945864779774967878) (lf 2007157) (lf 2007157))) (node (node (lf 11745222791) (lf 819744752580083736) (lf 11745222791) (lf 11745222791)) (node (lf 12617924756) (lf 9298239960631389061144) (lf 12617924756) (lf 12617924756)) (node (lf 16711852185) (lf 1004393985495842824) (lf 16711852185) (lf 16711852185)) (node (lf 16846250203) (lf 111060070252556) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838675991) (lf 878304193596047406) (lf 5838675991) (lf 5838675991)) (node (lf 139100906021021) (lf 102261024309292) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258181) (lf 1004417076045676564) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 909835981346619428) (lf 3187075) (lf 3187075))) (node (node (lf 6936696433977169445004) (lf 16107724912) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 58829979639883) (lf 963870381587398710) (lf 58829979639883) (lf 58829979639883)) (node (lf 110016824881924623630434348) (lf 13154115652) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3522871) (lf 134154512400466) (lf 3522871) (lf 3522871)))) (node (node (node (lf 684626317392527492) (lf 3309941) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1053937981793255562) (lf 783709901133545496) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 120410819158163) (lf 16643981408) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980582645) (lf 945870277333106768) (lf 16980582645) (lf 16980582645))) (node (node (lf 114908697043081) (lf 878304192388087836) (lf 114908697043081) (lf 114908697043081)) (node (lf 100617327796375) (lf 100066027552796) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855819) (lf 1044909887320743944) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050869) (lf 9002893890470824935436) (lf 17249050869) (lf 17249050869))) (node (node (lf 10330320810210796666888) (lf 927848737836482614) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11806208975238779568160) (lf 16643981356) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449944167) (lf 1826852) (lf 7449944167) (lf 7449944167)) (node (lf 3375377) (lf 127554758180906) (lf 3375377) (lf 3375377))) (node (node (lf 1269911) (lf 113260637192270) (lf 1269911) (lf 1269911)) (node (lf 59928820162635) (lf 9150449853951027707962) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449731119) (lf 15839256684) (lf 7449731119) (lf 7449731119)) (node (lf 3195205) (lf 7674755365147364638780) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155655) (lf 3162439) (lf 8707773037675025088580) (lf 155655)) (node (lf 1564823) (lf 1135020368882270286) (lf 1564823) (lf 1564823)) (node (lf 59928820162629) (lf 136351925076026) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943823) (lf 16376389748) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033517067) (lf 3187075) (lf 5033517067) (lf 5033517067)) (node (lf 59926403964965) (lf 83567984345112) (lf 59926403964965) (lf 59926403964965)) (node (lf 133605361344659) (lf 113256140750924) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980549845) (lf 1044950575089516626) (lf 16980549845) (lf 16980549845))) (node (node (lf 936828446616682632) (lf 107212853313564) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1107989974220161190) (lf 9297978754052024352796) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16980287645) (lf 860268902083624972) (lf 16980287645) (lf 16980287645)) (node (lf 139104664527037) (lf 9003074034455920082956) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10805780629) (lf 1080971125167358006) (lf 10805780629) (lf 10805780629)) (node (lf 106115624304800) (lf 6443073580) (lf 106115624304800) (lf 106115624304800)) (node (lf 16577798375) (lf 108858027065380) (lf 16577798375) (lf 16577798375)) (node (lf 3178773) (lf 1098971775351849002) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953329821) (lf 131954482479200) (lf 12953329821) (lf 12953329821)) (node (lf 131405532684431) (lf 116561118134336) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419347177) (lf 129755190755384) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 24740957888517) (lf 878285499884830736) (lf 24740957888517) (lf 24740957888517)) (node (lf 11142328850567594852390) (lf 8043618169236979400728) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16443416787) (lf 9150666037728258162766) (lf 16443416787) (lf 16443416787)) (node (lf 9150697582724241866934) (lf 107761266884616) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013756563) (lf 107214597963820) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648939) (lf 10469769244) (lf 103916399648939) (lf 103916399648939)) (node (lf 1585337444088922144) (lf 909804096918732812) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056439) (lf 1062930883168108564) (lf 2056439) (lf 2056439))) (node (node (lf 12550627467) (lf 1080971125435793466) (lf 12550627467) (lf 12550627467)) (node (lf 46734412128261) (lf 864786792409727022) (lf 46734412128261) (lf 46734412128261)) (node (lf 16712016103) (lf 1004410480183771174) (lf 16712016103) (lf 16712016103)) (node (lf 3473695) (lf 16375513144) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 13221601413) (lf 13221601413)) (node (lf 1315106069256880132) (lf 79171280011280) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 62128917192721) (lf 9150566950839874437184) (lf 62128917192721) (lf 62128917192721)) (node (lf 7718199347) (lf 945863686705791044) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140973579) (lf 963877532305375248) (lf 1140973579) (lf 1140973579)) (node (lf 16308953267) (lf 136349643374616) (lf 16308953267) (lf 16308953267)) (node (lf 14430134471) (lf 107764958093380) (lf 14430134471) (lf 14430134471)) (node (lf 8389615675) (lf 6936723446222775697420) (lf 8389615675) (lf 8389615675))) (node (node (lf 14295408787) (lf 119857706909740) (lf 14295408787) (lf 14295408787)) (node (lf 68723570860077) (lf 837769590141796396) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892547) (lf 9932890132) (lf 1892547) (lf 1892547)) (node (lf 8658034753) (lf 13959299108) (lf 8658034753) (lf 8658034753))) (node (node (lf 12684861595) (lf 1135012670153392192) (lf 12684861595) (lf 12684861595)) (node (lf 98531217821735768159698950) (lf 864791189114060854) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250187) (lf 1044928579018416170) (lf 16846250187) (lf 16846250187)) (node (lf 3408175) (lf 129755660517446) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13356032135) (lf 3244397) (lf 13356032135) (lf 13356032135)) (node (lf 15570616456) (lf 9150666003643397701648) (lf 15570616456) (lf 15570616456)) (node (lf 63228026216531) (lf 138552290541646) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936103172250681428) (lf 1098987173548294214) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 44531361882121) (lf 89620398833688) (lf 44531361882121) (lf 44531361882121)) (node (lf 16376103060) (lf 85767007600668) (lf 16376103060) (lf 16376103060)) (node (lf 16644751512) (lf 882780300131205128) (lf 16644751512) (lf 16644751512)) (node (lf 68727732019261) (lf 882782497342423052) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14429659287) (lf 954870335063883822) (lf 14429659287) (lf 14429659287)) (node (lf 1135012671898730652) (lf 927847081589604396) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852564549) (lf 1044916484390510612) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 765703199876530214) (lf 3293443) (lf 3293443))) (node (node (lf 221207) (lf 117660831105100) (lf 221207) (lf 221207)) (node (lf 99740291233316286277107722) (lf 9150512902146787754038) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1135039063399416036) (lf 13557555274) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506491) (lf 909834881834975288) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 9003056050843736145988) (lf 1204357)) (node (lf 2214830105) (lf 116561319559252) (lf 2214830105) (lf 2214830105)) (node (lf 1695823) (lf 1135009369000869946) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 1044940128856637490) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624254603) (lf 3416479) (lf 13624254603) (lf 13624254603)) (node (lf 33538124849165) (lf 1080947480969183256) (lf 33538124849165) (lf 33538124849165)) (node (lf 8929206032956583854226) (lf 117654187327564) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147447) (lf 1062972121699680338) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 963877533110681628) (lf 1204243) (lf 1204243)) (node (lf 35737953558553) (lf 837755299040804892) (lf 35737953558553) (lf 35737953558553)) (node (lf 138553096568988) (lf 76972189581324) (lf 138553096568988) (lf 138553096568988)) (node (lf 1056891) (lf 6936741465019331723284) (lf 1056891) (lf 1056891))) (node (node (lf 1269787) (lf 1135014320695902262) (lf 1269787) (lf 1269787)) (node (lf 140750441922720) (lf 117654187327532) (lf 140750441922720) (lf 140750441922720)) (node (lf 16040911015) (lf 114355585286180) (lf 16040911015) (lf 16040911015)) (node (lf 3326229) (lf 11945836594) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483101701) (lf 3227987) (lf 2483101701) (lf 2483101701)) (node (lf 864779649611399312) (lf 1117024662070427760) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 8781650092566125265038) (lf 131954281152576) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445818464107210014928) (lf 909830485197799484) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 81000834017453136398098442) (lf 107212047745040) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 131403384971431) (lf 9297996766251510611992) (lf 131403384971431) (lf 131403384971431)) (node (lf 2007253) (lf 1080981565830070358) (lf 2007253) (lf 2007253)) (node (lf 13872528070710259515448) (lf 134149546344456) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1220629) (lf 360483) (lf 1220629) (lf 1220629)) (node (lf 138001394393259) (lf 1116978477548535836) (lf 138001394393259) (lf 138001394393259)) (node (lf 876645) (lf 1004418175020449804) (lf 876645) (lf 876645)) (node (lf 2023647) (lf 7674755343157132083220) (lf 2023647) (lf 2023647))) (node (node (lf 15944730714125) (lf 12885426211) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681115943859833552900) (lf 136351119769646) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16712081641) (lf 1044926379995160614) (lf 16712081641) (lf 16712081641)) (node (lf 3195173) (lf 114361826410556) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (node (lf 10847144912192639614982) (lf 102264245534736) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12396716473473078771728) (lf 9298239982621621616704) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16443662515) (lf 1044942872669577284) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301985295) (lf 1080953530431176720) (lf 5301985295) (lf 5301985295)) (node (lf 102816619585683) (lf 1116976278525280280) (lf 102816619585683) (lf 102816619585683)) (node (lf 14430036119) (lf 860264503768612872) (lf 14430036119) (lf 14430036119)) (node (lf 8255135803) (lf 6567806579146423091212) (lf 8255135803) (lf 8255135803))) (node (node (lf 14295441557) (lf 131952334995500) (lf 14295441557) (lf 14295441557)) (node (lf 68723839311901) (lf 100062001020972) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925283) (lf 882786897200971796) (lf 1925283) (lf 1925283)) (node (lf 17249050873) (lf 16375513124) (lf 17249050873) (lf 17249050873))) (node (node (lf 103914654638221) (lf 13826023502) (lf 103914654638221) (lf 103914654638221)) (node (lf 963883583311200390) (lf 12214435894) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1941613) (lf 12819251250) (lf 1941613) (lf 1941613)) (node (lf 3522863) (lf 129755928952906) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1188963496369373188) (lf 3408241) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 90068884478223274941366282) (lf 6862891440528599253016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102157552558725185994768402) (lf 14362083414) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104933028083) (lf 1004418179181199434) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10035389081661512728588) (lf 1116999920173121560) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 31339772698647) (lf 1116978477548273692) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696389844703002650) (lf 909832137216704520) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14020102025498824900668) (lf 1098955282677432332) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 14429642887) (lf 1080971124630487086) (lf 14429642887) (lf 14429642887)) (node (lf 516151) (lf 1116998268757737516) (lf 516151) (lf 516151)) (node (lf 16443580645) (lf 1099000914557960212) (lf 16443580645) (lf 16443580645)) (node (lf 3211529) (lf 8707800042780114944038) (lf 3211529) (lf 3211529))) (node (node (lf 778255) (lf 131954482479180) (lf 778255) (lf 778255)) (node (lf 129206509461643) (lf 9298239977124063477814) (lf 129206509461643) (lf 129206509461643)) (node (lf 138554371817700) (lf 13959422032) (lf 138554371817700) (lf 138554371817700)) (node (lf 3408193) (lf 1098986069003108408) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 9002947967751213940810) (lf 1204359)) (node (lf 2214797329) (lf 1080981571400237142) (lf 2214797329) (lf 2214797329)) (node (lf 114912858300615) (lf 9150566947541339553850) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722695761) (lf 1099000916571226162) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624369291) (lf 3383707) (lf 13624369291) (lf 13624369291)) (node (lf 11068316684945203691532) (lf 95667712540696) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 46734814781461) (lf 138546787385420) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 1062977062656868447) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 107212853477404) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 864776895462899740) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 14966423564) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 111060607123476) (lf 1007727) (lf 1007727))) (node (node (lf 3959644171) (lf 102265520750650) (lf 3959644171) (lf 3959644171)) (node (lf 614467) (lf 138546787385388) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 127550328922148) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 12616958008) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 4630618117) (lf 4630618117)) (node (lf 352291) (lf 684626311150501904) (lf 352291) (lf 352291)) (node (lf 62127843434573) (lf 981890277923455040) (lf 62127843434573) (lf 62127843434573)) (node (lf 1153054011731804368) (lf 1062952873400983612) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 86321394720901) (lf 878304191582781456) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664260750) (lf 864774697781821464) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443416725) (lf 9298276025712291807322) (lf 16443416725) (lf 16443416725)) (node (lf 16712130793) (lf 7453151215494289850380) (lf 16712130793) (lf 16712130793))) (node (node (lf 10182728842672787832836) (lf 10939367468) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224227824150620029082) (lf 1080949679992864796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106994141370981130044981282) (lf 1062972117002059788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445859000902036996286) (lf 846770192460890148) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10478020867438799962124) (lf 105564055633984) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1026937276495052932) (lf 1080959575597514798) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742763) (lf 12819185706) (lf 7315742763) (lf 7315742763)) (node (lf 3326245) (lf 108864805060676) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3260771) (lf 9597689991) (lf 9597689991)) (node (lf 12282290311) (lf 113259361976336) (lf 12282290311) (lf 12282290311)) (node (lf 131955422773392) (lf 14630469708) (lf 131955422773392) (lf 131955422773392)) (node (lf 16846315699) (lf 1099000917779185732) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892722831) (lf 1135014318145765392) (lf 13892722831) (lf 13892722831)) (node (lf 16443220147) (lf 1080947480969609240) (lf 16443220147) (lf 16443220147)) (node (lf 16711868629) (lf 1004384089891045384) (lf 16711868629) (lf 16711868629)) (node (lf 16980598971) (lf 9395699724) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237015) (lf 138549404860460) (lf 1237015) (lf 1237015)) (node (lf 139101174472891) (lf 12482723884) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876069) (lf 1004411578487455764) (lf 1876069) (lf 1876069)) (node (lf 17249018049) (lf 909834881834975268) (lf 17249018049) (lf 17249018049))) (node (node (lf 10537312397) (lf 1335392) (lf 10537312397) (lf 10537312397)) (node (lf 1663051) (lf 131953610063926) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 12819333180) (lf 62129722466349) (lf 62129722466349)) (node (lf 3326259) (lf 129756331606096) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9731907717) (lf 3539313) (lf 9731907717) (lf 9731907717)) (node (lf 129204361715851) (lf 8855139800492854706200) (lf 129204361715851) (lf 129204361715851)) (node (lf 120410953392339) (lf 136354072559706) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662549) (lf 1062972121162809418) (lf 16443662549) (lf 16443662549))) (node (node (lf 114908697059469) (lf 878297595318222876) (lf 114908697059469) (lf 114908697059469)) (node (lf 93696104730989123407855638) (lf 9297942725255005323292) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14698569883) (lf 945860934235734024) (lf 14698569883) (lf 14698569883)) (node (lf 139105067180221) (lf 7453367388276404027404) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 31337759301641) (lf 878307492667850806) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564855) (lf 14630469676) (lf 1564855) (lf 1564855)) (node (lf 16443547845) (lf 516132) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 108863060230186) (lf 3244301) (lf 3244301))) (node (node (lf 1319055) (lf 954876383787122766) (lf 1319055) (lf 1319055)) (node (lf 1053962173196812426) (lf 7600923351756606799930) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584210991) (lf 15570821224) (lf 7584210991) (lf 7584210991)) (node (lf 3522881) (lf 1098993765584617528) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335435) (lf 3408207) (lf 1335435) (lf 1335435)) (node (lf 6509830161) (lf 1080983770423492698) (lf 6509830161) (lf 6509830161)) (node (lf 114912858267791) (lf 9298239979323086733370) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577380161132323209296) (lf 122608834625592) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 24740152582155) (lf 107212852977692) (lf 24740152582155) (lf 24740152582155)) (node (lf 25841409253391) (lf 819738700165857304) (lf 25841409253391) (lf 25841409253391)) (node (lf 14295916741) (lf 954876377143345230) (lf 14295916741) (lf 14295916741)) (node (lf 16577880247) (lf 9127100424) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013707411) (lf 1134996726765027356) (lf 12013707411) (lf 12013707411)) (node (lf 67623924949035) (lf 9150449837458353291292) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827031) (lf 882810539720867852) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 129752305074196) (lf 2105591) (lf 2105591))) (node (node (lf 12550643867) (lf 963877535123947578) (lf 12550643867) (lf 12550643867)) (node (lf 1663171) (lf 102266258800686) (lf 1663171) (lf 1663171)) (node (lf 1621357445551800420) (lf 134153237332004) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3522845) (lf 13959299128) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9463472261) (lf 3473755) (lf 9463472261) (lf 9463472261)) (node (lf 1466531) (lf 85771570872336) (lf 1466531) (lf 1466531)) (node (lf 62127843434513) (lf 1135012667535753280) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679219) (lf 909834883244310596) (lf 7852679219) (lf 7852679219))) (node (node (lf 85771571798154) (lf 89619861962768) (lf 85771571798154) (lf 85771571798154)) (node (lf 11289920813158002606098) (lf 10201169944) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134704470204565) (lf 9298276037806919712880) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249018089) (lf 882782497342259212) (lf 17249018089) (lf 17249018089))) (node (node (lf 10182981046451145187332) (lf 116559171977260) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 35738222026797) (lf 9298275991627431346204) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876163) (lf 81370236092436) (lf 1876163) (lf 1876163)) (node (lf 8658067553) (lf 12616957988) (lf 8658067553) (lf 8658067553))) (node (node (lf 103914386186389) (lf 105564055797824) (lf 103914386186389) (lf 103914386186389)) (node (lf 12027736550504854511682) (lf 8043618185729653817398) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906726091) (lf 882810541734133802) (lf 15906726091) (lf 15906726091)) (node (lf 3375405) (lf 127556503011396) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208351879) (lf 3211625) (lf 11208351879) (lf 11208351879)) (node (lf 1360008) (lf 136349106503696) (lf 1360008) (lf 1360008)) (node (lf 1728595) (lf 16912449612) (lf 1728595) (lf 1728595)) (node (lf 68727597867123) (lf 1004418178912763974) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892706439) (lf 878301993096364056) (lf 13892706439) (lf 13892706439)) (node (lf 16376103090) (lf 9298275989428408090648) (lf 16376103090) (lf 16376103090)) (node (lf 16644751572) (lf 860280996443275272) (lf 16644751572) (lf 16644751572)) (node (lf 16846250171) (lf 114358605185036) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838921751) (lf 11678277678) (lf 5838921751) (lf 5838921751)) (node (lf 12953559197) (lf 1080966172666970156) (lf 12953559197) (lf 12953559197)) (node (lf 7047258149) (lf 945860935041040404) (lf 7047258149) (lf 7047258149)) (node (lf 3195139) (lf 936859778536783908) (lf 3195139) (lf 3195139))) (node (node (lf 270363) (lf 16644595832) (lf 270363) (lf 270363)) (node (lf 50033081278475) (lf 100062001201206) (lf 50033081278475) (lf 50033081278475)) (node (lf 110016824868412175078228012) (lf 14966882372) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3359035) (lf 129757942218856) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1138699) (lf 3342709) (lf 1138699) (lf 1138699)) (node (lf 1053944578863022218) (lf 819738698689380376) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133604958691475) (lf 16912449632) (lf 133604958691475) (lf 133604958691475)) (node (lf 136905641205973) (lf 1004418179583852624) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 114909770817677) (lf 864780749122306076) (lf 114909770817677) (lf 114909770817677)) (node (lf 135801968418983) (lf 819740899189112860) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 1062954524547579912) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050861) (lf 7674755338759085572108) (lf 17249050861) (lf 17249050861))) (node (node (lf 10330428900450345598996) (lf 963877534855512118) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11806492703664705601592) (lf 16912449580) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274567) (lf 107764957872164) (lf 7047274567) (lf 7047274567)) (node (lf 3408145) (lf 129753781469226) (lf 3408145) (lf 3408145))) (node (node (lf 1269903) (lf 113262784675918) (lf 1269903) (lf 1269903)) (node (lf 44535388921869) (lf 12482871354) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194347) (lf 15838576735) (lf 16175194347) (lf 16175194347)) (node (lf 3227973) (lf 8707773033276978577468) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p30550 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x123e1d0848e87130dcc1c4438786e60e1a27fc51d09fd3fee1cf8ffa87ab0e741ea511b8742446a883c23d220d439e11390e6a10b0ddc8425167808e414a25fc049097d45963028636a2c705fc8b0c8490f2322143c847a38f4607c28afc03b0759457687883aca2b7045c8944839909e20e23edc8850fb545663028630a2af08a408551558cd2454e1d6880310f9454608a9128a29f089c1c6514d8f1a21f28a5c5930b161b028a4c5e30bca15521eac0670b2a0f528a3c0dd01b2009a1d6c3930759451628a874d0a4d450e1a09126891b0e8424651418696449a837c37901aa41ba89fc213068244f60c881b4a27306a4068820c83c31d1428c913908c220ec41e8897111e211441a852703c2130a89dc7452256085442881b50f3f1fe43cf51278442449a89cc1990d9e118427751378452063289ac6d7066914ae28a852a876f010c1db51338a3e137a898c6010bfe1552897c37702ca0c12896c84911072214441512b8a2a08542934f03880210347815129872600ec09d90f10759123632c848ca22b445458f8b13067e2bba7eecfc31e42125c7ee448d82561232893c5150e9a149c85a8382a24b0e7c2e58554a22b44545b7834116c10cde1ba8336a24707cc0fe818ca24307ec104818ca23f0484247511d85a6009c13981a70671446e28e851f091144662c9858f0e6d0afe11c82bea22f088c0c65115868a0d2c5fe5113852a3aea888c3a102421232887c6d7066d42b63a890aca21b0e84246477190861dc2830c39d0b120f421c5c37304560d841c547c5a0c21f12885c0cb05550ce61ba8338a2130dd436b8338a20f172c04c827e85730de415c510586e6089c1c351039d9a3b641458ee2a20315742d050ff856a43f630686090aa943ee52a8b2101422dca87cc55d075943de39e86eaa1eb00dc879c563075d200e42188028f1b210c3c650f1900a1e3e3f5878ea1df14ec29e86e2a1db15b42c590c6a1d717dc1b880cb055121be39e86c50ba61bb430e888d111e21ba874c0d50211439e1b190e58ea60e32871c5f70baa1872294c5150e92111c29450e1845a0e3286fc393080e158c1d542498ac200bc12450dda18e1d3c39b4b97873a148428f83d48fa3221c3e8410d821a17542eb8c96821b2e1c2e98b96820f04340fb81069eb73d6c2b4856520213d6e7ac85611eb5436e2aa866f0bcd4366095849085ef0dbc17b50d78ede1ff2859c36b2165435601883aaa1a7023c1f950d1834206741f950cf8a3e05bc013819b0419433644b87c4a197145429481b32193211c3cbc88f0f2d431e36986d10aa9431611690c381aa042a061c5c30c2102fe05f800d0185430604783f4a0173f5c2008fc89e0b3c148058ef920053c16860840308023c12860d015081a3bfa85fc5c707ea0fc400f86d90aa90e3e1b9838ea17b064c2784ef9880a100477c442d8a42038421650bb811e0fda85cc56d0b7e17aa85bc515044242cc29490b58fea2136427884ca16708841c250b1808a417c01350af86ea1b7c856c5ff0e6d42ae28e83750dc21cda1dac049076942a606a822d0205424629b90910bbd429e24d8115027942962af8246a14701b4850c7af0edf22243b7509f8c0a18d2124c2330522092284ec1ad0a1d426e11987ad048d42660ed80c0a12f219c3d850958eba1fea849c70b0bd94246432888710a5423e119803505260922846c0b9037a0724106508b8ffe219e4408866a113073c843c0fb0171421635281710611204e40988870ff5091601b8237050a15ac12250838ace00ec24d83aea103189c3108736a0ff126408b813ca0fb15a4124507b842a07c429387a1112e211283cc7b30f1721ac3c550779026221c3ba50758d661ae439b50738c0618d2838c1f703ea0ae4396830aa0df181415c506d811a02e2831c5b10c731adc2f0c6bf0e6d17761cf90628a5f178429785dc8c6718cc3908638a0c7172c04c83f4a0bf047408d820c8f73417c3dc5059805e00b4784906320b12a265918af1085b183c21642b786f20ada53eca8914fa41ae290860f086141a60b2818ca0cf148421650658f76203e421880ea0c700a482d5061912e21b2403c88710251d763ae8806a0bf221c42e44bf873612fa3dec8870f79417640488149063059c10647658eca20c242fc57f07851d863b0885e8fa71d943e948098ec2202282dc39b096a0eca82cc031005e3d0282bc5df20ab204c4438864897f15dc25f5053873615c41da44bf897e0eda159c379056541463e188730f35413e25a904d87360eda825c8870f7141261cd83b4a08f03cc3c0c84b0be321cc3c0416f82d605bc01345ed8be214ec2f6504582da05a4013504382c60584013438d86e60e32820c0cb01e140fe31a856d0c6d1dae3ef889711150e0e1b583828ed317dc22087490a2e032c10f8529108a212c3b5876910761e0443884f101de101430e503d80e601dc013503b814203a281ccecd05263dfa81bcebb1e9a0a3479a503584760ab413c503385263b927fdc19d03420fda7f9cffb1fe610347f34ffb880a100c7f64ff9873e0e6c7fd8fff081a3fe27fdc40508063fea818c233048940be392871d033e0cda815d02b204e40b662c844714a940ae62d902998f6110c52e5027888210dc630502580be018c10643b9808e0ee2811c29505163b32810c28b05223cd280fc2210701) (ReplayFast.packedGroup 6 0xdc05852158dbe0ce2909c0cb0bee1e12908c191068206da907c34f0e820e0a8c4d18901dd17ee108920b069217ea906c0cb01dd482e39f852aa4130644903c6c7064948162e0827aa40708843a6852a9063147c41852018e8247fe1c186ed10f61fba8fec21d014a46ca8fdc1490282009a8fcc26d064947de2959161030145ee3a4917b0a5147ae05091eaa3eb011c1d951f385660ae4304827ea3e306440db8797108e14928f7c7b7100947b63c0852aa3d7032c13680ef21d647a6866877ca3cf01ec11491dd23cb08140c651e38d9e0f6427851e187021e4e3c98180a3bf033c20a51ad8dc213fa348c215088e028429491ad109607a42f880ee8bf71b1c0c8836d0e7e085428a8845108e1f7c3cb887b064a0c8c0da81b70dda1bac85e80810b6e18fc08a80a30bb621943de87d110a609bc15f86910bf6215a8eec07b0452040a8edc1650611468e2fa91a2a3b3032c8d951d7808a02ea8d9c383236603ba8eac5f72372474e8c9861c91271e5c3d1479f8f3e224a8e8c199239f1b3c19251cd82ca0c2a8e5c27d0675472639f85d9238f45ec29551c58aea0ec28e1d1b3070547062ca83d2a37f07fc08251bd8d8a13c28d6c215235946468c8861ca3771b1c84485f704da463e43690cd0fbe463c15451b9842646d28dbc84d0a5546d63a58382a3671e0c3fa51b181aa0ada8d7c74d070546b629491aba19206da8d4c0d5230d469e3a68383234b42d429551a3819a104a8d0c8710c3d467e0c881b6a33b00fc8cdc08f018146662038edaa32f06dc864852aa32b1c3c1c151938fee21da8c8d18b0a551e4e3c987f4a31f07a4192518d8bde45628c5c84d10e9462640e877ca30f181415b51858c1e0ada8c1c57107611e6e2f8879aa3031d94400517f8d8a13ba8bec849106e130a8bdc6ed22f321ec42351778a521e04078517590f61bb28b9c7f5109a45128b8c857108945be3b38844a2ab089c1c7513980ae0164106511d80121ea2889c22b071d411e22390470a51442e0f888588f0b03bc30e878510ed43fe301842ea1f3159c8aa50f58c0618ba879cf410ace3d3a876c73f22d9438e24a8f14a1b721c430e50d58c0a0ad2865c3250fd31fa442850bf813a041a85ec6eb0ac21bb285bc23f2239426e2b3909aa11b011484650ad8ae6436a83dc51520f5078634681e0a14f0de487f50a5842a432a293c7450a4d422639e90e2a0fb0dac85b503b842240ea838c51d2271407e20690f49df300c487c489d8da642b244dc291222522661b8910a912f08ec8764895872643ca447c39321a9223628b90bc911307e4838485f872a217a443c03920f9221611990a491030ff477c4873807e4222427c39f217d210e01d90a6848308cc120438586d60e12154c371055109c611b827084df08dc13743e9872e0fa2420c21d20810efe1ca83be878b0e541e242f986de0be2127c235049d093611a824c85570dc415542a586e20a921f2c39707c90bee1b782fa854f0dc415342478466091a121c23304850b0611c82c08ff30dac80f438186d60e021bfc36b06fd0df61b5837c87570e4c1d543a987260ea21d7c393075d11c61cc847087830e541e043c3872a0f0a1e3c395078d11b61cc846c88eb0e6423a446f873211ba278c51709e1104e28d84128f4b1fe43d247f78ff21fda3f4c7f90fd11f763fc87dc8f9f1fe43e747858ff21e120f8c84f03e11e76427879c9047213c41147eb909e21023c1c84f0f051e4e42787928f6f1fac3db477b8fd61dea3b9c7eb0ee51f5e3f587d68013210c004477990861de2438c87310e1208643988208f9721cc3e547c390e61f0a41bc885106d21ee447888c907b223c41e47e1911e1f823e0c88f0f81215e44b88568ecf225c3b3483b912e20ea40ec89710391f7e44b87de8fb3225c3ec486b90d621ea414c8811051205e44088168eef22043bb48279112209a429c88710a51d6e443875a9057221c415471b913a1c6a42dc8990e35216644d871a90af225438d453790ae14da42ac8550a6d214e42985368f57216c29b47a990b214da0f8c7a903e11e9e3d381f08f4b1eac0f847a18f4a07c23b3c7a103e100263b380088ec71d8c004475f8ebe00223adc75b00110c861b6832086470db4191432586da0c92277c51709dd130e28c84c2898b146426244158a3610521f1c39707c50f9e1cb83e687c30e5c1f04473873211ca8b6c5150a4d148e28a85228a4b145429251458442451289ac37522690ede1cd83b687730e6c1dc5125847a4492887c375221d447e1d0911e8a53087c29450b38e9a42ca8b5c22d21d143461cf90d0a1a70e7c86950d98cb2436285dc39f2175420e1c99082a11f159484750c1873e43021dac39b076945a60239048a09f15c4827505b8092416a15ac37905690aee1bc82ba886314842184279847a09e213ec23d04f909ee11e827a87670e6c1d943b187360ec21fcc39f07f10fce1cf83f287e30e7c1f8442b8a4210aa214c521085110be290842e860f0ddc183430b86ee0c2a186c377061912261d0848886770dd419d433586ea0cd2199c3750665096e11d825a84ff08f413f5035812240d2248c3a10921122e1d0848a87a70e741e944d58a3e1352182c37706090c261bb830885a708fc1694281847a0a021e8c39d07a10f361ce83cc879f0e741e743f5873e0fd21fbc39f07ed)) (q (ReplayFast.packedGroup 6 0x9541a982fb0e461c74046827f0a76418c13442fb88fa0234116838706a609fc2a680d5071e1c8415c825306be0cf43ac87230e3a1ce41b9826b047a027495e803f207a049460a82fb16f22ab457242fb845a0e3c38e80d50e420ae4129847d007e0e1c1a983730e46023413f854d047a40f40928c1501fa49b4933807b04960d7c19e87590eae1ce404e92bd053a29f417d8ca7258529f603d8069220e09ac53e8c0318fe1b1c593819124121f9c3ef879d11161bb40db85d5041e2b5a53eca7d155a2a2456ac43b16512ab610a8aa718f245b442288470fbe21ec5bb4aa7842a064c547d1ab22d929f653e821b025214ac42288470fbe1e5c43d8a8f154e2fa43778bc2954f48240db8193177d2a3e5838b0125062c0a53eca7d14e608549058845108e1f7c3cb9209036e064c5534a7d95aa29ec55786ef842a4a5a23ed2bd01aa08b41b9916b215210cc03492c724ce47741c783870e721c7439087230eae1d6419e835f06a60ae4125825d14fa0bec23e8c7f159204a45ed447d886611f459391dd00d210cc37786c714e610cc10d812923922bfa377caf9025229ba23ed1dd00d211f46018bbd154a04a6189812888fb09ac36392090fbe222c37686eb24e61ab496b42fb84d60bec60d8cb9197a2ce436392090baa1f7c44586ec85f70bec5568a7915b62b7c363821525a90bee03b807304d608f4034821b05f62cfc5f88c21146a056c0c8852b109221143c887df02fa0c9409a8cb7195a3054838847d04ee40f217dc21b05f62c4c59d86c725a90bee10d920b1092211442387910fb61f7c43d9209183a2f042ea86ef02b605f48e3865d025e1c5417182bd05f529f606a91dd04d610cc53e8b9515222e6c5b08aef0436482c3638191219529f606a910723ba09ac0348433053a4b6c13f801d012a49d41068157099e2de428a8ae114fa2a045348a7f151e2a4c2fa836d042a1a3c90586c722e12b8610d91f70a560c4c4228b4715c22d4c3ef9208a5b7035403b91dd047a153413b903d20be139c274816f041a049c25782e2a5b30c4c17cc15b0d1e0be296bcee105263d2a939ced705263cf265dc10d197617646494c15a20e08f427f8095034a09fc2a6802696ef305496b8b7715ca2d5c3628193064930566028c1524e62ca296bc5d525061bb43638c00a5ab17548e346ef8baa1bba969c17109a94b4636291c6a593086c0c050339e9e40cc7f0412982b64b22092c129024a0832967c5d70ba62e6a966c47709cd473e0c991cea4e706441925071a20e09fc00e809520e249cc27f52cb82a6077256ed2cb15ba175c56852cb8bb217545664bdd82b605745ee52c98e8a47de10d91f6982b1b1c3628c14a587035411692c3258f0adc962c721071d4b0e95e8cbd06a6306c363835f167206445ca833d04d60c9496087df1972222c2ea873d0dd94b0611692bf8eb20e3a95ec36124694aee0058015018147fe3a086c523fd4ae61ba819f04194ade0cf8338996f1b3c3638cb6a56b1c7436d86df207e1552941c7490baa4a0a929c27d0c0e494a533ca67197146be11087ed235d4ace30780e1085d4ac61428d78a55f3cfc76c82851ee549be0af926ea55b0cfc955c26d23a14aa60e5905ea54b0c949528382a54f09b419f86cf033246bc19292a58fc21fba951c08d0f85497692e83aa8f87170413e47bf8bee0cfc136829b0f7e1f0c86687f30552078c8da52a194ca320294fc43518c948c61ae9230a53b08848d7529b8fbe0c9294cc26d067e0a6c3df87c3219a1fcc15487110705295e21a844314ad329e5328a67993210d46534a6588823172531d29914ca299c2208a62a5334a64221844719314a6665c844519294a5e0c886cf24cb0c9493281b6a1b7174c39e82150882482c86d91c6a427084439e80a3242548ce42b9232a52b028c108929388864a3a948c0cd042210f4947d20b251b1e04077523f8e92087c91f528b807e02e28b7c51502ba45bc2955289809e093a938c60f24e14a1e159820506194a162e4827ea5071b143765281808201f293fc169060949f6209927b9042212a93cc21b24ef45b48bc86eaa4eb08340b9801504a647ca8e3c73f238d49ce23b8172a4e3038415c526f8d260bda936c42d220e4612935c73d042217540508784a4d301a40785267871e498e38f872124c549963ce87e6a2f71754223873f0a5245ec86dc84b0e2e436a836c04520d9498612882b505661cb4930526384a20ae4930c205061546160709184a4bf02b43bd8804a4bb16843b087fca4b701a4125859904cd1e4e3c98384a4470dd49115259a2f245b292bc1ff0215495602183b2a4a7172c83352518f2e06da927c221234d49368058fbaa49720dc4245189a312104a0d9c1350365492641e8846a48f0e0c922c1b70f3a1fd2921c0cd01dd49068f783aca47f17d40668784a427174c909523d8eb243820cdc19b033a40f23e9c0b7219d1d8e3e98762a40f0644903523b83360674013523983460832903c349240d48de0ad8180a46b08b4872481f907a207a919c86d0c3948c60cf9108a43b17dc0658845109643342f8887121d6487407748698ef621a2917c81d082548b61368f72a457100c7e052298d3a1cda913c3d9244b17f420952238db60cdc329c6530e6d488611387590719487e2fe82a8a43b0a3430e521b8b4248663b087aea42f) (ReplayFast.packedGroup 6 0xbc5838ce490c7368498c8d7906d2340c43187b7048e090c01e80391caa353496382db1b7e0a0c7154d998ae61a242a585e69a07368498c8369261636646818e669b3315fc2cf8da126320da4309837706f209a402d825b1b2314e46c5c5430bd535ce08f82d29ad301040c4807c9acb42c43e288989a1b16fc8604d038ae60ddc1bc87050d12151466fc25b00b609a2666c5730e0a1a22583c05b04b62b7e2a185ee90c313cc244485f89364542322c03d0c8a091a330c05100dd118e01c8179160d0da61b48dda88af48642ce436986d2115c6fb84631b3200f471382470d5a19163d787612449118e6fb84631af11746920824688c700f4119857f0726091c84d87b50f5e200c3b083ad075648942cf86610ba2214a1b4d30b06ea0ddc1b488611b9e118c00b805b05a6193c72a8e671a06367c74d80311c82091a231cdcf08c6376a2d0c05102f201ba231c37506ee0de412d854505a6047c96f930b0c8a118c6c28e5b0b42354a322cd991d1635a42d0c03d110a125c920446386ea0ddc1bc825b0a8a0b4c00e857b0a8635e41c98233007a22143d687b50f5e39043ae88030ec2168432283ad0756167c6f385d107ea217c429840f08c60efa430ce4d1b2a3a6474a8e0f007a4b7c16c8e8705ae3594719849705224bda1b4c3691bed203e046828087af0204056436986d235e46ed8dfd07ae379c6e6880f0b6e36da407c3d71bce203c31d864710bf373401e837706f2218466f8cf7050e40c43da880307560eb4206849310be333a430c03d06ee0de402d825b0a86168481887b5100637c41d5840d25e6344a407c03d072620e411c93210f550f5e1eb880f0c8920e6985837706f215ec2bf825b00b633aa407c72b06ea1cd41bb83790b42150c2e6825b002a09e2322c4010c8700f481886158f6a200c1d545a186ea0de4143827b1b6d0da69858ccd06d2115e9858de086d30da422b8d7f198a366430a85a11b151856018857f00a20e5411c84010b6a0eac3fd88050ffa1d744298773263916860188cc50afe01441ca823906d237346b985b7101e21843d4859f0b4218ec32386450c861d0c30a8d9110b220e468683ab0ff620143ae8773078a2b7c0374d0d86ee0de42068d0d094e217e279808f091e0fdc00b854304b5203e6e68d730b6e00c42bf8051072a08e440787711006217c1e2806f075a103c260817509264c1c2798d9109c6191c354885310ba4892720c0310f6a200c44790df081a10048c444578afe01441ca930b0e6a082c1b4802f1cf2331c7288885263e1eb43da87af1b7e1d743b887611b9a217c036859f08620394309843f08ae390273cd3231cf2223a991c02f264539e6017857f00a20e5473c8ef90ff620143fe875d0ee61edc3b0885f00de01b4818859f0b42085c21c80cd014a1d0c2eb85f50f0946262bf80510f5a1ed43d7875d0ee21d8442f806f00da167c10b80cd0c2a462273cc493005e15fc0288e790eba0f1426088850f6a1ebc3b8876100de16840ba92978d52138a73cc02f0f5a22126e6c37506f234e62e58099050133361ba836906f239547338ccd1b3e3a6c1c9803d263e3734991888f081a100469c8e79011e4a5a991c80526431edc442531f8afe014411c85b7050e40c43d687b50f5e1d744298771263b1d8442f83c50c8e1914321806f0b3e16842fa8adf0e8620e442c531b805e221298ccda1261a0de41bb853904b6002c98bc4ad07654c5690c859ea62716e41f24acf959e4c465f1830f062630f2987c55f243622123b4c1990d9e1da2850d0a100dd49f608a927ca61b12b41d84a5794ae318421c8a5aa6170ddc1bc93098b2a019c12d530786ee0de41f883f3260b150c00a825aa60716fc85d530180fa4bfe00a80baa5fb1b9428852fb83ae030297cc14b09d14bde9209030a5eb15fc1df52f389e642ea978c4c725df01741e952ed810e16e41f352eb8aee0ec2974c70b03b60d9a973c1db06ea0dcc3848366a5cb0d9457152e38d7a4b863268688a5bf0dd41bb92dd8256196416952db8b7e179a827c57122f90126024904e8f9f1ddc056471b8f9e1c6a96ac37506f24a0a5a8cb6f061e2d42963c37506f24812961c63f022a4b0c15f87d50fa21e3443c813b062a19a2961c311061e453609d914d0cd11dde3bb87b0a52f172c1405283811a09e293ec13b20f2221293bc57f00a20f121dbc577076d49d601c813b248741e412352258afe4402888c4c722214826263858907a546ce2bb84b3076d46ae334886b0f6545f60219048a2e315c41db50ff8c9a447a865c49722fa4512858c5f70c3942a622890fea0e30db436388568fb31f643f64cbd8e9632ee10e91b2996f47bc8184c798a8a0f4463c4cad847a08ec15a4c79890a1352610c759222530763aa8c158b5e18c2329c6570ca52fc636386ec848300e41204be98aee45a25e1c0cf244914de3b2853697831c7c3968630977f1a340ae84c4977b087c066927d0a552dde1158386967f00bc2b48b0780de42841234b038e7e49da580c0d101a6009a57fc1910d8e0c8a57cc21f087a490a577c22d15592b861a8826d24110bee11680d505f64b1a56fc15d0d1a130a56dc2bd0cba0b92556c757071d1f7629592d90fba2142544d045004e0b141844a7d811a08f4858447d997604345c942fb845a0e3c1c3837308fa1d6406a87210572))) (q (q (ReplayFast.packedGroup 6 0x355a6d3c51f0a4216042bf8da707aa38f29b2c51f0a4236d41ea8e68a6c71c8c3979356a6c3147c0c484e0a6b744849ad532b8abe00d481850d38a3a14848694be997d207ec101851d097e4caa9afc7090a110f0e02a858307854d7607e8454a6b7147c27053418d82139a417c1ad26810f9e20085b5105e1d9440b880107ce000c44a532d89464cb29acc04f0eb54d5e3609132a6ab147c2909320a6a718dc2f34adf8a722b7a9a8c57522d14d3e2b39128a65f1474997534d8e0a147425e8508a69715d41da534988060eba991c1fb04061474285932303b94d1e2ba930ca68b147c28e852107e60fc400e854b09214d0e28e85210132172c1fc53418dca143299fc3650e194cf628e852107e60fc4006853b20994cee44186b0a673147c28e90d8996f00f465b53378a3e139a99ac30906160b1c999c2590aa9487e067921ea6631d2422385292317462c30f51a1a3421fca997c7050a114cb628f851d2651446e326911aa657077428553298242122a86cc3a121b14c9e28e8521264b16fc1f853238a3a1c2c284532180ba0f3a98fc6e103560ce298ec5b51c4f158c7135319847609828e0c06723814c1e28a86650a4e44b43574b2386b6443a56acad5164546fe0f991bea60b015412653018526221a97dc327220d4bde38592e98b8217ba973c5c10bd54b8e3508554a5bf16fc1fa52d38b960fda94bc0430ae209a2923c61308b9490e041840501594896274909b0eaa1cda90cc50903421442907c509231314448a8c1a109fd426e274869909c13a4604185b51d21422e372909ca0af15fc02883c29d3721f43c6907e9d171eb43da87b310561e344358e8a9d3313042704e95898205d42704e91880a0f92745c13b0cd211c40ba84c1252d3a1e342870c9cf3025c04c83389a9b1a949694d2b8a7614e420b83d1002a0fd268dc0830b6a101482b83e49a0f04641608d4d20611e6612087991a0e12bc1724d079bb61e646bc824105c615ac01e92e71a0d34662b58e5a9a0f0da468c8d071a36045417582470f5a1f4415f8647094234aa733c37506e64ba23ccc7991bb5391e2b4863f048e0afc6a6c7d10f591e666a68d7904821e646894d33880234ca6d0d20f0ece1fb23ccc7991a8a126c0ed837506e60d9c3848e028faf084c92347998fae373c2b5803d1b42351419e87991c8e380a3ccc56b007a0da4123863f022a1eb43da87b30fa21e3443582bf0582210c09d866b0cd20bac179831d041e1cec0db86b111061e6265bccb7075d3956921813c9ca315ac01e90309c8f076c715c7090a2136fe20085b50bbd353612082dc8faf4b546db47ab85821f5c3d54d3d8a76152c3444d1f8e120b72681c58925e1334e29982be848309046bc480f89d614321e2c1792251090696f8d030a62155c1e2856b0ad2159468f8e471caa394416b82d90c9e203c7158d4d1b7e00e4669828304821eb43da882b0f1a399c24987051a79399e238813b098205d435e84af09c9396e01e82469c9b007400780bc9c83005405e4e39807e4c02719c00f003a02ea713c3af2116176a681cd031a8a376c96f8d9f1be3125c6f84cd3821e334a70ec01d0181383e2a5853d0e1617ba675c56d19d5340e7078dda90ff340c43f4e0f85b24b7c6cf8e03092a37c26f0c6ad0cd136869208884901f0dd41bc85c1101d365684b85da8f9f1f3c8184d858afe167a670c05b1ad1336682e83e48cc315bc259904c8c2b185412343699b424c641b4825d0cc2376c670803d00623362670cd790ad60ddc1bc858b04b6012c12e82470f6a1dc44018ce11c0601bc1d6817509261af42744bd9861e0c545ec4d7f83aa03026afcbc5062630c269ec6bd0d1133fe35e85b099a7045c1ba837725be0b4c3278e90999f15bc38492e28cc3374c1bb83790b16096c025825d2616333c6ed856719a6361466c8d3d006205e424d866121ae0eb2669c5670cba00f412387b5100633fc6698179075a12546af92df05c533fe2b3803d048e1ed43b8806f19a7334c24d8cfe999f333c6ed4d5383ae02ea67fc5671b3e336267bc5bf19df15b431485ea999f0ddc1bc858b04b6005c00a804b001609746678cee99e700c46794cef99de35e2679c3ad21ae01b2677c5671b3d333e32e8493092a4bec66781d905be4b7c6f84ccf82aa05d46bc85670cba00f412387b510062cfc1d58cf7199e4b7c206840908060b7c67f8cf319de15b4314870b25b533ae31485b099cb0c4c18a8b48960f0dd41bb83790b3b09ec982827886d34c641b483c5878a157c2ae8d7e878b39342b58d9486d337dc6d093191af20da43928731078a1aa436085730cfa1674583483980b6096a2cec03d048e19143d787610b3a01a4134459da6160ddc1bc883919d6167402d861304b6218e2a185e6878b368498c8d7910c637841c9803d048e1eb43da87af0eba1dc4401876119ca3be4249849b092a00f432e930b06ee0de41e2857b0afe096c6a98e5b0016012c00b8b3f25be05d416f81d902a90f1688086ad1c3a014433083c502ea13042714ce586d235e401e82470f5e1d841bb83791072338402d825b0a72150c672859e9bc34c646ed4ce58c2617aa431cda1263235e41b48863092633946cfc03d0ba1340e3db824699cb4c6472a85730d0e2c1e6d0930b263238e42bf8b070f5e1d842cf86130bd92c1e1bb8379048e) (ReplayFast.packedGroup 6 0x4ea60d1903ca74f0c9c17153a58e8e47829bdd37b0211478610c91e0a733022c9cc4f59808601f2761cf591d86100c7b053858baa30fa86bc5d50bae317a732c1ab06751ee664185d918b501c686b807081b303649c2459f8b0239943dc859e8fb31d1c10c87d8a7471a3c98353a180ca133c1e94b97805a2e5a9cfc22508a6042a9cec7452737086c29552ff80164bfa9ccc1c301714e5e5bf85d316e54e5625691f4a727022c0e180c0a6af08bc1064f5d801a4d5a7aacf5508023d729c8c05119e54e3e16a9084a71b2df418a8b628fb34b643ec8380a7170c4453f53898e421cb434085ad0d814e1e196827ea6770e0499d87f0a34b08648d25385811a0aca9c1d1630a554e0611091a4a6ff141c05f5373a6e64df61028102a6f7035c30847f9a28a42d43fc51a58e9a46943fc5379845a0e3a9bbc1db017d4dd620c85dca6e714ec29c873526aa040c70480d50c214dc625784e8816702cc295536f8d1e1ac2059c8490d1e4cea057c0b3000602ba9b5c03126d54db602e9060a6d701b486b888ea6d3067c19b536796da2dc42e98b64a6cb03541594619909621c430c5363855e18429b0c0d51eaf08940854ebfa6c23d5c2028ebea6c310342008ec0a6bb023405e5357802a01f29aac1f303fe040a783d0112036100c7834b97809e39945cb806ca69b03f401f80bca69308940ee534580ba0f429a1c22502054d0608a8d42a67b005413e532d812a09f2683c6471a0d4ad639492b4a2df086c8b7452d807a14b2983c73b260d4c76200931c977b10f45de4d658bee3592322c55d0c894b5e96b8fdea47f10fc91f52798e7e49e2909c445242547563a591d4a3770d1c8dd51d9843a47626f2c21f1bc932de2b58cb6a65700e41235301806e4d22972c55d22bd08ce11993009b7f158c6df528d86c24b92913c0cf244d478e0cc91e28d230d4434845278a2a149a93ec56b24f909be146826e9cab05b472a520b869646e257fc34915fd44462519110a1ff0854905501f8726407a77cc3931df1221e11988868ff31d343fc44ab895643fa854c0d721510e2e3a9838aa4fb00f41d5521183e607fc084511d808e466a137c0810b6e09ba88dc4f307ed444e8f98278a117157472d507d8b0a161c39b42f78d1e0bda836c08d01120ada823c01d001e03fc0e880ba98f3005c0b58c789d1f16341e84e5f80c2083272ac2570615392e221844718b5387e11280d3041938562c0824c9c13148406b820c9c0308ec1ce8595218d37ae30385549bcb032c223928d0a5137863a6907c882b033421f85f50829372e32786889b77025c27d83f69b67023413f4dad8eae444a6d3c5f52661368e11191e700f602dc05a9043031936760c98d83842a06da6b8c213242135b6188830f15b1350e31f82be9a2f07548364ced8072395266ec52126b92e0e257850a897312e46ef4aa78e8a2a9a2d0c02d0b410ee62bb83b88cd312643344789856e096a296c52d0ba10f563b78788878b00e409d43b78b0215fc68b851f19da4ce41db8cdd170604bc016912107aa045c1e243d58a3e14846d683d51cbd2e0e5c18ced05b235225c1c599170635246b6814f26c52e0e391872f0b321b041db851f025e448427343b78e46147c3978599076e4d041db887d8a3e139c34184e0876f33b499c857f26aa397c6b88d431b062e0c08b85811a2e14b42cc817502761e2c3c6880110fa36749b283b7075a369a1dbc4b3076d367629685331bc10ede391872f076e4d5a6c1c57f0b02124c24b84991b4e0edc9b24d71831235b2676cced1a8635c45c1c03917050f1627081790afe1604296853309260f1409d8da70f1a12cc43e8de126c935c66768d710e46147c397859909ce35d627084af0d8135c66a1872f0afe1c8c2cc817522424d547048b8324fa124c89986c122360edc72f84971b4d33b62cc80b1825e02c266ec51f0a4233b41ea8cdc9adb147c6b684b709c135b62cc87230a3e1cbc9a04d178a3e148470f83d51b452e5e825876c970b152c29e85ee9707147c2908d709703023413e44bb8ee62042058c0b103ae1474253c4b10a1511a63188452816302c468b4467843e411a058cdeb264e02c46a443bd894e446a058c467077a37ac6fd93431aea12ec6c1840d006e156425883ab0b6e0a34040840d006e02c2233cd9d077b37ac6fd8e01077a35b42348467268a3a3a234c51f0a4216042bf8db288cf11a42af82330a3a148423385b307e111a69a18dcb0f5a4caa233c39910a6191c31e8e1505b23a721decd491b7616dc0408deb268638046e580351bf6157c119851d0a424d141f983f11bea00542a1853b172e37942bf83bd081a0ed46ef43bd8732147c28e8521170a2e045c18469077a119c88e44bb89764cf26ddcdeb268636ea6e5c293050a372a700d3271bd735246be934d006a37ec2af82331bd63804149908f080a16d4041932d2116124c25d84bd1c954d7e147932aa69b12c49a693629caf12c49b0477b88220f0a058c51d100a1ffc3bd80b09c970e5c3d687b510064d247258e571b4e18f4429508b8a3a1ed43d887790163219c058908b0bbd39962c0804f049936ce73283d51b6545ce34788569b13170413f4d718b0215fc6b883d51b1138f61cc84951df12fa6110874d22e60e1225cc51d09724d7c5f44d57895a142a6a1c51f0a4216042bf8d4307aa)) (q (ReplayFast.packedGroup 6 0x6da5f6c7290e425234a4c870c8fd343fc3f49206931735b45f648ef931623ba7f8c4031fe1535e2198632a9ab170c20c83f0a32f087c8cb54d38cca2c0a8cbc0a3232d534621e8c24a99f132c0b954cd80fa098a77fc3d91dfd093e02a824ea99712c427454c98ba62fc23b5c76b240d4fee10f93faa98f09a4130805b28f14f269e48026a98b09a4130807504b55006130803f2801530e27f850aa98304ac24754bfa8fe135252aca5714a952f60b294a0a22f052c88b5473858651cc19b533b8d1e0c4499d53c580aa4f12a5dc03f00f94ef642693bca913004400f80baa85b2764a4489cea8231ca43969410a81f180c396942d226129b6a078ac2938b29c41888a6c91bf238c18888de93172714187898aa973141c2744ac195822b0aa5bc5730bcd52d617293c98e6a1ccc09193c8a753069c9d454b38882308aa58c17109cd52be11f8127207918462a4854f0c21529e1ce94a6a95b04840aa54ab86862c22796c4031e5952a62e991c6a94f0e7ca2294a581ae10aaa51c7450e8e312299dc7472675121e243865aa943018ca3c549f985e320418a8ac4a93b088410a821b14e1526e72a8a88a93315bca1b4ab99892086c55c54978b1a0f329bec1f526f9522e29c948aa92b019c747549395860c5463e544d83ea5132a48cab7041e2c6aa47c7470e96320261acc2f185a10ec2208c34a77308549dc548d8ada50daa45c53b0c21305e0c98191182d522621a89caa90f158c9b5447f8e521cb42a8865b08fe009aa22c547288951e639a87290e661c84a3c548581ae114aa41c7350e6652060458089041951fe03083d0a8fb171413e547b812a0832a3cd11904b5514e8219453004d512624084d4a84717fc30086030e5a08a403d944923b609a472a8165284641840c684d528ef053c26f544980f6180430294490c4a09a20dec1bd0181512603d915701a6512292bc1f324ad51d61618b2328e707f418454718b864302a37d2bb04b551b658a8c2d18465054615540d985a5034611546b803a0552a34ce8f2759519e0ff833aa8cb08f411f89bd1cca2642a31c3150ff150ee09a873f2875496e0fa925a8ed71dac5f8536982ae0c323cfc79f22d92f2e2e2827a958310ec5604b9782522f2a3eec21b27f62124441874502b61f745cb8128a25b0d64165936892ef0c4c89648e391c60c4c4bb546191660c4c4535287847a08ec11f9286a8bf1cb472a908502e23a3ca2ed42309a9516e49a89310aa951660c68143029a2c02a2bc14d0181515638285eea8a7050c0c654518476097a9dec21f087a14aa41ec51b23c61b3c41e4381841e0e043f887f50f221e749de494587420e746a68944a89f10d4913532d866a4cb419b53bb834e09f23d0d3bb0f415136102810aa4b70814084512d84364fec896874524b5512e0f9838ca893096c12f544782ce137aa22c54d0c21510e2dd85e8a4f31b1c93c5441833e0d641618336a87f08ec11f8306a87b17145c0543b841e45b442488470f221e5c9ded3bd02fd4cfe3948721267d20f641e885aa873063c27f54378b0a16c2a1ac5bb0bd537ae3058dea89db13b4209543385960cda8b0c73b0cca1aba0bed16102f950c6009802101812d4e1878b52a85f1cd4399905f02a950b663c903ca857067c591536f84a24dbaa14c3a1073a25146a68926a84f01140aa542584a2099a9b7c2c7060d49be390872d24dd33965b1830f16952d466728b50972f2e5c9b75423847e0e8432c8554a4cf499c1288888a4b74f64094925b26dd50861b0838892ab254c4aa8554929b252c4a68554a83f0b1c184526f8ce61b020afc69302be1ca439688370fb649baa0ec2c723b5458e10d813522c644aaa0dc23d04764d92a0cc4810a1549be261926f08be0af432d46eb86861b1c33286eaa82f4ff431940e381c60832a0ac2150a4a211c05587971b39504e048827c8ddf09b405586ee903f478c40f9226a82313fc0fe84d4a7ef086c0ad93f68f3f211c0558797233d06d63cf81b4a81f2afc21a8ac0a81b10d4612540b8496098292cd25917e1469618a91a4a813127427f540789ce500c2745405822e33b25bacb7916ea10d45b9540388ee3532a00c05b00f906e609a81b8a7ff0c9c13d53fd8c061152579c0a501422bca9fdc7450a554fe60518ae4a7ef458c29253f5858642129f9c17106194fc627f849d0a214fbe1af9220a7db057c26153eb81b247ca5cbcb9727054fa603482628977014493b84bb00d94f9e1a982d305c54f961128e08a7c70d3c3fc53e1843618629efc25104c14f761618b22a7b702ac8cf42f782b60bda3b7c06d0ebf1dbc3af519f842a0d148cf53d984361f729ebc7490a554f563a48522a7a700f41d753d185c60b241b353cf82460b8a9e6d05f02e54f2e34783130d6118663a486190a554f26093820ca78f035c045808f1c124e842154ff39fe63bb477384011dd14b3696684e8a78b160c1e353c3880222529e0c17106154efe24f83b2a60b005c03e40eb843e14ac3c080ea8eef160c98243d788a6041a0ddc03503760f5a057c035015e06ee3bb9030837306e40ef81ba9d0f1ca43908e86a77b079c0da53bb8fb60bda9dcd0ff219206ea9dbc49b196d4ed61e880dd05654ece55f8c23062a31729d8c4c109cd4ebe29d853926f743a49bd53ad89d2139c24e84d4a75730bc5eb830f1589) (ReplayFast.packedGroup 6 0x182439093790f261ca43f5867d27122ce499f870d0b320cf41ad83d722d236cca1890c121fa114c5fc849d1572304c60d948b224e311462c4bf997f250642704bf9a4ae530a5facbf917e91a1634285788fd7029c06a860f0e5a4e7c1eb845325765134a3447bf9e963df41438fde814f1c849bc8793014e2ce42cc87290e4219f4386835b067a4cfc2f987eb224e300c5938c5916f22eac63d85d701561efa622c3fd080e3ee2621cf75050e3d0261bcf43050e3dda609cfd71f763dec7ec8f4720163f4c1438495196d029ea5c872126f21e4c394872109d21a1c386835b0a02029a605cb33162a2d8c1a28bf297f340847bf82831e992c1614490231efd2ae65828ab897eb3dcc7d982871e7d1e7e5a88a82814f0cf42f980a70f3d18463a4918a820b5114308845302092e9e8938b2696ab2dac5aa821523e122369878b908fd72ae43f5850111191fae1c08c2f0e9245b442287df0fd62d8a446c88d185e1d248b6884b10e252cc30f4b918e9646848dc4b6997f20d145b54b5d986a51b45b1410584520414a2b9458967732041888bd696672ccc1a5834116ad2cce572833f16112c96a23818c954f2d449c58a9094f30d6c19c49c5938a29e254ac749195d223655c8bf9163630e45d38b6b156e312462181910156175c13681b320a20a6a377cab3152a2ad455186ef14e11e7e19e835b06ca2ae41c08b3b0f3e1d0c8b6884510961f7c41d88710fd64a345b28b5516d211043678aa7111a18723f5ccaf174a2c5c5fa8c3704da473a1c0cc4517f22c6c61c8ba716d6064c36780ab04da4992053c72d164a1fcc43887ed0fbe1fd43f5879d160a17cc053912716660e046598f8d172e304c0d78c0b170e2e445ae83ff0d9e13c2605c0ab1815304e6b881b70326304a7c6cf8d170e2e445ae86cf1ae22236202888c9f1b175c605cc9118164ab45d94cb3996630645c992ad176d3d4e3f287cb243d2ae6a4e94908f3f312455c94a30f3d3bd677a8f8d050a3d4a598c34106962d62053c5f30e5a2cc488a87ed0fde1fcc89390cd0f8221c45ca8c951972175c0534b5f868a2fd2576cb5f15da0cfc58849c5862a27129c6c011003e0302600cc01185a308c5b18ab1185e1d1410d8caf8882175c8c84c4b84da487a61ed02718f52cd659287f50f3a449c59a4c01a9ba30f462685d716dd2cee61e8c4b189a2dbc6238b1f08825052592cb0516621d1c1c14b13a71a2a12477c37d0fea1fb43ce8b130fbe1d1c59287d71ae2064c60048df91be23ba0afcb3b195e2cdc5f58c191966057c0c886cf0fc60c92a45c5f329b629968938c7a8f272994302860f01aa1e4c03d948388a6455a3c9c5bb14ca18143c985eb06ca089406a941b0c1e181429f868508a64e7c874807300ee02d40eb94b5004d517e3a583848c8715ac32153bb89aa139a3c9c72d0b76299430285eb2712183c306879307ae4d14229925b2759305e21d8c52953f0c4418a8a9e91c73b843568ee491bf237c18a88e28f271e4c53286050c1e114a5cbc74b0c391e4e53286050e424de42dd945f00ee03ec2f580690c1e18142e785f3271215b406093df29062e5c0ab8c17160a1d1c9dd83851f3e1e4c3f88a6d0f224b22a2fc5bb14ca1814a2685eb0c1e4e242b68263292a517a871cbd708762f42532ca650c42179459c942321c5517e39693aca1c7299430186010bca188459c85bb09ce517ca634f1ba1c63c6a532c5bb14ca01ec13493af8ada17aa59dcbeb061e2b5a532ca650b761cb42f5853f0a82522c9c4856d01ae106420e94c704d251d472a807701fa09ec544809b03fa4eb2532c5bb14ca17ac1b28225294e1cd4399854129161a149d780d7016a07140eb810b041a40f409182e494cb16ec53293890bd5299659d872126f216ec2e785f30e5a17ac2b6826900d22e5ca3a8a648f271e4c3a583850fe621c430e930fa04e31623c9ccb917d62b5ca51815b0f252cee2dd85eb0ada1c849bc85f30e5a2c1460b94c704c251d41258b3b0fea1fb442690cd228a2eac5bc94bd054d2ff613682a68f3f30ec5b68b1d0f3e2fea532d4df16de2aec6268b1f187a312c88a8bfd0436299498754df985a52743a28c2f296646425cbcb9729bb2aec6268c4b04362994a0fc74923212e5e616949d1562306c3a29191172d4c3e05591f0983730bca598c2c91bb0c5418888dc96771d1c1c28383062a2cec5394c178e5a305c5984aeba83e2c3c19f8aea97731d2c30d4b398e421cb414cc67d0d81029e5dc8b9519722ce460d874b0c3609b43df82a70532029c2c0930ea9b71d2c30d94d9a32646d25afc34b06822d7aa0fc34b06822d72569ca9b151a2b4c9568aa896672c3c5998aeb255a2bd299ad43f26694ccea1f81712782507c99941bb850a06eaa5ecbab04da300a9ddc31506222a7253ad1352776443a1c0c74714ea0c541c0545783ea08140825207a97a35b60c6948328ad2cc65828b311ada51d488a929d236a32e26b6ca7913164a741a58b511521305e3fa884d228a31f2598c37d070a1d2c5984b25964a2c2457892ad15c92cee1a58341150129d6426879d22da2aa489f8a74966b2c9c6b88c0296632cec1a58b98965f08641098a72960b527410c821314e911e6274847909cd06d63638191036a1bb253ccb05061e29e2589c7eb0f3a305c5988b13165e478c59a4c17982e)))) (q (q (q (ReplayFast.packedGroup 6 0x1042548121223e009c279807f07c639c2a41c495290551fe20483fb28fd520e1d6918128f951fe29d947f0ada34c473892f31d1151fe69a8e7525e63a32a3ec5170a3218f4236546d9bf215b46cd5087807e42ec211808f09f6421c1065459811e009a44ac5170a32125431e9459112951a60c48b68a8b3460423654578112023c83354498a36145c2da83e0a5eb146c28c92f4a88f020c1f154458a2e146408b846ea49704840134a5780a20f02414c51b0a2a49f43ff844a84e3146c28a8828810b1ef40428271032a1d6a3d0c647057d13169eb924b098904460898111022a1e8252aca5514ae316421e8c52a85f2f2c69c9066a8470ddc34d8736a84318148a952d381324b4a32ac0670ca916a62d485a30aa9507634c86c0a833004400f80bca04b409412d53f9814a4fe232ac59507a1194632a86510e6d503e34e87370caa1352942c32f250920a693e84490fff20a43ff53c98c96192439b53c184220d4405081b6a73f42ec36f85cb06714e4610e833f07054e2e2b685b0a6e71a5c34a8554a6df1d5c8aa53638eaa452434a866f0d81490e102842ea0ef490c83b8e90a67f0fb421850b3862a42ca989c36324794ade112845101ae4adc084530f8e164d2295bc45101ae180c83387510c6a141498152ad86b24ada953c5910e6d4a9683e85b0a51b162c12f4149a3820ae43079496828305240a08379228e08340ce91faa4cb32b4013914700b60ae215dc23b0575490610e8e1c8f8b08741c1461d8bee18743e282aa8e37146c1b885fd0e360aaa83cc93512c226548dd89e0826f41e409b520784be162c2d851f18a8a16c28e1d1c301e5477e4988935004d474e2a2947ea39f1b1c0ef48638a72218a8dac3d300c2419a8c9c7290e3a18c28c5c7290e3a18d2192c5a90b46431a0efc33f04da1d2c2fb81df0552078c0f492a483bf1f1c86687e10fda0c940ef91b4a2b716942d590c686ff1d2c8e9837ea2a716bc896c7550c6d04fe2b58497022e49d209cc13f000a04e22c2c58519fd44a63a4873f189d445677082851ef943ce7df8ee108063f32872c221254d163e2e2858e96d3075c5b4415f8b9e057a53cc6d714f1428e3a194a2a0a31884a4650398ea6508281bc69f26dd0bde18982f6a04717f48ef4c798d3a31e2810c69f2839402e36d912ca00f1a949e047ab84721eaa308c61127ad3fde6178be918f53fd620e8e8e9fd71c2c38282e69e0b3e947cc840d1dad3bde7828ed39da6101c20583fd1ded3bb67768feb080e102c7734feb9dd610347f44eed9fea3fb42048eec82fb086c0be4fdd8d5a3f6277ac0fd0c652cc65988ef49df740dc7439039050a3b8a651c043262d2cc68118ca295cf2d945988ae69da73b4c1ff8409200d3b4e77d83fb1e01328e6518ebd050e3b4a651c29319453e3602e8e8e9eef15d48be4f378b1a10849a246158ad600f430a4f1b8ace00ec24d91530cd92ce659c8f1b1fb93ca6258942e9e4b18940834bb99772517a2c7c58f26c53c8e5b18de116f1091e2af8051048d3a1e81b82872071328e14682951e6d2bae21b8ca2820b2bac0824bb9a3262ee270ece1d23692b065608ac4982f305c62d4e1da3262e5a6b8c087262535b65768b6c99670d848724caf9ca215ac01e924098c7159c8ad4c3d9e463ca424a8f249827045c24b9128980315a47f04bed9fc2126c78f4ba7a1e615a42b58fc297272e4c24d84971fed2e4e7f784991fd52e46203948696d301145aec4a929592d567a193911e812ce67ee849909363ef259ac00f1c392cbe31e866a87cb204c1f24ae39d5a3a7c1438ea295a73f5c1438f7a93171a1c33e84e891df13a426f816709a9223639487210e1a3a1c33a91308fe330f462c47eb9392275c22089da8f27181c85d94a48ddf10d46314685855e51f2123c02f2146091a038c88f006201c2306c23f2791149601d849b21f10fc632c94c087af1594123438185ba1c24171415f8ac63d6a082cb691635029e053860507ae180c30085ff0f261c849bc87290e5a057c034807b268a13a427386870a0e1c3419e835b093a140425693ad179635341f8815703fa07d410281050212026c21986250d0a0e0446f9319281d0e0655c860d07021494424879125921bbc5b1460da24e0df43f887ed0f221f7c0c08ad2820b027407e8c13281a29b48938105062a262a0afc0a707ae057c06c85ab28450f5e2d78b3882bf029c30184e90a0e0f5ca4a8e8f2576057c08343d789d2127427386050e5a4eb46a6944d2942057e3128266820b2cbc47740a7814e01ec3c987290e42057c33e8b39267e1c342cc833d06b60f5c03d872126f218348ee80d702091836114809d1ada513421985f30c1a1fac58a8c2d184630bc444c21515291fae2f98ba7224e2e4463d460d8c1a2d54571460d8be62e9c8938b911725057e053807b02be0f5e30780d52905057e053807b04520364a1b8bed26e6097c1b2920681b301ec13440a7814e0354a0d860f0c1a1c849bc87930e521cb41eb93450fd619f49c48b39267e1c342cc825d067a0d6c229936523e60364135802121d2496c87e8889166a135c2808b5d0be6449c593888d02bd2fe67a382931dbd2cd627094490a151faea5c83d7014e183c30693450e424de43c987290be61cb4274868708a61c3419e835b275a496c04e8b3518010f5e053941b0c1e) (ReplayFast.packedGroup 6 0x330c2898407081235ac6849081099a223c854948898231784702844b0ace3042645ce051942112c25880030bc2159c6b38c118076520a40ac003013e381428a84330bce275c40a8e971ace101c84148158b6250dc44788148897328428184d709b212c424983c11c0a17842b384fb09f213cc1f1839f0006027c2198e891ac200ec608844b0b6250dc40ac5891029112e1cf8c111992144c219844b0fff03943ff4c118a2a322a3ffc603102a304439b444b8c26332428d85150896189c7468407075e1ffc2264ca19c0a17842798449092a37ca1e0ce05013e000c1f185e109f213cc1cf851b0a2614541fa90c10782007c20384091a6a34c46608d2d111e125484085e70a02327a643c01100460552412c00d28d5178664385e119420f022f0cc871c0a027c00184f3104a4c3472484991a9e331c72784f907c60e7c289851507da275c2f08ca918b117861cf888f02de13542c484210bc216c2654ccc7013e144c00880451a42102c0f28e529943146c28a90271941321e412849309f613e427983e30006027c70283b11c9e392424c8d4f1952321c1e04ca9998e0e7c28985150c06489426d81871062108c4778c8b93ae223a643ccc7073e146c2898515218227f4690888f190d209628d8515104a3182643c40b2102394a412c4490a0212b41f1809f0a2a316463f882518f6179c2e98e52904b027c1cf83e3000613e427d8449095a393c28a89d7111e3164663850309ae136428984330c06209439b881501ca30463ac84cf08464d5a447c5870d3a1552412ce0509e613e422484ad1c9251f441987b70962353c66380031c9e140c26b84d907c60e7c04f85130866180c225871f0c4e394c2058d21102a133c8438ce7005a0f5c6c04815a4864eb2225c6030a26145483e87370d3a13342aa90a91195112628a8c6887c708cc1f583e18a36145463043c18a36145464342338a2e145463940038466000c6ee8407089d0ea628d8517078109162df85548007000c119c09f2619000e6ee80031bfd07be01b80e710260eaa001ce05013e000c20483fb1a2a37a42ad8513073e16fc98190c10bd617bc658801100520114a41879903ca4bcc28c85151ac2140424d8ca88007027c702851b0a2a3044001844b0892039430985eb0b66152c2df8233017e43ec2ad851b0a2e349c1f08815100e20243fd81ee8007156c28d8517104a209c3ae88070ffa4bd41d5888f21060ea40148003006e12541f18c8b0bd632bc65882451a5932c68cd808f21824adc05e4245848a348c668854525e132be6938e6d19e251a46ac4c8b8a9616fc7368e5922223562608ce050ab6027c28d85170a2a17bc2f685b30a9616fc3098449104a209c3ae88070ffa4bd41f09083075239646ac8495222239b238cc51b0a2e021c2dc83e88af3146428a8c11171e0d1c65841e58bd617bc30187510daa1cdc34e92e2813f027c0f285710aea15e438c4829898e39b22bcc4330c66185c2bc47198aea37fa2bcc51518f512a600b8154889f145462c42718f6e423a0f2c09f0ae237e204fcddd013e381429e855703ca09c4204803729060eac3fd875d100e4bd40738d931b0e363427984c7093a1222138c1e5013e38142ab8d0f04e21254a41947d005200c401d882d0eca202440092f507520fec2a0853f0a76144c6628cdb1a7e361c6c6805d03ae023c86080270236421a138ce05013e0794687853d0a76155c28d85171b264bcc6c683fb093a09c46c392f50783202c3ae88170ff60f8c00183aa84e3146488884c71a7e126c64541efa5ea420c1d484950489079604f85991c0a15e40f7827107f6155c01e94830a7607942f6844f095202fc0eb83c1007a126c1d68713900a1edc99544a98aae00f4a41853d0a7634b4693911b09e6007424e848e889f184c2ab803d290614f428d851501ca113c41288270eba1ff497a83ad093609142ab803d290614ec2548de883cb09c41fd870b0aae00f4a41853d1bd21c4c6968d1d09e607949698d091a22126c1418cae8e27155c01e94830a7612a69798df284e320a413880e50c2617b411980bf1a2908ce28b85150a0a32420f7c557007a520c20483ab04e21fec4028613100e1edc9af80e71bd2424c28b8e3109e6315a073c51b0a2e511a04fce050a7a14ec04f8df90ada07bc3fd8805100e1edc0738d0119b6101ca24803d112a33c467c84f325e60794668823319a9039e3fe88270ff6201c29d85570a36145401894831bfe101ca24844b01ce18546878d9325e636321e0cd5925e63582122cd2d1a12444469141ef8aae07bc018888f2906437ca3f41ef9a02336c01e90de813f027c70241e58952447a04fcd7b013e04862038614813f01a42ab87190a36145c0f281ef0e2651b401e948328fe20a493e82710ff62014403878f0f6e1d746e3856d1d1a0f040908d6b110e186c43a878301d240ec04f8285051e210c1f18dc91c6e384c97d8e748243150429f851b0a2e0104090802700fe0f8c73a808f013234d41228dc88783146c28c804b00ba0f047314dc7a8da49f43fd875d100a1edc3c7880700d2146c28c8dc71ace3844025805d07823982708c557007a520c744927d0ff6201ca434dc78e32146c28b81e503de1c4c443861b10ea1e0c074903b050a027c14788431b8e0f8c71a8e11064e441c73854878a8214fc29e851b0a2e)) (q (ReplayFast.packedGroup 6 0x11ac93b446580a215fc1cc802b0ab208dc04085b710aa1ea4404800908ca49da8f5d3f91489470e25786b509bd46b6969918507e5465e049841b07e545f62a2853d0b61458627d81c10a15453620b83d0a12712b481350878ae24c32828c4f3091d409e1d892970765407612882b89fe308741a580a123853fa60c88349036d3ca630183cb085d112e3ab844a9e4f09e406d942e9dd70c3c91b44ab89e612aa774c51f24511e5694d87949d130d4c1c4483f8ca60b4a410c53d0bcd13c605587d688270f64367819923c613c441f81e31042104a736c1910641398631e811722990ca619482d29c93097482882b89c6f175c5cb40f38082492a076c0ed03c603ca3d2c36f02b61e9271ac1fd066d38c61ec84f18a5649242784e138eb20e22708c6db286537fe22191969b8f1cf4a644d9386a60e1a6c3c279012251ea6bfc5f7266134d63a48529088e487261ec21123d52e4e79384971fd923a65c98c3c91cf23a447380268f4304643d04d2d8b7e0fda691c5a70b5a1552690d3cd041934762a785410bdd343e39384d49a1334247738eeb07f63ba2684cd091fd20ffc7f34d0988123fc2678c5490a8216c25c6ccf1171a0d0c5ac4cf1869a0cfc607479f954e1e7a668c23d1df624da65fc5630aba159c80e4b99a59e2e642ec8cbe87cb10441f24ccb8a9a14fc2f3486f867a21ba664c5430a7616c215dc23d0575331e34d8308998b0b141824cc1a4760772658d1310c61329620b936c994315946ca908e954f0dec5534a3d8432087451e4c9f8b6e177a64bc23701021d6a597c6290bd90f961fd83e524f921fe2b4887f165d322e0228d7e834b06940964bc98eb218c233fc215160519c633f86710aa9144e898863687fb085454743cd8b120f320d4c1a919150f8e01f945880070f8428a8c59000612bc00183fd0d7608cc650851308661bf490c8689193e13cc26f87210e3e0f8c64b4ab5845a0e1a550cab5062a0c445504ab5956a0c4c5e44ca18a2a329400184af0a3214546508c6e995310a42f0906699430ff4001864d0e421c7438f85130866325c2f0906709f60f8e37e87250d760f8c2884c97878210ba1f1c3e3044613a21fec51507fa000c2578c6891230c44448888322c118be2b985ee89a706ac3708336889708ac1c643fd87fa1ffa213ce8d092e394a212c58925dd0ff628a851718e6109421983fd084e112c21483eb073e1a8434c820b0a26000c9e480d70926333400185150866275c2aa856f0c5e316452d844518f5112e39384d30bc1109e10582050a2610cc39b8427073a0f24211851513ae304464f8c58884f135427e8428884b1cb41fe8205084e1354001864d0742109406b851518b2180c28a8c9f1bd6289422288ca87fb113c11984331952000c22586bd07fa10ac650842e889708cc219849309d2059c1fe842b089610ba1feccc50006124c9758233192e1b541ce84c7099a0f2c658842107fa13fc0d481a50e0a33040134cb1800610cc83387051961331628a89d6998715042a98688992f08cc2198ca90926000c9758c9707d6330c35a86bd194232c42b9935299430fb41f5839f0006124c97585150c06275c8568c7b19423312661c00309264bac64b823309d2059c661844b89e6112a661c233192e0fb41cf84930006144c219842f098e13341e58cb10ae61a242a993c91992331c24b851123f6330a658ccb1198e101c6654cc589e6112c0b78cc19d1a394c24b84091ad6011469a4c978866419c1fe8c9f0c06510c64b4cb18a2613e439b4caf8ade1a22654c60b079210ba652c51718e509161cf85730489328620386171c9d327e00185730aee0ff464bce7507f6394a1fec3fd080e38fa645c1a5004d17860ff842309fd12068be81068007145c28a800318e50f9e214842b0e5a0f0610284d4813f07fc27f400387c20f0400183e70742027c28a87ff13ae32ba1f3c5190a2a10cc21484c718dd000e24083e10782027c28a84330ffe322c1ce800320ce32840ff8a2b03cb1b5427f400387c20f043ff843319160e741f384930006027c70285130a2a1ca439a86070c06109c8a884ff03e6275c1d88c59195250dc26d81e50bc1120628c851518de0f042408433013e0f8428a8c8b073a32c41f383c109021ca48a8849325f91206219809f07820f8428a83a10ffe131c240842913ae37aa630c1ab23590f9e28d851507ce08cc6308c9f0a023292630c7ff0a2a31a426c84d70866027c1e0823307ce14542748c6108520e7465085011455318611984e907ce0f04001809f0a26145439087290e6a180c95284ad0a0232a464b43e78a2e1454639851b0a2a3184219809f07821ffc28a83e708520e74658c9d719410f9e04f83c10ffe1b940018e050a2e144c39087290e6a180c22484d708ee4a947388e89095a51f4727944307ce3a5a657c4811bd532a673883fb1c9d32862149067098e0f240ff8c1109fd322ea08842898231b6436e8554904f035c21748158ace520a1e0c3c10fff146428a8c6e8bc31784203840b1c92348424c8d4f008a3ca22f0ce53092a3a32226c09707ed0f061e0823288971cb421084d487c7133c211820c87830f04702809f07c6178427d84f9073e146c28985150866328424984b109b2135c2818501089651f44168765104e200440a8613191630446618ca913d6113444787fe9953) (ReplayFast.packedGroup 6 0x42220f3c3491fd22fc42e78ff8830323944f0804d0e7e08548b688450fbe0e7c1d0818103ce02cc4b189e918c22664570893883db0d2489e41e7a7c60c544f84181835a203a0acc39d074225f46a689f8827b0e741d086cc822708548b688510a2a248c1b880cb20f61e940ae9428809b23944ef821b13c21cfc0268791109245b2026c9e1073a0e840268d4d09cd0136026831311a6237a026c21b0e7e14542498391073a0e848b68849108a220c026883b2592060447c88a302ae079c0f6815d02b2140c4bf897b1302135436291bd22fe1a2c42b83db02261abc358857d08e2198c29b404d84361cfc28a83910fb60134089897902b61a3c17b93cb25b205fc3578239022a156c2c0804f005a41fc3c3904b0fa2214c8b68e15054621142fc90708227190432f86ae809b1f6c10d804d02fe056c4bc404d84361cfc28a8493005a45b44228851009a044c09e87870fa209344ea819912f20a8e34782f7252e1aba126c391073e0e84630850311fa227c47c819726b24b62026c83b005a124c1cf83a122fe2754630850311fa52f447c90710d620bdc3d292d9054615f408a804d049a04f43c687ba92d30e741d0895b1a9a25a2a5ec39d07421a3434794a6a973284c6a68980960719fc581821b11b152d687389b4a96716bc13254ad873a0e7c219843b294a273aa51c74d0e8228b2a30cf3d0c863e629fbc39d073e4a46229845d24cf035c218517b8e96187a881c4ff1439160e06680cb0b053a26630850a8faf02843eb420384061cda743ce5b092a46aa71ac69b060d36b620883ab10263a426cec19f066511d628c851708e936566d689b49aa700840098d529b0715946ca9030952b1cfc5474a35814e46c2518c0b312c10e263ab83888bb716d420085da945f0b0c18383050e4e38d250cc5f70bea160e4b1949113c5093e2c1824e942b1c9c38649f5931e353450c4959813a24862e78e86923b0dbc1b8895a923317dc54a48f1878210c20f2c39f07420792098c39d073e5222059c0b305f626d2059c9b5016604c447848eb81723bea098c1310eb21814010854d1d1223ac95f4131a07204c44fa910512422464a48890b087e245c4bb891d0eae25641c449f5a07204c488288d9124224641158387122e256619e917b11e923c605989b524ce234a475c1f72945234e88288f8816726d444980b2918f0e7c1d0819303222524630892a816704c405988c7014624e2463d491127a25642a8853f0a9a151c948894c8167231c098949113b2273c10880b306a2028421e90ff108e1e5c7f48d9d11a30e7c1d0899518c22752059cc2124ce1d6429f854d131e28b4478843d0bde18148ac8c1d0b3228d43a283130165231e09880a1035a008400980b9292214fc2a685e9118e3b8c2ea89f4918f02845018a312522289a449d03913691e6e3cd8d9c836708444ff89a311d6283c28d80cd06da064446388930365231e1ce83a102b605743d5c9851a9a28522cdc9e70f4a35344bd4131919a04c44688759004215342cd827f230e07dc1c7459b826223442cd88471c264414455835711ae1d4e39f912a8b374414455813111a222bc2cd83a1073e318446481930f2e1eaa2cdc33d1c2504c688288ab042a52444628749087614ac42387970262234c3ab88af0b3622dc3a9833d07111d4e1d0839f18c223240c987aa826304c445746cd916635344634131826222dc3a4910511560854a4888c5087614ac42387970b37166c8cf41318e92441445582152922231421d852b109a17d428d813124ce440c459413187420e7c63088c9062e1b1436686c911ae1d4c1ab813128964f723d5cd830b3702ac460413191661d2410a852b1092220c3ed83910716229ca3093f727b24f2c17b81310b02166c3d54a29a95a28a43a48a2ea95b1d0c3a28a2693eb175c4fa54a791f2353448754a384fe0adaa4ec53f0a9a17baa4bc5f5283d443e3a983572896443aa4ac2c305bd2fc61a48bf0a923183c1ce839f01c210c2a46c39d073e180c218548b84da51faa44c6030851521e39388eea9071ca4218547f95f247a490f506b81c241aaa3dc2c3198d168e29c85450b4632c2a36c4410ba6507a9d3d3a705cd3b0e11192b89d7f3afc761546b8686534a747d2711d1e0ae227ec73709fa5162a34c6ff0dea1cdaa2cc651091d50bea17830aa88f124c274543788a218caa19c75115bd50be2c886a525dd4fe637b8ade87fb06441a280ab07f94fce1a18bf0a79b035c22881089ce710342018e72a6bf08548e3467b8e9e1b0433d84e08d33164434c92eea6af1bc42f34f8d8c063e329a9c5bb0b7a1cda964c15b06264b22071d48101c549ee302927aa4730ab491c8d88a61b43f42aa85c1056d4c0e91d8225041a042405a90448c1316ec2e091b084ef09dc30491b0a5fb024404985cca487036c921466f8cde19e42aa525fa4e217721d5c409006e0eaa80fd01f006e497a289c7550a2549262e09248a5c7020c05652cf9b960b7294dc03b075544161af9104a52f18fc160527b8ea218da925c71f0e5a18da924cd8904f6024415c524387de419a6cfc56b1b3d48de06a82b8a453035c301845120cd487693d8528a3f717046d9515d8ea24562881c36f0d1e2162582d15d0271226e19e8b052205215644d8f4d051e3b8a3d4c6a527e511ae27983f0873301441cc875d0eb6))) (q (q (ReplayFast.packedGroup 6 0x241c4558745043e45b422188510fee197c1c881e711b10e4628a839d074245bc3d294a686371d7c03741e78e8a0e2c4da939111e906ce0108111002607940ff818f06da277c012801b036627b44608745042a44ac2c188510fee079c18d88e7071626d49c88938863714541ce83a122de166a0f3c39d073e10cc21e842b13c506ce08881e503fe0c5c4ef804d0636079c3a28a29291a06ca0f3c11103ca07cc0f38cb3136906ce46680a303650c6e4ef831b0e8e1e1a18dc38b136a079e1a0811103ca063c0f388cd07fa22ba0f3c5510a7e15342a38dff03cd056629f854d0bd504464ef811102b228744a489e90e8a0ff4489831b1192110c10f81e10a5625ac42880b30fee4e4218dc39d21524c4c4fd89b5086a0a8e19f924e82b327640ac889283c3110c10f93fb014a212c2f8920c82b301348a2884510760a8c8f18159292207844b390e5128107864ef81e117d2449c188833f28510a8e02689df073a0e844f281e113ce35344bd83110ff20cfc49c415993be01344fb81e102b20c443fc833f127904f623093ec822328a41b689df009a0e741d082a3022227944f689ef143227a446081e10a2a1b3c294859f13cd04464ef804d073a0e7c1d08111072204f45088a27143e078450b845d07cd04f60888391292228a418d89d90d9e145ca488a2906da277c1ce839f0882148c426813d10b217cc22e8428827b1a3434789690ed204f218dc36d13be01341cd839d073e0e845058a1d12d61d6c46485150882148c0658d7f0bee087c6f288451096507c86688570be2101420682a90d9603c4800846520090446514839b081e116408880b30a4e17d421b8413143a25ac464821f177a3794a0f809d1101044651484ed0826287450f88c9086a148c1108bbd1096507c2f88110854728a415183910afa0c6c2fe80b309da104c50e9143122517f651485270bea104c50e891307fa2522293ca27143e25bc21a881e86370a8c1c8857d0a4e0c6c2fa85fd12dd0c6e28d8a2906da277c2098a1d143e25ac21a93d5108a2134866875b10b2439c4da91270636487a3adc39d07421a3434794b88afb146c514836d13be01341ce83a113ca27b44f78a1913d2078421d86cf13ce167c9ea452785460e4428d8a2906da277c026839d074202cc2be89e513da27bc50c89e903c2088436789e70a4e167e6a6884522e625ea2bec0b305460e4451484ed13aa104e2be8435082515f61b689df030220f2276c7170bea289c50f8221086a0664718439194520db44ef804d13ee27fc50189fb13c614540f084410d9e0564291868f109a21642fb896501660c446f042a3809a0e741d086b10e5a23ba11ad48702530e7c1d091888223101457c40a9814e18c2026c9df009a13642be89d2809b27642be804d073a0e7c1d084e71a9a02a42cf843311ca04a408880e5245213b2088c433273a212444187db10a2086c3a8839d074235343a285150dca124c4bc815b06264f644298235009e00b422a82f727960c4c1ce83a11a9a147c1c89491291a180c451891d018a082c39b868b0f4a1abc088863f0ab619ac43c87d10eb6065c1514129809a15f44ec839d0742139c6a680a90b3e2394219874502521eac4598455291a25ec06280eb014a249a3d5c501086604a44c0939d108a20741cf922912fa25ec91389690166141c8d28927069623e22cfc39d09ce0e7c1d083e7009a02a4a1686131a9a27643a2857d0a021f7444f8849108a23944ea8979139e272c441881d06261a3c9ec93cb0252489c357855b0b3d02a61ce83a109ce35344ec857d009a14041cf880f07ce02a43d587dd81ca13b63a28523108a207442488830e8a23944bc89cf02b60c4c9e5812910a600b43ee84bb204502a63a285152056227c45e8845043e23944ee89d5015225e44e7881d02b61a3c2fa80cd0ece13b442b48a3873a0e7c1d087270e5223c244fd39d27f6229a429c21b2705203e026845d014e4fda2bec57d13b11eee30186308afb15f402686cd117a4fec42585f1043e14044ea802100260e7c4e58935017a029490689612922115477f89ce8d9b22f422189ca8afb0e741cf86cd086615f23d5d4ad13b91b3636689d88f0f0e2c4da46cda76201342808507071626d44e589d51206009400d80210026477c1a594148d630e741cf92668d230c5495e89b48cc70db41b8895c8cbf0334065890b292223da320cf711e7a0a1c7d245f9843e34d22bed4a5285914de7b88f3d050a3b5a115c0d5203901364ec89e1045601321c3c0250036008400991de8457009400d80210026477c1a69126809b278402689d9136a08ac1c389b5184202cc1af83530a6e240c4ee8691126914de4ee88bd07b752b483c424d80f644da0f3c7d71299013602689d883030e741d0868d0d1e1eaa089c5190a2e284a054c36b06e228c2026c39f074201340d680a918c21432054c18111ca2784026873f042a45b4423887b0f2e21143ef81ad0926044c4da834f27c6518c4d486c71fd22bfc89f8b03217a02a4961411386f602cc39f821522da211c43d8845103a06b429f854d07360e7c28681e7067a17bca188ed3049a231c495892302262a3c5f88dc7115e10144a89229178624f2126c2150e7e0e7c1d091c901561b0ca1c8a8e83cf0dec059873f042a45b44258871108e21ec3cb81e712ba384c4d3892b0882) (ReplayFast.packedGroup 6 0x1b0c36781fd220510de10c8995295a0f6e19f91a6874f0084009801b004a0e9c20991df07b62772209c04d09ae00842a6827f15de26d4209867b0e5a46c21edc0210a9a09fc0268aef136a25e493083db134625b48e78a2c874f0e741d084e11a9a25e2094c1110042153413f81750166013457789b5061e46a42d78129074e104e02684d70a0219ec34d8973124e256c4c290e513010e9e02683a5a13608d2094c04d0b5e1d5429f854d0bde307439687290d820e940948508874b1a0c0264391a83a138214cc5f7074908d63a7829883cb3d1c3228fba83030284089c26d1d9902ce088804d0042044c059830f12f209440ac820523e5044e0ba8111073a0e8433181811a9a044c4ca88bd12c2274c11a8217019614640ae87670efa276436680f082f718f47434177908247a444c411392c20794125817702f60e741d081811a9a04443318175132a22f44e980cb0a3208d40f887cd004a006c010801302260a9211ac19903222754481850309c10796026801b002605d403e88bd12c2099c2cc85af13ba35fc4ec4181917a258408881e5136a25e4026801b0a8e096c012855105a600842a68281002626549b78903017224d413680a11d9e0bac762411384da477a088c111061e25e40888181062e2344026869b28ea0b0c71a825128f607f40ab83a1073e31841ce8d4d022608641d38a2d046a0e4448b42358042153411a43a7809a1a6ca3a94a3043245b402682c31c6a0944a3d81fd10a21fdc010854d04fa0ccc19e929c874b092c155423586b208d21c8c36b0326368211ac27d066506060c0811103cb0c3c4bc418182ea044418782190302013416182511c69060602681810d3608d4a3a81e4846b031402680210a9a0e741cf80cb019a2594a3d82c3074d079602681810d360e741d08d4d046a07943aa85af1ae907960c080c5009a00842a6839d073e07941c888b128f60b0c1d283a783fa10c439491ca872306041c88961074b033c4ff4391809a1a6c1d0839f18c20e74a5286b1086617cc39489ed143a289c4379472846b0134010897111ae033ca3d82c3140e07f41c88e3483cb06040268021046a07944b7947b0586033c0fe8e3514060e4635887290d0a0cea11ac04d0d3603141ce839f1162449c067833d118a520ca3941e5830207a41d0839f18c207944b59145108a20ec8de8963228a212c43883d90882174c4b28b970be61ac20f2c0cf0bee013434d946d224e278c19e86b10e5251ca0c0c39d073e256c06580cf116625f4a5292290d6210cc4c385f3014e25eca5189852322174c4c741598d360c2a09ecaef009904c61aa914e822326d41a98389009901ae1a98b76809b272c0ac804d086604c4a16404d827a060408889df009a154429f839b073e0e8403586890a12144463089ad0cca08d480c90091e06125c0eb8f3280d704f40c0806b03ca0e7c1d08fcb073e12547e8406b827a01ac0f2c39b073e3ee2035c13d073e0e847e58181027a125c035839f1e2d01ae0c083a7074a1c24382813d02220e7c16c806b1ffe3f947b08d07051e0794780406b827a0e7c206806b03ca3b041488ef083cb075ca18406b827a01ac1cf8f9280d710340c083a7074a079409e811113be0e6c1ce839f0232191c68382c11eaa3b047a887d51aa603f43b880e50d223a84028806a83cb04f40c08111009a154429f839b073e0e84801901303ca0e941d38497202e3cbc34482d905b61c147f18f5f1ffa40541488d0683cb0e6c1cf83a120061254809413d822204f427588d0827b276409e804d0a120564a4681ff292200842a681e504fa29e20f2c159073a42a4a48811113be22dc4ae81e1125504f60f281810222277c02684130e8a148c4248837072226744fd850b0a121b5c1ae92310446067c1ba80210a9a004c13e814b288207744be80bd0d1e04f406a883113f10e461ec83911302277c026850b0a1252d41888be8882728741ec89fe83cb0134274415993ba07940c089df009a0e6c1cf83a118c2056420984370e0a119428590e7285626d416c83111f323e742008b92886f104c1d0839f18c206044ef804d0736142c87389b506223e9c7d084951f31104e1d0839f18c2013428441598a7e153421b81590bd60e841cf8c610302277c026841308ca118451189810a1613b636b944082b30e841cf8c61030201342a8853f0d12056436b846508c22604a20850a88cb0e6c1cf83a11f7a3f2c2008fda886f0e841cf8c6113be1d0c1ce84370dae25e46a694410586284c487910f136a06cc4a244378302277c02685510a7e0e741d08689199627d4209c6650ba63f820f3c39d0742267c6a6897283cb04444ca41b383260d2c2784181809a2742088c181009a079c48681b313be079439d8111141e10dc20989b506be1424094871d229d10de2ec894088274fcc8bc9144846b0e7ca4e901a8303277c0f28391030226d402681110a121444094871d22a9060611a81810e7608d4375889113090f9e7838f032012101477e4391873a0e846a6804d09bd06ce0d9839f07420134088850922a21c744ef81e513ca27b411a9155136908d6363822128d5079e0d681b3809a04440d9850e83cb04444f041b3822201341ce83a10469044608885050042004c06081b3022207940ff81f3009a040c03d84e8836704440f2818f0a0a0db44ef81b3122e)) (q (ReplayFast.packedGroup 6 0xcce1c2823f047a0bcc89a843f0bea48d419945f5870a0a7c11f823d05e644d495b93130a0a264c15d833f136e26e440f89bc887f0e1414f823f047a0bcc89a82bb1252253c95b893b126e141421f459f81ae419a293c9a5132e11044d044f1938226dc22089be870b167c2fa84f1067e191428b8199043a0aec0658371047e08ec331852711b6254c3a38315070a1fd40f8815b02ba24943d489428c8b167c278833f05e60a7c282894689e313c44d845f589e2167c45c833f1159167e11f823d05e644d445a8929132e5064052859b9d9a0a0c75d457d888a02942eb87848aa31544331801904760044a66452785e608fc293417fa73a0c4c0bf88488aa308fc1798cf10a4f19f416f445991ba166c4c4443f903e251a18fc23f047a0bcc89a8992854326440c888fe853f10fc11f823d05e644d415d823b0a4e24a4479894b032208542be86451ed60c7c150829f08b224942fa85511259116615d829f054214541b8859f0e9a11622bec23f047a0bcc89a857d125a13c6179823f05be13c416e45f58a2a0aec1b8823f04761d3494e87f50fda07c42fa88568a4f10fc11f823d05e644d415d826d11f6007c008852706960a0c1448991257a02e475d4527a71a149a22cd039125910fe179801f002210fc22c9235115a02e4479823d1d9a1a46051893688b310fc11f823d05e644d4348892c887f08fc11e82f3226a10fc22c86af1321116611f823d05e644d400f80110d6202e422c8ecc887f08f421f83451ee51ac691a82f2887f10fc17986b1067e4af447f46b1847a3dca21fc2bb003e004405c86af0d6223fc48a88a9087e246c0f089048d630d1429346af847e08f417991350d2315f47b942f385e608f468e8bf48cf71b0c36286c728c9166e187831111d90bce2cd89570e820aec1b8823f04764c642cc866311b6086433d8e350b5e24944a7830f0bee517c7cb8bb91ed237547c787ed0dce0bcc42b467b8cc6236c4ab859b047e254c18a8f9705ba0b7c1a78cc302a623ca331c23b04be08fc0c482dc8b37166c496465f847e08ec71a4645847e3e422fac68b26d1166e11f82df05ba10fc25b8cc28aa308fc11d8307060a1c7c1c6c1f50719116647d80a11169112e2a985410a9e1524a2d42bb92be08ec11e9365057510fe9b7823f08960b7416f8683190d0c7600f823d002223aa15dc2bb12be15442cd84588577257c18e82bb283610fc2fa843d0b36233a15dc31d12be0aec11f823b047a506c65690d5056617cc3908729119e07fc0fb833b071e22d411e88b9044222b419f8f7b1e8e0a1c70e42bb92be0aec4d88cad047a08ec15981f725890aee18e821f234e0aec11f823d0bfb3e5418c8f7a8577257c18e82bb047e08ec11e8cad21aa0acc3949467134917d62a8823b047a435450042bb843e469c2a8833d0576266c494823d0bea48fc14582911e7117d611e85e785120a3c79c431d92be15444fe859b144a17d428d823f047608f4a0d8cad0566232c21f872d0e421ca406281ff03ee4a1c19d898313420c741c789be863b0dbc11f823b047a1d2c10e8f951ef63db418e859f863e0bc4179910a8b3708ec11e90d48b07268409e8a1a887f257c2a8843f0b06232a21fc95f0aa2111c21f89fc8b0710ec461457d8afa23cc1a089288afb0cfc1a588fa8667253c4e0833f13490aee11f823d06660cd40ff872905751546070860f057515362a785ea8a8f153c2a085eb047a506477d453f847a3bea293c23d255d13c634390e70716321a232c14f05c506ae68e8efa827b06ac09e4461847e08f41ad9134886f004c06b837702e21a941848e09295e022c084441384da17dc8c7861a87b71c9c38f835328960cda17bd25f26c905fe347815b0f221f6c441817f05ee1abc0978ada87433254644843b14cd0e7e26391c0873b0cdc19985c917010e6e35a86bb0e6d0e1e311862b2791079e2b5855d1e9505ee4438039026d04f611f823d0dc20cea094c4ff0daa1442088c1710d4a4eb2026cedd1f7210347e7401b8ada179a009c01b0736004c7cc83a11f42013435486bd1f4e2e9c0bd8f3c816718f48d58e5a804b159c1d64021844a4b2a00dc013009a1aa41cd839d1f463e647cd86451e79004e08880b3004a006c010801311ca477c0268aef136a276411084dd13a20e6c1d09141120604a44ee94ad234e0d344f0814b0cfa2ce2094c07b0452013400d853f0a9a0e6c2a383a10eaa16bc133814b20d22ce412d867d2319044605988e5022227641c388bd043e1b348d3833d0042004c8a0833f120626540a58223033e02f40ee41119b2a0132059c0b3022201340f38129073e086ca568aef136a0c3c4b983db124d04a60f380b3009a04a434d811113b252b409e8235284a41e209ec0b303ce044409e89b5043227642cc94ad27ae212c438874b0042153413f9261070e469c30f833f0bee25721d3d1a10705079e0f3804d02ea0e741d08d4d09c21a0c34d89dd0eaa16bc36041e7816604440ba804d0a7e15341d389b5061e261c0f385af0eaa1b04396909b183a104c2f743a7827a02ca1cfc0b3009a26141878aef1369079e0ba804d073a0e8432e898b0d0613842608d4d03ce26144c7834324f104a60ba80b3009a2bbc4da830f022200842a6827f02520e9c12e838713ba4d944b0804d15de26d41cf83a1086e268c4c281df02b2) (ReplayFast.packedGroup 6 0x2141cc84ee9143087c3a490eb236e1f322fcc53f0f8e06042fc82ba90471f1c0c0826306c6468c29f82bb0e9217dc41187cd10ea43ac858861f0ab2230c2fc88a0918710146f248a1993e41549764363853e0aec50289b906c60d5c49d8909187a266a131c1810a7e0a7c19e8263249e0aec45c88a1115243fc4258871211222b2131c1810a7e0aec065813b00d217dc99885990476098a411c84d0a511f762e992408a7f14fc0c088230f8e230c49d8957125a1f7449b48c38c26151a29fc8230a7e060414f82bb145624541aa89131295208e29f829f10460d8c480482385761f1c06581810bee0a7c19e823d104626e49208cbd12b224ea411c2bb0f8e032c0c0853f0bee0a7c19e88c311fe1d2c9208cbd0f8a1fd441191a3080a2412461c6e50576032c0c085f7053e0cf411e89230e96490465e87c50b9e02743fa8efb1046468c20289368f8f1f1c0c048a1853e0aec1aa891711591f1e3098547115914fe0c0801f035a004405c8613004600642a0801f0a9e00442f5853f23bd1e6e065921324d624da0c0c2bb0f8e032c0c0891d053e0cf445089070f3623cc47f874d23fa24123cdc21f053e0cf415d879b1186028490685f110961fcc87f929d138e264436b94648f370a7c19e879b1279241e14f833d13fa252c4d089bf027a286c48389ea91431f1c0c0891d053e0aec450894b13422454050813d06ae08449068a1b14561dfc0c988cb8f2e4f02450c01f123a004405c87c703020a7c19e823d043e228447988fb027a0d5c488891f12424b42450c21f053e0aec45088c3014248342f8884b21fe232c1b089aa91970a7c09e83571441230e494813d128d228614f879b06a624a23cdc21f053e0cf415d80a10f3648323e3c181053e232c45a8353053e0cf44934181803e247400880b905761f1c48d81811142252c48a826d1ea62b82450c2bb0462230c13688f3114217ea461c2bb243e24ac3e647c7923a0a7c19e82bb1152230c46588ad042a0644136921f0f9a1f1c42687e123f21c3c295491b923a0aec48d89fd1296245413682110142487c8f4920c92370aec065801f123a004405c829f067a246c49c8909137224ec3a6890c92730a7c19e8939127b493c4964939853e0cf415d826d28fe487c05090cd235e23fa48dc29f05760d840c0891f1236255a0c0c2bb047a24240c0893a926b02944f9491d853e0d7c48e492b8e7e4ef2493d24f1171248e14f833d057626e44e3835d132224b4136921f0f8e14143f092ab137924764eb89b1053e0cf4927491b8142522a3eec2bb053e0cf43a091d90f8a1fd43f7882310f6489c5e18947080a04f43ee8928922f46ec45a4913a3762682487c0651cbd24360508cba921702642e5827c920f033410e80a523fa0f640778711245e1df2481c2232246077247ec0df004d23e610f94d28277111c10f917680030004003813a91ef00f48508d1888e7045c23948f58daa1c32478cafb14e22c6c4bb8b1e837b022c0de48578d8a215c42290ec91db1cb439086c08b1b155444e85b08a27163495340138026144a475c0132619239e00993028cdf004c33745a38026168a079c01301e523960098d228ce3004c33843e380260f8a46fc0131821223e009888e91bb004c65841a9802606a246dc0131981236600992648fa7004c3e948d7802648ea469c01322b50c96009832491a3004c9b148cf80264dca0a0c013028116a600985a88c1b004c306488d80262232466c013266923260099332918f004c9d4419b8026066a462c013293523060099452917b004ca5748b7802637aa459c0131b4522c60098b00915f004c54448ab802629f2453c01321f9228e00992b4913f004c8a44899802644c244bc013216d224e00990a69123004c44b488780264372441c0132159220600990ce90f3004c863486f80264112429c013208505be009816e90a3004c81e40278026009a2aac0130aa920f6908809a903f0d844ab481d847e08ec897480f8e5218da101c2010405112e10a844a8ff3085454a47dd8e824fca3ecc5f722f51f562b18dac83df100c0f745858ade16123d5c0df1e511ea6302901c8653049c19447a58abe4caa3c9c4b325d51e1e1108a3c82d305a466247858e9a44a23b4c08d25091d7e30392428eb7000c6ad46eb800637ba373c0031c851b3e0018cf48d9b000c74046cb800636aa358c0031c151abe0018e208cc7000c6e246458006363a2fac0031a5115460018e828a4f000c73544f1800639f223fc013053a0aec8a341b5869206d2225c73f24b110fe2a9847e886b1e4c413438586f62712199c31527490c7e18787d885e72b4c7a3429f857608f4199831f245a0e14199829f05e610d495b894b126e22b410f84432442469c496443585e60a7c2a7801f07ea141419989371276251c1ec8fac870b0a7c1c2831f06660bcc15d8553004615042a7823d0022141c28285eb209a123c21a843f04da2cc47c58f89092e075c787443f870a0ccc496894f126e252c220924e886b0aec50489bb141a439449f43858d621542199c29f047e08f41799135070a0ccc21f8435067e149c95b85f4886b112c1c2829f05e60ccc27889bf136e4adc21a89b88beb26844cd8435132d112e3588384887f24dc14f82f30666252c1c28441086a253c95b893a8667112c19986130a82153c11e85eb17e9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x122602a942288e3015470f446980aa41f2230c055244910e602a8652882b015495443f980aa4ae21edc0551155049602a8124877b015491143b780aa44e21cbc05521190e4e02a889c871b015488c437d80aa221a1b1c05520e90c8602a908085db015485742bf80aa418a150c05520bd08e602a8736841b0154106423180aa02dc05a885304460de406a820d1d86235c12993ea83f71d442d7867d046a1c9c34b88d10e1902c619382c30f1101561908d491afa0df468c87b5100615ac01d805521be0eac30a80b11a6e0fec8698e768163148428e932506fa01546cf86150926126c1fd932f1cf501561be83a30162147c02a81fb09be139c0c48493095e12740ba836283f7147c27380b10a4201ec22a405583f605d4354837d074602c411884dd0312015422f82391826125c2b1856706c63a74150932284730df46b78d5d092a0e3202ac0b103f61cbc39182310312137436081750d52148428f851d05da4ce42458489021e007431d854b04ba0fe46a485210a3e02c4990837d072600ec2928e691d0a38a470b8db51cf60a8411c82eb00aa34ec15f80830ec50bb61be851d1d26358c2b38f1b0076126c372909d160908c60fd81750d520df405883bd0d7a37ec1db855d0312352401d823118260a841768d2f1cde100c92e41fb90fa1aa41be851f09c2124c258849d03f635746b18d6f071b0a8431e8d0b006e43e20fdc37d00760df41d181fa86fb377c25c80b10e46147c39784ad09be45c43604323994e2baa190ce5701610bb639987230a424c9c23442a199ba02c2118cc131cfe0ef499c8e8506be3832104c3fb0c2907ee28f851d1c0e0c8431f863d046102c605882a103f60824714851f093a12c42738e231a9612b4354863d0a4a386a150c1fb092602c415084ad093a12c417683231c0e1aa41be8d511ac618f487c437d8d52377c2b380191be90d8e6ae8e851cfe318c722432384124cda150c2090a3e139c0588d0503f6127467d863d095a12c417684930d520c8a104c1fb096244820fdc51f0a3a4d6c270814b0a1502c605882a11bf502c62cc80b103f608240c6887c86bf159c42f432399d243e468243219bbe43e4703431d85260bc6206864285df12bc28442a1895e0a82176c2ed007600c466b42ed9aa200b46744231846237420cac19516590a9668c856b23de4f4a150c6bd22650a5e42585f10301098e1878bde846343646fa41f18a9614f42f541ab801639020cbc219063e4cec0ad824b0b324fa41994195a9562c5209ec69327d9044e1ed947306121c741c640e98d0219cc2aa4085807e52ec01380fb290100660bc8e608023045c24b847080130a7c19e82bb0032002446a836108c20d9445c88b5115222b4109819100221f9c3fa919523f100463ce8010803f1eb41eb401180120a7c00c88d506c20d944548461116a064445c8213067a06dc004801911aa0a7c4568365115202ac45f4009853e00241b2890100320a7c004836108c20d9400f80110172021407482bb01960cf42a985410a9e15240898929032204f43e687e70fea1f141be870f0e221d1c19182ab12aa0bac32f8924827b11844948191053e0d841b280e90d221e7414f833d036d044e00484611326028414f800906ca007c00880b9057608f4089408581d20aec0658371047e08ec11e8085054223fc4c880a104da098c6888ecf1d8a07c41788157060a25d2074c21d042223fa004c019053e002410e8211138e0d7c48f40098032255c14f85410a9e00244d5813d06b20d4c18e8a21123e064c4ab80a1138e0aec065829f067a03a481d8069248a0a7c19e823b0f8a1d1ca598a3281d3288448f819312ae028414f833d24a21dfa004c01912ae0aec065829f04da06ac0c88197032a247c1af89c700121df42f890cd0fe60aa4388939080130a7c1af89c7057609b445280cb067a08c4515929d0fda1fbc86687c1054a24d494c80e9052e00bc027800883570aec13680cb04c606ac28a8a2a83570aec1b8823f047607c40ab81ab060a26320d5c23b047a06ac17682f11ecd098e15d826d053e0cf43e687e705521c5c8fc41ab853e0cf415d8371047e08ec11e83211eca1f9c0f882ef1f05021614f881f1259006645d8019283206ac04286e51a3a0a7c19e82bb047a13bc221894b072e26fc2ec8ed5043a47fc1368582810b1b9468e808504c61d648394263853e0aec1319213088a0d7c1b141ab8dca3474a0c8cd0803310cc0d584152832006421c44ef853e0cf4277892d137e19ec2ec821f238d13be14f833d05761d048ec8399072d10e63728d1d053e0cf42a985410a9e152411e8efb19a225341cc892c8033006411d8011184201f412f441584c60a7c21c836306be0aec2fb829f067a151c49687dd126d0d8e14f836306a6105221cc2bb0bee1e6a20ac2bb11e646ec47d43638a8e24b449b836311e506ae372823d115a50640d543df81424a3a004c0090f6a0f5a1eec21d26750e66221924e872f252c05289ea86c71d2c14f833d0576111405191d8863b17a418e42638a8e253a0c0c21f01dd04ee3a4861e810b021445d89cd08722722042c29f067a060429f87c7243a493c0c082630f8e0d8c29f821f057617dc8d184151046513c2fc941f057622841ee83df072e032c1188529027637946d38845005601442ac857f1076177c84888650d92) (ReplayFast.packedGroup 6 0x27963708e6493c7147406049df83460834091833a93030ddc0fe820524b6151c95189de802b00544c0469d8a260f4c34e889e865f0cbc13d49e189de44324efc33b06cd02a63a880a893bb276456f89bb067527669608366901f1c74407432b86560cea4eac05507a5274e3b4832d0e070e3424546f98df21c0a4e6cb0703ee27324e8c0ff01ee08324e7d34306b240d24e6d4130a86122a160c1f7058241a24e5c69f04710cae393832b0611272607486c0938f0d9c19391da938b0d9c288850d093a31824e1d4b10419270634d8234937f092c18f49bd8d4a139a4ddc5bd13731b6c2aa49839b12003403e8101130526de77486a10aa92676058899c931b14f42b9898c936b0e4427449b1a84213a239bca6d0e6e503249fc93f18a11c5610f88f90e2a4c1a4d6c97f04710be65e28c3105f22ac24d5c21b147126a6774835b1305269e36f8554934b049488647038e0608e24cfc737133d268e7968f3093433ad475c84011d6d267e1898bc68d47144c1e8469f8d461a7c2aa499d84fe152c169499b8b8e08e20bec17d273526664bd84e6932f09d42aa499580ee03024c9c7d31b66152c3534991853a0aec1bc8275065a15541068ee902e5263e07485bd0735263617180b105a600746c442b5a4920ad24c4c5c10aa9261e77484e6930b46c406a825304aa0a7415d8273016221440a382e293070de415689791b1208344c0c01d02e525fe26884e692fb08e419d84390d4d25ee14e82bb06f209fc0b7897492f30cb404a8d8892eb0cb410649738dee1c0411c4971a10a139a4b7c351157925b631680f701fe08e406086a702de0fe2492c29f10f224924b5c0a7288525a60fc820b021524f62ef85e9014e24f24b3d00709cd25960fe88c70a51258e2ef85ee92c308d42f6495f90a222c404d495d963a0d145fd495b844607724acc7250e6a18c24abc29f118e0ce24aac5ef0da215524a9cb8d184511e623c93ba92a31d5407488cf0d81253e05580a5147d25360508b149297060c0c3820c9293177c2a985ee928f4d549a449458bba3bda4a1c9250e4e08d24a0c8ed183924fe5e68313157924f647f85e89277092c1b4843905fe177c2aa4939811e0fd4060854321a2249a49bc50d0a22237ca0449358d4a05c428e88ae925b0c5461a492b8252142a494c30f17c1249e1258369041a21bc24549258cfa1d3c38649238e4e1c7436048f1924623c458a4923869a0d2c596491f83a20714106491b853e035448d88ea923b02f49b080c0923718148d49257077a47ea0d7c0ff035d018e046806323ad17e6302906d007e23641bc91fb0bf2068c091825d066e1c7431b49178542225a48acb29069630ba489c05d0caa3a3a1cbc4b908720b920dec5eb24f617ba0d7c0450c7206f40d741c9892e367a031c08d072e072403183da922305cc106490f8ae65152484c573114217ba483c22310612416774889e914317943a883870de22282480c379055e162c2d888ff919e0df247dc6fb097123ce02380bc91470a7c451419f84b6122c0cf92ba91e30d44619439d8c421f0c2e09249012a0e72473cadf2689238656f825a91ab08b408448c38c420e7245fc03f00b60b3a45ecf5d117706140c5820c859f2e040468543059e09e245ccba3152e0c545d748b58c4e03ec01f936d084a133c26692291c12177c7fd919a8cd719ac24548a391460ce215fc5bd057d22b62b68d8b0b6122ae07488ec91530e3412d48a58a3a02f2450c38d0aa90e7614f85a50ada189c1de8554859f0a7c013825b03460b3c1ce489d80160114834825a910f235c106487d823e009a432cc211c264afc7ae887290bf2a8465a4843949a297c1888a50907f2fe47eb483b9e8e3b7c1478fae9047029c1be481f83f2082c084445988b2270c470831312e9200638f872d0c691ff609181728fcf0e1447847dd98820c3c5f347cd986e3f1a3e3c56926551ee69398fa48f4730b41888bd48f3708fc45e8851024608323c4c03525c51dfe05383668efb3b7c7a382851ef51dae23282e708720c9c1694763a9a229420d3c1a70346009a3a4c56d25b51cde187831517c511c623892ba87ff3b6c7dd83ff1f711206240863322ce413c0834481a6a215d42404733a49a1cbe6228fcf07f63f02391c45120e508c611280d50462040a376c1f723c919ae1bb8165041918fe2fb8bfc86bf4e7485a90b282830de40b38223028220c40c6807911ad0b060a1814d08fd027e1f586dd013e10c2089c2c306a6044a0d7c06300be0832029c4090ace00dc31f8395022a126c841835f0cfe1fec400820f21f206bc3e8886b26820b04335815b0d8e1cec376876b10f6325c02987a28e2318f400846c98936367a348c56722bd19fe24d884321e2009233dc0250ffa1d84880853321f1194e04a820c8ca31b1c1a4867e844f089c0cf835503b9192e325939716f5192e86b87b88c7303fc1ed461f8d12187c324864b0c4a18b411c461fa3e21a22121c5650485015602a890e810b0154042451380aa144a2c6c0550b190e1e02a8386873701541cd45f980aa48e2071c05501c5177e02a935289fb015427e458380aa51622a9c05528d1151e02a88e68a830154690453f80aa18e2294c0551b0d149602a883e8a430154a07451f80aa4a920a0c0550281147602a948089df015432844b980aa4f22245c0552049)) (q (ReplayFast.packedGroup 6 0x283405a81c3016e249a17ec24b06d208e444786a50b9a22a40058938810b02a40a3808505f90f6e04385b907c90bf607e80f501f601dc0399319258209841258369101e18cc8d49393041a0f6c3a88adf04b60bf44c043db84960da44078633235218dc31c854705fa1dfa042c14700ee16ac2d283db0c4e18840ed870b1cce4e4c4ec938d010a24121edc0a904ba051c07a80fd01f601dc039864105e64b04273900708b2067c301872328ae1c9444080c0828f051c1ed807b0f850f6e0a383db0f870f6408346778ea2029c31b43db87b6098405491a9028e1da433b880f26321f0c29b92c10ed61df23f3cbd91abd1f0e03b80732152180c06b91c1261227c42a389968ed75034536831527664a7c63e47699b6e4ac4689467781f204040a386230c5611441ed8073015246a498c8261049619541b4863904b2139c41c81710d4a14846a6893b041a08e444f92cd118e43ba31cc24b06d2096c9fc88a887b7051c054825d258214dc1ed832e89470ffc20483fb1db90f6e96085a519d6496c40f86210c4e16ac8549229279a1094a1785bf044a116450e8554865f14dc2d28ceb0efa259c0cfd40d17b229b20a3cefb015302a40a392a3033e0354197915707b318a4134432f828e02a40cf8269028e02a4951906f04a609548fd92c7047a16ac4fa84e6833f4a8c06a808d0b8201ec03b80fb1331051e054819f028d0cb64c3889e837b00ec784419f80f608a48ee937d01aa1f0a0a3c19f04d2067c05485c1047a01cc19680d520de18143d48255065e49ec084822513b209cc0de8851131a051c4d8432f81520cb430285c120de08f49638909020218ac12a80d50f5201cc0cf832f25d2263415083d902a626d21ecd06f0c0a01dc4ec898502a90cbe30292c7047a1bdc4d4889e865b01cc0cf80a904c217049ff832f258e08f4118925b049a0c0e12d9433115109361848a230e3e1cb481f4231865e4b1c3158623020222a411c83030f85067e05485c1258e08f42d585a519d6189c3108555020e280412e9237065e261a054c19f20de02a41968269033e41bc054832d0ed2094c06a87a90c0a0de411e83d9045208c48ab83db0c5a09345928b350472059c8e1876a87b3067c83785ab01520cb43b4808d04aa08f41ec909f26c21d444ec8275064e15543028379123a0114171867708c10f660548769011a067c837825304aa03543d4860506f208f407f862d04720f641ac899287b318b40cf8379015241bc12980d50c7203fc2d587a90ed2023412a8605166a26444ce89d913160b8a196c25d1de902a6960819f01aa4774837825304aa1ea430280a9020e4d0c22885dd04d210cc2d587b909d226b43f3859d009a02ac77184011db502a60cf80d523ba41bc3d4807704ba18cca1b81010bba02a413a8273133102a696087b90c6610cc054943709d20cf44ec8503095a4dc41ec419fa582128c42f9283064e2e042a192d5045201ec1968bc104ce476c0cf432da5060d641ad832d170214ec2a192d5045201ec12f89c70e3e26ea42fca0109451f762b28c008e6f308c6f08c5887b31674879804d07ce1ab439b87dd07b2217c9278c468e6f2b649278aba8b3b2b3c39b8a9f1565128e251863312b2242c197823d04d2098407c810112ca083427381710996167427f80a906b2143239bc99f2621128e197897d121648a482789c50f724db412e84e709d2401c25187370c5a18944bc47379dee1cdc41f49c580ee08f496a808d250603ec07a89e709cd25f6485832f04be2c1c4be81071e4a273c316823909ce1a942ce835b138925f612f85a50b5650f4941832d06b225f427349bb960e08f4a1e9283065a18d44dd80ff13a20c0c4e94a238d3e0c22510c69f23b5287e2b685ee943b28347744a1b8312097a50cc095270d285e22e92b29427448c8348a0294230b8c0588366941f17342aa4a0d8b56169439388d313760d9a103c1f9040e06324e3c9c71417280c12f4a098bbe4eba2f4c56d0bd1057e2b3856b02be3d8a503c33b0db6269a502c18313c5280e2c5848a940301ec460c22923ba0344069945123ce0534460489d845201eca2689690a3a455c64586ec8cd703dc12f824b113a0da49c9866a93ff514412f848b113a22ba427c179027d030e42780c30a7d27f65c082f293f70b0c1b3477f86761dfa4fcc2af04bd03ce0798799024927de35288c491231b6c36f88e4810b189c95d8b35271a16ac4488e671292134404248918c524aec9c689691122097a4ddc375047226e617689b892fb092c1b492bb12fa46c412d817113a218d43a88997a7ea27624bec4e904960da495d938d0ed20234060804512fa1d4431a823912fe27424bec9d9064e4fd4171825b0cee265a482c9bb06b64ba44ee82c312f9224631385ab0b4a27d44ec8891120927d64dd832113e7223c352825b04ea46a24d6d049076a0034007899d09660b8a4bcc10101f225e2251c73106ea081c26a84a325ba12841714979847a25944d6497592ea14a23e1c7c312f24b1c068820c93e301744f7c7510d3a08e241cc261210a20e24d6c9ad041927b61ba807700f618dc08080f908a2139c68e89e7118e026c106932512fe42aa4b1d1810e2119c633884e091bb1d5434086730cfa258c46e45e98bbe17a24f5d14b0d821a6c12d49e9816a1f4a197c5c9065d279e463816f0419) (ReplayFast.packedGroup 6 0x1804455438d86d20e32353cb6327022de2176c5430a961a9c17646a18a262752344cb6317d22de2342c33f06962c2a33bc5730d110c361bb886f004e0834093830c8ce306a4226466b819e1c6a32bc69b0bbe2722009c7552496004c2b986c08c730edc488462f8586476a2fcc4b90d11165e35085968667057419945cd9dca16e67a782851f01166e76d8f41050a3dd219dc36705860cea088c11109cd164e0d383668aef14e42a28688803300b400c43fb87f616e4043841119b21dea240c08f0e6511c62e4827a88a33e5c79e82911f490f963aa85a3178218c436085ff01d10f6e2bb904887b3344c6fe82931af10e7662c924f18450c8644d8b308607310c7e042fd9b6e37f41438d78859f161c35341a3812a09fc13e81a30c0a2362126c24d18660d1c5f9428b8ea21c32126c34d067e3022118c14b116506be6db828b1bf9067e77082951fbd005e0cf8017010b16bc1344071a2362ce200bc231033e021491e829f04d2097c2d585a504960da400b86290c4e188448d92572546228c03881af12760f9447881d705b906be0d78c0a80e318a4a268627123618849a8829f1f5e3cfc7d48071127609342df848080e306bca374017833e09a42d5825f0462021491e8bf5011a1a1400b86350ea201c417e825704a20b3c05b88f085fb01c45fa808d0d0a18d43a8923d11e206be92b824b06d208949b08a0280e33ebc79f8fb322d204847d44017833e097c0428bf50462092c1b482690b4a16ac14f80f701fe18b40d7801720d2095c1288b8125060bb44f984e6802f067c118826922ce097c22880e5010a2fd42ee824b06d203dc0d780710b4a16ac125836901ee06bc31680ff011a1a1491e829f05ce0b7425c85550b9208e435382fd0fa602dc00b896d05a50bf695d89f3181501c679f8f971f663eb47528fa91e2615940bc840100e108c60cf8085020e0f640a3419f810a0a7c0cf82310b5e3bd407e91530b76180447688d10c5d08c60428147033e16bc039829f04c208c48a9942124b623b4a3c8cc70ae6193c0094231833e16bc1308085028e0cbc2e0832d0eaa01dc039829f020203e4484823112461b04128869508e1067e19082fd033e18cc9a8880f01ea03ec03b8073010a48f414f826104960da41ce89570606151c8cd92290caa302c7d78f3f1f523dcc7d683db1f550c0e8d4824b06d218cc4078302873b17e445f43018fce2b1c54e83111561067e19080f501f60bf403b807300f6021414f85ab0b4a09741ce86270c42067c1bb8547200e0f944f185ef0bbe0c0427284af05bd12061048fac833f0e74190825d20de4a8c17e80850b26166c2e6819f050736dc1418d78833f48f403d8481033d173679e82831ee1166e7a382831ef5164e9a88faf1bae3cfc7b58fa91a321eb43ae848126da34347d5877b1f59120645a90a8873b0974837832100f602144e28bf48643021417e883b028e0cbc1ce832100f648f4240826104a2242c914876a873b0974837839c865f4abc2cd828f05123cd2190c2fd103e02140a3829f06421c7439485bd101e40fc2d285550972195c16f4321810a01ec24082fd2422051c14f832101aa43a47248225065e48a49368e79066e0b24428432fa47a19dc0cf88f11f5d0c8604282fd028e01cc2e6859305fa021440f814700f648f414f85ab04ba0c8419790a9245210942df888e8b9b021417e9211028e01cc2e092051186164e130867711c10cb6963876885fb021407e81470c56188c31480f9020201dc039807b053e0984125836905fa46a4304825504a2242419685ef0a7a0b9c16f847105420cc429244819f2e3b5c1478f3c88e30b9c48b82de865b18ac311829f0bca21e419642fd810a03f40a3862904c2092c1b484510caa18ac311807300f60a7c17e825907ca11c42ef82390bde120427489ed09ce500c877448184c2092c1b480f9020201ec14f8965138511c603d89bc87cb178c2f2887913950bf6125836904b614e42c98948828f215479f8ed905263eca06cc6f70b7a17ba054c30f17a9021604285af01b202142d78269010a02a407e91530e6a0bf2054c0850b5e09a40a38769010a02a48a982fd8e5a16bc98c88dd11d902a603981470ed246a4054808504631d542d7931904c227ac35a85df1211051e05480850eaa16bc2e08147020e496c8b2915300e64ffc39686010612096c1304147810a16bc13480a9258e021403986230b8208f43aa85af04c208c448489b504a250744c28982815302142d78269010a16bc60e8efb047a17143aa915927fe307430087550b5e45644a088390ce10216042807b04d202140a385a5015233ac44e40a9810a01ec17e915701a6051c4b48229289a147492b85a5015246a41f2871f13fd0bf62d2808500f608a40a380a9235219aa042c08505fa09a222ccc571752316461190e517fd0f96a26925712d211c4240918b05e61c8c31a86a30bfe1f34860873318a610447bc8fcf050e3d1217ec08505fa513492b825f04960da4a2885a50b56051c05491a908e2096c1f286270c4224ec12685e303b627721f2c08504be169405491a904b60bf4a26824b06d251440a3918b09ce16942d586a5210a0f9422c82c313b1116611280b712690f963a883930e461a8ca2e42fd810a097ca2892c10b4a16ac0a380a9235218a422880f701fe189431684e705fa))) (q (q (ReplayFast.packedGroup 6 0x2b6e04d816e8a83150461944a9801612a2287d31f0a1d2b66832824e93971c9c3968731111d11362df844c873b272c1ce4ad5858618bc393833481c707440e280e289ff237c27f47a38f4631f222ac751002e1152569c1ff04161a823ddd477224511563dd845495a331941888bd08d0b1a145af8b16959f2bf41888b2a87bf087c1ef4ac982ce148255ecfa51f323cf418e8ed687e34b7437083f090f32e045fa470d90f21c321e6c4cd07992a262058a01979e308c1888c5c93ff076c50046538d3e4732297c0910ca50ef61de89fe848714bc84b824294e327944858c60929f253c87d496f92de2a24538496f869625ba3b5c8f10ed5253e4a791ea95772d2c6058b7d26762d8a557cf991e7a190432144fd899213f2551c0cb12092a863aa8017282e18c254fc41b04192a761e484e0929b25345284a9795262d4c5b84a95987e2f941878ad0951f2d941878b4c84c7098c61c4a8195022a32544c34d14f51b8e19886e295032dac1878b4e94fb33945424a6f8b6e360a536cf47148f367c7dd4977946e29245238977148129ae31993fd179129a6a498c2c94bf297c18a8a3a870b0e1457d8a7106262c7a526c5b71c4d28f61f6809a927f0d441a5893e9473024c1064a3389621442518c4b1095e0b9a4f9c9f3157a0d1c551483990720b9a05dc51d017528b625c8cae94570b7c6b982e6879b46d41e64a298e0a17b2371c5c90dc5289e0eb80be94470f4c0a4933c943b08f41b180e8941f005c22a49d58b122752506c4690aa9280e0b787fc9403005c05f49ffa42a15524fdcd9f1d3d27d61a98e12935326a47cc49f3869a0cfc55749f194de46ec53543638b8a17241b149eda70a30ea4f3c12305a519b615094268ccf19b4298866687ab0f5409c49dd8bda3e924ecc5f7283d274e06a9412939f22dc21449cd895e14424e5cc5f18460d3c59049c78bae0a6a4e2c43b292d0a6e055829a83eb07f40fa41d383a6071c10649ad935a3e8a0eac29f03aa321a186c69b06191c9639289c382460b820e7c1cf038608324ddc377024649fa4dbc2410245049e01381238246049a4d8c0170bd92576576895d1ad926b630b8fa49353367c79e49a38d0e0b9a392c7310e4a1b024d0c9a1134610142068f2a933f15cc2ef9356933b157c90d903092fb446c2a59050864f3bec1938146809b25f4026499b8e9e1b022e1c5c31335235606b88d4933322dc413499789e62ce248dc91b007600dc7584993a6424bbc305859e93230df44b9829e8cf319e41be498d86ee1a6c2ef49878e2e48023b5c76b16c526161bb89ca93073aec7a084031e8925f64be922b1dc525f6200897c9303029c2a9497d880a3b6a4bcd185220e41aa457c69b115d25b6842846b1a99168e17389fb05c509fe2e492850b4609fa4b5cb8b150e2d941af8b8692cb1ca432d88b692b3242c77d4941982e316249ccad5164d24d61a78bf2924f1ad435d85df296d247645382b892373b6c0198f14922f3cfc30a8fa887f73e7c7cc8f691f363dc41fd8f9c9043152c41049119f863f442018ee4921b3e7476b84031f3107d60fa81dc80c72c1c03149058696243200cc499003120f6068883c91d7237447548db853e236a156c2ad1399238600b896a8cff00ec33f48c98d4a2322449c8dd1125195e36d8656813f181c04f48dda836002246cc4f3094a14ec1fb801d0a7a123a468c5e50bc6005c0048554871b092c1c648c3802e4dea3ebc34b0fad22fe1498ca0915f50fc457488d853e2232251c4a125c10a167848f0b050a3ac21ffc4a307fe3f242018ede866f0b4419b48b59e823f041498eda91673c2478f82931d610e4e00b8009072522ae184943f10dd102e2058ee323323b7a205c40b1f7610347eb440b881610247e048a391463e7a3e7c0350f9d22a66428ac9062a30ca451cfa5080e3e62131c2631595049e093820c913f37f42068d1290bf0a7c45847c38eaa1b02337cf9908123b5a19cd2570671195e165833482ff231c0bf46098f320e5a2d1c33105c915061a08c0887272264507428184362aca0bfc095050102169f8850c802f005c1c9817e802f195c9608017010a0f965be8b6306222d2a042c17f00f602121c9c22900f641a40b2837728a208c40a6814313c622c48ee423180f65144118417fa582005c0bf885e834717943a8889f10f23ba20bfc17f0b5e4c6430093190ea225645e085a312820e4c337417f87ca41bc9608017034605fc128879e82ff0f94837825103464b0400b817f03460f9427491a92582005c91492d30a061f0a0d1c5af07ca1d54837860528360de431b86310c122424491941d091241bc06a91a906f2094c134810100ee068c2a0489b84ba401c21243e587ca4b0400b885f9626195e960885e87cb16bc44d823b0cae0f9244ec10101f2083232bc89b04762b7c3aa824b06d2195c66f489b8b5e0982447c9b7047105fe5ba817f16f11f0e5428b7d16962d8c3b581968d4f1f0c541417f950a2df45a586a704361d1419e817e88970d24225485f802e1a2241cc2e306b60b4a3bdc77b15051f4e27a8508864b0c9435e828a8f872a4c1a18a808eff05140a880268ef72a4c1a78a688ed72dfc1a78ae48ed305340a180268e472e1c9278b648b27235c2c945418c7208342a093ce8e3713e4284469796c6493c5bc460191a21a5c11a45ff8bfe) (ReplayFast.packedGroup 6 0x2bbc03b80d70212089403d854f06ce0b2c36d865b16ba0b8a2a7c0d7021208949088e111e4e20f41f6850c890321443af88cf103e208a1c7c54f002e17ac2058cd085fb32dc2b48f8503763b9a00fd04f002e332412e8073275e0e3c17e829d24e2035474786ef1f8a3f5c7a38f6d1f761ddc01e904b003d0bf61c7801719924ebc8278cf100f60974039807709021bec37780d711aa3bec3208bf505fa03ec9c9820d09ce05ac4c983e30e5d264e803816f0b3a4b14a2b48d581ae01ec4858a0515f63bdc3dc88d5200e167237dc9fd107d12061c7801719924ebc8278cf100f601cc03b89690df603d407d8b811bda13a4273849313d2264c24080c08df7005c4b4807b0816511c37d438f802e33249d7904f22fa01ec12e807301fa03e4080845324e20e3c0268f0512b2283c08894cb26e21e7c17382e306e60d4c4f3438f80f6097400b80fd086633249d7838f12d61ee44b3c9670b390e3e03d825d002e114c938810101f203f466493af209e03941b98ab5257a0e3c3908a371dc63f047a6856b03763dfc48589750292499a51bc0170c950fee77d8ef700f62a1c5b28b4d061e0fea3c0c78101d9283e2c4914c889b10a42178205089927b650784528d0b1af430f4065899e019202fd30900be096a2cbc6851bad0f5601683d4877b41ac21881ff03ee08146878702832f290c5208a49032e28da1b7c59703450dae1b7836b17890e5e2cb88de85cb0b941cb82d3077a442456f48c193da17644604b0fa6fa040c06a85288edf05bc3b74b0d81aa48dc21f860a95d301ec4b541c1828a05440e0496992d22dca502c0d724e22812533c73315cd282e03d8017158a11045614a05811a494a4fdc34b1869278e616834b164d25a65bd844116f105ce11291bf03b9019603281729183175c627433f973232742ea8c98848f2c3c4fd8b551b3e091c7db41058d0a257419f81050882525a19fcae911822c3419f8b1891830d141a58bf690bf005c377476f80f6139a371d2bb299e278a2acc4390dc608e21cac39500a21dba094c5530a161324094423189d201ee118807a8383076442f81c08a27144c1e943238646299a0a7c483025101ee03d814e8453005c229414f845223040a7810b12d251345ad448b941609a20a7c14f04d2169c35f86b71182136c114825f04960da450291c10452005c24584530c1e1564855897896b71bb402289e2829f097c1258369118208a40a78a05808a28120a7c14f04522c92101c6fd0de6080a5a9cc2717a60c446364b37990a30cc1888bda966b4f9c173415f82be3d6a598d26f271222da58fcc2f249e31ea58dcc7f249e30ca245c24b06d241a4891848a95d32d9c574834116b5281e16b8a0695f315b422990b9286a10c24e4cb27249e2c524d5c8cd09a9156606e8af888b311645b9414f80f6053a103ccbf040e403c2b0900c840f15642ad9010829f053c89b944d029e137426c9123040e08a44d589c893270bcc37d454981fa4bbc4c9854907c5272600b822908a609a412f858b139216c48c289790ade4e9a529c90b014e0d6c21889d584f6150c9d04787802e1e1c083499f8e4e1c744cf49ab93aa47041324787a90a040a0d9c74d0365085e3c389ab042e294a55bc205025a23f24d5c78713562ada0f3c1e71e82157c7df4b17a22a3d2a587cf4b1b3e3efa0f2cfd503ca3f12585c0bf03a22292141c2831bad284e12892709357087c4d540b98012009c50980b893f727ec7534b078ae617e249dc93b0ca528861c6825a926f14340d48936927724ec5104b05a59e0b9a3b8c8850abe4c52003c771000e01ba493c9271b31284e46b812c93930974509491d8cbe2722450c5e311410f3e97f83ce8c17237448e41fb853e07ea2cbc60b0b2d0f6619683d8855b07fc15642b18b8a0ac243ec23f10f9262611e8988944b002400b8a2493b7002400b89da927b005c49e40f3804603ca34ec71f0d39014e001805285f30c0417c497b92f609f2484c23b1211240611d890092bf01dc4af48578a2e215a2a3c3770a8d004e00986329427081c50949c98d362722450c23b1141219600b8864927708fc49d461f8ade187a581c86b0ccd0a3e1478f40927f1e7c1c2c93f0709179e2f38fae95eb2cdc57a91bb161d112e5ca844b16c1179e2f38ede95b707f41028ada95cf3d1c30a8fba851f3ea41478eda8d0b1a145734a758b8229d49024b019c9a02fc91882d29473497c48542b18562504a226c44d147234b2569c251200d272e23f88a7056d17f62fe8fae919b1c7c4e5469f82ca1a7c466420b84161cd4833419d83ee2b4a04dc19d01352bee833842b0c160f4a0dfc1cb037e0eda449c00f26091bee7dd8cb71e8d0f3e0048e3307c5052626784e681c34c248c286fa81bb052406e80e1079d1bee44986550a724ed228fc6f10df6147a570d25f1a710f561ea806e8a472b8481484450882296a14bc2970a452be68c292d320d523fe11e8255055e23fa4a0c9810dfe272a3f8c1c109511bbe3f8894108821bba449d1850caa224c8e982b295db3d1c3218fba926b07fc0fb81dc8a83092c1b44195832a150449a831706920652575cc2f19060d3c594443b990631fc21d8c6690b317dc42c48fd81b623f202fc05f085d2b868168c5a953f10bc06d8d2c8b2f0f242cb437f9b762a7a0e6c5f706fd07060e681c10419)) (q (ReplayFast.packedGroup 6 0x5a4160807908fd0196448891c804722c4085401f80ee007c2d6904900f6007c577825d0b32005c01180fd01f204040548065015e053c079813b02b2114c61d8ab316ca49c40618efb07b2051c4608a5312e90566079801f15de008c03280af01fa056477d8b6482b303cc00f8aef04ba401c0118065084a197c07c807300ee04041868e35015e03f404c801708a62d949389267064e2f2a09dc0f300ca007c5778c3881e7053c0578065004603f4219807b04ba166400b813b02fe2b5c0798159151905fe09d8065002e324c054830f0276053c0578065004603f4219801f0b5a09742cc817f05762ecc91b88a70be6056481b8b4e82ff10cc2fb8159170d05f6a6c87d88277053c0578065004603f4219825d0b321d340dd939b109621c40be81d502fe10cc09d85f3246e2d0a0eac065002e2e220ddc0fd086601ec00b8ac501e60564542417f88661f6443a884d240505f642a924e82b31d2c42a83a6829f019403d801f15de053a057c06500f6007c57780af029f053c61c82191595053e1108280815f173c0328023086609742cc80af02b2053c03d8017159905660ac80650152007c577801702fa30ec00b892882fb056405785cf00ca02a4011801f15de09742cc801708a649c4061c4330c32030c2fb830f17390566011801f0b5a169c12e865f200e109434d8377002e114c470882325b6499a0a7c61901e701ec2f985f7246e2a62061c43327c217cc2fb9237174902be00f825d015e197c71a86bf131a0b1c47240af80ca02a403d801f15de098a032c01700ca42e403d825d002e008c229927101fa01944ac841900e602a408080f9003e2bbc03b8a7d06ee197c71a830d07de239435f843880cb008c07e804d002e007c2d685a700ca02bc00dd443057e006a057c065002e008c07c801f0e9e4ebc57c86990bbd019600f85ad002e15344d880170046114c39a9267084a019407e8201003e257c26b80af029e142a057c02301fa05149874065802e008c07e801f0b5a01946ed8dcd25ce39cc6998d2480cb08f412e80170046114c00f85ad0b4e01cc03b80af00ca1cb441180fd002e510c026406580f601dc039825d003e169c2d68023002e114c057823d020203e40dd84250d32226c1be89371102066c00e80651c1102be5079375037502a66e980a9004603f478280af0186007c00b86bf0bd1030e35b801e815f02a401180f3003e169c2d680fd002e1adc0578ff308321be414f837c815f1d3c50440a982b2008c00f85ad015203f407286bd015e01fc0618f3c82b303cc0be81590e6a373493341599e7a097400f85a70b5a008c054807700e603f4079817d02b232dc11e9271020206ec45b8607083205fc70486bd0e521cb4249807b09c2132ca08865b11d20b5428489411249056611e840f002e03946ed8ee7006a06ec30384191fce41dc3c48fed0ef2220c3da8159206106ee11e9267143a02642e5912515c24b4c01388cf0db60b44243417d9e7a08f401180f3081e007c2d385ad015203f4039801701ca3fd434c8ca50c86376c7738fe706fa00d483b8fed10422622079c2290045030e0ac80f30f9e3b42057c0e500f603f4061810101f23cf40ac80f31b7a3b447c382a1015e0bf442881ad0926321a079c1bb1dad030e79e80f302b206ec06141598ad215ac7f740f39f0e3c349db8f8481873b9c77793b71d6502ce58684e0815303f400b853725ce1ee2011c017004602a43778f9e8153097400f80230166496c0ac8aef018602a43be807b14f902a603d8017158230d418790e300f6005c0548ac08187030c00f80b3103e16b42d38017047a262434a88231041030e03d825d003e008c9b680b301e6496c0ac8aef018625142ee82630d6e007c03d936d24b6005c37786bf047a09740ac881f0b5a2bbc2d3806910461e140ea87290b92237c47285590a420b8c55f8bdd025e05f20eac01f0b5a169c11e881f104601cc03b853f0b8a230c1128936818716b457785a724b6056406183fa81e7496c0ac881f15de169c35986b901e603a42e1836303a9030e00b881f05ee030a0eac5df07f503ce2d6838e8167007c35e80f301f603d404e8023003e16b457785a700ee02cc3cc82e303aa08fc091808b011e082c27f87990d6e208c286420b85c608fc03d86b70dc6208c2d140b390be01ec03b8b5d00f603d407d8ded0cda124c3548ba71fb23d1c7dd80b31fa5075607d80f5013a1e643cd82e28387126c15240f3803e03cc05a80fb01ea0274039807700f622bc0ea8c8b03861e64171820d047e280a0eac29f05ce0b7c08f885081e71af400f4023803e1af4166809d003e01ec039802301e61cd41058799104e0f8c0ea84d7084903ce00f85a7059a008c07d807300ee4f1c0139099053d008e16680fb013a035c4db80d700e60b3407d801d013a03cc00f80770b5a008c21f8827084a05bc34c859f0902066c0a2812c8903007c35f807301ae03ec00e8023013a03cc240872b0f32196c47283eb094d120603980fb004601dc10685c30ce110fe396860d12c90b3600f85ad00e601dc240801d00461af42a788b7090a0b3421f4485804622dc396807b09c2121416689648a9f007c40f8481004600742cf854f0a9614fc36c83f68a9f207c2cf88e50b8e14fa240c01f0b4e16b412e9271071e21443af88e509021af4428875f119e) (ReplayFast.packedGroup 6 0x80c49583cb083e1e4c483872b2616483c384825f00f635a44ad809d0f31080e1019218871b1bcc37e838c8b8305e49a745bb89d620ba2dcc49d05c9165e2608647002116061ba85968ab306c46eb44d389a6142a2a7cbd702263012155c5f7055515060ed8540894b2364252904d001a003c4be454d9f9a10049ca8fbe800f00e43e39275000e1ed208dc11b284d150638489cc8a430474288850b09d2426c3a786f911e9047625789cd0dfa1bcc84d82388237047408d8e3285a3197c168451f8ac6176a287c55d1b0913f640e869e89cb0dd44ef44b981b64cfa253d35d0167005c059448f87461cca23cc7310d39114e27e89e0889b08944f444118e7e215a1fac8dd13950f0e4b7877a866f2b641e1432783364d52168c69b11890abe31b80530c6903ae04e80ea841730742d785fe83e351045f941d5843643b2094c52f04f9047e05f8efa820b005c52a40b38bda041408f812904a20abc059810100e601dc4f6812906f210442e081f103aa1bdc3808a1906b625cc1058978823f02cc08f8128820b17b4082812884e7133406e411fa4e227b2059c12908a617b4059808d132a04162e0826904be15b448040b3825217b4229807b0b9e45ac55c80b304e649b442f81050e163eba059c45300f604a48b58ab90bda0de420885c10b9e02cc29c8575023e183c9598a1324e20c9c2668552823f0fd41ff8c5318b6271462c40b3847a041c4288d8900e601dc92d921101aa0de403d85c1023e0cdc489847911fe11341688c7901650cde36b83790c1e0cb44b9833711d5121e7a382a51f7504a609485ec88ff481c134411f919a047a094c70b08a648144858a75025211fc2468e8888ff1c2c208847e82531c2c208812908ff12c41734129a58e170413e890b08a6260404a872d0251114e03d85ed258e141c84d8980889b035430544118ae64b9a1d0c92d07410f3e45b859e879b2b0c51d844715890f061e087450e8e30b21e0cc7d0e9a30c20c0c21f23da06021cbc3970e961d0464d439798761cf461f436f8b2a0982196d2710b2a4aca172d2f309e6152c8cb848f208e049216fc41713d90ad60478009007e0f3c0c18853123d07ee2df84f32236535400e848f0b0614f437f862b25b507463018460836750448a884310e4e0f020d1c397111d06762c08770830752ec71c805700b2247a071c0e30bca178c3a88053002e0024382870b0dea141c28081fb2072060c3118985129e3b5c76c88e307ca28044f18b2b18ee06cc6184183802e18dc3018a55129e3b7a0bfc01700120dba08fc8cf09cd017e1c6805e81c7005c9bf4053802e014c08f937f023e12bc029809d268e005c513879926ee16bc2d2856d0c4218a43138009129202fc72681830bde2e140e881c50a06170490a820b08a6113407182b504a20b9208fc19d00a602749a38017144e1e642d785a50c4205fc08f419d80a602749a38017144e1e642b686210c4e252472684c913c105fe00b80090346137a08fc053268e005c2d2856d0c42189c004811f0aaa060c2df920e823f027451393770c11014e2d78053023e0da41258a1b2995047e02984b10b5e16942b686210c4e005c004817f0872047c4c488d11292060c0ce82d3255a0b54287419d8d4a0bfc50d84e482ff16bc310862700a612c40bf85a5033a234416f828f83b214420cec5af0c42189c02984b102fe383c16f405380a60cb49a385a50ada18843148627002e00241ff85bf0aaa12e421c82e280a74d1c2b6805316e6166c97b828e80a70cb400b800900a60cc47588ebb03863b92029c62900a615b45b9877d25ee20ea029c32d268e16942b686210c52189c00b800916e6060c4a4833100a615544c485bf050a16e484187fb100a201c3db87c71e8a3cd46b88411079a3d0a029c5cf0a9613bc21c8b851dd22ce43858053065e0674511432d865a4d1c314847e890b37c46a2447f8f32376c23f84819af2190c6ed447f881237b2029c2a51aee3aec7a18f091e9e3cec33f81b100a5114e268897f030a41a4167444ba7ea4704183416d82da0c12221c75513d510fe4f986a6885712c441240c183ae011406080bf003a01ec2588154885303ec07a866d0a820982209c4b524a90fee12c865287c7016c13041598ae6056428f43a7831213a200dc56d10c6006a1c7d4990ade193444c437d80f6005c56e8a84868f251c9be81c085630374959423f88520ac42154127847e373404c8126800746ec00185d50e8617dc1a386c706fa1aac209437d8d8e1d0c838886d1116186c35686e8802b005429743638c7a19a2192c29f0649085e10b894286631c14257890f170a2b7c2dd898f199906ae52c8c55088631a2071c1ab01c602fa193d1c12566017a186ca9f2649060e2de8954817701ec0c38183017506ee5778ab5257a44141a981ba85fb126c34842f78ade33fa166c02d10fd0b1e020818916b90b0627992d2812f025c45e42bf8d8e0d249af42818ade1af42578221195d098e0418dbf10d2485a10bc29f0e9e169c2d6870c830303bc0c0821684531c7c50a42218dfa1bcc25c8a0c84171334350411b823627420eaca2b05be0b24198889683772b942258b9a82ff1c1458341598ea215bc37885e30c4223ec506414f8ade08e446985f8827701ec22e40f3a0e62952061c24b06d208ec33c40af83ae19b2054c2510f52)))) (q (q (q (ReplayFast.packedGroup 6 0x22b400d86b71b2250d433640838106159c07340838106393c314851b0a2e2cbc67786e50b6633241f486a91606206201ac5f50a4e1b9c2b3802b8936039a012c6eb0b7e02bc7028cef005615d46958d151bf235ec6ee8de3006a009440a849303f637ca015c5bf0bd617bc68a86e5077a338c0158ddd2696471424f8d471af6124c1668df2805700ac28b85190a2a20546f98c7318de11dc2418452877b005c004862b0c4616fc28c8515012634b436a865b18dd039e20180e710264c020d1c65b034613e446f84f50b2a0ef2229c6230c56114a147c70b051e3562012c02501ff425497a40af8dd602bc2bc90b90d9203f413440afa6a237746f486c90cc6381425380af092636e438c88190eca51f424e8df2815f03dc07f844900f602bc24d8d468cc74d4429386e70d9201ec7028663092a126c2788b690eb5198e25386630e3220644358e050af217b437286670d5222b436686ad0d5d1b262bc845d0dd515e628b851518e61bac2538017017e38144ff8dd90c5237e431585150a0a4c7c2bc8dd5283a1ab463e44a79c0a02cc04688f3094e37746bd80450d92351a2f4c51b0a32295a04bc4012891024e0498096877b35341de437f88fa493c460437586ea041a0d0c1a10446059c2f4837f083e06ca22bc1a1044632a4477842387a6108c2f443e78d5a115c4424137807204dc818417b93423afc0bd83e686d301ec004807900ea0da2377c07b0012107c02e83688dd3308427443758bda07760ee810a8567035491b837505651b8e2ea834d1c391b6e2ea941e8d7f035412893df246e0acc00f89f882b31c1c14f815888132b9410982111485101e79086ad1e3900667548fd91e323d1c7e9856900310b961728409081a3dba172cecb080e3b2200ec01d05c9047600e811c8a43007429045b9803a16e20fdc01d03f5068e00e81a28d7300749f241d1803a074200ac01d00291ace00e88bc856b007415a401b803a006a0acc01d02b105fe00e817e868f00741a34183803a060a05dc01d017502be00e80ae837f00740df4097803a025a297c01d0a5d088600e8220866300741984281803a0a020a7c01d029d070600e81c08d0b00743424513803a144a355c01d161d0ef600e83bc8917007424546a7803a2c2a351c01d160d1a8600e89268d3f00743f84453803a114a1bfc01d06fd1a7600e8ac88d2b00745164691803a247a091c01d0245074e00e81d2889b0074226467f803a267a33cc01d1349073e00e81ce8b8700742e1466d803a2642334c01d12e5197e00e889c8cb700744474639803a18e2329c01d0df118de00e894a8c63007445d461f803a27ba30dc01d0d45186600e87028c1b0074450460b803a241a304c01d121117fe00e893c8bf3007430f4055803a01522c6c01d0b190e1e00e8386873700741cd45df803a177a2c1c01d0b05154e00e85528a5300742944525803a1492277c01d09dd17ce00e8e088bd300744184469803a11a2230c01d08c110e600e8438882b007420a4125803a04921dbc01d076d176e00e8880854300741504239803a08e2106c01d04191726223924e86230c4457e45c7842a43fc8648fe88b8b0814a5f451d95e6292a141c01d04461474141458184323baa2acc8a7236114fe75681791e3d121629d856d10f2051a240c01d0a7d0f2e39389b8820b0414377411b803a046a1bcc42b23ad0dde00e898f0f850dd600b860f0b1e27e400f826086e71d641574369803a088c4434319803a0a7c06080f501f6270c42842f3a24a0cb448542ad803a2292141c22311b509ee24e905084c7281c1b3423fa566242c11f4241853e1a6c517949528e609643408673134d04a600e8128831b01d40c6420386e22162100c07500f2069a0fccfd50afe3f120eec0f504be005c0ee89d303f208141568201198e3322100c0d503ba034415682c304f1077607a8ae301ee0bcc5fa80d301ae03440728c8b03f2080418181dd0e66101c1f98f4d1e3e13cc7ed884f0c8107760ee805120c21f32100d16703f303d413441dd97224dac2b58f4c835f00743828926800f15a4003401d803a06bc6fb83690496413c12f401d803a06be1b48599281500761e58dd7003a06bc6fb81dd0406344a0eecddb080610246f38cf71bd906be1ba837903ba02749418241035e0da41ba83771b6e0c646e741dd803a227c6ed401d83ba0f2c6ed836906ea0ddc1bc8dd71b6e34e46f3920525aa09ec13c8dfd1a26152c00e82d31b9e07e41758dd283f30a541ba837706e62d1c5a483410686098a0eec48104d60f2c0fc82010f320a0c0ee448184d60f2c6ed837301820a0c6bc8d131ca202043da8779242e06b42c043198632374c1758b4683bb02740ee8ae50ab235121ecc07500f2009a1e5c3cb1bee0f643cc8ddb013a102444f8ded0c5217121ecc3cb1bee1e6404e8d451bb635e41ec93b7196e380c2498ccf09090f2e6fb80c11a260f2c6fe8053090217166ed84031bce1c2c3a4448181820f6424043cb9bb635e4060831d1a25055602084b10312224c0aa420381821e6209dc4af13da107410184df09c2470435e86bb0276097c97785390a865154318420393da107c20e82df095e131c26784cd0792080c49583cb26e21af42e281d327ca0e6c14f845d0de6142427f857323251716257872b1316483a1e5c4af05be131c4f6841d099a) (ReplayFast.packedGroup 6 0x3892002c0250942001400d804525c21bac28b851513ae13a43ff8c73071e01ec26486d508ba18b411c4045804a1af46fc401d80a200c4073806d0b420394057401b80364bd440887b7003a422c66d401da5ea202c40b88110f6e009425086eb01ce4c6c00e811b1b1a025c6cd401b81ce4bd43ae885d0dd603f4923850e800b00942ab856f000a006c0d092f5056a365c0ac871324f9006e073875d0ff649f494d80c11a7d001601284a10dd6006c97a905d0009006e012856f0ae6039c74b801d0a99001601285730dd64bd440887b70036366c02280051ce9011607387191b92023498d934d1a01006e97a88110f6e00940738401000a36342a08e2f05223942002c02509421bac00e80e68003039c000804707b60092000c005000201146a740018106001437380e70a36045ca228833105a1e3c40481a11b4a006c0008e4f01fa415c67340018342369428d85190036393c07f857f02ea00041e3401b8dce097400d8ce71ca638640bc8d810aca49d207fc0e70a36393c82b940119cd020e00286e701ce124c02280ff022e020c08c811d19ce2044406802d0f6e1d9423a85311b02060c8184083800a124c02280ff01ce045c28d851902ea01ec6c08183036200e481881370f5a06b43ae88071056020c23a928b0a66339c02883c683631b9c2b2855f03f6394a0c1c02501ce1504716829f05220cc4729411d8dce039c01285190232339c93b8e4f0d7a4dc208cc0fd0305011600280e7008a1b9a07fc0e7004a0ee46a74005800a125c07f8119106620b43db8809023903fe6a380e7004a011416c86b0800b00143fd88050eba20ac3db94450239001628b851901fe11bc23680050a620eb207fc833105a1edc40480ff023b4bd40d08025023a056435e825d1a8212dc1d3415981ce359c3668daf01fa338208ec5e9056a1b3c00d8d0119b600f41eb40ff905a20242f488330f6e03fc08e86cf19fa006c68085632656336a08ec0ff105a20240d0811d0d960974366411d807603fc416880910661edc08e8d970ad64caa08ec1a101ce097400d8db104e20a3c6d4401b804a1af431481590035039e28a8c590366345428a80a301ce005c52d40e78dd6117437589ed00f606c4375802501ce106408e40e79a2a039c20684030362009473a8705139906ce0d88515164d06c601281b30e0a0bbc01281b30ae60f8437585150ffe28a4309862b070e180c1668a250362068a0d9c2330a06145462c81b301ce0e8c68a85150806103473a8d6b09e6109c63441b38dd627b41788293089e009468a80e70806103473a87052432144411986eb0ffe076414f8573023613fc1e481b28527009437583e1083612f48b0863708320a4a178c4b700490b3638284af0c4e188435e86a2836316f438284af073619da073c0e7004a12bc28a802502760b346a78d15164e06c47158e2c81cf0b3409d8d4f01ce009428b8515006e31cc28285030d0a393c71d92f510221edc3d28d80859b377425f8024856b4bd42f48cfc8233191c08c84748527009428b851518e6532c27c839a82771e4c012411b8c9a1c143508ccd0fa6188c1cd40ff81fe4b9201bc13b004b00dc68a9395004902be5138d668107023c0468082804b377405786eb004a011602281d7096202ec08d4025815e1bac01281ef807e03f4015c183030a1a9a012c6eb004a381428c8515052620540f782b505be3164637802b098e100474641ef9c0a0a4c40a86eb059a07bc2dc8d6083df126c17e81ef05e21fea166ce05052620542b38025059a126c17e84490ff61274178c75d0bd233e2166ccd51ad635642f4840107510ad60128e051aaa3974731849b03de09c472c4293806200ec66a428f81fa0ad420d89ec83df145c28a849d03dd09c604b8813278502be68a8037815e381401285510c8a0a4c01b82f10dcd00de01b84f1094a09c429341ef89e632aa01bc03701cf424c3734037806e07ba057ce0501ce0b3401b840d112a37cc07380af059a103428a828e859b424c6ee428f893a3232138c51b1d2209c440d41ef881a2252057c28f1bba38140738037081a22540578df28343146c28c93c4815f0684073840d015e38142b0851b1bd207bc6bd41a181ce1b9424985190a2a27b428482cd09e6106427c83eb0342323c2ec8b8e83431b94288850913da14540d0846108f90b3624986e50a22486428489ed1c0a199414780e70a32145416683bd191e32540d984db0fa6132c0e886b908b90ef6202840d1c7d0b3624986e50a2248644f68025083e1074166863109c213a426784c70d72483c22e871d18290b364f6841f09261b9428892190a120ef490782cd0dba1b642c493a10d720834004845d044616a4a2343bd873e097a166c9ed09261b942888509241e1c7436e82cd034226d2166c92309bd07be1498d1a81cf00940738e5303de0a3e249902683df00940738e530a2a12b463440e7806e38142b380250a2e14540f788151cea3a342798c72815f145c28a84f31921020e6e087191c7d00969a38ddd1c0a159c01281ef015e345201ac189136900ae28c8515102a20a46374025804a02bc693802b1ab21454258828f1c5e31645bc80a50512296c0598dc2805700946f48e05268e02bc0128d15006a156c0158ddc806b00d404180e71a61020e166808301ce39c2166c49b03f7393c073c56d0c52)) (q (ReplayFast.packedGroup 6 0x5a417383290c62060c087904f02ea060400b80090aaa30842d781a1059e06b42e1817b002105a60c2818b00ea01e400b8009239a02a40b482c30e4e14a401380930725068600b80090b4a16ac2aa85af05da0b3c2c6836682771894316801d00160624171843905ce308403a807904ba16ac2d780530b4a005c2cc9007065218c40c084090276060e00b800908721554013852507964bf200ec25d0306401c00b88930c4a18b400585af003a27d429294cb05c5007600b801d04ba060c803904f086616bc02981a10f723c144b541a18b3a1e7c77d8a390099060e2d784e6817b137c26484ef0b1a1f4c11c4011a09e014c30981830342004476d8fc11e8222fc00585b50b6e2ce47dc82c11ee9004624d801100163d3a008c0530362125c24d904f017a0604309856b26561ec44338a6f0022002c7c041b180162fb2008c4930c26090c28f86e500223f444cb92d28343413c0298f151e3e3c2418e8eb08307413c05e8181209e0974029861303063b6c7e08f41117e29bc2da8f7514723ee20c1c25d00a6184c65b8f4d263a29347a28a391e690606827825d00a6060477d88b3116a28e4026800b2066420c24d87fb054a201c75d8f451e9a3a44207936d1e8627b43ea814e8303005c0154143a09e014c00b814328c22af45578d1708a1050e029814f01e6097440085af002e050a079c0170eb203ca0a7c14f00a63f5c7a385ab0b4a005c004861322ce0ed48c18edf1e32124c45f908f0a6a16cc2da85b70f5a15547e48f7b10564b4c275847b08e63f4a0a7cf4700a63f5c00b8aed052220fc05f81db1f5d050e50d92811caa1672090c63528e21cca068cb7915ca2d5c2fd8b7e817701349d940b993da027c285402b807e00aa005c4af0b4a097400b80090d7a15bc26f84e902ce01e450d80b91b96002c34a84a30e3e23bc5829345139a071c55b81d28173050c39680b88037006c94540b98b4a005c00486bd0ade1d442c6814f0c9a3e3447740118b5e17e42b792e1195e18ec0088053230602e2008c0531fa63c647eb803907ae1eb4415801123063eea008c13f1d2a004205ccfdb02423ef2005c00b04be413c05c400b8b5e15bc3028d3d01a202e4a3c800b0cc102e6342805303021af405d82db195e19242b792e11b961a14029801709d230848ed818300ea01e45448185003602e20c1c60304be195447740bb8d7a32bc324856f1b961a140298e13160a0604274814b23b6053405d891711e20f9205dc0bb0815060679e8f99114618520a1c0530e1212bc37e86f3055e27b40a181d082b31af42c28cc922fa0a020a1c031002e02fc446829f03020a2c2b782210286056450d825f05ba01d403c82010592009c97e863082b3050c4468751030208e414591c3099215bc01886870cea11a412e84d305b2448c53c91251255050e4468751030208e414591c309a21a942b7829f044219d43438469030605640a68143030e06841c9852f0a52094c3b441a18b960fd48b0861882b322340c0828b0ea208e48e186a5028e05620c1c88d0ea2060411c828b23861a940a38a1b02b30b740ac852483030a7c46941598ea222340a180310716005c20483250b320a2c11c868709be1a9416e813b85922aea09bd0bb0b3d04761b491168237032c0c04119853a0aec453410b84c209a402d8a20800300041014109800248ca07fc0010f4d034e0008766815f000442d4031815e1a1c057867d006213a205ec0bd037a3d0205ec03d00723c52018c14b006202bc384808383ea24d41b48902806300c45138223010602bc37e86f3017a11a42b781c51c9a0024069864f16020b4c2aa935d04ea00fc24540d39a3e02ba05ec0bd007e09a205ec031017a006c13440af81fe141c05781d90296034c37f83910a0e4be405740ff8a0e02bc0ec814b01a61bd4073c56d00a650d424088ac81a7085c27440d1919213f427140af86ca0b9a04bc87d1155022e1308ce104d102263a88605055d021e02c9280810741a40b2803f0d4d00d60f38246806300c401a81db0a0e02dc14f80b501ee1a440b7807b09c100d6112878701060764283801f010e1bfc3828034810f01ec4a194ca810708943c3807700e60d9446d4031844a439c01892110212035c06a80d10106021c9a4930f0a0a0d741f98ef708b1021e04182250062042406880d501ae041c03b9211076e496c044887d285614140ec83f30a52179c1ff85fd16b1020e018810700ee141c1d94031812e035405b808b116200c494182c9285500c604b80b70112020c04588b1021e03d406980af20a6418407380e51ef63f147dd8ea9046e00c47e480870729039e05a850507e502be04b80d3010602bc1e8859501ea099a057c09701ea0224057850723e902be7ea8fc51f763aa4018855d00a201ec0728cf30976124c74c4097844a042c03980b5016e022c2ed807b0a0e1382045c1db053d020e112808281130894036885f0107035c08581db00e6035c05a80b7044a0a7c2ed8afb0a0a42ec21a854325dd01b608480d710bd011e63f8a5b164e30b45bc8741008b24140f487d6806f177c2f74025839e0d9a000c001006e1baa000c0011bc5001600d80fd0012001401f885325161bbc4f6400580ba52ea000c0011be604ec6ee86eb01ce07bc002401da69a006e044808b0d65001600d8005056a33f44088773003a) (ReplayFast.packedGroup 6 0x5d471c840a8017007c004800a8077007c004803b0017002c0ac403b9e8e3eec7ec849b1f3e340c7e2812f1a3200b415287ad0a72150c2a2858b20963db4101824f1f2a0ba409592dd10720b9c1ac85ef03a100b67a38fbb1a321ed4401878d0f5a20ac7cf80291fb2420c24d803b1f8a013c7e9802d02ea0f1408781151f2a19640af81fb04f6123a016cfbb1e8e3e7c0148fd91a321eb4415803b1f8a013c7e987b51006420c825801f025e09744498f6d005a0044127865905d220e417385ed0306102a027cd190f6a200c841849b0f6621ac3d6904b003e15aca028363027e06b43548175062638e40fd825d049e0b9201dc4251a0613043888fd2807309a401c8f471f76346401d8fd90f5a1d7402786a9148e124c24b8fd325e219347e281f9199a2b9c533840b10c213cc04784c107e6103c1df404f9e8e3eec68c803b1fb21eb4415856b03ca4bc49778fd30982045c24b846f19da13ac0d68b8280773eec24d8a6c80733f547cf8f471f7634643d9886b0f6a200c2b5803b0af600e47ec86ad07ce420c24d86670c261b942e988631fad00e61b785451faa3d1c7dd8d190f6a200c09781e50d524b9424984970aee33347e9838108d6299a016cf471f2a3eec0168d191eda1ed412e88031faa00e42ca81e50d521ab49728fd909260e342bb40399faa3d1c7dd8d190f5e1d843d6882b00b6013c0f28fc50d5a143c7ec86130071013e97891c10b2e3f4a01ccfd51e8e3eec68c87b510064b945738493092e3f4c0d7864d14ce102c43084f3011e25b48d6825a803300b47b68f95022a3aa40bc82691e8e00442c580191f7615ac93a849b05ee3f6200cc02d1eda09a42c580111e8e3aa40978571240e00a43548fd9003215a41cf81b11f8900b67ca811505d600e4754802d02f2013c0b6876d00dd00e67ca82eb049604541308f470072391c7ec91b304070bac7dd8d190f5a412c3e8824f0f423f146818fd2840303fc3e582a881cf1bd40738feb036600c41349281096212a20fdc56d02f506ce37a86ff036601ec385870503f506ce00b856d286a06ca0fdca31136907d603d8a0b157d07be25c850883a3102c8ce873281eb214407a8122839f13141dd8a16838f4a349c541c58b1605ea0e1c6690bd906fe2c58028837b150c29d817a83671204234817a8363014423140f3895a03cc6ab4197806217b20c0c56d04d105ee00885b082db412c3e88cd32511057e26e84db221902e603d80090a72150c1fd402980220bda009d2830d5500369f78013162600440af80b902f64f7c00b802903022f040c28e55032e238c146816d04f2003403e819f802209a20cbc0110302057c5e08e55002e52ec1344181830202e4008819f1f6a06c40cb8268836302e40cf801102be05ec9ef92050b99067e008815f02f64f7c90280290d5a2c5c008818100521ab40ed8fb0832f005c0c1418181720044014815f00624fbc0bd93df002e10fc0c0816d0512238c513840702f2065c356802b1d55065e00b802b1d5d06167f086ad1fbd0606902928311c6067c14a86ad1fc100a6008815f017205ec9ef801704c209a412b928100fa52ec7ae8029008609e4142859b162e173424d867a82f7057c05c8359292905b67be86ad1f01057e00993ef060102e69b880138026005c00480110a7a152c2a289508027004c05c803115bd004e00880b9002e0024009862306ee1ad434d815f0eaa09a417388930039057e00880170115055612b816c829f00443194143816646c202cc18900ae016434f413b9f3e3aa478c8fbb109e3f4a090c78127f502f64f684e10a121b740d140b9802e002410540759fc20a1c7c04011a10e01d425881211e2a014c008908700ea124c24e84af0172048400b813b116a4ddc7e08fc31d4e02f41248fa8827702e401c8053210e01d4249849d095e04840af9031017b1ed43c687ad105600e47e180bd1f79048605c8075095e124c8438053007a057c2e840bd8c7a11cc43f85bb20fd02e68438075095e1274258849300223c247a78f49022e3a7c7a085c11e79027e7de82a51e91021e2818ca90bc208bc27d820c80eb421c2d780530b4a005c03a89ed14aa053c04387510242102a043c9ed100213a426f85110a12486430585c509e61cca03ac0870b5e137c2d580530b4a005c004860300ea18b405e82390cb6133405c809f01e700c428440878b56169400b800911be234c28440758c06137c2748801231641cc3d587510a22142422b84c709e6522200ec2e306b21492008c053003a200412e801700ea47341858e55010e52ec7ac840b002101d600b802b01e6002c17380750b5e03cc7098053028e1e7c00e80491dda050a079c01701e635a40df815481e7005c03a8183067a00742d780530b3205ec0c080f3002e04ec0cb417b803a014c41f817a83073d7401f94bb273221cc1db417b803a3e7c03a85af002e1e7c9f788650dd225dc5728edf0926413c051848682d33e6479e8fa703863c4209dcb4b16fa0f745b14075a09e062400e81850316308403c80530b5e005c156818100220f94776401d802e00ac00e8185031201d403c805300161894316825d0b56169417182e7087205a41948631030604ac0bd84d9027600c40d0872713da106c90741a189aa107c2e2417b8b4a014c2d5862d0c4a007403c807500160624171825d0872))) (q (q (ReplayFast.packedGroup 6 0x3cc026412581fa007c98c801500e601dc07c81a90cbe28f400f931900ee1dba04aca37010b4af45b1403d802a231c53c4015847a02f4039807701f2040400a8127013200f41714015834608f4039807701fa005419381a90a19005600b801525221c849bc87290cbe055c04a81a3016601dc07e843300d201ec98b8085241e008419e812509ae05c40268397157e16748f091f7187104964f6823d003e01ec59884e6802b197c4f681a3017a01cc03b80fd0202007c03d93a10292133c2a1859504522a742588125002a09f2092ce35124602149ff88da812b08f407c8101024a214404a81228347029c01880b3020201ec00b85210a0212c496992910362068c1398653134506c6059823d00f6231c1ad865f007205220d1c9d50a51048e24e81be8233103480f40bd817a12bc11840bd817a19f44d840bd8cfa1a0c340801f263203f403d80170d76046477d8261024602f41cd41239662163a08cc6bb0cfa46cc3418aef0ce61a0400f931900e601dc07e80f9020201ec08c81b104c2068c2c9865f0246098c12c8248824713844f685090bb62b6c5988122834701cc03b80fd0202007c03d85110336236c32f84e113da1dfc0b894a10a122b6c091c3ef0345046633e91b315de007c98c80fd00d20984125812304a2095408c827701d1048e00b8b7b04d62bbc03d890b009a2afc1cb8b4316ca17dc10c82a70f9243343c887ed0b020e0c5a6833d0482254a08cc10101f2007c98c807700e6009c09182a105ba19cc340824f03624a1408c424f803e098403991b301fa01ec12d854304fa3bec124ca7d1579091e42180a3159e2c52121c3a1125a0c8a11bc58309b21242119c26d07fa4f6c0c883450e1e1e52117c2ff05c500fe75e803f1de508a612a927084432e8c6f08baa842f0174289420d986a24e41a7843a84171b4c36888e51245020e0a580828123024404c843080ab015421141ab967206aa08cc6bb07361a0408c810a837302840dc42098fea01843c1926884070bec5bf8c7f0436005c6418bb11232317a096c2c5025907ee29d854b0b7e273a0fcc4e9073e021a0f2c8c709ca18e20eecb7513f624e20ecc58703f507466408315185d07262fb8e1c83830ff461d41b3836608a209bc137020d01961ac8a2f0586510412c902f0dbe01920dfc07b0cbe132c27040eb818a03ac49a41b591fa27b20c6c523001501d603a8f4e809310cc024406d886601b20b1c163031906c646e8558835f0a84392419d8e4e11e20cbc2c30895060e02e854882f70b0c182416d8d5a17320afc017001218040af92df0c0605fc07184de82bf005c049825e82b3261c70e413f87be43fc0f488cb108d04ee1a882150baa1b6c38b935e821f077408340c38696172204bc6710c610076610845c801f421c256879320b60ec41d9853d001e3164173833d003a1d5c8938c22803b0b9c62c892311da122459a801d1642308c8a08b72811f25a4391403f833a3b1a00dc03f2336006c9ca8f9d011e08247cc408f81fa002a03ec017032d01be061899a80c3032c10e874b0f8a05f43f68599219a0a64132405988b640ac005405188ba002a027c3e31eb10126413885e808710cc291948914a901062e5897a807b0a840608851020500ee50882e6807319f410b402f8e8e1d0c5b6402d8e7a174c0da40298ade05ea00cc5f7019641048f482a8801700b424e8019007200440248fbb00de002c7ec84ab035e123a005c019007201247dd8029001601bc0088ea91f8a01447a3802d093a2cfc0ba8b69005e0ffc3a485bf223600c44124029805a006401c849d098e4ca427b91110a8a4e8490480610c6e1a7a00cc00b1d5200b424e8f191f3e006424684c71f8a01440bc8f47005223dc7dd4029801609a412f858b1e8e00b424e8f191f3e006424684c71f8a3aa49a380290fba06c201cc00b04d100be7a38fbb081620fc321402d805e00b47ec84b7096600ec78c402d805e00b47a38039096a1f1c78c4039805e124c536402d8f6a200c32e802f007200f401684b11e3100f6256802e807300bc249800b1d523f5477c84ad1f7500be7e9800b1d5200e47ec863d1e8e00bc2b4803d1e32045c24c8e8b007a3c647a380390f8e3f6201ec00b1d523d1c01e8fd5263600f47ea80391fb23f4c0058ea90f6a200c82d8e3d1f7500f67e980391fb201247dd8495009229b201ccf9f1fa63d1c01e8f19007201247dd82d91f2a34643d687d10f420bac0df8f6c807300e425f8fba807b002c7a3812f212604ea005c00b209e002c8d98fd91e8e15a401e8f191f3e010c7ea87a50d5a1ecc4358363277e3f4a005c03d1e323eec0058038807b00f402081d724b60702020c03d0082007c0278fd908263eec1638fd3092a29b2027c3db00723eea01ec189008201f42588058807301bc1d18039007a075c01e8269074600e40c484b108520de201ec269074600e40c482611faa3d1c01e8f9f08160ffc02785bf03f2023c1638fd314da12544878fd8811f12c47a381d9001a20ec0d78fdd133901be30a8f46807300e478c404fa382133432a823b00ba01040c48d6901ae02cc07080970a8e10aa01dcfbb00763f4a016cfd9001600b201dc1c91e8d00b67dd8fd3092e045c75485c11f3d002e00585a70059002e01d800b1f763f642b38fd3092e007c00884871e8e501409f88ad035a) (ReplayFast.packedGroup 6 0x16549d08f77002200143018373101e00748968f5d03f234b4286800d1a110076301801702d22ce462a84d9010e00342864005833e01f48e084cd09823ddc1cf8011002e01746b4862b000a177c48d803503ce00743048b39013e0a941d78f0912c63d3a01ac037003b180c0cf862b009a01f48e084cd0bbe005c002841f08663ddc2ca93a100ba35a4025860905c60b9c05881d306ce00747ae827f0b3600d201bc19f00fa4704266862b0bbe180c20f85952742005c02e8d6900961824173803703a6284201bc04b0c06067c315807d2382133400b805d1ad2165400480370bbe18242ab801106ee3ddc002891b05be184c00e84e9092624344c190f3122214b41f3407d80220982026c239099a085a01bc62b006d012e00b80090bca012c301804d04be019c700861e809b012c3018017001201740ce855280971d4432a825f00ba1bd430d403d89b230a201ac613126624bc0688a448067000477b8c23005b449c62c40158002002a009c60f04550006009803d0866005c0168001122a2c7a000c015005a00d401e807b00262ae400080a7086600cc63e89e3185a2c9c026807d0096088203ec07b1586035435f82b9137e2f52019c015005a00d401e807b00262ae400080a708664f5c6f088490fb600cc11080d50d7e0ae412582f8806710cc03e4015805a00d4009803d0866005c019801500fe25749278c4d17f62c7485181c0806700b401a803d00f6004c55c830114d21afc01988b880ff000401a807b06b628c4274402d805a00d601a800080fb246439b404b8bee38dc39b4015802e0054624403392324eca016c013086601ec5898f22802b01ec00b8cb9062a2b5a009d039000300f400b807d045a4de455a8d930e720cf4009802d16f62b9402590db16b210cc87f884710f61e5c42287df109a085400a80e506da0afc3f485c70d8e06440f68aff013a020487b8033022a040c05680c50eea034c3de87d104de350c17a8000809701ec1018a92805b004c03e8ab5067a08b46c982fb007a01ec016804b010a29ec57b821b00fd021601e822d05f6364c02593790e7202145d085f71112303a042c21500fe0ff45da407f8bee005421986110b3209a2025c017167a2eec60f8233193500b6219807b002e00b403f8a7700962aaa03fc433002e086c03f8b110d8e4724590407f802a10cc00b804b00fe02ac2ec85ed27722774097853e8097012c15f407f802e3032025d0ff108e1e5c8cf828d0fd100b6219807b027627c410d802d0e2e52a4590402d8866086c36d4013802e01f400a822d1b260bec0098b7918fe012c60c85d513ba17b4016404b80fa08b455682fb1b2600540098ab516f231fc00b807f1ee217b4136804b1f4901fe5d58015086601ec00b91bb04da2b5c65c8ea3062605e42738beb271e3c2a016c03d0866005c57a80151d5a3dfc01e807b005a2aa4519853e805b01ec00b826d176e2a6c5d9820f02f200b203ec03d00fd012e2ea8bb6807b01f40188015220a26c40259451010a02d405b80f7002e2dec03d803103ae1a440ab816f10de2a5c01e837d0ba62a3a01ec07b150200c44d881ad007a02545418a8b14fe3f0478f8693219602f204ac0150a7d012e112801500960d1c1ac86ab1df5012e882807b00fa00c42198017016e02d404d80950096441403e801501ce030429f40e7807a3f0404d823d016a02dc07b807b006208940d689f320160fe40b780e703ae3c7a073c0bd0926125c33c8fda817b04e43c587b31a323d32025d10500fa012c04dc09b03b63eca04dc0310866005c1bf404b816a02dc03d80310866005c025809588fa0df4460835f061e0d3419f82d1152a175c5f7404b816a02dc07b807b00620054756833d053e06b40eb86911e3e14fc0b7886f13e64c7c6ce85090ffa124c02583d480fb10cc00b807d006244147d2847d1bc223049b34085844a00543c3407f80f62ae421980170ed60e7432589c916362c7c86d8159185900d600a803504ce029c240867d002a51441054035814e19f411d80350416120201ac03d002a039403f849309ae470401a407f80f60e92026c87510ee21343fb93d7237230b201ed087007900be3a5802f16dd00f600a8268804315c40e24015807a007c01089c1017a248c07c801511da0adc3a7810a804302f401e801f12464c64577801500e601dc07c810100f600842c9804d06ce0cec0f284d70a21013603b801f007a4c6457780730042164c19e80170bda02f435480fd086606b40268153262e048c103891b00fe2dec39180851fc23f6c78f8e9b06c5021608685d3249e2dc203fc015002e17b407e8efa809b040407e8073007a007c03b931915de00842c9865f13da03e400a807b09c2176c56d83ed0a11008605e801f007a23b498c801501fa03e408081af10a201340cd8021013627b416f81ee809b007c01e9319020203e405e81af10a201fc07e8015002e17b4190892312ae2bbc07281950a223ecc76c8ca3092604647d4403d802e00f42f6804d002a02f407e8433003e01ec7d28efb030a2dec54881bb16a22dbc9308219168a27645ca403d802a03f403d803d01ce3bea01ec015146a4af4018804d086601ec00b8b7b010a24c401e8b411626302c0e6404d802a03f449089ed146e025495e80fd08662ba4092804d082e173c03d80f31e0a0444553404d8b9e)) (q (ReplayFast.packedGroup 6 0x5ec13081d905aa444c5fa4047808600f40228b1304d2097c23f81bd0042071c24280470252030477d4047962607dc0e5811f1216018c05d4045830e010c01e807b0296053400480c1031209a412f8599037a071c12b81291df601145a08b7b16c61024605803b02f9011640e82c315aa069c195403f807e010e0048251007a1afc9388058807f0f0400488b9174600ec927807b1496059419e803f0296445c1b4806901d500fe5d18af106962d0201ec009000a00f401f80450086012c0268ba3007600140268ba3043e059400b9203249e212c02385f100d203c407680c5023a14745a0404d8022498c8ac404b808600fc00480a91755010e02283c1001200fc0b280170196010c01a804b043a2414026806900f241042f8884b0fe60e0c19e805304460ab40414053a4062c9a026c0450782010c01a80cb002e00f401f800902ca012c4829117164e011c927404b878230b410f852b109617c407880ef00d2445c4a64043800a010c219814e8087011406583c1001200fc0b2804b185a087c295884b0be203c40778069222e010a025c045001200fc01e8697008e01a442085f11096480c5bc404782ca445c3dd876b27ba302a022c0170012294452d803b148a493c151834d0696293c53084ed147d00fe0238c31002e29449d98009008a22e401f8a68808f4ecc00480451172005c01d8a5f078229a4023811a808b00449ef403d807a4ecc01e8a690782002456988b9002e011452f803b023600f400b804514be011e0528b12808b005c5288c3100122b4c01e88b914d24ecc01fc1e116c500f60048011000a0f0401f94d7002e29445698ba3019630b430989db007a0a5c021cb15002e29440518c22807f004400286330076002430989db007a004400284550076005c3b5924f008d00f6803825902e21a94842911700f20da400581a1025606d201dc01d00f600d4291401d94d210cc01d8315007a0074531403d802e4a8201dc1f5086600741e6403588660076002814e80130c0403d88430012007401a87a30866111c21e8b3b15a20014008875121e900d600e8009006a00c45674035860201ec4218009078200d200ec01d166d00d602283e4803b0c04004807b10861e8c50083e5069a0e62004c30100f6210c004801d174600ec59b803d185e18143d1803f162a052c111803502c60314066811d0282461c612816101ba02441ec819e807f30bc00280110c6610cc09f8b62807b0c0403d884300762cdc01e8b15185a111c09d8b62807b184c01d801d174630c45e2868f060201ec4218009185a052c1118035043e111c0b180c503d603340a08c25039e30a201dc01d17460c0403d8843006e30bc01d8c2d0296088c1b280830a0e02742338069164900ee00e8ba3060201ec4218a01007610cc2228089185d00ee180807b1402091c58a8c2d178a30c44d789b3060201ec42187e70e8a4fec0908297109207a406380c920b220dc852831b0266045c5a9813d007900de002801122b900d6180807b006a210a00ec30100f6210c065801d185a00c401ac21f166e280494980a516c5007601a8c2f00220c0403d8843019630c401b875107ca00741e087a3052e001421990f50ec500de6168b15166e0c0403d884301964a5450040358bee00d46168037006230ac180807b1086087c6188bc50d1e0dac2088b36806f0c0403d8843043e17dc2828b3728da280201ac30100f6210c00685f718621d0c06583e50afa280200ec94d01420c42006c211043a2c52002c00d0866001400b8009020a010c30181fb256610bc18680df003a2e1456f8a1f048a00d401b8017001200140068433020a07ec00e8b8500862b7c1228603085e036c18693470296140c88d81aa806f005c0048005001a10cc08281fb003a287c5c2804315be0914301842f01be036c9599347017e253c01b803b04b61da4006843306e6168a01dc00d0866005c004861304be35a41b983d912361dac9e8803e806f00745c28017001a0014021800915be0914219810503f6287c301842f01be0c34959803584c2096c2219406803b00342198005020a180c00b8043061a1d4401b805302bd00360028017001200d4301800b0c5218ac00685e50bc6180401d80e3003a137c34e817f02ce196c30689ab0daa036488f83f105c100ee005800d0c52005c004860101c613a2006c035001618ac3148603000a0034835843101be00ec56f804b0e4e098412d84891379012e0028035001a180c218820500162b7c01d8629002e00241bb93ac807700d43018005001a10c406d80df002e00243b486ed00f200ec457800b20d618a456f94c4807700d43018005001a10c406d80170012037c3b486ed07b201e4005820503fe41ac3148adf298a27dc162812d09be1284232400d806a180c005862b0b7e17bc2b980170302024c1fb86290116002420d826100b600ec27c82391126012c56f8b85001a08bc59a403b80f2025a006c41b0c06003401d404b801616fc3148017268e17bc2b981810116024c03889a8806f00149598017001207ec30185e50daa261402f403593da002a00ec0b912750016002865504be001402588e6800b005c0048331002e067c015801100fa0014407860306e647042ca839f00ba35a4025800905ce007403c818b09b2164c02a920e803b012c0cf801700ba35a403e839f2382) (q (ReplayFast.packedGroup 6 0x2ad419e81db00490046008803388ba0632017c02f00021172017cc5b0a0e2ca463d84af031a002c0178c2f218a2eb491a8b7b06ae08cc602402f80f60dec8938be9067a0d049d58c05036651d2015c02b18f6392c0728050805729740178c2f00561404641402fa57a08b4005800106ea2dea015ca5d00f62b1428182190e821b941bd8aeb07061fd44268b290ea631ea013c0011331009663d8b290ff2320a00fc01500f6005c1218ac0803719f40d9899a8023000485f800b8002002c00d8011003e005c42f80490fd62cc200dc011003e005c34c89610036009400a814712d1009600d829f003e004434c80010016217c11a8b310b3e515c01283188037005c00f80110d32258403b80010036002c98c885f1662515c84c401b8036424c000840a804b0e6c257871a80370cf4008869915de01cc03b801f0002003c0198f37003608f4485809925f64b4c2ee802701aa0cb415982b109ae120c0b581a5082a01bc288401b80222bbc77d8017011d0046017802b004a000400580311f323cf400d866f0022190a00dc01b1e7900be01592bd000500ae00a802b00921c84000885f294a009400f807300ee035c207807b26324de40018f9909ce3e6c7d1855d098215fc1df875d0ff60eac76b844d233500ae0398077002a217c06b801f000201ec98c802f0a8e00fc116802b086e47044dd8182807f000c3b584e71f2e4fd41b3402f80ee005442f80d7003e0004017822d00562ad49bc87210b3e515c13091c100820382017c077002a217c03d800309ce1a2406b801f00020984008930901c203ec216860f028602342e5897b08a100ae116806c804b01a4012822d003e000403d800b26f24c64039872109ce217c03680d70b3e113488e4025803e005403d8017000600949a880fb1f4a3e8c79e82612632185c1258b7b19022b14617864105220c7c046833317ae03d48428c70804b000c00f8015002e3ddc01289ad16f5009600180118a6e02cc3dc400d803200440068c210079004600b802b000a1ee2006c011001a00a400b80112802013c0124029802e00440028a6a804b001401e8abc803b0cf40ca83c328e60e145a84019802200360028aa0801300142f6400780f631ec291924f06962dea001c043007a0024012807b02ca207400e800316822dec5228b63005e02e401d8007067a0b9c16e802905860b14130826916660f6412b80790505001e10e80cb04120e0a001c02500f6010c01e8007035a000c6188ba3185e29443a185f7019600342be8c228007001c0018009004a059400e807b008600f401d948f017200645cf8aa3149d0066a47821306960e0c3f9887105860b74171835b005209a40348ff114ba292c8448a60800f000c004802502ca007403d8007008600f401f80190076523c0228b29147e2c24161817b05ba092c1ad8d650baa2cb2022c01900625104601824d249d00660f88b1480070094021803d062e011c022803f003230c46178b15000600c461940198086009403d8317008e00fc136803b249e00ec01e8a5b18f6018410e8069003100fe01f8baa808b01ec01e8045175a2e8c52580c31755011603d803d008a30bc52e803b291e2a8a022c07b008a294461e8445184501162fb826d0076084c905817d0fda1664866826104960a9a012c043001222e4589804b0bee009402288a90062013402380530076493c534405385d22ac458a820f17e609b40c88053057a39b43f187e5106e1f2c153921f04960cdc8038bbf1851014e136908502aa30a40ae8053184a01540658a510002029c41391c107a61644183405586e20802029c371019e312c3e580fe809b0114454800905862c8c0fe801d070101160258043162600943a188b90bee0dc400380090dca000c2ea804515622fcc9fa82c3288230a458a876b0d1a05740268c2b0d8a45d4057404d962600943468a7113ca117c13584c3106a1f0414d93b2808b012c2ea8043004a22e4001800900760c541a691d5154a510453940259172012c2fb8c31158e00ec10c80250dc622a2012cc310076012c45c803116560d2c8ea85d72765001e02180090e4e1b0c394800711722c4c01293f505861b5c0cb8309060e22a4102824b009617540228c31158e00ec10c834d0391012e01e949e808b1cec2ea804500760d3430e81e3039101162fb837118521a343358109184a10cc217402591720dc458986c3007a0024025804700aa074418a85f70e862fcc136800311521b5461591d10fca1f843e580af0c7e1a3412590071851001e3938043007a002403d8165239a18bc125800716822dec5228b630bee00ec0bb80690089001e0218727001218bc238803d23b6001c33f82d717e9001e01e80430d861c9c004862f00aa059400e8471008e01348ed82c5239a40840ba87290e3a0b9c0298efb00ea1ab43df825d00421bb45718ba70606009424d8c130daa001c11b8f4880ab30c46408baf03be301a029c72705ce1ca40e1404d8e4e1ca47898f091e160a1c0e18f1e80972ac456281df1549011e6058031049901165b1911716661a5a00ec043007a00240228b13003a09a423f848505aa25c200ec04700020114589801f009602cc060800b25ae051c00e82db18621ab4819404b803e000400580c1003a0cbc58b8c3105b605b2023c0451626002402392811eba095c72a815500ae) (ReplayFast.packedGroup 5 0x28033002a0004005810501ae3d5c003807b0006002455c8017002a306c4b48105001611042eb874b13c62c9c1c180ab0fea1fb43f7879d219a1f044e3826b230a2eac2fb94db0b32099412582ab03d206da001c00300120cf40064009802a002c000822d257a0024a269257021e17cc5ba4003801e002c000807b156a000c112803100222afc004810f151d0046007807b00062ad414f800b000200440b980b7016a0b44462886f003e1cb435c882711ae019c4b34011844a002c0008151028a008a001c011156a003c009801b0005004e0078ab5053e000c33e80390e9e16b42d381b30bfd00460088ab50019004655a8015002e077455a8195001e000403d801100320074396859f127e004c161890b0669006655a81950016000439486df0dc204da008c00f00222ad40ca829f00f60064393871d0dbe224436080e90d062a7200cc00b003216b41344019956a06540108001001e004400c859f00160ce400082f28043002c000854b1c220b2c0f990c32659006614f80010e521084303860f27124cb416583ce80232ad40ca829f000201ec0088827047e1cb43948657003a4e240134011956a005400b820c801f0044007800b04d2097c01080119f32185479e400d802a005c0168c1a800f001c002c035003200141bd803d1e4600340cf4005802200a45b18c33003200f40028c230bb23e92008d03916c600dc5d18019002e29446168c2303c230c2003c02b000e00bc01d8025002231ec562802f007e2ca4635873f2876458c1a4815b0a9d00fe9b78006805f3fdc012cc7b00560094594802f185e45045bd402f98f600ac003802f0077320c1b08388805f001c3ab8ac5002231ac0128b29026a086c0ea88470f2e07b4602835321c229745bd835103710096003936f0062320c00389db185e4eac893834300ca3012003c02f004a2ca401d8007185d00ee01d8025165232040088c6b18f600fc562813506262f5c0898c05032244ec1a28b7a807f00446358c81004a2ca463d838b19061994328806b180900ee008803b19060e2c274403b990200446358665004a2ca463d8215260e19449d1868b09d230143178bd6804b3204017803b004a2ddc7fb4025802231ac63d807b14ba0cf438a80248077010464190e7185e00ec58f833d007d01060088c6b190200bc63d807b14ba00fc19e88f9224e1b1c6178355180900fe0178b77000500be00884e8805701ec01940258062320a008c02f190600446178a65069a2dea008c033002a00040158c75096200440c7819303322ca46028355044e04c4082939f0e42167a008c033005e00440058001020e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30550 : (runProg 6 (evenMask 217) (s30550,get4 s30550 0) p30550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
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
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h82 h84 h86 h88 h90 h92 h100 h102 h108 h110 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30550 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,Z7733,(R u1 Z3 1)⟩,⟨(R u79 Z749 79),Z4638,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1930,(R (R Z5667 u36 36) u100 100),Z1930,Z1930⟩,⟨(R u127 Z2837 127),(R (R Z6396 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3854,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1075,(R Z4940 u86 86),Z1075,Z1075⟩,⟨Z2121,(R (R Z5786 u36 36) u100 100),Z2121,Z2121⟩,⟨(R u90 Z3006 90),Z6643,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z397,(R (R Z4150 u36 36) u100 100),Z397,Z397⟩,⟨Z1383,Z5122,Z1383,Z1383⟩,⟨(R u110 Z2380 110),Z6023,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3218,Z7014,Z3218,Z3218⟩⟩,⟨⟨(R Z590 u44 44),Z4452,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1629,(R (R Z5382 u86 86) u102 102),Z1629,Z1629⟩,⟨(R u49 Z2598 49),(R Z6195 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3395,(R (R Z7410 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z768 15),Z4706,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2015,Z5707,Z2015,Z2015⟩,⟨Z2886,(R Z6467 u92 92),Z2886,Z2886⟩⟩,⟨⟨Z261,(R Z3911 u86 86),Z261,Z261⟩,⟨Z1142,Z4986,Z1142,Z1142⟩,⟨(R u108 Z2165 108),(R Z5832 u112 112),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3061 127),(R Z6756 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4188,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1468,(R (R (R Z5148 u36 36) u100 100) u102 102),Z1468,Z1468⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6063,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),(R (R Z7094 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4498 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5453,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z6238 u24 24) u88 88),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3460,(R (R (R Z7506 u24 24) u88 88) u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4786 u86 86),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2044,Z5730,Z2044,Z2044⟩,⟨(R u49 Z2926 49),Z6542,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4016 u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1260 u26 26),(R (R Z5013 u36 36) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2189,Z5879,Z2189,Z2189⟩,⟨(R Z3119 u92 92),(R Z6909 u82 82),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z486,(R Z4288 u86 86),Z486,Z486⟩,⟨Z1503,(R (R (R Z5317 u36 36) u86 86) u100 100),Z1503,Z1503⟩,⟨(R u113 Z2529 113),Z6107,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3268 63),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u110 Z704 110),Z4542,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R Z1787 u36 36),Z5596,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2733 113),Z6311,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3528,(R (R Z7529 u24 24) u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R u84 (R Z1018 u82 82) 84) u88 88) u92 92),(R (R Z4867 u36 36) u100 100),(R (R (R u84 (R Z1018 u82 82) 84) u88 88) u92 92),(R (R (R u84 (R Z1018 u82 82) 84) u88 88) u92 92)⟩,⟨Z2084,(R (R (R Z5764 u36 36) u100 100) u112 112),Z2084,Z2084⟩,⟨Z2968,Z6591,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z346 79),Z4078,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z5075 u86 86),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R Z5974 u24 24) u88 88),(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨(R u127 Z3166 127),(R (R Z6956 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4332 u36 36) u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1539 90),(R Z5361 u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2546 49),Z6147,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,(R Z7270 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4588 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1892,(R Z5622 u102 102),Z1892,Z1892⟩,⟨Z2779,(R (R Z6366 u24 24) u88 88),Z2779,Z2779⟩,⟨Z3591,(R (R Z7566 u24 24) u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,Z7747,(R u1 Z18 1)⟩,⟨(R u79 Z753 79),Z4654,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1937,(R (R Z5671 u36 36) u100 100),Z1937,Z1937⟩,⟨(R u127 Z2847 127),Z6416,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1084,(R Z4944 u86 86),Z1084,Z1084⟩,⟨Z2130,(R Z5794 u102 102),Z2130,Z2130⟩,⟨Z3012,Z6663,Z3012,Z3012⟩⟩,⟨⟨(R Z403 u88 88),Z4158,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1390 u92 92),(R (R Z5128 u36 36) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R u110 (R Z2395 u102 102) 110) u112 112),Z6031,(R (R u110 (R Z2395 u102 102) 110) u112 112),(R (R u110 (R Z2395 u102 102) 110) u112 112)⟩,⟨(R u110 Z3222 110),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u108 Z606 108),Z4462,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5387 u86 86) u102 102),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2623 113),(R Z6200 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3413,Z7434,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3691,Z35,Z35⟩,⟨(R u79 Z789 79),(R Z4716 u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2024,(R (R Z5711 u36 36) u100 100),Z2024,Z2024⟩,⟨Z2897,(R Z6492 u92 92),Z2897,Z2897⟩⟩,⟨⟨Z265,Z3978,Z265,Z265⟩,⟨(R Z1153 u24 24),(R Z4998 u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u110 Z2169 110),(R Z5839 u112 112),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3071,(R (R Z6799 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z450 65),(R Z4266 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1479,(R (R Z5154 u36 36) u100 100),Z1479,Z1479⟩,⟨(R Z2478 u46 46),Z6075,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u127 Z3254 127),(R Z7117 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4508,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1733 u36 36),(R (R (R Z5464 u36 36) u100 100) u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2684,Z6263,Z2684,Z2684⟩,⟨Z3465,(R (R Z7512 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z889 u26 26),(R Z4797 u86 86),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z2051 u36 36),(R Z5747 u112 112),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u113 Z2940 113),Z6547,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4032,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1267 90),(R (R Z5020 u36 36) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u108 Z2218 108),Z5931,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3136 63),Z6925,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z496,(R Z4296 u86 86),Z496,Z496⟩,⟨Z1510,(R Z5341 u86 86),Z1510,Z1510⟩,⟨(R u113 Z2533 113),(R (R Z6116 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3272 63),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z708,(R (R (R Z4554 u36 36) u100 100) u102 102),Z708,Z708⟩,⟨Z1808,Z5603,Z1808,Z1808⟩,⟨(R u113 Z2744 113),Z6343,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3539,(R (R Z7539 u24 24) u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z141,Z3817,Z141,Z141⟩,⟨(R (R (R u84 (R Z1022 u82 82) 84) u88 88) u92 92),(R Z4905 u86 86),(R (R (R u84 (R Z1022 u82 82) 84) u88 88) u92 92),(R (R (R u84 (R Z1022 u82 82) 84) u88 88) u92 92)⟩,⟨Z2096,(R (R (R Z5770 u36 36) u100 100) u112 112),Z2096,Z2096⟩,⟨(R Z2989 u26 26),Z6600,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4088 u102 102),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1341,(R Z5080 u86 86),Z1341,Z1341⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),Z5992,(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨Z3199,(R Z6974 u92 92),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z550 79),Z4348,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1553,(R Z5368 u86 86),Z1553,Z1553⟩,⟨(R u49 Z2550 49),Z6162,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3335,(R (R (R Z7308 u24 24) u88 88) u92 92),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z732 15),(R Z4604 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1897,Z5646,Z1897,Z1897⟩,⟨(R Z2801 u86 86),(R (R Z6371 u24 24) u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3596,(R Z7645 u92 92),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,Z7768,(R u65 Z22 65)⟩,⟨(R u15 Z760 15),Z4664,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1978,(R Z5694 u112 112),Z1978,Z1978⟩,⟨Z2855,Z6439,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z232 65),Z3876,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1094,(R Z4950 u86 86),Z1094,Z1094⟩,⟨Z2135,(R (R Z5807 u102 102) u112 112),Z2135,Z2135⟩,⟨(R u63 Z3036 63),Z6670,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4170,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1401,Z5135,Z1401,Z1401⟩,⟨(R (R u110 (R Z2400 u102 102) 110) u112 112),Z6043,(R (R u110 (R Z2400 u102 102) 110) u112 112),(R (R u110 (R Z2400 u102 102) 110) u112 112)⟩,⟨(R u63 Z3234 63),(R (R (R Z7083 u24 24) u88 88) u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4470,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1659,(R (R Z5408 u86 86) u112 112),Z1659,Z1659⟩,⟨(R u113 Z2634 113),(R Z6210 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3434,(R (R Z7490 u24 24) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3703,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z811,Z4728,Z811,Z811⟩,⟨Z2029,(R (R Z5715 u36 36) u100 100),Z2029,Z2029⟩,⟨(R Z2907 u88 88),Z6511,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z272,Z3992,Z272,Z272⟩,⟨Z1171,(R (R Z5002 u36 36) u100 100),Z1171,Z1171⟩,⟨(R u110 (R u108 Z2175 108) 110),(R Z5859 u112 112),(R u110 (R u108 Z2175 108) 110),(R u110 (R u108 Z2175 108) 110)⟩,⟨(R Z3096 u44 44),(R (R Z6887 u24 24) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z460,(R (R (R Z4274 u36 36) u86 86) u100 100),Z460,Z460⟩,⟨Z1491,Z5170,Z1491,Z1491⟩,⟨(R u49 Z2511 49),Z6091,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),Z7150,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z688,(R (R Z4514 u36 36) u100 100),Z688,Z688⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5472 u36 36) u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2694 u100 100),Z6287,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3491,(R (R Z7519 u24 24) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z948 84),(R (R Z4849 u36 36) u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2066,Z5752,Z2066,Z2066⟩,⟨(R u113 Z2952 113),Z6562,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4040,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1280,(R Z5028 u102 102),Z1280,Z1280⟩,⟨(R u108 Z2225 108),Z5955,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3151 127),(R Z6934 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4304 u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1520,(R Z5350 u86 86),Z1520,Z1520⟩,⟨(R u113 Z2537 113),Z6132,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3292 127),(R (R Z7230 u82 82) u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u110 Z712 110),(R (R Z4564 u36 36) u100 100),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R Z1814 u100 100),(R (R Z5609 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2756,(R (R Z6352 u24 24) u88 88),Z2756,Z2756⟩,⟨Z3553,(R (R Z7545 u24 24) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3829,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1048,Z4910,Z1048,Z1048⟩,⟨Z2107,(R (R Z5776 u36 36) u100 100),Z2107,Z2107⟩,⟨Z2994,Z6619,Z2994,Z2994⟩⟩,⟨⟨(R Z378 u24 24),Z4120,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1355,(R (R Z5092 u36 36) u100 100),Z1355,Z1355⟩,⟨(R Z2319 u46 46),Z5999,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3208,Z6984,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z557 79),Z4368,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5372 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2570 113),(R Z6172 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3357,(R (R (R Z7399 u24 24) u88 88) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z741 15),(R Z4616 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1918 u102 102),Z5652,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z6378 u24 24) u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3616,(R Z7660 u92 92),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3666,Z7807,(R u65 Z26 65)⟩,⟨(R u15 Z764 15),Z4692,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2006,(R Z5702 u112 112),Z2006,Z2006⟩,⟨Z2880,(R Z6455 u92 92),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z239 65),Z3882,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1098 u24 24),(R Z4957 u102 102),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2146,(R Z5814 u102 102),Z2146,Z2146⟩,⟨(R u127 Z3050 127),Z6706,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4180,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1452,Z5140,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6050,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3244 63),(R (R Z7088 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4480 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5415 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2647,(R Z6226 u82 82),Z2647,Z2647⟩,⟨Z3454,(R (R (R Z7502 u24 24) u88 88) u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4740,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2034,(R (R Z5721 u102 102) u112 112),Z2034,Z2034⟩,⟨(R Z2911 u88 88),Z6534,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R Z294 u86 86),Z4006,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1180 u88 88),Z5009,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u110 Z2179 110),(R Z5869 u112 112),(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨Z3108,Z6899,Z3108,Z3108⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4280 u86 86) u102 102),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1497,(R Z5188 u112 112),Z1497,Z1497⟩,⟨(R u113 Z2525 113),Z6098,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,(R Z7195 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R Z696 u46 46),Z4522,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R Z1763 u102 102),(R Z5504 u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2719 49),(R (R Z6295 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3498,(R (R Z7523 u24 24) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3773,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z952 84),(R (R Z4861 u36 36) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R (R (R Z5757 u36 36) u100 100) u102 102) u112 112),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u113 Z2958 113),Z6571,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4052,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1324 90),(R Z5052 u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 Z2272 108),(R Z5962 u82 82),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3162 127),(R (R Z6948 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4312 u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1532 90),(R (R Z5354 u86 86) u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2542 49),Z6139,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3299 127),(R Z7255 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u110 Z716 110),(R (R (R Z4576 u36 36) u100 100) u112 112),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1873,(R (R Z5615 u36 36) u100 100),Z1873,Z1873⟩,⟨Z2773,(R (R Z6359 u24 24) u88 88),Z2773,Z2773⟩,⟨Z3572,(R (R Z7551 u24 24) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3842,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1070 u86 86),Z4919,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2113,(R (R Z5782 u36 36) u100 100),Z2113,Z2113⟩,⟨Z3002,Z6626,Z3002,Z3002⟩⟩,⟨⟨Z386,Z4140,Z386,Z386⟩,⟨Z1366,Z5115,Z1366,Z1366⟩,⟨(R u110 Z2329 110),Z6007,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u110 Z3213 110),Z6994,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨Z579,(R (R Z4432 u36 36) u100 100),Z579,Z579⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R (R Z5378 u36 36) u86 86) u100 100) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2593 u82 82),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3378,(R (R Z7403 u24 24) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z745 79),Z4628,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1923,(R Z5659 u112 112),Z1923,Z1923⟩,⟨(R u63 Z2821 63),(R (R Z6391 u24 24) u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3620,Z7689,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,Z7741,(R u1 Z4 1)⟩,⟨(R u79 Z750 79),Z4640,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1931,(R (R (R Z5668 u36 36) u100 100) u112 112),Z1931,Z1931⟩,⟨(R u127 Z2840 127),(R (R Z6398 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3860,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1081,(R Z4941 u86 86),Z1081,Z1081⟩,⟨Z2122,(R (R Z5787 u36 36) u100 100),Z2122,Z2122⟩,⟨(R u90 Z3007 90),Z6647,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4152 u36 36) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1387,Z5124,Z1387,Z1387⟩,⟨(R u110 Z2381 110),Z6026,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u110 Z3219 110),Z7015,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4454 u112 112),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1630 u24 24),(R (R Z5384 u86 86) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2610 49),(R Z6196 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3397,(R Z7411 u92 92),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3686,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z785 79),Z4708,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2016,(R (R (R Z5708 u36 36) u100 100) u102 102),Z2016,Z2016⟩,⟨Z2888,(R Z6472 u92 92),Z2888,Z2888⟩⟩,⟨⟨Z262,Z3922,Z262,Z262⟩,⟨Z1148,Z4991,Z1148,Z1148⟩,⟨(R u108 Z2166 108),(R Z5833 u112 112),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3062 127),(R (R Z6779 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4256 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1470,(R (R Z5149 u36 36) u100 100),Z1470,Z1470⟩,⟨(R (R Z2475 u44 44) u46 46),Z6067,(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨(R u127 Z3251 127),(R Z7108 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4500 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1712,(R (R Z5454 u36 36) u100 100),Z1712,Z1712⟩,⟨Z2678,(R Z6248 u92 92),Z2678,Z2678⟩,⟨Z3462,(R (R (R Z7509 u24 24) u88 88) u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z886 u20 20) u26 26),(R Z4788 u86 86),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2045,(R Z5734 u112 112),Z2045,Z2045⟩,⟨(R u49 Z2927 49),Z6543,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4018,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u90 Z1262 90),(R (R (R Z5017 u36 36) u100 100) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2212 u44 44),Z5883,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3124,(R Z6915 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u90 Z488 90),(R Z4290 u86 86),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1504,(R (R Z5318 u86 86) u102 102),Z1504,Z1504⟩,⟨(R u113 Z2530 113),Z6108,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z705,Z4546,Z705,Z705⟩,⟨(R Z1788 u36 36),Z5597,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2738 113),Z6319,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3531,(R (R Z7530 u24 24) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u88 88),(R Z4874 u102 102),(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R u84 (R Z1019 u82 82) 84) u88 88)⟩,⟨Z2086,(R (R Z5765 u36 36) u100 100),Z2086,Z2086⟩,⟨Z2976,Z6595,Z2976,Z2976⟩⟩,⟨⟨Z349,Z4080,Z349,Z349⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z5077 u86 86),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R (R u108 Z2291 108) u112 112),(R (R Z5975 u24 24) u88 88),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨Z3175,(R (R Z6957 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z543 79),(R Z4336 u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1542,(R (R (R Z5363 u36 36) u86 86) u100 100),Z1542,Z1542⟩,⟨(R u49 Z2547 49),Z6148,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3323,(R Z7292 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z728 15),(R Z4592 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1893,(R Z5623 u102 102),Z1893,Z1893⟩,⟨Z2781,(R (R Z6367 u24 24) u88 88),Z2781,Z2781⟩,⟨Z3593,Z7605,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,Z7752,(R u65 Z19 65)⟩,⟨(R u79 Z754 79),Z4656,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1940,(R (R Z5676 u102 102) u112 112),Z1940,Z1940⟩,⟨(R u127 Z2849 127),Z6423,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3873,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1085,(R Z4946 u86 86),Z1085,Z1085⟩,⟨Z2131,(R Z5796 u102 102),Z2131,Z2131⟩,⟨Z3018,Z6666,Z3018,Z3018⟩⟩,⟨⟨(R Z404 u88 88),Z4160,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1392 u92 92),(R Z5129 u102 102),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R u110 (R Z2396 u102 102) 110) u112 112),Z6032,(R (R u110 (R Z2396 u102 102) 110) u112 112),(R (R u110 (R Z2396 u102 102) 110) u112 112)⟩,⟨(R u110 Z3223 110),(R (R Z7068 u24 24) u88 88),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u108 Z609 108),Z4464,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1655 u92 92),(R (R Z5388 u86 86) u102 102),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2624 113),(R Z6202 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3417,Z7438,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3697,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z790 79),(R Z4718 u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2025,(R (R Z5712 u36 36) u100 100),Z2025,Z2025⟩,⟨Z2899,Z6494,Z2899,Z2899⟩⟩,⟨⟨Z267,Z3980,Z267,Z267⟩,⟨(R Z1154 u24 24),Z4999,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2172,(R Z5843 u112 112),Z2172,Z2172⟩,⟨Z3080,(R (R Z6803 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z452 65),(R Z4268 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1480,(R (R Z5155 u36 36) u100 100),Z1480,Z1480⟩,⟨(R Z2479 u44 44),Z6078,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3256 127),Z7129,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4510,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1735 u36 36),(R (R (R Z5469 u36 36) u100 100) u112 112),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u84 Z2686 84),Z6267,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3467,(R (R Z7513 u24 24) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3761,Z88,Z88⟩,⟨Z917,(R (R Z4803 u36 36) u100 100),Z917,Z917⟩,⟨(R Z2052 u36 36),(R Z5748 u112 112),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u113 Z2943 113),Z6548,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4034 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1268 90),(R (R Z5025 u102 102) u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 Z2219 108),Z5947,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3137 63),Z6930,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z4298 u86 86) u112 112),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1514,(R (R (R Z5342 u36 36) u86 86) u100 100),Z1514,Z1514⟩,⟨(R u113 Z2534 113),(R Z6124 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z709,(R (R (R Z4556 u36 36) u100 100) u102 102),Z709,Z709⟩,⟨Z1809,Z5605,Z1809,Z1809⟩,⟨(R u113 Z2745 113),Z6344,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3540,(R (R Z7540 u24 24) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3823,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1023,Z4906,Z1023,Z1023⟩,⟨Z2099,(R (R Z5771 u36 36) u100 100),Z2099,Z2099⟩,⟨(R Z2990 u26 26),Z6603,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z375,(R Z4108 u112 112),Z375,Z375⟩,⟨Z1343,(R (R Z5084 u86 86) u112 112),Z1343,Z1343⟩,⟨Z2295,Z5994,Z2295,Z2295⟩,⟨(R Z3200 u46 46),(R Z6975 u92 92),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u79 Z551 79),Z4352,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5369 u86 86) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2551 49),Z6163,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3341,(R (R Z7309 u24 24) u88 88),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4606 u102 102) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1911,(R Z5647 u112 112),Z1911,Z1911⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z6372 u24 24) u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3613,(R Z7646 u92 92),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,Z7797,(R u65 Z23 65)⟩,⟨(R u15 Z761 15),Z4676,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2001,(R Z5698 u112 112),Z2001,Z2001⟩,⟨Z2859,Z6443,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z233 65),Z3879,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,(R Z4951 u86 86),Z1095,Z1095⟩,⟨Z2136,(R (R Z5811 u102 102) u112 112),Z2136,Z2136⟩,⟨(R u63 Z3037 63),Z6672,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4172,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1404,Z5136,Z1404,Z1404⟩,⟨Z2401,(R (R Z6046 u24 24) u88 88),Z2401,Z2401⟩,⟨(R u63 Z3235 63),(R (R Z7084 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4474 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5412 u86 86) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6211 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3437,(R (R Z7493 u24 24) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3706,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4730,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2030,(R (R Z5716 u36 36) u100 100),Z2030,Z2030⟩,⟨(R Z2908 u88 88),Z6522,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z273,Z4000,Z273,Z273⟩,⟨(R Z1176 u88 88),(R Z5003 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2176 108),(R Z5863 u112 112),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3099,(R Z6889 u92 92),Z3099,Z3099⟩⟩,⟨⟨Z466,(R (R (R Z4275 u36 36) u86 86) u100 100),Z466,Z466⟩,⟨Z1494,(R Z5183 u112 112),Z1494,Z1494⟩,⟨(R u49 Z2515 49),Z6094,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3260 127),Z7151,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z693 u46 46),(R (R Z4515 u36 36) u100 100),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5477 u102 102) u112 112),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2700,Z6288,Z2700,Z2700⟩,⟨Z3493,(R (R Z7520 u24 24) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3765,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z949 84),(R Z4855 u112 112),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z5753 u36 36) u100 100) u102 102),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2953 113),Z6563,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4044,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1287,(R Z5047 u112 112),Z1287,Z1287⟩,⟨Z2229,Z5958,Z2229,Z2229⟩,⟨(R u127 Z3152 127),Z6935,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4306 u86 86),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1527 90),(R Z5351 u86 86),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2538 113),Z6134,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3294 127),(R Z7246 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u110 Z713 110),(R (R Z4568 u36 36) u100 100),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R Z1815 u100 100),(R (R Z5610 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2767,(R (R (R Z6354 u24 24) u88 88) u92 92),Z2767,Z2767⟩,⟨Z3559,(R (R Z7546 u24 24) u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3830,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1063,(R (R Z4911 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2108,(R (R (R Z5779 u36 36) u100 100) u112 112),Z2108,Z2108⟩,⟨(R u90 Z2995 90),Z6622,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4126 u86 86),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1356,(R Z5093 u102 102),Z1356,Z1356⟩,⟨(R u110 Z2326 110),Z6002,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u110 Z3209 110),Z6989,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨Z562,Z4424,Z562,Z562⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R (R Z5373 u36 36) u86 86) u100 100) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2572 113),(R Z6174 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3359,(R (R Z7400 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z742 79),(R Z4618 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1919 u102 102),(R (R Z5653 u36 36) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2806,(R (R Z6379 u24 24) u88 88),Z2806,Z2806⟩,⟨Z3617,(R Z7665 u92 92),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3670,Z7817,(R u65 Z27 65)⟩,⟨(R u15 Z765 15),(R Z4694 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2007,(R Z5703 u112 112),Z2007,Z2007⟩,⟨(R Z2881 u24 24),(R Z6456 u92 92),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z244,Z3885,Z244,Z244⟩,⟨(R Z1100 u24 24),(R Z4962 u112 112),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2156,(R Z5815 u102 102),Z2156,Z2156⟩,⟨(R u127 Z3051 127),Z6710,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4182,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1456,(R Z5144 u112 112),Z1456,Z1456⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6054 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),(R (R Z7089 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4482,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5417 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2658,(R Z6227 u82 82),Z2658,Z2658⟩,⟨Z3455,(R (R (R Z7503 u24 24) u88 88) u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4741 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2038,(R Z5722 u102 102),Z2038,Z2038⟩,⟨Z2912,Z6535,Z2912,Z2912⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4010 u36 36) u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1181,Z5010,Z1181,Z1181⟩,⟨(R u110 Z2180 110),(R Z5870 u112 112),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u108 Z3109 108),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4282 u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1499,Z5190,Z1499,Z1499⟩,⟨(R u113 Z2526 113),Z6100,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z697 u46 46),Z4526,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1765,Z5507,Z1765,Z1765⟩,⟨(R u113 Z2727 113),(R (R Z6296 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3505,(R (R Z7524 u24 24) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z969,(R (R (R Z4864 u36 36) u100 100) u112 112),Z969,Z969⟩,⟨(R (R Z2081 u100 100) u112 112),(R (R (R Z5758 u36 36) u100 100) u102 102),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z2961,Z6578,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z341 79),(R Z4058 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1333 90),Z5054,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u108 Z2278 108),(R Z5963 u82 82),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3163 127),(R (R Z6949 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4320,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1533 90),(R Z5355 u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2543 49),Z6143,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,(R Z7256 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u110 Z717 110),(R (R Z4578 u36 36) u100 100),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1879,(R (R Z5616 u36 36) u100 100),Z1879,Z1879⟩,⟨Z2776,(R (R Z6362 u24 24) u88 88),Z2776,Z2776⟩,⟨Z3575,(R (R Z7555 u24 24) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3847,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1071 u86 86),Z4920,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2115,(R (R (R Z5783 u36 36) u100 100) u112 112),Z2115,Z2115⟩,⟨Z3003,Z6628,Z3003,Z3003⟩⟩,⟨⟨Z390,Z4142,Z390,Z390⟩,⟨Z1367,Z5116,Z1367,Z1367⟩,⟨(R u110 Z2330 110),Z6008,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3214,Z6999,Z3214,Z3214⟩⟩,⟨⟨Z582,(R Z4436 u102 102),Z582,Z582⟩,⟨Z1606,(R (R (R Z5379 u36 36) u86 86) u100 100),Z1606,Z1606⟩,⟨Z2594,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2594,Z2594⟩,⟨Z3380,(R (R Z7404 u24 24) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z746 79),Z4632,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1925,Z5660,Z1925,Z1925⟩,⟨(R u63 Z2824 63),(R (R Z6392 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3632,Z7695,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,Z7742,(R u1 Z5 1)⟩,⟨(R u79 Z751 79),Z4646,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1934,(R (R Z5669 u36 36) u100 100),Z1934,Z1934⟩,⟨(R u127 Z2841 127),(R (R Z6399 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3861,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1082,(R (R (R Z4942 u36 36) u86 86) u100 100),Z1082,Z1082⟩,⟨Z2125,(R (R Z5788 u36 36) u100 100),Z2125,Z2125⟩,⟨(R u90 Z3009 90),Z6652,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z401,(R Z4154 u102 102),Z401,Z401⟩,⟨(R Z1388 u92 92),Z5125,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u110 Z2384 110),Z6028,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u110 Z3220 110),Z7020,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4456 u112 112),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1631 u24 24),(R (R Z5385 u86 86) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2621 113),(R Z6198 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3399,(R Z7424 u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z786 79),(R Z4710 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2019,(R (R Z5709 u36 36) u100 100),Z2019,Z2019⟩,⟨Z2891,(R Z6483 u92 92),Z2891,Z2891⟩⟩,⟨⟨Z263,Z3971,Z263,Z263⟩,⟨(R Z1150 u24 24),(R (R Z4992 u36 36) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u110 Z2167 110),(R Z5834 u112 112),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u127 Z3063 127),(R (R Z6795 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4262 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1471,(R (R Z5152 u36 36) u100 100),Z1471,Z1471⟩,⟨(R (R Z2476 u44 44) u46 46),Z6070,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨(R u127 Z3252 127),(R Z7112 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4502,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1729,(R Z5455 u102 102),Z1729,Z1729⟩,⟨(R u84 Z2680 84),Z6255,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3463,(R (R (R Z7510 u24 24) u88 88) u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z887 u20 20),(R (R (R Z4789 u36 36) u86 86) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2046,(R Z5743 u112 112),Z2046,Z2046⟩,⟨(R u49 Z2930 49),Z6544,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z300,Z4020,Z300,Z300⟩,⟨(R u90 Z1264 90),(R (R Z5018 u36 36) u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2214 u44 44),(R Z5887 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3127 63),Z6917,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4292 u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1508,(R Z5325 u86 86),Z1508,Z1508⟩,⟨(R u113 Z2531 113),(R (R Z6114 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3270 63),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u110 Z706 110),Z4548,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R Z1789 u36 36),(R (R Z5598 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2739 113),Z6323,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3536,(R (R Z7532 u24 24) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R Z4899 u112 112),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z2087,(R (R Z5766 u36 36) u100 100),Z2087,Z2087⟩,⟨Z2977,Z6596,Z2977,Z2977⟩⟩,⟨⟨Z353,(R (R Z4084 u36 36) u100 100),Z353,Z353⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R (R Z5078 u36 36) u86 86) u100 100),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z5990,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3177,(R (R Z6958 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z544 79),Z4340,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1545 90),(R (R Z5364 u86 86) u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2548 49),Z6158,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3324,Z7294,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z730 15),(R Z4596 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1894,(R Z5624 u102 102),Z1894,Z1894⟩,⟨Z2790,(R (R Z6368 u24 24) u88 88),Z2790,Z2790⟩,⟨Z3594,Z7610,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,Z7766,(R u65 Z20 65)⟩,⟨(R u79 Z757 79),(R Z4658 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1943,(R Z5677 u102 102),Z1943,Z1943⟩,⟨(R u127 Z2850 127),Z6424,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3874,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1086,(R (R Z4948 u86 86) u112 112),Z1086,Z1086⟩,⟨Z2133,(R (R Z5798 u102 102) u112 112),Z2133,Z2133⟩,⟨(R u63 Z3024 63),Z6667,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z405 u88 88),Z4164,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1393,Z5130,Z1393,Z1393⟩,⟨(R (R u110 (R Z2398 u102 102) 110) u112 112),(R Z6034 u82 82),(R (R u110 (R Z2398 u102 102) 110) u112 112),(R (R u110 (R Z2398 u102 102) 110) u112 112)⟩,⟨Z3225,(R Z7070 u92 92),Z3225,Z3225⟩⟩,⟨⟨(R Z612 u92 92),Z4466,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1656 u88 88),(R (R Z5389 u86 86) u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2632 113),(R Z6203 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3418,Z7442,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3699,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z792 79),(R Z4720 u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2027,(R (R (R Z5713 u36 36) u100 100) u112 112),Z2027,Z2027⟩,⟨Z2902,Z6495,Z2902,Z2902⟩⟩,⟨⟨Z270,(R Z3986 u86 86),Z270,Z270⟩,⟨Z1167,Z5000,Z1167,Z1167⟩,⟨(R u110 (R u108 Z2173 108) 110),Z5852,(R u110 (R u108 Z2173 108) 110),(R u110 (R u108 Z2173 108) 110)⟩,⟨Z3086,(R (R Z6804 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z455,(R Z4270 u86 86),Z455,Z455⟩,⟨Z1481,(R (R Z5156 u36 36) u100 100),Z1481,Z1481⟩,⟨(R u49 Z2509 49),Z6079,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),Z7135,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z671,Z4512,Z671,Z671⟩,⟨(R Z1736 u36 36),(R (R Z5470 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u84 Z2688 84),Z6272,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3488,(R (R Z7514 u24 24) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3762,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z940 u20 20),(R (R Z4828 u36 36) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2054,Z5750,Z2054,Z2054⟩,⟨(R u113 Z2946 113),Z6558,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4036 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1271 90),(R Z5026 u102 102),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u108 Z2223 108),Z5951,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3138 63),(R (R Z6932 u24 24) u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4300 u86 86) u112 112),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1515,(R (R Z5343 u86 86) u102 102),Z1515,Z1515⟩,⟨(R u113 Z2535 113),Z6130,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3274 63),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u110 Z710 110),(R (R Z4558 u36 36) u100 100),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R Z1812 u100 100),Z5607,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2750,Z6346,Z2750,Z2750⟩,⟨Z3542,(R (R Z7543 u24 24) u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3826,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1025,Z4908,Z1025,Z1025⟩,⟨Z2104,(R (R Z5772 u36 36) u100 100),Z2104,Z2104⟩,⟨(R Z2991 u26 26),Z6607,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z376 u24 24),Z4114,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1344,(R Z5085 u86 86),Z1344,Z1344⟩,⟨Z2315,Z5996,Z2315,Z2315⟩,⟨(R Z3201 u46 46),(R Z6980 u92 92),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4356 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5370 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2568 113),Z6164,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3351,(R (R Z7313 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4608 u102 102) u112 112),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1912,(R Z5648 u112 112),Z1912,Z1912⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z6374 u24 24) u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3614,(R Z7650 u92 92),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3663,Z7801,(R u65 Z24 65)⟩,⟨(R u15 Z762 15),(R Z4680 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2002,Z5699,Z2002,Z2002⟩,⟨Z2860,Z6444,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z237 65),Z3880,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1096,Z4955,Z1096,Z1096⟩,⟨Z2144,(R (R Z5812 u102 102) u112 112),Z2144,Z2144⟩,⟨(R u127 Z3045 127),Z6702,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4174 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1413,(R (R Z5138 u36 36) u100 100),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6047 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3237 63),(R (R Z7085 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4476 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5413 u86 86) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6222 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,(R (R Z7494 u24 24) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4732,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2032,(R Z5717 u102 102),Z2032,Z2032⟩,⟨(R Z2909 u88 88),Z6523,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z275,Z4002,Z275,Z275⟩,⟨(R Z1177 u88 88),Z5007,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2177 108),(R Z5864 u112 112),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u108 Z3100 108),Z6891,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z472,(R (R (R Z4276 u36 36) u86 86) u100 100),Z472,Z472⟩,⟨Z1495,Z5185,Z1495,Z1495⟩,⟨(R u49 Z2518 49),Z6095,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z4516 u36 36) u100 100),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5480 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2706 49),Z6292,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3495,(R (R Z7521 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3767,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z950 84),(R (R (R Z4859 u36 36) u100 100) u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z5754 u36 36) u100 100) u102 102),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2955 113),Z6566,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4046,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1320 90),Z5050,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2241,Z5959,Z2241,Z2241⟩,⟨(R u127 Z3153 127),Z6944,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z507,(R Z4308 u86 86),Z507,Z507⟩,⟨Z1529,(R Z5352 u86 86),Z1529,Z1529⟩,⟨(R u113 Z2540 113),Z6135,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3295 127),(R Z7248 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z714,(R (R Z4572 u36 36) u100 100),Z714,Z714⟩,⟨Z1817,(R (R (R Z5613 u36 36) u100 100) u112 112),Z1817,Z1817⟩,⟨Z2768,(R (R (R Z6355 u24 24) u88 88) u92 92),Z2768,Z2768⟩,⟨Z3560,(R (R Z7549 u24 24) u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3831,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1064,(R Z4917 u112 112),Z1064,Z1064⟩,⟨Z2109,(R (R Z5780 u36 36) u100 100),Z2109,Z2109⟩,⟨(R u90 Z2998 90),Z6623,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z380,(R Z4128 u86 86),Z380,Z380⟩,⟨Z1357,(R Z5098 u112 112),Z1357,Z1357⟩,⟨(R u110 Z2327 110),Z6003,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u110 Z3211 110),Z6990,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨Z565,Z4426,Z565,Z565⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5374 u36 36) u86 86) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2573 113),(R Z6176 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3372,(R (R Z7401 u24 24) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z743 79),(R Z4620 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1920 u102 102),(R Z5654 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2814 63),(R (R Z6380 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3618,(R Z7671 u92 92),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,Z7852,(R u65 Z28 65)⟩,⟨(R u15 Z766 15),(R Z4696 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2009,Z5705,Z2009,Z2009⟩,⟨(R Z2883 u24 24),(R Z6458 u92 92),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z247,Z3886,Z247,Z247⟩,⟨Z1129,(R (R Z4981 u36 36) u100 100),Z1129,Z1129⟩,⟨(R u110 (R u108 Z2163 108) 110),(R Z5816 u102 102),(R u110 (R u108 Z2163 108) 110),(R u110 (R u108 Z2163 108) 110)⟩,⟨(R u127 Z3056 127),Z6712,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4184,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1464,Z5145,Z1464,Z1464⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6059,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4484,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5434 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2669 u20 20),(R Z6228 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3456,(R (R (R Z7504 u24 24) u88 88) u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4747 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2039,(R Z5723 u102 102),Z2039,Z2039⟩,⟨(R u49 Z2920 49),Z6536,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4012 u36 36) u100 100),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1235,Z5011,Z1235,Z1235⟩,⟨(R u110 Z2181 110),(R Z5871 u112 112),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u108 Z3111 108),(R Z6906 u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4284 u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1500,Z5191,Z1500,Z1500⟩,⟨(R u113 Z2527 113),(R Z6102 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z702,Z4534,Z702,Z702⟩,⟨Z1783,(R (R Z5588 u36 36) u100 100),Z1783,Z1783⟩,⟨(R u113 Z2731 113),(R Z6302 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3517,(R (R Z7525 u24 24) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3793,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1006 84),(R (R Z4865 u36 36) u100 100),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z5759 u36 36) u100 100) u102 102),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨Z2965,Z6579,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z343 79),Z4070,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z5055,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R u108 Z2284 108),Z5968,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u127 Z3164 127),(R (R Z6951 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4324,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1536,(R (R Z5359 u86 86) u112 112),Z1536,Z1536⟩,⟨(R u49 Z2544 49),Z6144,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3318,(R Z7257 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z718,(R (R Z4580 u36 36) u100 100),Z718,Z718⟩,⟨Z1885,(R Z5619 u102 102),Z1885,Z1885⟩,⟨Z2777,(R (R Z6363 u24 24) u88 88),Z2777,Z2777⟩,⟨Z3579,(R (R Z7556 u24 24) u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3848,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1072 u86 86),(R Z4937 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2116,(R (R (R Z5784 u36 36) u100 100) u112 112),Z2116,Z2116⟩,⟨(R u90 Z3004 90),Z6631,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z392,Z4144,Z392,Z392⟩,⟨Z1381,(R (R Z5117 u36 36) u100 100),Z1381,Z1381⟩,⟨Z2338,Z6019,Z2338,Z2338⟩,⟨(R u110 Z3215 110),Z7000,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R Z587 u44 44),Z4440,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1627 u24 24),(R (R (R Z5380 u36 36) u86 86) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2595 49),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3392,(R (R Z7408 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z747 79),(R Z4634 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1927,Z5661,Z1927,Z1927⟩,⟨(R u63 Z2826 63),(R (R Z6394 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3633,Z7705,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3642,Z7746,(R u1 Z9 1)⟩,⟨(R u79 Z752 79),Z4648,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1936,(R (R Z5670 u36 36) u100 100),Z1936,Z1936⟩,⟨(R u127 Z2846 127),(R (R Z6400 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3866,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1083,(R (R Z4943 u86 86) u102 102),Z1083,Z1083⟩,⟨Z2128,(R (R Z5792 u102 102) u112 112),Z2128,Z2128⟩,⟨(R u90 Z3010 90),Z6662,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4156 u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1389 u92 92),Z5126,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u110 Z2393 110),Z6030,(R u110 Z2393 110),(R u110 Z2393 110)⟩,⟨Z3221,Z7036,Z3221,Z3221⟩⟩,⟨⟨(R u108 Z604 108),Z4460,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R (R Z1653 u88 88) u92 92),(R (R (R Z5386 u86 86) u102 102) u112 112),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2622 113),(R Z6199 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3412,(R Z7433 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z787 79),(R Z4712 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2022,(R (R Z5710 u36 36) u100 100),Z2022,Z2022⟩,⟨Z2896,(R Z6486 u92 92),Z2896,Z2896⟩⟩,⟨⟨Z264,Z3976,Z264,Z264⟩,⟨(R Z1151 u24 24),Z4997,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u110 Z2168 110),Z5835,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨Z3068,(R (R Z6796 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z449 65),(R Z4264 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1478,(R (R (R Z5153 u36 36) u100 100) u112 112),Z1478,Z1478⟩,⟨(R (R Z2477 u44 44) u46 46),Z6071,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u127 Z3253 127),(R Z7116 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4504,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1730,(R Z5460 u112 112),Z1730,Z1730⟩,⟨(R u84 Z2682 84),Z6256,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3464,(R (R (R Z7511 u24 24) u88 88) u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4795 u86 86) u112 112),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2050,Z5745,Z2050,Z2050⟩,⟨(R u49 Z2932 49),Z6546,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z302 15),Z4028,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 Z1265 90),(R (R Z5019 u36 36) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 Z2217 108),Z5915,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3128 63),Z6921,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4294 u86 86),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1509,(R Z5340 u86 86),Z1509,Z1509⟩,⟨(R u113 Z2532 113),(R (R Z6115 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z7208 u24 24) u82 82) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u110 Z707 110),Z4550,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1791,(R Z5599 u102 102),Z1791,Z1791⟩,⟨(R u113 Z2743 113),Z6339,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3538,(R (R Z7537 u24 24) u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u92 92),Z4901,(R (R (R u84 Z1021 84) u88 88) u92 92),(R (R (R u84 Z1021 84) u88 88) u92 92)⟩,⟨Z2095,(R (R Z5767 u36 36) u100 100),Z2095,Z2095⟩,⟨(R Z2988 u26 26),Z6598,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z366,(R Z4086 u102 102),Z366,Z366⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R Z5079 u86 86) u102 102),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),Z5991,(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨Z3186,(R Z6972 u92 92),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z545 79),Z4344,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1550 u86 86),(R Z5365 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2549 49),Z6159,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,(R Z7295 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z731 15),(R Z4600 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1896,Z5630,Z1896,Z1896⟩,⟨(R Z2800 u102 102),(R (R Z6370 u24 24) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3595,(R Z7644 u92 92),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,Z7767,(R u65 Z21 65)⟩,⟨(R u15 Z759 15),(R Z4660 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1977,(R Z5679 u102 102),Z1977,Z1977⟩,⟨(R u127 Z2852 127),Z6438,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3875,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1093,(R Z4949 u86 86),Z1093,Z1093⟩,⟨Z2134,(R (R Z5803 u102 102) u112 112),Z2134,Z2134⟩,⟨(R u63 Z3025 63),Z6668,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,Z4168,Z406,Z406⟩,⟨Z1400,(R Z5134 u112 112),Z1400,Z1400⟩,⟨(R u110 (R Z2399 u102 102) 110),(R Z6035 u82 82),(R u110 (R Z2399 u102 102) 110),(R u110 (R Z2399 u102 102) 110)⟩,⟨(R u63 Z3232 63),Z7071,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z618,Z4468,Z618,Z618⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R Z5404 u86 86) u112 112),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2633 113),(R Z6207 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3420,(R (R (R Z7489 u24 24) u88 88) u92 92),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3701,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z810 u112 112),Z4724,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2028,(R (R Z5714 u36 36) u100 100),Z2028,Z2028⟩,⟨Z2906,Z6503,Z2906,Z2906⟩⟩,⟨⟨Z271,(R Z3988 u86 86),Z271,Z271⟩,⟨Z1168,Z5001,Z1168,Z1168⟩,⟨(R u110 (R u108 Z2174 108) 110),(R Z5857 u112 112),(R u110 (R u108 Z2174 108) 110),(R u110 (R u108 Z2174 108) 110)⟩,⟨(R Z3094 u44 44),(R (R Z6805 u24 24) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z459,(R (R (R Z4273 u36 36) u86 86) u100 100),Z459,Z459⟩,⟨Z1482,(R Z5163 u102 102),Z1482,Z1482⟩,⟨(R u49 Z2510 49),Z6080,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3258 127),Z7145,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z676,(R (R Z4513 u36 36) u100 100),Z676,Z676⟩,⟨Z1737,(R (R Z5471 u36 36) u100 100),Z1737,Z1737⟩,⟨(R u84 Z2691 84),Z6283,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3489,(R (R Z7515 u24 24) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z941 u20 20),(R (R Z4839 u36 36) u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2055 u36 36),Z5751,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u113 Z2947 113),Z6559,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4038,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1273,(R Z5027 u102 102),Z1273,Z1273⟩,⟨(R u108 Z2224 108),Z5954,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3140 63),Z6933,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4302 u86 86),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1516,(R (R Z5348 u86 86) u112 112),Z1516,Z1516⟩,⟨(R u113 Z2536 113),Z6131,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3291 127),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z711,(R (R Z4560 u36 36) u100 100),Z711,Z711⟩,⟨(R Z1813 u100 100),(R (R (R Z5608 u36 36) u100 100) u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2753,(R (R Z6350 u24 24) u88 88),Z2753,Z2753⟩,⟨Z3543,(R (R Z7544 u24 24) u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3827,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1046,Z4909,Z1046,Z1046⟩,⟨Z2105,(R (R (R Z5775 u36 36) u100 100) u112 112),Z2105,Z2105⟩,⟨Z2992,Z6608,Z2992,Z2992⟩⟩,⟨⟨(R Z377 u24 24),Z4116,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1349,(R Z5086 u86 86),Z1349,Z1349⟩,⟨(R Z2318 u46 46),Z5998,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3203 u46 46),(R Z6981 u92 92),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u79 Z556 79),Z4360,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5371 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2569 113),Z6168,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3352,Z7381,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z739 15),(R Z4612 u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1913,Z5651,Z1913,Z1913⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6375 u24 24) u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3615,(R Z7651 u92 92),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,Z7802,(R u65 Z25 65)⟩,⟨(R u15 Z763 15),Z4684,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2004,Z5700,Z2004,Z2004⟩,⟨Z2871,Z6448,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z238 65),Z3881,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1097 u24 24),(R (R Z4956 u36 36) u100 100),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2145,(R (R Z5813 u102 102) u112 112),Z2145,Z2145⟩,⟨(R u127 Z3049 127),Z6703,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4176 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1447,(R Z5139 u102 102),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6048 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),(R (R Z7087 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4478 u102 102),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5414 u86 86) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2645,(R Z6223 u82 82),Z2645,Z2645⟩,⟨Z3452,(R (R (R Z7501 u24 24) u88 88) u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4735 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2033,(R Z5720 u102 102),Z2033,Z2033⟩,⟨(R Z2910 u88 88),Z6527,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z284,Z4004,Z284,Z284⟩,⟨(R Z1179 u88 88),(R Z5008 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2178 108),Z5868,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u108 Z3105 108),Z6893,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4278 u86 86) u102 102),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1496,(R Z5187 u112 112),Z1496,Z1496⟩,⟨(R u49 Z2524 49),Z6096,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3263 127),(R Z7191 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z695 u46 46),(R Z4518 u102 102),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R Z1762 u100 100),(R Z5503 u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2707 49),(R (R Z6294 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3496,(R (R Z7522 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3771,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z951 84),(R (R Z4860 u36 36) u100 100),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R (R Z5756 u36 36) u100 100) u102 102),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u113 Z2956 113),Z6568,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4048,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1321 90),(R Z5051 u112 112),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u108 Z2271 108),Z5960,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3154 127),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z512,(R Z4310 u86 86),Z512,Z512⟩,⟨Z1530,(R (R (R Z5353 u36 36) u86 86) u100 100),Z1530,Z1530⟩,⟨Z2541,Z6136,Z2541,Z2541⟩,⟨(R u127 Z3297 127),(R Z7249 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u110 Z715 110),(R (R (R Z4574 u36 36) u100 100) u112 112),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1871,(R (R Z5614 u36 36) u100 100),Z1871,Z1871⟩,⟨Z2769,(R (R Z6358 u24 24) u88 88),Z2769,Z2769⟩,⟨Z3561,(R (R Z7550 u24 24) u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3832,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1065,Z4918,Z1065,Z1065⟩,⟨Z2110,(R (R Z5781 u36 36) u100 100),Z2110,Z2110⟩,⟨(R u90 Z3001 90),Z6624,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z383,Z4132,Z383,Z383⟩,⟨Z1364,Z5101,Z1364,Z1364⟩,⟨(R u110 Z2328 110),Z6006,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3212,Z6993,Z3212,Z3212⟩⟩,⟨⟨Z573,Z4428,Z573,Z573⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5377 u36 36) u86 86) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2575 113),(R (R (R Z6177 u24 24) u82 82) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3375,(R (R Z7402 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z744 79),Z4624,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1922 u102 102),Z5655,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2815 63),(R (R Z6390 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3619,(R Z7677 u92 92),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3682,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z767 15),Z4700,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2010,Z5706,Z2010,Z2010⟩,⟨(R Z2884 u24 24),(R Z6460 u92 92),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z250,Z3902,Z250,Z250⟩,⟨Z1141,(R Z4982 u102 102),Z1141,Z1141⟩,⟨(R u108 Z2164 108),(R Z5819 u112 112),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3057 127),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4186,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1465,Z5146,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6062,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4492,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5444 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6230 u82 82),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3458,(R (R (R Z7505 u24 24) u88 88) u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3738,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4758 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2040,(R Z5724 u102 102),Z2040,Z2040⟩,⟨(R u49 Z2921 49),Z6539,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4014 u102 102),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1259 u26 26),(R (R (R Z5012 u36 36) u100 100) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2182,Z5872,Z2182,Z2182⟩,⟨(R u108 Z3114 108),(R Z6907 u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4286 u86 86),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1502,Z5192,Z1502,Z1502⟩,⟨(R u113 Z2528 113),(R Z6103 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3267 63),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z703,(R Z4538 u112 112),Z703,Z703⟩,⟨(R Z1786 u36 36),Z5593,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2732 113),Z6310,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3527,(R (R Z7528 u24 24) u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R u84 (R Z1017 u82 82) 84) u88 88) u92 92),(R (R Z4866 u36 36) u100 100),(R (R (R u84 (R Z1017 u82 82) 84) u88 88) u92 92),(R (R (R u84 (R Z1017 u82 82) 84) u88 88) u92 92)⟩,⟨Z2083,(R (R (R Z5760 u36 36) u100 100) u102 102),Z2083,Z2083⟩,⟨Z2966,Z6580,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z344 79),Z4072,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z5056,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z5970,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R u127 Z3165 127),(R (R Z6952 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4330 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1538 90),(R Z5360 u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2545 49),Z6146,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3319,(R Z7265 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4584 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1886,(R (R Z5621 u102 102) u112 112),Z1886,Z1886⟩,⟨Z2778,(R (R Z6364 u24 24) u88 88),Z2778,Z2778⟩,⟨Z3589,(R (R Z7564 u24 24) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z194,Z3849,Z194,Z194⟩,⟨(R Z1074 u86 86),(R Z4939 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2119,(R (R (R Z5785 u36 36) u100 100) u112 112),Z2119,Z2119⟩,⟨Z3005,Z6632,Z3005,Z3005⟩⟩,⟨⟨Z394,Z4146,Z394,Z394⟩,⟨Z1382,(R Z5118 u102 102),Z1382,Z1382⟩,⟨Z2347,Z6022,Z2347,Z2347⟩,⟨(R u110 Z3217 110),Z7009,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R Z588 u44 44),Z4448,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1628 u24 24),(R (R (R Z5381 u36 36) u86 86) u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2597 49),(R Z6194 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3393,(R (R Z7409 u24 24) u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z748 79),(R Z4636 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1928,(R (R (R Z5663 u36 36) u100 100) u102 102),Z1928,Z1928⟩,⟨(R u127 Z2834 127),(R (R Z6395 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3635,Z7710,Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30550 ok30550)
