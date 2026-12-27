import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s25375 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375473) (lf 57349) (lf 57349)) (node (lf 1319069) (lf 1080977167783411752) (lf 1319069) (lf 1319069)) (node (lf 1679437) (lf 7785406544) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 828760195756130354) (lf 16040911055) (lf 16040911055))) (node (node (lf 109960357789828) (lf 1117005968225271886) (lf 109960357789828) (lf 109960357789828)) (node (lf 1071952929991475342) (lf 136354072559706) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7852499027) (lf 8117396129536604045320) (lf 7852499027) (lf 7852499027)) (node (lf 16846315739) (lf 990907374527807570) (lf 16846315739) (lf 16846315739))) (node (node (lf 1204243) (lf 8265123208911926280208) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 8855365009061525962828) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139083) (lf 972854493111320588) (lf 138003542139083) (lf 138003542139083)) (lf 3219847)) (node (node (lf 12550627475) (lf 102265050841116) (lf 12550627475) (lf 12550627475)) (node (lf 2105529) (lf 122605479264276) (lf 2105529) (lf 2105529)) (node (lf 876645) (lf 6789167521225479897124) (lf 876645) (lf 876645)) (lf 3522871))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 10773348921001831055364) (lf 131953073193006) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100949364644900102929465358) (lf 122610311397468) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880275) (lf 8117540267814424346674) (lf 16577880275) (lf 16577880275))) (node (node (lf 1155085) (lf 8264843985735028801552) (lf 1155085) (lf 1155085)) (node (lf 102816619585683) (lf 7600959377255090946100) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804250415315) (lf 972852292208951304) (lf 135804250415315) (lf 135804250415315)) (lf 114852675792886373586534460)) (node (node (lf 29139004465171) (lf 117653515862040) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416639157) (lf 9150566962934502342742) (lf 12416639157) (lf 12416639157)) (node (lf 6241869853) (lf 747678907372978196) (lf 6241869853) (lf 6241869853)) (lf 3375377)) (node (node (lf 86322065875085) (lf 8855247889082935050268) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821732469624815622) (lf 1004418176631062564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 846766897684250660) (lf 1892455) (lf 1892455)) (lf 3539273))) (node (node (node (lf 1220741) (lf 927831143100301328) (lf 1220741) (lf 1220741)) (node (lf 8486322024707295297670) (lf 123157516910646) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535523123217) (lf 7969660047360073564168) (lf 44535523123217) (lf 44535523123217)) (node (lf 7986798647) (lf 891816085681651772) (lf 7986798647) (lf 7986798647))) (node (node (lf 918813498284261508) (lf 123154966773776) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64324987412501) (lf 8265105214304626065460) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526963769431) (lf 7969660049559096819724) (lf 66526963769431) (lf 66526963769431)) (lf 974943)) (node (node (lf 5838675991) (lf 927840484519739416) (lf 5838675991) (lf 5838675991)) (node (lf 138001394393259) (lf 891787499385962504) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733389981) (lf 8117396136133673811988) (lf 121510733389981) (lf 121510733389981)) (lf 3522845)) (node (node (lf 8117414157133615939724) (lf 13825065000) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 48933166964745) (lf 990893079467360312) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355549855944) (lf 6936777503711955402790) (lf 136355549855944) (lf 136355549855944)) (lf 3162451))) (node (node (node (lf 1122313) (lf 12483584058) (lf 1122313) (lf 1122313)) (node (lf 1053944578863022218) (lf 117661435084876) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 101553901283135817486237712) (lf 6789149491433807593480) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13872528070710259286072) (lf 111058459689034) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 13892706439) (lf 7600959357463881646096) (lf 13892706439) (lf 13892706439)) (node (lf 103915996881045) (lf 8043708267617806041160) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622509769) (lf 6936804511016068513804) (lf 123709622509769) (lf 123709622509769)) (lf 8658067553)) (node (node (lf 84628054252196339615170568) (lf 1008923970718318616) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12685107381) (lf 1004418175020449804) (lf 12685107381) (lf 12685107381)) (node (lf 1827035) (lf 990873288056635412) (lf 1827035) (lf 1827035)) (lf 3522857)) (node (node (lf 1319055) (lf 900819985864507432) (lf 1319055) (lf 1319055)) (node (lf 99740291233317385855918146) (lf 1004418179181199434) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68727060930661) (lf 91266713518118) (lf 68727060930661) (lf 68727060930661)) (lf 3318163)))) (node (node (node (node (lf 155655) (lf 3506545) (lf 155655) (lf 155655)) (node (lf 1843361) (lf 1117010363385823272) (lf 1843361) (lf 1843361)) (node (lf 59929625469003) (lf 1004423677276291154) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129856946257) (lf 846774594265645106) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 2885787659) (lf 1117015863829921888) (lf 2885787659) (lf 2885787659)) (node (lf 16107552912) (lf 138553498501216) (lf 16107552912) (lf 16107552912)) (node (lf 6241853461) (lf 7453331357280361742344) (lf 6241853461) (lf 6241853461)) (node (lf 16846119099) (lf 120954064568412) (lf 16846119099) (lf 16846119099))) (node (node (lf 82814444134824463330082835) (lf 9298167898639304491024) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1107986125593821334) (lf 9298276018015710412876) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956933029675210) (lf 6567779561946705330196) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3318163)) (node (node (lf 8043618171440365453450) (lf 117658213859356) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 680003) (lf 1004421474092253204) (lf 680003) (lf 680003)) (node (lf 942187) (lf 801730898994544676) (lf 942187) (lf 942187)) (lf 3440955))) (node (node (node (lf 1409359877) (lf 3506557) (lf 1409359877) (lf 1409359877)) (node (lf 11074289796) (lf 109963242962996) (lf 11074289796) (lf 11074289796)) (node (lf 131405532717199) (lf 6051162634893771505672) (lf 131405532717199) (lf 131405532717199)) (node (lf 16309182643) (lf 846777890384609336) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887797105876965343236) (lf 900799095143464976) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8929061900174174208146) (lf 7600977391653600460852) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804116066455) (lf 7969939270536971042824) (lf 135804116066455) (lf 135804116066455)) (lf 140754468946108)) (node (node (lf 3557007381) (lf 12080021528) (lf 3557007381) (lf 3557007381)) (node (lf 136351858475188) (lf 9298167937122211463254) (lf 136351858475188) (lf 136351858475188)) (node (lf 6510321693) (lf 6936741465019331723284) (lf 6510321693) (lf 6510321693)) (lf 3522833)) (node (node (lf 121508719730843) (lf 8855364982673246896156) (lf 121508719730843) (lf 121508719730843)) (node (lf 127008023060679) (lf 90167738884132) (lf 127008023060679) (lf 127008023060679)) (node (lf 2023655) (lf 945846087204864036) (lf 2023655) (lf 2023655)) (lf 3293515))) (node (node (node (lf 4764803079) (lf 109962102112280) (lf 4764803079) (lf 4764803079)) (node (lf 31338833158153) (lf 109963645616186) (lf 31338833158153) (lf 31338833158153)) (node (lf 53331750395977) (lf 6125057697579801018376) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130775) (lf 103361341423676) (lf 16712130775) (lf 16712130775))) (node (node (lf 1171471) (lf 6715425569931664982032) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 8855446060660679245876) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426882073) (lf 738667310071709708) (lf 66526426882073) (lf 66526426882073)) (lf 2105591)) (node (node (lf 14429642899) (lf 1135006070465789976) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109979) (lf 1004418174752014344) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103322218653) (lf 7453331363877431509012) (lf 139103322218653) (lf 139103322218653)) (lf 3522847)) (node (node (lf 270359) (lf 16107044904) (lf 270359) (lf 270359)) (node (lf 1477229061658451976) (lf 1004418178241675324) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 16644964552) (lf 828753596270444582) (lf 16644964552) (lf 16644964552)) (lf 3539285))) (node (node (node (lf 40133852274697) (lf 14362632278) (lf 40133852274697) (lf 40133852274697)) (node (lf 61026049810471) (lf 136353133035596) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438020456222074355730) (lf 747672312182259720) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 17249018073) (lf 972892974139195472) (lf 17249018073) (lf 17249018073))) (node (node (lf 44531361882121) (lf 8855337954478412857360) (lf 44531361882121) (lf 44531361882121)) (node (lf 846776247694688404) (lf 9298086864632337252424) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 123159866687688) (lf 846753701128798220) (lf 123159866687688) (lf 123159866687688)) (lf 17249050873)) (node (node (lf 1946378259) (lf 1135026961187029016) (lf 1946378259) (lf 1946378259)) (node (lf 12685058205) (lf 76973599350796) (lf 12685058205) (lf 12685058205)) (node (lf 53332555800657) (lf 8117513229723985657876) (lf 53332555800657) (lf 53332555800657)) (lf 3309867)) (node (node (lf 1826971) (lf 918844280247222312) (lf 1826971) (lf 1826971)) (node (lf 120410416455883) (lf 1004423676739420234) (lf 120410416455883) (lf 120410416455883)) (node (lf 13429788191944845590604) (lf 801734199945347114) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3473761)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 1117015860944044072) (lf 417827) (lf 417827)) (node (lf 59929625468941) (lf 990910671653404760) (lf 59929625468941) (lf 59929625468941)) (node (lf 1657395039200723024) (lf 909824988512075826) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 9597722763) (lf 9663873040) (lf 9597722763) (lf 9597722763)) (node (lf 92487031301390908245950482) (lf 8264952088618760306734) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1531287651155116052) (lf 846751503984590856) (lf 1531287651155116052) (lf 1531287651155116052)) (lf 70926889558125)) (node (node (lf 14161191059) (lf 900805692213133336) (lf 14161191059) (lf 14161191059)) (node (lf 31339772715033) (lf 8265123242996786741326) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956382669815962) (lf 738671708118220820) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227913)) (node (node (lf 51129237020685) (lf 136349911810076) (lf 51129237020685) (lf 51129237020685)) (node (lf 13691846788) (lf 122605479559188) (lf 13691846788) (lf 13691846788)) (node (lf 1892515) (lf 6936804524210208047140) (lf 1892515) (lf 1892515)) (lf 3162439))) (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (node (lf 30239724216359) (lf 119858847760436) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071978770998018190) (lf 7969624018563054534664) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121131061) (lf 7969885253729721565240) (lf 8121131061) (lf 8121131061))) (node (node (lf 86321394720907) (lf 1080943082922639376) (lf 86321394720907) (lf 86321394720907)) (node (lf 31339638579237) (lf 8855355988668131672116) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061472918) (lf 972852294088065032) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140754468700348)) (node (node (lf 810733704834072708) (lf 13825064984) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 32439015923739) (lf 9150666047623862812768) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389369933) (lf 6936777493816350752788) (lf 8389369933) (lf 8389369933)) (lf 3408153)) (node (node (lf 121506840682637) (lf 8855446047466539712540) (lf 121506840682637) (lf 121506840682637)) (node (lf 1035945575865450695) (lf 122606687518758) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16040911015) (lf 8117540260117842952228) (lf 16040911015) (lf 16040911015)) (lf 3457359))) (node (node (node (lf 11208302727) (lf 327715) (lf 11208302727) (lf 11208302727)) (node (lf 1333096278779002888) (lf 112163608428616) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 53331750395921) (lf 7305649318299359805448) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577781975) (lf 990895279899902012) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301985295) (lf 7600869285471334072336) (lf 5301985295) (lf 5301985295)) (node (lf 64325524299813) (lf 8265123229802647207990) (lf 64325524299813) (lf 64325524299813)) (node (lf 8120901705) (lf 6789149493632830849036) (lf 8120901705) (lf 8120901705)) (lf 2056431)) (node (node (lf 963870385950048390) (lf 1008916274136809496) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1126003273486450842) (lf 1004423672310235144) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1135030266232520860) (lf 8117414150532183326740) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3260709)) (node (node (lf 221199) (lf 927837185984806952) (lf 221199) (lf 221199)) (node (lf 14564270279) (lf 972886377539240006) (lf 14564270279) (lf 14564270279)) (node (lf 7181262891) (lf 828753598686363686) (lf 7181262891) (lf 7181262891)) (lf 3490135))) (node (node (node (lf 79791760605864921497911300) (lf 16644333688) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11142328850567594852366) (lf 131955220676686) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133055538446547) (lf 6789203534629336137736) (lf 133055538446547) (lf 133055538446547)) (node (lf 8389615723) (lf 118754504278096) (lf 8389615723) (lf 8389615723))) (node (node (lf 10035389081661512728584) (lf 8855355968876922372112) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 30239992635415) (lf 9150566955237920948296) (lf 30239992635415) (lf 30239992635415)) (node (lf 136354476007624) (lf 7969903243938975268876) (lf 136354476007624) (lf 136354476007624)) (lf 17249018097)) (node (node (lf 3959644179) (lf 10469310492) (lf 3959644179) (lf 3959644179)) (node (lf 1135011022429913244) (lf 1004400583371014164) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 106390194929471084095471648) (lf 972858891157831700) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3506479)) (node (node (lf 999887088542466190) (lf 1117002666804314152) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 120410282221707) (lf 115455096930384) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584210991) (lf 909820591002435626) (lf 7584210991) (lf 7584210991)) (lf 3162467)))) (node (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 100067235512366) (lf 1466531) (lf 1466531)) (node (lf 14832738445) (lf 118755041206360) (lf 14832738445) (lf 14832738445)) (node (lf 1990771) (lf 990889780731052082) (lf 1990771) (lf 1990771))) (node (node (lf 11476787339) (lf 1080943082922508304) (lf 11476787339) (lf 11476787339)) (node (lf 133602945179827) (lf 8264961099116549947444) (lf 133602945179827) (lf 133602945179827)) (node (lf 103366625961301253300994070) (lf 909801896888844296) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 68726792364093)) (node (node (lf 14161240211) (lf 327704) (lf 14161240211) (lf 14161240211)) (node (lf 66524279119913) (lf 9298167932724164952142) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725987057755) (lf 6272640663966070390804) (lf 68725987057755) (lf 68725987057755)) (lf 3195149)) (node (node (lf 85837127663781805736280084) (lf 7600869292068403839004) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 47834058006599) (lf 1004411579561197604) (lf 47834058006599) (lf 47834058006599)) (node (lf 133056612319394) (lf 828752499174735908) (lf 133056612319394) (lf 133056612319394)) (lf 3293511))) (node (node (node (lf 10000375941) (lf 89619861536784) (lf 10000375941) (lf 10000375941)) (node (lf 819750800901554310) (lf 138550545711156) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62127843434573) (lf 6936642379230459625480) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121147507) (lf 101162855039032) (lf 8121147507) (lf 8121147507))) (node (node (lf 112709673787525) (lf 112159850332176) (lf 112709673787525) (lf 112709673787525)) (node (lf 33538661834773) (lf 8265069185507607035956) (lf 33538661834773) (lf 33538661834773)) (node (lf 5973401673) (lf 6124985642184786214924) (lf 5973401673) (lf 5973401673)) (lf 1056863)) (node (node (lf 810733704834072708) (lf 16643981336) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103916399648939) (lf 1004384089891045384) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890977997) (lf 7305739396888977145876) (lf 123709890977997) (lf 123709890977997)) (lf 3522841)) (node (node (lf 121508719730829) (lf 12214255656) (lf 121508719730829) (lf 121508719730829)) (node (lf 1035945575865442438) (lf 122607492825138) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16712081639) (lf 6789167522324991524902) (lf 16712081639) (lf 16712081639)) (lf 3244369))) (node (node (node (lf 11208417415) (lf 112161125400616) (lf 11208417415) (lf 11208417415)) (node (lf 10994736881380117200906) (lf 131954818023496) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62127843385361) (lf 738665112927502344) (lf 62127843385361) (lf 62127843385361)) (node (lf 66528305946681) (lf 8117540278809540624454) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13892722831) (lf 8855247882485865283600) (lf 13892722831) (lf 13892722831)) (node (lf 101716973740181) (lf 7600977402648716738632) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287234073) (lf 747674511742386188) (lf 53332287234073) (lf 53332287234073)) (lf 1958111)) (node (node (lf 48932092846101) (lf 927853678659469336) (lf 48932092846101) (lf 48932092846101)) (node (lf 33539064504349) (lf 666609717040283660) (lf 33539064504349) (lf 33539064504349)) (node (lf 778331) (lf 909808493958610964) (lf 778331) (lf 778331)) (lf 3309863)) (node (node (lf 778263) (lf 981883680853491752) (lf 778263) (lf 778263)) (node (lf 1646729) (lf 108859436556358) (lf 1646729) (lf 1646729)) (node (lf 16846250155) (lf 846767996659007526) (lf 16846250155) (lf 16846250155)) (lf 3440987))) (node (node (node (lf 110510650499207) (lf 1008916278633300040) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040452267) (lf 123159664394326) (lf 16040452267) (lf 16040452267)) (node (lf 1089990970954113170) (lf 7453313342881852227592) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16980599027) (lf 7785513040) (lf 16980599027) (lf 16980599027))) (node (node (lf 9731940489) (lf 8855364976076177129488) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 9298167929425630068808) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 76973062357004) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105585)) (node (node (lf 10537361555) (lf 1080949679992406044) (lf 10537361555) (lf 10537361555)) (node (lf 1548473) (lf 1004411578487455764) (lf 1548473) (lf 1548473)) (node (lf 1013431976714764448) (lf 6936723459416915230756) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3359031)) (node (node (lf 2214797329) (lf 1080976068271767592) (lf 2214797329) (lf 2214797329)) (node (lf 981897982156300426) (lf 120952655151184) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16175194343) (lf 8117540263416377835562) (lf 16175194343) (lf 16175194343)) (lf 3244397))))) (node (node (node (node (node (lf 90117) (lf 3441009) (lf 90117) (lf 90117)) (node (lf 15100813469) (lf 1135020364117164072) (lf 15100813469) (lf 15100813469)) (node (lf 51132727140427) (lf 14966227024) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040714415) (lf 846774591849726002) (lf 16040714415) (lf 16040714415))) (node (node (lf 109960827576454) (lf 1008923975214694486) (lf 109960827576454) (lf 109960827576454)) (node (lf 1433745) (lf 138553095848026) (lf 1433745) (lf 1433745)) (node (lf 6241804309) (lf 828737105475076104) (lf 6241804309) (lf 6241804309)) (node (lf 16846315707) (lf 990910672525819992) (lf 16846315707) (lf 16846315707))) (node (node (lf 3422724115) (lf 9298140877041540218896) (lf 3422724115) (lf 3422724115)) (node (lf 1107986675685277862) (lf 8265105227498765598796) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 138003542139035) (lf 76973599457292) (lf 138003542139035) (lf 138003542139035)) (lf 3227907)) (node (node (lf 14698111123) (lf 109961632350236) (lf 14698111123) (lf 14698111123)) (node (lf 140750106329248) (lf 945837291984273428) (lf 140750106329248) (lf 140750106329248)) (node (lf 942181) (lf 6936741473815424745508) (lf 942181) (lf 942181)) (lf 3277113))) (node (node (node (lf 729663413244969092) (lf 3391869) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 88255274414891845003001860) (lf 138550143057966) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100949364644900102929432590) (lf 7785513055) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880243) (lf 972875383832248370) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944059559941) (lf 8855139796094808195088) (lf 15944059559941) (lf 15944059559941)) (node (lf 6863008549520194945170) (lf 8265042163909842763828) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804250415303) (lf 990866690986868744) (lf 135804250415303) (lf 135804250415303)) (lf 139105067049149)) (node (node (lf 29139004497941) (lf 123151745089560) (lf 29139004497941) (lf 29139004497941)) (node (lf 136901614297269) (lf 9298140915524447191126) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725718605901) (lf 7969741118750436147220) (lf 68725718605901) (lf 68725718605901)) (lf 3440913)) (node (node (lf 121506572230805) (lf 9297969746852769595420) (lf 121506572230805) (lf 121506572230805)) (node (lf 118211393167559) (lf 972867685841567780) (lf 118211393167559) (lf 118211393167559)) (node (lf 7986798663) (lf 891802891542118436) (lf 7986798663) (lf 7986798663)) (lf 3162443))) (node (node (node (lf 1351813) (lf 1008895936393117712) (lf 1351813) (lf 1351813)) (node (lf 31338833174565) (lf 131953610063926) (lf 31338833174565) (lf 31338833174565)) (node (lf 62128917192783) (lf 8117233999950018412552) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986667575) (lf 909830484191166524) (lf 7986667575) (lf 7986667575))) (node (node (lf 918820095555379338) (lf 131951059927056) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 33538930286629) (lf 9298122882434240004148) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287348761) (lf 666609718449569804) (lf 53332287348761) (lf 53332287348761)) (lf 909375)) (node (node (lf 5838659603) (lf 963869282075574296) (lf 5838659603) (lf 5838659603)) (node (lf 138001394393243) (lf 909801897895477256) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053766813) (lf 828743702544842772) (lf 139103053766813) (lf 139103053766813)) (lf 3359007)) (node (node (lf 8117414155484147122316) (lf 14362001448) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 48933703852041) (lf 101162855161912) (lf 48933703852041) (lf 48933703852041)) (node (lf 16644964582) (lf 801731998506172454) (lf 16644964582) (lf 16644964582)) (lf 3375445))) (node (node (node (lf 13745036271621) (lf 13423108168) (lf 13745036271621) (lf 13745036271621)) (node (lf 8633913991695749628042) (lf 119860458373196) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 6936723444023752441864) (lf 1728595) (lf 1728595)) (node (lf 13872528070710125068344) (lf 8117540281008563880010) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 13892968591) (lf 7896107262643771342864) (lf 13892968591) (lf 13892968591)) (node (lf 6936804533563976614036) (lf 8265069196502723313736) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136904298930391) (lf 828739302619283468) (lf 136904298930391) (lf 136904298930391)) (lf 8658034801)) (node (node (lf 84628054252200188107210760) (lf 1080981565829988376) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107357) (lf 972854491702034444) (lf 12685107357) (lf 12685107357)) (node (lf 1827031) (lf 81371108868116) (lf 1827031) (lf 1827031)) (lf 3162411)) (node (node (lf 1826977) (lf 927841584031383592) (lf 1826977) (lf 1826977)) (node (lf 99739700883462732043010058) (lf 972888576562495562) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68727060930637) (lf 91267250389030) (lf 68727060930637) (lf 68727060930637)) (lf 3375457)))) (node (node (node (node (lf 155659) (lf 3539313) (lf 155659) (lf 155659)) (node (lf 303139) (lf 1008926169741606952) (lf 303139) (lf 303139)) (node (lf 59928551710733) (lf 122609640243282) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657395039200723052) (lf 891810590539431986) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5033271307) (lf 1135030262339436640) (lf 5033271307) (lf 5033271307)) (node (lf 1466419) (lf 136355548954736) (lf 1466419) (lf 1466419)) (node (lf 7852466197) (lf 846751502105542664) (lf 7852466197) (lf 7852466197)) (lf 9298289549712696230074)) (node (node (lf 10134659219) (lf 9150666003643397701648) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 8265105228598277226574) (lf 1515577) (lf 1515577)) (node (lf 8191345281055680184474) (lf 6789140490831622602772) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3326211)) (node (node (lf 1286173) (lf 119857237147676) (lf 1286173) (lf 1286173)) (node (lf 13758963845) (lf 990873288258060308) (lf 13758963845) (lf 13758963845)) (node (lf 106994141370981130044981282) (lf 7969795170742057713700) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506491))) (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (node (lf 98967120789636) (lf 112162266251316) (lf 98967120789636) (lf 98967120789636)) (node (lf 1071978770998051014) (lf 6789032397843495747592) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1126035163082014898) (lf 8117414170323392626744) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 9887797112474236461066) (lf 927820693310341136) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 8929061901273685835922) (lf 7896125296833490157620) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061571270) (lf 8117513223126915891208) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1153060609606779068)) (node (node (lf 83417800140907063963435012) (lf 12214255640) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1531963) (lf 8855446081551400173658) (lf 1531963) (lf 1531963)) (node (lf 68725987057741) (lf 765693305882492948) (lf 68725987057741) (lf 68725987057741)) (lf 3424531)) (node (node (lf 88521223348365) (lf 8043744272225569259548) (lf 88521223348365) (lf 88521223348365)) (node (lf 118210990497927) (lf 122606553301028) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892551) (lf 972867685371740196) (lf 1892551) (lf 1892551)) (lf 3342667))) (node (node (node (lf 4765048839) (lf 10469269532) (lf 4765048839) (lf 4765048839)) (node (lf 1333096278779019300) (lf 131953878499386) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 62127843418185) (lf 6567779555349635563528) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130743) (lf 103361878294588) (lf 16712130743) (lf 16712130743))) (node (node (lf 3154255887) (lf 6862999522521609830416) (lf 3154255887) (lf 3154255887)) (node (lf 64325255864357) (lf 9298167918430513791028) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288969) (lf 7969732107153134878732) (lf 6510288969) (lf 6510288969)) (lf 2105583)) (node (node (lf 12282159239) (lf 900819985864507416) (lf 12282159239) (lf 12282159239)) (node (lf 138001260044443) (lf 972852292678778888) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103053652125) (lf 846758099175309332) (lf 139103053652125) (lf 139103053652125)) (lf 3178789)) (node (node (lf 270351) (lf 16643981352) (lf 270351) (lf 270351)) (node (lf 14564270279) (lf 1004421476776607804) (lf 14564270279) (lf 14564270279)) (node (lf 1925227) (lf 7969822193439333613606) (lf 1925227) (lf 1925227)) (lf 3359063))) (node (node (node (lf 40134926016521) (lf 14631067738) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026049810447) (lf 138552156323916) (lf 61026049810447) (lf 61026049810447)) (node (lf 133605361377491) (lf 6789167505832317108232) (lf 133605361377491) (lf 133605361377491)) (node (lf 17249018041) (lf 990907372917112912) (lf 17249018041) (lf 17249018041))) (node (node (lf 10035172900632860393480) (lf 9298059812248247402512) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 846777897163456660) (lf 8265105225299742343240) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 136354476007638) (lf 7969840193544191967244) (lf 136354476007638) (lf 136354476007638)) (lf 17249050865)) (node (node (lf 1946378251) (lf 1080987063388209176) (lf 1946378251) (lf 1946378251)) (node (lf 16980091061) (lf 122604942688268) (lf 16980091061) (lf 16980091061)) (node (lf 106390194929471084095537232) (lf 945837293393559572) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3359023)) (node (node (lf 1237135) (lf 927851479636181032) (lf 1237135) (lf 1237135)) (node (lf 129206509478091) (lf 122609103372362) (lf 129206509478091) (lf 129206509478091)) (node (lf 13429788193594314358860) (lf 6936804527508742930474) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 1117024657037197352) (lf 1351843) (lf 1351843)) (node (lf 14832738507) (lf 1004423677678944344) (lf 14832738507) (lf 14832738507)) (node (lf 1657395039200706640) (lf 909824989048946738) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 10403029131) (lf 810727101253746704) (lf 10403029131) (lf 10403029131)) (node (lf 92487031319405306755432466) (lf 9298059828740921819182) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1761367) (lf 846751504521461768) (lf 1761367) (lf 1761367)) (lf 68727329366109)) (node (node (lf 12013723795) (lf 918820090991050776) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 9298140911126400680014) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810525) (lf 7969732111551181389844) (lf 1810525) (lf 1810525)) (lf 3293449)) (node (node (lf 51131384569877) (lf 138548935098396) (lf 51131384569877) (lf 51131384569877)) (node (lf 1638532) (lf 1004400584444756004) (lf 1638532) (lf 1638532)) (node (lf 1990891) (lf 828752496758816804) (lf 1990891) (lf 1990891)) (lf 3211591))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 123157382692916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092016033906830) (lf 630578722407284744) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389566565) (lf 945857082321141816) (lf 8389566565) (lf 8389566565))) (node (node (lf 112709673787531) (lf 98965710602256) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339638579221) (lf 9298077846437966217268) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798001593970114710) (lf 990866692597579784) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1056891)) (node (node (lf 85771907383428) (lf 14362001432) (lf 85771907383428) (lf 85771907383428)) (node (lf 67623924949035) (lf 9298240000213807661152) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241755165) (lf 801722102901522452) (lf 6241755165) (lf 6241755165)) (lf 3424537)) (node (node (lf 103914386137229) (lf 9298167905236374257692) (lf 103914386137229) (lf 103914386137229)) (node (lf 963883583378350214) (lf 1004423674591936554) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16577781959) (lf 972867686713983012) (lf 16577781959) (lf 16577781959)) (lf 3490127))) (node (node (node (lf 13355786375) (lf 1335336) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 113263120072776) (lf 1400875) (lf 1400875)) (node (lf 62127843418129) (lf 738665111048454152) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577781943) (lf 972886377069412422) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956875) (lf 7896017190651223769104) (lf 9731956875) (lf 9731956875)) (node (lf 64325524299797) (lf 8265042167208377647162) (lf 64325524299797) (lf 64325524299797)) (node (lf 5973286937) (lf 6936723446222775697420) (lf 5973286937) (lf 5973286937)) (lf 2056415)) (node (node (lf 48929945346069) (lf 1080973869248479256) (lf 48929945346069) (lf 48929945346069)) (node (lf 1126003273486385306) (lf 74774039224328) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1135030266232406172) (lf 846758101054357524) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3309861)) (node (node (lf 516123) (lf 900818886352863272) (lf 516123) (lf 516123)) (node (lf 13490512009) (lf 1004421477447696454) (lf 13490512009) (lf 13490512009)) (node (lf 16040943819) (lf 846767994779959334) (lf 16040943819) (lf 16040943819)) (lf 3277145))) (node (node (node (lf 79791760605869319544422404) (lf 16912769148) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11142328850567594819598) (lf 136353267253326) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119861130453138) (lf 801715505831755784) (lf 119861130453138) (lf 119861130453138)) (node (lf 8389615707) (lf 118755041149008) (lf 8389615707) (lf 8389615707))) (node (node (lf 10035389081661512712200) (lf 7896134284241535614992) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 65424633258023) (lf 9298140907827865796680) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 945832893065330700) (lf 1794139) (lf 1794139)) (lf 17249018081)) (node (node (lf 6107127827) (lf 900805692213231644) (lf 6107127827) (lf 6107127827)) (node (lf 516155) (lf 1004403881905946644) (lf 516155) (lf 516155)) (node (lf 106390194929471083827036192) (lf 990873289667346452) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3162419)) (node (node (lf 2214830105) (lf 1135017065582231592) (lf 2214830105) (lf 2214830105)) (node (lf 129207314800843) (lf 122609640030288) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449927727) (lf 972870983906623530) (lf 7449927727) (lf 7449927727)) (lf 3228003)))) (node (node (node (node (lf 1335431) (lf 3506553) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 109962840309806) (lf 1351717) (lf 1351717)) (node (lf 120960038027404) (lf 122610042962008) (lf 120960038027404) (lf 120960038027404)) (node (lf 7852679251) (lf 97863783284786) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624270987) (lf 85771570872336) (lf 13624270987) (lf 13624270987)) (node (lf 102816485367955) (lf 8264979113515059462196) (lf 102816485367955) (lf 102816485367955)) (node (lf 103367511432038939215151126) (lf 7969903241739952013320) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 114852675792889672658419804)) (node (node (lf 14161436819) (lf 98959536488472) (lf 14161436819) (lf 14161436819)) (node (lf 66524279119897) (lf 9150666037728258162766) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332555816989) (lf 6789149498030877360148) (lf 53332555816989) (lf 53332555816989)) (lf 3244301)) (node (node (lf 85837127663781805736280076) (lf 7896017197248293535772) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821735768226848834) (lf 1004413778584485924) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852630117) (lf 846766895268331556) (lf 7852630117) (lf 7852630117)) (lf 3342663))) (node (node (node (lf 11074117765) (lf 89619861667856) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981531652258) (lf 109963377180726) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535523155985) (lf 7305577260705321746440) (lf 44535523155985) (lf 44535523155985)) (node (lf 8121147495) (lf 7969939296925250109496) (lf 8121147495) (lf 8121147495))) (node (node (lf 112710479126669) (lf 113259361976336) (lf 112710479126669) (lf 112710479126669)) (node (lf 64325524299827) (lf 8855364995867386429492) (lf 64325524299827) (lf 64325524299827)) (node (lf 8120901719) (lf 6789068428839538032652) (lf 8120901719) (lf 8120901719)) (lf 1007735)) (node (node (lf 98966516703364) (lf 16912449560) (lf 98966516703364) (lf 98966516703364)) (node (lf 103916399648923) (lf 738665112055087112) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103322218715) (lf 7453313349478921994260) (lf 139103322218715) (lf 139103322218715)) (lf 3391773)) (node (node (lf 6936696433977169445004) (lf 12482723880) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1646665) (lf 1004406083345154104) (lf 1646665) (lf 1646665)) (node (lf 16175128777) (lf 6936741474914936373286) (lf 16175128777) (lf 16175128777)) (lf 3260753))) (node (node (node (lf 13355901063) (lf 11678277678) (lf 13355901063) (lf 13355901063)) (node (lf 837765199679471754) (lf 136352864600136) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62128917192721) (lf 738665113464373256) (lf 62128917192721) (lf 62128917192721)) (node (lf 13872528070710259515480) (lf 972886378411655238) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 11745222795) (lf 9297969740255699828752) (lf 11745222795) (lf 11745222795)) (node (lf 103916265447589) (lf 8265060189303468556360) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526963769369) (lf 801717704855011340) (lf 66526963769369) (lf 66526963769369)) (lf 1153058960071049438)) (node (node (lf 48932092846089) (lf 1008919572671741976) (lf 48932092846089) (lf 48932092846089)) (node (lf 68723570860085) (lf 1004392886252634124) (lf 68723570860085) (lf 68723570860085)) (node (lf 778327) (lf 909808496374530068) (lf 778327) (lf 778327)) (lf 3375401)) (node (node (lf 86441664369572614215221262) (lf 1008905279020367912) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14564270217) (lf 122608835002438) (lf 14564270217) (lf 14564270217)) (node (lf 15772246187) (lf 891803991053746214) (lf 15772246187) (lf 15772246187)) (lf 3473755))) (node (node (node (lf 110510650499205) (lf 1008918477656555596) (lf 110510650499205) (lf 110510650499205)) (node (lf 11745419407) (lf 131955757547606) (lf 11745419407) (lf 11745419407)) (node (lf 6241853523) (lf 828737103596027912) (lf 6241853523) (lf 6241853523)) (node (lf 16980599019) (lf 8117540285406610391122) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805715085) (lf 9150512881256066826256) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957911) (lf 9298239987019668127816) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357895706) (lf 76973599227916) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105569)) (node (node (lf 10537361547) (lf 95667980976156) (lf 10537361547) (lf 10537361547)) (node (lf 1548449) (lf 909808494965243924) (lf 1548449) (lf 1548449)) (node (lf 9445746397716005191840) (lf 747687703466000420) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3424567)) (node (node (lf 6509830169) (lf 963883575726948392) (lf 6509830169) (lf 6509830169)) (node (lf 1053955576194228362) (lf 122610311200848) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16175194319) (lf 6936804531906789441586) (lf 16175194319) (lf 16175194319)) (lf 3309933))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 155653) (lf 155653)) (node (lf 1319057) (lf 1008923970718318632) (lf 1319057) (lf 1319057)) (node (lf 59928820162635) (lf 972892974609006674) (lf 59928820162635) (lf 59928820162635)) (node (lf 8855513644349823500462) (lf 7969840214434912895026) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 109960827576452) (lf 1008926174237950042) (lf 109960827576452) (lf 109960827576452)) (node (lf 1974447) (lf 131956428636256) (lf 1974447) (lf 1974447)) (node (lf 7852417045) (lf 828737106011947016) (lf 7852417045) (lf 7852417045)) (node (lf 16846250203) (lf 990910673062690904) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570207763) (lf 8855446040869469945872) (lf 5570207763) (lf 5570207763)) (node (lf 1107986675685277846) (lf 8265123241897275113548) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 138003407855819) (lf 6125057704176870785044) (lf 138003407855819) (lf 138003407855819)) (lf 3285391)) (node (node (lf 14698111115) (lf 112160655638556) (lf 14698111115) (lf 14698111115)) (node (lf 581699) (lf 1004418175557320724) (lf 581699) (lf 581699)) (node (lf 876647) (lf 6789203550022498926628) (lf 876647) (lf 876647)) (lf 3359035))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 10773348927598900822020) (lf 100067638165556) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 131405532717255) (lf 14966227052) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 990889782341763122) (lf 16846315731) (lf 16846315731))) (node (node (lf 42333143965709) (lf 9664004112) (lf 42333143965709) (lf 42333143965709)) (node (lf 8929061901273753084066) (lf 8855337974269622157364) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 119311441649815) (lf 74774039101448) (lf 119311441649815) (lf 119311441649815)) (lf 141304224522429)) (node (node (lf 1946361877) (lf 131948911853592) (lf 1946361877) (lf 1946361877)) (node (lf 16711622839) (lf 8855446079352376918102) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605853) (lf 747678909788897300) (lf 68725718605853) (lf 68725718605853)) (lf 3457297)) (node (node (lf 103914386186381) (lf 8265042150715703230492) (lf 103914386186381) (lf 103914386186381)) (node (lf 127007486189767) (lf 1004421475165995044) (lf 127007486189767) (lf 127007486189767)) (node (lf 6912794663) (lf 7969885242734605287460) (lf 6912794663) (lf 6912794663)) (lf 3195211))) (node (node (node (lf 1105927) (lf 10939072536) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 136351656640566) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750412305) (lf 666607518889443336) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712130803) (lf 972880879511273532) (lf 16712130803) (lf 16712130803))) (node (node (lf 918820095354028164) (lf 136349106503696) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 33538930286613) (lf 8265123228703135580212) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426882121) (lf 6125057699778824273932) (lf 66526426882121) (lf 66526426882121)) (lf 115457138689183988937637950)) (node (node (lf 5838921751) (lf 1008905279020367896) (lf 5838921751) (lf 5838921751)) (node (lf 102816351084699) (lf 122604673957896) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218701) (lf 828743703081713684) (lf 139103322218701) (lf 139103322218701)) (lf 3440927)) (node (node (lf 8117414157133615890572) (lf 14630469672) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12101460473106039095304) (lf 122607895478328) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16108011720) (lf 801732000922091558) (lf 16108011720) (lf 16108011720)) (lf 3391829))) (node (node (node (lf 40133852209157) (lf 13691543628) (lf 40133852209157) (lf 40133852209157)) (node (lf 1433647) (lf 123158993305676) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 747672310303211528) (lf 6107619411) (lf 6107619411)) (node (lf 16712130777) (lf 972888577434910794) (lf 16712130777) (lf 16712130777))) (node (node (lf 7600842263877932630150) (lf 8043681215233716191248) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 846777897163571364) (lf 8855365006862502707272) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 136903762043081) (lf 7969822179145682452492) (lf 136903762043081) (lf 136903762043081)) (lf 8658034785)) (node (node (lf 84628054252200188107194376) (lf 1117010363385823256) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091067) (lf 1004421473555382284) (lf 16980091067) (lf 16980091067)) (node (lf 1827023) (lf 81371645739028) (lf 1827023) (lf 1827023)) (lf 3244331)) (node (node (lf 1269911) (lf 1080963973643681832) (lf 1269911) (lf 1269911)) (node (lf 99740291179273090748661770) (lf 1004421477716131914) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429734148749317144652) (lf 8117540261217354580006) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3408225)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 1135026961187029032) (lf 319523) (lf 319523)) (node (lf 59929625501773) (lf 115456506323026) (lf 59929625501773) (lf 59929625501773)) (node (lf 1657386792662171728) (lf 909824986633027634) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 2885902347) (lf 702640708586242064) (lf 2885902347) (lf 2885902347)) (node (lf 32439284441139) (lf 138554572243056) (lf 32439284441139) (lf 32439284441139)) (node (lf 7852498965) (lf 7969840191345168711688) (lf 7852498965) (lf 7852498965)) (lf 2072701)) (node (node (lf 10403094675) (lf 9298239956233342550032) (lf 10403094675) (lf 10403094675)) (node (lf 31339772813353) (lf 9150548944137946316878) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029675162) (lf 6936714443421567451156) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178761)) (node (node (lf 33537051025421) (lf 123155772080156) (lf 33537051025421) (lf 33537051025421)) (node (lf 1671368) (lf 1004423673115541524) (lf 1671368) (lf 1671368)) (node (lf 1925351) (lf 8117369123332002562084) (lf 1925351) (lf 1925351)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 98967120789636) (lf 113261777895476) (lf 98967120789636) (lf 98967120789636)) (node (lf 999912930287337614) (lf 6936606350433440595976) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8389599349) (lf 846777892800528440) (lf 8389599349) (lf 8389599349))) (node (node (lf 9887797112474035109892) (lf 963849490866176016) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1482805) (lf 8043699249423435006004) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 945830696323792904) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1153060609606779068)) (node (node (lf 99516339626131) (lf 13422362648) (lf 99516339626131) (lf 99516339626131)) (node (lf 33539064487979) (lf 9150593986731289870426) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555702301) (lf 765693308298412052) (lf 53332555702301) (lf 53332555702301)) (lf 3277077)) (node (node (lf 121506840682645) (lf 8265123215508996046876) (lf 121506840682645) (lf 121506840682645)) (node (lf 127008023109831) (lf 1004423674323501094) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892519) (lf 90167201890340) (lf 1892519) (lf 1892519)) (lf 3359055))) (node (node (node (lf 9597689991) (lf 10940022812) (lf 9597689991) (lf 9597689991)) (node (lf 1333088032240467976) (lf 136351925076026) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 44535388905489) (lf 6789140484234552836104) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880279) (lf 8117540273311982485564) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301739535) (lf 7379508356586416799760) (lf 5301739535) (lf 5301739535)) (node (lf 64325255864341) (lf 9298059833138968330294) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120967257) (lf 738667311950757900) (lf 8120967257) (lf 8120967257)) (lf 2105567)) (node (node (lf 14429642887) (lf 927851479636181016) (lf 14429642887) (lf 14429642887)) (node (lf 846779546229620890) (lf 1004421473286946824) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1135030266232520908) (lf 7748479269057321205780) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3195173)) (node (node (lf 778273) (lf 16912449576) (lf 778273) (lf 778273)) (node (lf 1646791) (lf 122608163913788) (lf 1646791) (lf 1646791)) (node (lf 7315742795) (lf 8117396146029278461990) (lf 7315742795) (lf 7315742795)) (lf 3408215))) (node (node (node (lf 40134926082057) (lf 15033720928) (lf 40134926082057) (lf 40134926082057)) (node (lf 11142112669538808283150) (lf 117661569302606) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 120410953375891) (lf 6936741458422261956616) (lf 120410953375891) (lf 120410953375891)) (node (lf 16711884985) (lf 115456506216528) (lf 16711884985) (lf 16711884985))) (node (node (lf 10035389073414974177288) (lf 7600977371862391160848) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1499191) (lf 9150548940839411433544) (lf 1499191) (lf 1499191)) (node (lf 136354006221000) (lf 891789697402585100) (lf 136354006221000) (lf 136354006221000)) (lf 17249050849)) (node (node (lf 3959660571) (lf 1117015860944044056) (lf 3959660571) (lf 3959660571)) (node (lf 16980091037) (lf 738671709124853780) (lf 16980091037) (lf 16980091037)) (node (lf 106389051217826615441096736) (lf 8117540251321749930004) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3440943)) (node (node (lf 1826967) (lf 1008916274136809512) (lf 1826967) (lf 1826967)) (node (lf 113813212455051) (lf 111058459811914) (lf 113813212455051) (lf 113813212455051)) (node (lf 1957999) (lf 828755795293700138) (lf 1957999) (lf 1957999)) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 1135039055815114792) (lf 1368227) (lf 1368227)) (node (lf 13758980237) (lf 118754504335448) (lf 13758980237) (lf 13758980237)) (node (lf 1974511) (lf 945853783786258482) (lf 1974511) (lf 1974511))) (node (node (lf 11476770955) (lf 927820693310210064) (lf 11476770955) (lf 11476770955)) (node (lf 92487031319406406267060242) (lf 8265105211006091182126) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 48934106587207) (lf 891787498379329544) (lf 48934106587207) (lf 48934106587207)) (lf 68727329366077)) (node (node (lf 14161207443) (lf 1008892084880637976) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136281) (lf 8855446074954330406990) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510321755) (lf 738671709997269012) (lf 6510321755) (lf 6510321755)) (lf 3326217)) (node (node (lf 51131384569869) (lf 7379508363183486566428) (lf 51131384569869) (lf 51131384569869)) (node (lf 1671300) (lf 1004403882979688484) (lf 1671300) (lf 1671300)) (node (lf 1925283) (lf 7969822192339821985828) (lf 1925283) (lf 1925283)) (lf 3227975))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 131953475846196) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535523156041) (lf 6051198663690790535176) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389566517) (lf 972878680488017976) (lf 8389566517) (lf 8389566517))) (node (node (lf 112710479093899) (lf 100065222246416) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325255864371) (lf 7896134304032744914996) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777753) (lf 74774576201736) (lf 1777753) (lf 1777753)) (lf 1056887)) (node (node (lf 98966516703378) (lf 15033171992) (lf 98966516703378) (lf 98966516703378)) (node (lf 94905178124558541550665754) (lf 122610311200831) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369885) (lf 801722105317441556) (lf 8389369885) (lf 8389369885)) (lf 3473689)) (node (node (lf 121506572181645) (lf 11677319208) (lf 121506572181645) (lf 121506572181645)) (node (lf 1035941177416278150) (lf 1004406082942500914) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16577781927) (lf 972867687250853924) (lf 16577781927) (lf 16577781927)) (lf 3178833))) (node (node (node (lf 11208351879) (lf 548904) (lf 11208351879) (lf 11208351879)) (node (lf 58827831894059) (lf 119860189937736) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192777) (lf 7748371176069194350600) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577650871) (lf 108858899562566) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956871) (lf 8043591143241168617488) (lf 9731956871) (lf 9731956871)) (node (lf 64324987297813) (lf 8265069188806141919290) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901657) (lf 747674509326467084) (lf 8120901657) (lf 8120901657)) (lf 2023663)) (node (node (lf 31337759285257) (lf 1117002666804314136) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126002723126591642) (lf 74774576095240) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1826911) (lf 846758101591228436) (lf 1826911) (lf 1826911)) (lf 3326245)) (node (node (lf 188431) (lf 918833285130780712) (lf 188431) (lf 188431)) (node (lf 1777865) (lf 990900776048754758) (lf 1777865) (lf 1777865)) (node (lf 16040943787) (lf 7969840207837843128358) (lf 16040943787) (lf 16040943787)) (lf 3359067))) (node (node (node (lf 79791760605869320014209030) (lf 1008905279020367907) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11745452199) (lf 138552290541646) (lf 11745452199) (lf 11745452199)) (node (lf 133055269986450) (lf 801715508247674888) (lf 133055269986450) (lf 133055269986450)) (node (lf 8389615675) (lf 120953527566416) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956877) (lf 8043708236831480463376) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 8855446071655795523656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626206978131) (lf 972854491232206860) (lf 67626206978131) (lf 67626206978131)) (lf 2105593)) (node (node (lf 6107127819) (lf 927827290380107804) (lf 6107127819) (lf 6107127819)) (node (lf 516151) (lf 1004406080929234964) (lf 516151) (lf 516151)) (node (lf 141302345474265) (lf 81371645968404) (lf 141302345474265) (lf 141302345474265)) (lf 3227955)) (node (node (lf 2214830097) (lf 927853678659469352) (lf 2214830097) (lf 2214830097)) (node (lf 129207314768011) (lf 118753631862864) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449731119) (lf 93465736773674) (lf 7449731119) (lf 7449731119)) (lf 3309923)))) (node (node (node (node (lf 1204363) (lf 3539321) (lf 1204363) (lf 1204363)) (node (lf 10773132748219717271556) (lf 112161863598126) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1695823) (lf 122610311331932) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 97864320155698) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476885643) (lf 6641530507245635469328) (lf 11476885643) (lf 11476885643)) (node (lf 133603213615283) (lf 8855274923874838855732) (lf 133603213615283) (lf 133603213615283)) (node (lf 103367511432038939215052822) (lf 909801899304763400) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 114852675792889672658288700)) (node (node (lf 1220629) (lf 109955994943512) (lf 1220629) (lf 1220629)) (node (lf 66524279021593) (lf 9298239990318203011150) (lf 66524279021593) (lf 66524279021593)) (node (lf 6241869901) (lf 6936723450620822208532) (lf 6241869901) (lf 6241869901)) (lf 3293453)) (node (node (lf 85837127663780156267462668) (lf 8043591149838238384156) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 98530627489893313900199942) (lf 90166329475108) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693605) (lf 7969840206738331500580) (lf 7315693605) (lf 7315693605)) (lf 3375433))) (node (node (node (lf 1155205) (lf 10939924496) (lf 1155205) (lf 1155205)) (node (lf 1035923583015338118) (lf 112162400469046) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53331750412361) (lf 7453151213295266594824) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147479) (lf 972878681830260792) (lf 8121147479) (lf 8121147479))) (node (node (lf 702640716170477700) (lf 117657408552976) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 29140480991253) (lf 9298086853637220974644) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973401625) (lf 6936642381429482881036) (lf 5973401625) (lf 5973401625)) (lf 1007727)) (node (node (lf 1237015) (lf 900818886352863256) (lf 1237015) (lf 1237015)) (node (lf 138001394393267) (lf 1004392885984198664) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709890977949) (lf 828743700665794580) (lf 123709890977949) (lf 123709890977949)) (lf 3440925)) (node (node (lf 8117288054694580748428) (lf 13422362664) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 48933703852103) (lf 945857083193573432) (lf 48933703852103) (lf 48933703852103)) (node (lf 16711999689) (lf 765703201487142950) (lf 16711999689) (lf 16711999689)) (lf 3293521))) (node (node (node (lf 13356032135) (lf 12080930868) (lf 13356032135) (lf 13356032135)) (node (lf 1053944579064422562) (lf 138551887888456) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 101553901350691461298487368) (lf 6272640657369000624136) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 113643749955258445950812216) (lf 972888576092667978) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13892706443) (lf 8264979093723850162192) (lf 13892706443) (lf 13892706443)) (node (lf 103916265447573) (lf 8855355999663247949896) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426767385) (lf 801717706734059532) (lf 66526426767385) (lf 66526426767385)) (lf 8658067577)) (node (node (lf 84628054144109948558278664) (lf 1080977167783411736) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 68723570860061) (lf 76972189941772) (lf 68723570860061) (lf 68723570860061)) (node (lf 778319) (lf 945837291111841812) (lf 778319) (lf 778319)) (lf 3424553)) (node (node (lf 1319067) (lf 1080962874132037672) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 111057050402890) (lf 1663051) (lf 1663051)) (node (lf 1126030764498567338) (lf 945847186716491814) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3490139))) (node (node (node (lf 79174032212100) (lf 1080976071694614604) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452263) (lf 123159932829786) (lf 16040452263) (lf 16040452263)) (node (lf 7852466259) (lf 7748461248061741924360) (lf 7852466259) (lf 7852466259)) (node (lf 16980599003) (lf 972892975481421906) (lf 16980599003) (lf 16980599003))) (node (node (lf 10805715081) (lf 9298086833846011674640) (lf 10805715081) (lf 10805715081)) (node (lf 135802102669491) (lf 9298276015816687157320) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439179) (lf 8117540246923703418892) (lf 121510733439179) (lf 121510733439179)) (lf 3162371)) (node (node (lf 12550643867) (lf 98966515908636) (lf 12550643867) (lf 12550643867)) (node (lf 2105533) (lf 1004413777510744084) (lf 2105533) (lf 2105533)) (node (lf 1153045214564941984) (lf 7969741127546529169444) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3473719)) (node (node (lf 6509830161) (lf 981897974504865832) (lf 6509830161) (lf 6509830161)) (node (lf 1053962173263995018) (lf 7248535632) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16175194287) (lf 828760193340211250) (lf 16175194287) (lf 16175194287)) (lf 3342701))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 90119) (lf 90119)) (node (lf 15100813457) (lf 1080981565829988392) (lf 15100813457) (lf 15100813457)) (node (lf 44535388921869) (lf 990907373118521426) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974385) (lf 8117414167024857743410) (lf 1974385) (lf 1974385))) (node (node (lf 1138699) (lf 1080987066810892384) (lf 1138699) (lf 1138699)) (node (lf 1974417) (lf 136354475212896) (lf 1974417) (lf 1974417)) (node (lf 7852499033) (lf 7305757404690416893960) (lf 7852499033) (lf 7852499033)) (node (lf 16846250171) (lf 118755041312856) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570453523) (lf 9150593946049359642640) (lf 5570453523) (lf 5570453523)) (node (lf 1107986675685179542) (lf 8855446073854818779212) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 138003407855771) (lf 6272631656766815633428) (lf 138003407855771) (lf 138003407855771)) (lf 3293443)) (node (node (lf 14698373275) (lf 113260167282716) (lf 14698373275) (lf 14698373275)) (node (lf 614467) (lf 972858889748545556) (lf 614467) (lf 614467)) (node (lf 942183) (lf 6936777502612443775012) (lf 942183) (lf 942183)) (lf 3391803))) (node (node (node (lf 872488965) (lf 3473789) (lf 872488965) (lf 872488965)) (node (lf 98967120789636) (lf 102266661453876) (lf 98967120789636) (lf 98967120789636)) (node (lf 113813078204559) (lf 5460866824533992112136) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 97864320385074) (lf 16846315699) (lf 16846315699))) (node (node (lf 81000833945388945089052676) (lf 810727101253877776) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8929043885775664726162) (lf 9298059832039456702516) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116164807) (lf 74774575972360) (lf 135804116164807) (lf 135804116164807)) (lf 140754468946140)) (node (node (lf 3556974613) (lf 136347495235608) (lf 3556974613) (lf 3556974613)) (node (lf 16711622837) (lf 9150593984532266614870) (lf 16711622837) (lf 16711622837)) (node (lf 8389402717) (lf 6789167512429386874900) (lf 8389402717) (lf 8389402717)) (lf 3490065)) (node (node (lf 121506572230797) (lf 8265069172313467502620) (lf 121506572230797) (lf 121506572230797)) (node (lf 113812943986823) (lf 1004423674189283364) (lf 113812943986823) (lf 113812943986823)) (node (lf 1958119) (lf 909817291930681380) (lf 1958119) (lf 1958119)) (lf 3244363))) (node (node (node (lf 2617319431) (lf 1335320) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174537) (lf 138550679928886) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843434513) (lf 666607519426314248) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130791) (lf 990895278289190972) (lf 16712130791) (lf 16712130791))) (node (node (lf 918820095555379332) (lf 138548129792016) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 64325524332597) (lf 9298140896832749518900) (lf 64325524332597) (lf 64325524332597)) (node (lf 48934106505241) (lf 6789140486433576091660) (lf 48934106505241) (lf 48934106505241)) (lf 2105595)) (node (node (lf 12282159251) (lf 1080962874132037656) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 945830694914506760) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890863261) (lf 7305757411287486660628) (lf 123709890863261) (lf 123709890863261)) (lf 3490079)) (node (node (lf 270363) (lf 15033172008) (lf 270363) (lf 270363)) (node (lf 12101460473106039095304) (lf 103360469008444) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16644882632) (lf 7453313359374526644262) (lf 16644882632) (lf 16644882632)) (lf 3424597))) (node (node (node (lf 22541666230281) (lf 13825761358) (lf 22541666230281) (lf 22541666230281)) (node (lf 25841409253391) (lf 131955086458956) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033618214931) (lf 7969741112153366380552) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130745) (lf 111058459918410) (lf 16712130745) (lf 16712130745))) (node (node (lf 1187857) (lf 8265042144118633463824) (lf 1187857) (lf 1187857)) (node (lf 828761849185206420) (lf 9150512912042392404040) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 136904298930377) (lf 8117396131735627300876) (lf 136904298930377) (lf 136904298930377)) (lf 8657969249)) (node (node (lf 1269787) (lf 1008926169741606936) (lf 1269787) (lf 1269787)) (node (lf 139100906021021) (lf 1004423672578670604) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843297) (lf 7969939277134040809492) (lf 1843297) (lf 1843297)) (lf 3260715)) (node (node (lf 1269903) (lf 900822184887795752) (lf 1269903) (lf 1269903)) (node (lf 99740291233316286277107722) (lf 990902975072010314) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429788193594314408012) (lf 972868786225610790) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3440993)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 1080987063388209192) (lf 352291) (lf 352291)) (node (lf 59928820162573) (lf 122609640308818) (lf 59928820162573) (lf 59928820162573)) (node (lf 13577380161132323242064) (lf 7969903264829696196658) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5033517067) (lf 79167521751056) (lf 5033517067) (lf 5033517067)) (node (lf 32439150206995) (lf 138555109113976) (lf 32439150206995) (lf 32439150206995)) (node (lf 12544308438262711205908) (lf 8117414143935113560072) (lf 12544308438262711205908) (lf 12544308438262711205908)) (lf 68727732084845)) (node (node (lf 12013707411) (lf 10469212184) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813337) (lf 9298122896727891165262) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029609626) (lf 7453223277486374420500) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3211529)) (node (node (lf 33537050976269) (lf 131951865233436) (lf 33537050976269) (lf 33537050976269)) (node (lf 13691846788) (lf 81371645861908) (lf 13691846788) (lf 13691846788)) (node (lf 1990887) (lf 801730901410463780) (lf 1990887) (lf 1990887)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 117659824472116) (lf 1368103) (lf 1368103)) (node (lf 1071978770998050958) (lf 630578719991365640) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727597867061) (lf 891813886658396216) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9887797112474236461060) (lf 1008885487810969616) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 33538930286643) (lf 8265060178308352278580) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798002144061571222) (lf 972852293551194120) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 139104999932092)) (node (node (lf 99516339626117) (lf 13690830872) (lf 99516339626117) (lf 99516339626117)) (node (lf 67624059232299) (lf 9298167939321234718810) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725987057693) (lf 6789203541226405904404) (lf 68725987057693) (lf 68725987057693)) (lf 3375385)) (node (node (lf 103914654638221) (lf 9298140883638609985564) (lf 103914654638221) (lf 103914654638221)) (node (lf 118211393151111) (lf 91267250511910) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911047) (lf 90167738761252) (lf 16040911047) (lf 16040911047)) (lf 3440975))) (node (node (node (lf 10134560903) (lf 10469531676) (lf 10134560903) (lf 10134560903)) (node (lf 1333096278779019272) (lf 138550948364346) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 62128917192781) (lf 6936714436824497684488) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577880247) (lf 972880881390387260) (lf 16577880247) (lf 16577880247))) (node (node (lf 3154239499) (lf 7527082309176361648144) (lf 3154239499) (lf 3154239499)) (node (lf 33538661720085) (lf 8265105215404137693238) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510288921) (lf 738667312487628812) (lf 6510288921) (lf 6510288921)) (lf 2056439)) (node (node (lf 14429905047) (lf 963880277192015896) (lf 14429905047) (lf 14429905047)) (node (lf 1126003273486450858) (lf 990866691188293640) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1008927827197264028) (lf 7969840197942238478356) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3227941)) (node (node (lf 221207) (lf 900815587817930792) (lf 221207) (lf 221207)) (node (lf 13490512009) (lf 122608834707526) (lf 13490512009) (lf 13490512009)) (node (lf 7315742763) (lf 828753598149492774) (lf 7315742763) (lf 7315742763)) (lf 3424599))) (node (node (node (lf 79790579942186610048679940) (lf 16107462768) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11142328850567594852390) (lf 123159127523406) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 133605361344659) (lf 765686708812726280) (lf 133605361344659) (lf 133605361344659)) (node (lf 1153058410315055288) (lf 990910671452045392) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10035389081661512728588) (lf 8265060158517142978576) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 31339772796967) (lf 8265123239698251857992) (lf 31339772796967) (lf 31339772796967)) (node (lf 1117015867454570696) (lf 909804095912099852) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 2105597)) (node (node (lf 6107144219) (lf 1117024657037197336) (lf 6107144219) (lf 6107144219)) (node (lf 139100905971869) (lf 1004392886789505044) (lf 139100905971869) (lf 139100905971869)) (node (lf 106390194929471084095537184) (lf 972858890620960788) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3457327)) (node (node (lf 1826959) (lf 1080973869248479272) (lf 1826959) (lf 1826959)) (node (lf 129207314784459) (lf 122609103437898) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211023) (lf 7969822195638356869162) (lf 7584211023) (lf 7584211023)) (lf 3539297)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 98967723868206) (lf 1400995) (lf 1400995)) (node (lf 121509793849485) (lf 122610042896472) (lf 121509793849485) (lf 121509793849485)) (node (lf 2105585) (lf 972875381953134642) (lf 2105585) (lf 2105585))) (node (node (lf 13624254603) (lf 1008885487810838544) (lf 13624254603) (lf 13624254603)) (node (lf 102816619602099) (lf 7379517383576880857140) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038939215151174) (lf 891787500258377736) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 68727329235005)) (node (node (lf 12013756563) (lf 1080949679992307736) (lf 12013756563) (lf 12013756563)) (node (lf 31339638497305) (lf 9150593980134220103758) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332555817037) (lf 738671710534139924) (lf 53332555817037) (lf 53332555817037)) (lf 3178765)) (node (node (lf 85837127537679366701088780) (lf 7527082315773431414812) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630279) (lf 1004406082002976804) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 828752498637864996) (lf 1990819) (lf 1990819)) (lf 3260743))) (node (node (node (lf 1122437) (lf 3539327) (lf 1122437) (lf 1122437)) (node (lf 100617059360903) (lf 136351522422836) (lf 100617059360903) (lf 100617059360903)) (node (lf 53331750412365) (lf 6789068426640514777096) (lf 53331750412365) (lf 53331750412365)) (node (lf 112434676557187077582389300) (lf 101162318168120) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 86321394720901) (lf 109960827043856) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538661834789) (lf 8043708256622689763380) (lf 33538661834789) (lf 33538661834789)) (node (lf 6510288983) (lf 6051198665889813790732) (lf 6510288983) (lf 6510288983)) (lf 1056879)) (node (node (lf 98966046916740) (lf 16107044888) (lf 98966046916740) (lf 98966046916740)) (node (lf 94905178124558541550600218) (lf 666607518017028104) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718491165) (lf 6936804515414115024916) (lf 68725718491165) (lf 68725718491165)) (lf 3490073)) (node (node (lf 121508719730837) (lf 12080021544) (lf 121508719730837) (lf 121508719730837)) (node (lf 1035945575462789254) (lf 1004423675128807474) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15503777959) (lf 990882085760368676) (lf 15503777959) (lf 15503777959)) (lf 3211601))) (node (node (node (lf 13355835527) (lf 109962102112296) (lf 13355835527) (lf 13355835527)) (node (lf 10994736874783047434250) (lf 123158724870216) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53331750363153) (lf 7969732104954111623176) (lf 53331750363153) (lf 53331750363153)) (node (lf 2039929) (lf 108859436433478) (lf 2039929) (lf 2039929))) (node (node (lf 11745239183) (lf 8264952072126085890064) (lf 11745239183) (lf 11745239183)) (node (lf 101716973740197) (lf 8855446063959214129210) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526963769417) (lf 7969741114352389636108) (lf 66526963769417) (lf 66526963769417)) (lf 2023647)) (node (node (lf 48929945329673) (lf 1135017065582231576) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548349) (lf 122604674252808) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 891794097865015316) (lf 794719) (lf 794719)) (lf 3162407)) (node (node (lf 516119) (lf 927840484519739432) (lf 516119) (lf 516119)) (node (lf 14564270217) (lf 1004423676470984774) (lf 14564270217) (lf 14564270217)) (node (lf 16846250187) (lf 8117414160427787976742) (lf 16846250187) (lf 16846250187)) (lf 3391835))) (node (node (node (lf 79791760605869320014209028) (lf 1008905279020490804) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11745452175) (lf 119861129461846) (lf 11745452175) (lf 11745452175)) (node (lf 133055538421906) (lf 6936804508817045258248) (lf 133055538421906) (lf 133055538421906)) (node (lf 8255135803) (lf 120954064437328) (lf 8255135803) (lf 8255135803))) (node (node (lf 88520417976457) (lf 8265069165716397735952) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407757334) (lf 9150593976835685220424) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961290) (lf 990868890010124300) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 17248952545)) (node (node (lf 6107389979) (lf 1008892084880736284) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 891794096455729172) (lf 516143) (lf 516143)) (node (lf 1153045214564942040) (lf 6789149506826970382372) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3277107)) (node (node (lf 6509830173) (lf 1008918473160097832) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173398221003) (lf 122610042732624) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16175194347) (lf 93466273644586) (lf 16175194347) (lf 16175194347)) (lf 3178861)))) (node (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 10773348927599102173218) (lf 123156980039726) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 44535523139655) (lf 120954064461916) (lf 44535523139655) (lf 44535523139655)) (node (lf 7718199347) (lf 945853786067976242) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624500363) (lf 7600761199080276983824) (lf 13624500363) (lf 13624500363)) (node (lf 133602810945683) (lf 7527172400960118521908) (lf 133602810945683) (lf 133602810945683)) (node (lf 119311441748167) (lf 945830694042075144) (lf 119311441748167) (lf 119311441748167)) (lf 114852675792889672121417788)) (node (node (lf 29138736029715) (lf 113254932480024) (lf 29138736029715) (lf 29138736029715)) (node (lf 11511308765289616048152) (lf 8265123247394833252438) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8389369947) (lf 7453232284685629177876) (lf 8389369947) (lf 8389369947)) (lf 3326221)) (node (node (lf 85837127663781805736230924) (lf 8264952078723155656732) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 98531217785703672605851654) (lf 122606553006116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564517) (lf 8117414159328276348964) (lf 7852564517) (lf 7852564517)) (lf 3424585))) (node (node (node (lf 11074183301) (lf 900809545336029200) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981061849222) (lf 113261912113206) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62127843434569) (lf 666607517010395144) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147447) (lf 972878682367131704) (lf 8121147447) (lf 8121147447))) (node (node (lf 7526974222789667537028) (lf 119856431841296) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64324987412517) (lf 8043744285419708792884) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287348809) (lf 666609716033650700) (lf 53332287348809) (lf 53332287348809)) (lf 974959)) (node (node (lf 3691192343) (lf 918833285130780696) (lf 3691192343) (lf 3691192343)) (node (lf 103916399583387) (lf 747672311309844488) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766861) (lf 7969822183543728963604) (lf 139103053766861) (lf 139103053766861)) (lf 3490077)) (node (node (lf 8117414157133615939732) (lf 13690830888) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 44535120453641) (lf 1004421476508172344) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712081609) (lf 6789203551122010554406) (lf 16712081609) (lf 16712081609)) (lf 3342673))) (node (node (node (lf 7305658333200028598407) (lf 12215148598) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053937981793255562) (lf 113263388508236) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 101553310987325458780586000) (lf 6567788562548890320904) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13872496543863466033208) (lf 111057922818122) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11745222791) (lf 7527172381168909221904) (lf 11745222791) (lf 11745222791)) (node (lf 101716973625493) (lf 7896134315027861192776) (lf 101716973625493) (lf 101716973625493)) (node (lf 103972048137830297584074776) (lf 801717707270930444) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 8658067569)) (node (node (lf 84628054252200188107210772) (lf 981902372551442456) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723570810909) (lf 945832893937762316) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843423) (lf 972858889278717972) (lf 1843423) (lf 1843423)) (lf 3457321)) (node (node (lf 1319063) (lf 1135006070465789992) (lf 1319063) (lf 1319063)) (node (lf 50033081294923) (lf 122609103142986) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930667) (lf 972868784883367974) (lf 68727060930667) (lf 68727060930667)) (lf 3539291))) (node (node (node (lf 900799099506311300) (lf 1008919577168183374) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131403384971407) (lf 131956025983066) (lf 131403384971407) (lf 131403384971407)) (node (lf 5973368853) (lf 7969822176946659196936) (lf 5973368853) (lf 5973368853)) (node (lf 16980598971) (lf 972892976018292818) (lf 16980598971) (lf 16980598971))) (node (node (lf 720655664502898824) (lf 8265105194513416765456) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717107859607) (lf 8265069198701746569292) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139091) (lf 972854492574449676) (lf 138003542139091) (lf 138003542139091)) (lf 3187075)) (node (node (lf 14698127515) (lf 100066027552796) (lf 14698127515) (lf 14698127515)) (node (lf 1515681) (lf 81370236452884) (lf 1515681) (lf 1515681)) (node (lf 1153045214564909216) (lf 747687705345048612) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3506487)) (node (node (lf 10805813393) (lf 1008919572671741992) (lf 10805813393) (lf 10805813393)) (node (lf 1053962173398212746) (lf 14966161488) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040943823) (lf 7969822200036403380274) (lf 16040943823) (lf 16040943823)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p25375 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x76a385c74303b504263958108801b1c2c00647078e0e0032381c70300191bf637e800c8e7707dc2ab85710fca209439d816d0332208c33a869d0fc620bc3c282c106693e360208394866b0dcc19a433786e60cda27cc55909f1125e2ad84968937156c24d44998ab6126224ec55b0939108e2ae84229d2b112c74a43e3870e0f8a1f3c38707cd0f861c383e08adf155c2b7456b8aae15aa2b6c5570ad93e0e10b8f828aff157c2bf4f61842e3d8201dc21300753cc60fe8f30996717446594f1f8c523c7a770c59d1dc13bfe1b98efe87430e141d044338aca10ca12dc21704b5097e10b825e84bb085c12e45098ac2142274fc2191d3d10b62b2842c8857159421544318aca10c211fc215047d08ee10a823a848308541204261842e0982151c21905450a9e10c82a68473085411c44b38ac612ca258c563096112be2b184ae8557086415542a584320a92154c2190551098e10b82628957158c25544ad8ac612b22bdc55f0af514462b085108a1b1584286450b8ac2142a287c5610a1d15e62af85788aef157c2bb457d8abe15f27a6c2171e9908ae109822a9d97158c76541c58432071217fc21505fd3e2e0db81349f13057c7c3c7e70e67205c3994f858b5a08fa3aec8170eb91f463f687d08ef7205c3bd4f8384ee026412f475b9e2e1d6a7c0c05501b608f27bfc05d0b6e0ee206fc2190cfe19e415540db81be036c0114f7d9e263da27bdc16d03313de6372855b1ee611943ea87d7105e20943f187cd1e76072424d4f778dca13342948f691eeb07dc3f781990e831e3c3a04f7382ee19dc23284f89ee319fc1a745738aae15ca7b7c037072537562d685c69a47348c6ea818f19ad3db626a84cd097625822fbc5f90bee16627b5c7e7102b205c40a4f698aae07dc294856e9ecf16b42e14f658d921b3c3534f638c523d8a1d4c5630ca20ea42584f63823611d27b0c5db0b313b3e01e8ece9ebf104c1ca4f5d822211da7adc5630abe13aa7acc5b50b621b6a148c21105213d5e08884749df71bac77d4f558dde0e0a389c7e10e253d4e2d583b48f2708542d6823a8ed718443c9876a9ea3032c1394f4f82fa07027a6c5db013e09827a5cf411e93083c04482588aff1bdc2bf4f4789ba2baa7a2c4c90986131c57b4f438b9e083c0448f2f04b23d063b187169967083c04782588457010c11542278c2e185436d403b8076089a656c043045132ae655848d090632b2655ccab090a32ca79fc58d0b1e1a2a751c5b71d453cf609481989e7713342b7442f8abe03642174f398df608241c14f378df615f279ac5f11e671fa440388050c213cc62ab86e708b615c2797c0891dc53cb62cd86950bd13cae2ce85cf041e022477082570ec61d2a793c0c70dd21b6a791c6fb1e453b76333866b0db51ea62e8808f0b3e00bc3d48edd0fc21d4a3d4c3870e3a1ea47934f29811e095a793c3e5088e02a23b9c81f0ee53c9610982df007e08aa791c55f041215fa790c0d901fd3c7e08d847885eb0dd417a4f1d812e0fe278dc17f02f60fe278cc5631d52008c0bc81f09e2f20bc3b54f158aae15c40cb8f138fca3c46412873a9e1f136c75e40c78cf619e42cc40c381860044063423d842a08f2751c2151d453c361228dac9e1707440774f098cfa150c3564f078be21842782c5f1046209ca75ac56501c63ad2781c09707f91fae3f687ea9e0300ec1144eff8cee05dc19a4efd8d0e3bee2fb86da9df3158434486da9def01041c841c58c52046c15341c3838607740e243a18b4a012c1d04ef5848a3bce1108ef180e23bbe3a6870f90421c3a776c0f900f93bae07382889dd31bac3534ee78ff21d3a772c7cb105e1cba771c027081e03a40544ee1841600bc1124edf8b9a179276ec20b05a2089276dc5cf0bc93b6605e81a1035607c23fcc80f0ff103de0d780f701793b5e0c581329dab19540a783049da7005c008807e9da300441c94ecf88320e52766c59f05aa0892765c655029e12ba764c1f703b615bc3a1882f0fc51cb63a887ff0e591e8e3d1881f0e2d3b1e01e83909d8b050431e8ec382c63b063308ebf8e6e1fb440d4ebd86ea04fc31f82f7027719843bc882f102104d609d80130269021604a80bc8107021400780828bd7157c2bf45e78cca19a436d42ff8b5a0bfc02c823e8b0317ac2c085e69d773adc0984eb987aa0e4a75bc10d021607c275ac603085d1ac62b2860308651abe35786c70d613ace2b2842e8f331f843cc4eb18bca181c2e24793905e20023c8c81f0f451bfe37f87908ec7207c3b147778e021e92382c7050eed1c0638087929d5f043c09c47098e121ea23abc81f0ead08a610982288eeb1dd43b2c80f0ec908b6109822c9d5b044409c4eab8fd21c9640387249d5305240a680229d4f052c0a380229d4b032c0784ea380ba08fa750c56107d210ba74fc2d9021e0a9a74ec4cf099a12dc4b24e9b83be07940e04e9982f605fc1fe4dfb83c2079c0e0422184160882157c2af1bf63a6c6d082b11c110abe74c82c7055e0b0c6c74e9b856a0b2c6c34dfb9bf63a6674c82bb05a2361274ccd99056e38026fdcd911bf60afc7164e9795b6116c46f4e9588aa10fc57f4e9395ea11444744e918892113421a88f69d1700f47454e8f807204e2746ce8d1d1e009c0158cb69d1f3a3461a802f184d3a36014802d006230a2745c4150729) (q (ReplayFast.packedGroup 6 0x57a81fc6e1207d41ee06980d5004540563769014a0f305b483bc675066941d610487dca0e7194c1845071840615ea837c2070bd540260fe8445201141b60fe84570ae541ae321814505ed41a6297819aa0cf050431e849a8f131dec3c44f2985160ba23f7c44312611a8679486a08f031e043f75055862a41527a3c315027e18fc17b4f459e8a25b44a884c512c13d167a28f47164d41965438a5709ba24d282dc4cd0996255282cd05920b5418e0c98195198141868308a830a36264a830c5190a5e262a82cc4d920b1417e0a784b29fbf07ec7ef505d83f6058a82dd05b15da136c4a7505b8982130c4aa505989ae12fc4b250578c7a197282ac13f0f9104660bc81ba822b046408a81f08f931b940fd84db1fbd1f0e24787c30f921f5439c84f9039e057280bc17d03e1401607085fb202d2c6e0be8352921705fc1f7850e920f01a480248fb91f62cc44858445163523ee47d845b088e2c5a47dc907088623ea829c60301c610c281cc1452071414602081369f9f19dc7e7504f886e114422488e09d5702940fa84511fd63aac077415383fa155c07887210e4a1c2c3f481530ae53bee2ab84c302823bec2b9504d808e08d2825c06902c541262ec8260a08f048c0f98198a06340c40cc50458d9e193c32a8f570a191ec63d887e89dff0a3477f5043821e0a8a820c14f096140fe2b7903d9e521a72362c7810d8940ee0ea80f0a073190c17a503587d240d281bd02f02c53f967f287aea06b1b1c365850f2067079c75950318e7e1e2a817c7330e5540b601c80bc8e7714bc39d502b82de13e2814c1e70a1d1c1e3ae824e82d3096402387070ed104860908168a04f1e9c3815025838637ec0e0902501fd3f9e1018fe6a04b00d403c817aa0473adc09b5021806a407e026807c871f00dc1c7501d8b660eda7dec67d1f79406e01a8136a033061c1a85017874e10c280ac5450af9404e0928196a0231f5c3f2500f8406151c7f3500d88ca13da805c1f900ce03c2804c0cd01dd3e5e3768f96a00f02dc78c417b82f205ec0115005827e058a801c17f038140060358f509fff15cc7c381649ffb1b2436786ac9ff717a47fcc71f0ff93fde1ef85f50841188e31186da9feb17d41384ff38fd615ca7f8c67d0a761ab27f7c6fd1fdb1d2c112464183ea3fac1ae86409fd714bc7f4c6e107c93f9e37b857c9fcb1f3c24e4fe380d203c27f0cf990c1d3f7e2b98f8702c53f7637685451f353f6e03484d901e63f6675585729faf19dc1ef84fa9fab3a9c1834fd381a2108a7e8c6890a2120de092815e82d305a40cc482b8c86051424e46418cea05b41b9852f0dc207dc2ab87e30fca1e14788880d066e0cd40cc819b0d3e1a7441b80890b9e187408180a50bca1fdc3b187730e8e095c14886410be61d223a0c74110553f3e0bb84fa9f9b07440754fcb8b5a014411e4fc98b5a08f27e3c14102c53f160bf850e9f8716dc1db4fc183ce03fa7dfc67309f53ef61f4850e9f7716747dccee11dce17a27dbc3e91d693ed610185470af93ece0c386890a1d3ec61d1842c9f5f04940cc461382ba1ce43ef460d8c261adc3064fad83ee0f927d5c53d0af93ea62f682709f2f15247cb4fa78e4a03c27d2c6e70bde3e8e7cc86109f43025c0624f9f83363c4c1f24f9d8bde0e642114f9b840e15f27cccf810ae53e5e101857c9f2b0e641e34f93809a01fa7c8c16f0ce63e3e23284f89f0b17bc3084f818fd620227bcc72901e13dce2fa827290171d844054f5181e23cee39486109e6f19cc27c4f29901a1f9278acf311d5603c2787c2030bd508b601f822c9df71c2c3f1404d809a013c0f84ef583b61fca394c72910153b662fd84309d9b0e8c2584ec9819a03c2762c6e10a5e15ba75ec11b0c520aa241bc69d0b361a7a41ac0391db120ce2ab8ec8906308547c2482f8c7a3de2416c1f71e2920960158ef4904713247624821842a3e0240fc6e51e75205e18a8ebc901f0c5478748078ab23dca3f6c67b1df51f861bb8f508fbb157c79b478f8ba23ca22b8c0311d9903de01980f6843b082c10e427186ee09c212cc20f04b1095e107825687cb155c2b8439b870a0e6a17bc37505ed08d6106823484670834119427386ee09ca136c37704d90a561c383e484df0ddc13742238416088a10fc20b043d089610582248423084414a429384220a4a1cec38507390e7e1c2839e88d30e2423444fb8ab213ea210c55d084113de2ac84f68e871e3c3a147818f1e1e023b0c78f0ec11ce63c787388e531e3c39441db8fda076a39fc7ed0e7d1ece3f687b28f1b1fb43ee47278fda1c9a39bc7ed0e6d00363c6800c8eab1e343aa471f8f1a1c7a38ac78d0e291c1e3f087068f7b1f843de471d8fc21c72402c80710091ec640387b08edf201c3b7475f900e1d7a084c81702111f1e40b87c68f9f205c3e7479f902e1e7a406c82510451f5e41287d68f8b20943e24787904a1e1a3a4c82f0e911c2e417870a8fab20bc3ea47cb905e1f2a3d6c82f0f591e1641787848ef320bc3bc47ff8ffe20323e9c7ff0fa51e0e3ff87828f73203c3dc47a7901e1e9a38dc80f0e351ede41087b68e8f207c3a346fd903e1bf23e0c81f0f811b1641b86c48feb20c436247f3906a1b123f8c8330d891d2641686c48b171fcc2c547478fe2162a3a2c7f50b15076e3a381da8e871d240ed472b8e8a) (ReplayFast.packedGroup 6 0x10146214fff83f63ffa77dc1fb1df53f6e0fc8fdaa2e7152c35747a9880e1ea28b5c64d22e543ce26c916aa1b7091c86d49058dba2412834c02721e53db60fb9068920f07e4483482f898220ba39dc35b0e753a760fb8e9c92db3db44b65079805e08827fbc0d11fed3f5e0bb8fd69f3b10fc7ce4f918a423e4240fc557103d3c161bb8f04901f1b944074fab86ba41e2101c2031f55242e2a0890a9fd707dc7f54fbd8a7e3ef23eec2050fb91e3e107878e8ae3082c2b8517781b23b627d0c03d082a3e828bac0890b9e095a170c4fd07f900fe01f81b705c204e28b9c5971d52008c1d584b0a04b07fc81250f587da037421650418caa410265ac5a70b521b6a570c5ad21e924162668cb491eb18fc17a47b187ca1ec421148e591ea2bbc472844515c123a648288e8a2e305fc286516f840615e247ac8f508ae110458848f5920210f447a516d85920b3462d516b80da0c4482e516780b60eca482d167120a110422c8b14920b459c47b843f120945a62e983fea2cf115c22a843d11f145962d783b49d23015c0f848ef9d224594477844115fd459622b843d11d92c1e583845708aa11244784b07960e241422588ee960f11642268b06a2c707fc06a81f0a2c30c8c11d476b8b9e1daa8afcc6f185e32947958c52a2bb188c154515b8aca03640f84e9d8a3615ba593c5570ab62c9a4b6ce9d12da3a7425e8b26a2b317fc2cc50358a720fa481a857d03ba078428786d11d65455e1048578a2ab1b2c36886a6a2a707fc05d8f20a2a308041c150fb8bde43ea8a7c1f70331453630e8290a2970b541608b92a293110c5295147859226da8a2c7cb1021450e8a18b93059e2ed28a1c2bd05722e5a8a0c27506a5430e01490c2a27f1aa42a8513d803a0ffa89dc3cb225144e61dd8392a26f0b6487e5135812a097a589c527162543de89a90f7128944d626084db12853bb602880331dd944ce01e83929e3b15842b284151e3944c600e8011026544be2228a74904b011c412512d855a04d2895c41f223944260c59108a253157c2b184e8a17b42f48335127a05e05727ecc445019a07f47ec80f0a24b043c1545123975a3dfc5eb51219f02183a88fc65b102a1fc288ec04b0b4a0e7a88dc1fb0dca15bc88ccf6b0cc1445e0a081fb09861b8488acf890add444e18e882283731b4c366855f0ac210642a6854f03721aa21e7c5630aca014c1e783b2a2231a5451c510f8ac21594886c09f0bb60ffa885c413220544263468550a20f005c05e510581d2107c44a51038ac215941fc910180220e5287fc5630ac23c7a87ec10f026d3fd60688ff4a11b1b4c36681b70d512b7e0fb8f3307c9238e2af85650ac642344718aeb088a2b7a388c71b0e2143ee373845b1e663cc287bc4c9158143a62b18561219b044423950b585aa088a7e1c689030e0d4a7e0c05d1f8532d62ab85270c5a207c7b5865c995707747e04c9d8de63e6a3c3c04b0465162e2d690e8866b1fd43c38334871300dc021802508c643dc200838b0712162c62d847f195632c42098ca7196a32742ce85cd0116310c77082c902523214056866d0e3e17243fe90cc9887022c2e690b49877164c130458b890a0e2687b838b080200dc0218041001e0e2461a8c470416167c30d8c43082630fc6228c3d0b9a162c758905f083a107c1da8c3a9d631e443fb8eb08b1717342d085ab0b1630ec3d3841f20bd310e0208037188e120462150f7806e010487b8c47008200dc1c683d508fa310287cc6510b3143de1c6803707aa121423f8cb0a1eb09d411e50f3881e03a405750f18116102c05450eb89e243ac877c6f10db543b60bf8510a1d713c432484e8a0bf022c2e6905ea1d30be411f50e78cfe1aa282fc40b05291fce36786c90d511d9e32a905e8e0b041c15b82930fe608922c1c031065a040c12c87670ec61c143a582930b0608923f9c7730e95076e0ed87f2a1cb055c03950e380160a4a870c1110265161e2c38290a1bf100406250dd8eae08ca86dc04702aa01ba86cc58f0b8d435e10f90d59dce17923b5c0890e961d4c3a787630e3a1fe412b80a91dc617942f485f10dbe1dac3f0509d865a4272869c777052943460078392a19f06cc06250cd8c0e1792865c77b0e55432675f815ea18f012403950c5801e006409b50c3809205540394241854a0a8c2c780190481430604480a8a17f176c04f8262a17b1f443f950bb880a179285cc00f07213fce2e882948eff3fcc3bf50b7801e0e520edc55d01a2076a827d04f1d222b8c21d88e6a16b1d2c3a9874f0f221c743fc82950152111c2f250b382b601ca858c08b0ea61c7405650af811602b2856c3d50b911ffe3bf873702bd18de3a887ff0c6d42ae1ea838ca153046c31482aaa14f0f641c750a587aa3b1a851c03d072942860208eb8a13f4264054509d8006001412c8775052508a601f8228a13702240564f498b9e3d2284cc71b0e9d3a3e0da8e8ea12f127c1e890958b560eda849c111026d42461eb8f6ea11f0f647b750678992419a474c8e9211e2b8c22388e6a11f116c22188e091d323a4572844515e942368468457087a23ca846c8ff08822c2a311c6270c45422e33a869ea11334f471c82d51b250876018821ca10f17c422c8610a10b0794288508383a203c2840c0bb03fe070283fc02b0492167c16580731ddf3bbc111507d9d82))) (q (ReplayFast.packedGroup 6 0x404a305d17f0c154a4e402860aa5230fa4216528f816602e4753474183be07ac07f46d9824a24b234fc67502da1a7a0c0c6d103021b641aa469f8e821a7a7cfc1fd1f3d4a36468843d11993e7e052852d1f3d241e26e8906a5131374944528b9d7a1d9a11ac04b04694a260348160a39f05048e790569f5f14d47d752878636136c3e252858bc6422a941c10d02654a061d485988efb1dbc3be527f859e359288cc6e50c7a130488c504f823611da477d04f11de237a934c29724d20d428e1d1c30bd546160fe86e508ae461293ec1dd0af9369662b83bf1b4949de0ef8306a437328493b8e34a3a71b4436a921a929b474c4a68950a3a7115421f895a8db31b6408991d2a4f7387415b8daea4f3366c70182bf1c95499606c842c9de718c493240d581aa017a4b2c02b1de525560c891bc89a3253c25d89548973134c26884b912c949de0aa8d5ea4eb41047a250598b5e0ec27a2d0591e8946e60fb91b88123024c04881f0a4e700f405e5271801e0044072526f822e0cec151526d8baa097a935c09d03e148060fb9200922b24540948944a4d307941825019862a4062933c6dd09b614ac2b7525ba4b61cba904c4cf0a524822932c465091d498e28d816f106549860a0863d2477135418d923aa0331b740f984d5024a18b480c494d88862532416c52d10590f1622080690789132e26784cb1259218e4318598a0d708c483551158dc244521e2c39909a63f4c3d7879f0789497e2d385c4a4bb115c910525b82de1c2a8eac58f0b261812864c13f23a9406609f863f21910a7614e9018a4b30c14181814b04791f1637081230a5e1f1290cc5352431495e37292568cc7198c49c84cf150d495e09f8f88a4ab05b41ac8f3ca4a7139c837511583f6133c0938527222949467c3856ea49f07ec482524d842a086418151bb9ed6197a3e2c1f30ade1f9c3f287331e2246ec0af448f89aa419c24787c50f993e462ad8f910ce61fd63eb87f4a497169c2e152498a6a40c67d5835d02da40c28acc60122b1491e36e862d0cb9491629481250ada490e7c3815ca483151c7cd523fa47e296c2698938a47f1354268892ca47b04a40528cc2a477049c31890c8a47300e40995237908e166291ac8710b3148ce4368598a463069c062522f85320c12916c2d31b693e2626781fb024a3e247b44165824e18c40b2522ba3f224a4094890ea4533aa4258466389aa133449a465f8cc61ad432f52238dc2488a913c0e503e1489631a8129091d488e295856aa44322ec21e88b6a43f0d9c354521d8132097a57ec4750a212a9e57e8631154d2c2658486311565486e28881e5096543ce09f90f29fcb07ec09f9208828b03440a28fe4a4331a743a0c7410331485e31a8a369fcb0e643218fe4892314c409386350922057a90ac6e11fbd484e092862d02c93f1651483211475124624887c50e61150e2a18fc4a3c3478432e50c9a1921972908c1232401483e220844d14bd483600e801901c9482e270857ea4133e242b65207829e0c22902c2092029480e091835f1fd614bc3f387e50e663c440ae81cf229d48061af91b8a3ff05b439551fd828a126a350c52f1fd60d7c35051fb824a049c4d051f9824a049c4be4f759eea0f928fbc45b23eb110c45d51f386c20aac17346c586ea190c362906aa3e31b84293856e8a1b07742864fe59fca108a8f7c465093547b60ff915aa3d7110c0fd8fe0a3d304fc18a91cf0155479e09f8fdea3c713740a091e2a3cb079418448f5827e23d23bfc6e50efd478e1cc849d8c7a12728f0c80d10251dfe0fd877ea3bf1b9c2b951dd827e057a8edc53b0a1d1dfe7a384db0efd3bbe777806ea3b33adc0a851d78c7e0c543304fe18dce3f828eac16d205f40bc0af51d3822e07c28e8c43f08aa29ba8e7cebf02c5460e8c1874aa39b061c0c08476a397136c37291c982c63afc32e51c7829e0c1a8e2c4551181437686e874aa0db136483647878b4a1e1a09dc13b20d5470e0ef84b0a383137440b51bf8886271a0e3c02f038e43028dec02f0006071e84c8220833f19b42e4419d833a071c0cf41c98da21b2c35441658cc6206c39b816182ca07240b051bb839e066266ec2bf19b946e62978feb1e26067a39dc6e10e7545968d7805d0c0645928dbcabb11b2111456448ab916222ac8dac443115d46ce02c823ea33b024c8ce51b19d7a0c228d2c6e523092cc629f86a692df46944b784cf166146be02e823c9d8318fc7608906a34b4694266896aa35b18bc82b44a580b612941db51ab86120ca282dc4cf20b546a60fd84db0c7e04fc37285730fce1ccc3bd881511ea057c160865ca34f1c3403851a589b62a12040c011002e02028d1c6e503f6136c2b95107801e441a8d0cdaf056a36228cfc31b136d46760d280bca31300e48c4519b89b23f7a3acc7590f320e823cec3991f2a12743e5879ca33327044de83991385465e18a831d1371465651c85e31455464e7c48572a3230e6424e518f824e057a8c6c10f054d462e4dc89cb062a24628c4c1b30262461e00e80bc88f3045423c518589ae446688c8572815f1c7487840ab8c7e1982001c0af000602aa8c1c1050df9014e1e980531ea546062228a70a2ff2054401517d812a03028bdc6350c622a3a8bcc1ff037508ce1328232a29b040c8a650d78b3a435a382c61f0e09160e15c85829887) (q (ReplayFast.packedGroup 6 0x1134592917711fd2f0e2d583b0975f138c2e44ba98b5610c2579c6c1039a076435c8ec295e32bcc3168af0971f104c8554b69996a16625aac015004204ca43ec87d10f11f4e37985768f7f2d2c2458b368f772e2c2458c108f73121c2468b868f6f15742ac855b0aae2c7c1d18b108f6b1bb483747a58c9a43e23cbcc07093e30422bcc7b70f49137e00c813288bf0104757445d820204ca1f8c01100f90f8e04b80c08737138479141718aba15642bc407384ca0a22000c0010802428c86f8b68800300048478b548003137c5e183f102e22e3c2ae85570052000422e845f0c0e03a45b48f0117520b2412487b90f3601cc387874d0f2d01ce8618bd9079a0e6a000c4df178600041248cad175100063df87150f6a1e4426f8bc302e22e3c0aa802907e215742ac90c3000201cc5ec80e9000e0f345b483e31d8e10545f647b98eaa00a416482490f2f3fec61144df82e22e3c8478b5500520fc42ae85570f761e6c3cb87950e2a1f4c3dc84df08ba117c30380e90b923d9c5b483d5079a2ebc7808c1917b22ea40ab8245218d1eee8478b5507e215742ad916b211e2d541f88171171e15742ad85570736181c22e87bb0fa6137c6ea85c7175e16ac1d08bd889bf156c2ab86570cda30640ab84de87370e6c2e285ab17b11c0601b83d900fd0e6e2ae855b073616842e2457981160f8a1f8c3bb02e22e3c2ae83f116aa0efc1e1802917b230642d58393001e00f41db8b69093e03a46068483071a307c2098c230f462fb21f8c3bb1edd05c661183f117da05c4020855d0ab2156c2e683e10f4a1c042bc908f26120e4a8b5c3cd260d15e6020913887e30fc42098f8c87e301041f883948a1b044401143f1983e01042ae855b0aae45ac1f883ef07d2143443f8b0b1d52428460c847b181a11ac94083928a1b0104850857722de15e436390e10a1945ae60f804122d6428460c916f21c211ec606516b983e15742ac855b0aae2c7c58883ed2142010460c847b181a04447ae916b07254c2e37b8576a6130f345aa930797b201241ce4171a60e05c45f65307880a308a0b8d0df02e22da286fc40f184505c604b8171036a307c2068c2282e3010486f408d8ec6023412c81710df90a4630f8290a60b17341f35303804e01c2980c3cd0826499256fc5ef0a52110c56f52ff8dce0f9297ec45b088e2ae240ec53b20e91d863b0881ca5f7192c36d4ec189ba3b02889c1f900ce444a97cc4dd23ad16de02e85b6a5ef16e42cc491b914e01a448d5217927a019c46645b78b6e0ed2824c06d00d6224a328c651096131561a09048985316342e34aa78c460a921c4cc2907123152310caa7043b18b490b411f8c4a188436d406f80de047c10e503d85b608aa2b5c6e10a4e18d433a903d0ad53dce0688f72977f2efc0f852f58bea4bce11887e0a5e3049425e815f1dca126a322c6470c8a1662977c6f5064e4b92976c5ef088e3d42975c63d09921982974c64925cf0e8c76681eb08611e8e87887a320bd12760a084c909394b961b491509e0f3e64783504b83f2412a971c5bd018d01de3738076a5c31ba435352df8746414a03bc1fd08b615ca001c5811ff2000a03ac6490961000603b800100e94b762f880cb20014b6e1dd91328b6716cc36d52d9842a0a0296bc459088e2a8296acf4d05014b4e2a3916e8767015c1d9472d8dc61842095c03104461cb409552d18a8e41d2967c3b1076e015c75952cd8b76031a965c6e308aa3e8a8d8c14f20823b2c8b291b0a59316e406352c78de617aa962c5ab07a6171256fc6e715bd4b0e0e88420a1b700a486d482f8a2a20ba8edc67d23b548be327922e91eb0c5447a429d8d120a727e9c5f51fa5494e2ce9078a38f1bcc92945438cfa150a8d7c655238d45962db91ae92171a144854eb18b3a3ac2800c45920012bb657691de8b6316c48b252c18dca15ba921c1fb24854afe25b84cf126548ce2cc92372466130c43452bd94be29942218a6687ef174c1fb49e993de27b422789e8a577169c302475f8ebe1cd295cc3a320814ade2258a0e9d2b3a5422484351629482602892a4a37f46fc4e45149840e3c82890c0d11e09365e2d8823a92c712dc4b14d7f8dce44841f24c6994b2452452b4c5998d2365c6bf8c5898d348246bf824318d1482664182451b9d35fe12482471afd3c3609f8de783ee04949044de19bc23c346524db3995e379c1228db2a37f46fc4e04cf1881e101467852b59e5e3d048ba52b382821262958c36b03914abe06b80fe92a725344a94ff3811e3fca740c47f09123a026b4c48b090e11f46b452ad8886261a955c20525530dac7aa477d85d61df417252a785d60be417452a58b6208f2951c5b104fa08f294ac24525294a8622789bea2ff09148bf529f93d227bc21c89eaa53b31fc6ca82451b954a6e57584bd12a121f694d844908aa21f294dc87b0896221a94ccca11b5609146ef4dc99b924a6c94c8c52a537091c1248d7a9b9337246c9824518f53c0e2ff8f0324c94a661218c64a52f10fc4fa5295808e3bc28bfc0470b3a3bc60158ef10445413e314904e9ff716741114ddb8b9e02247fd80a889a301240238dda897312e42684583811e160a576c6e71e6511ce08a8472818b005400f80c489a3134426a84bd15d941960b7851b229d416e82d90648efb043c099426f85ee1df4137501383e6) (ReplayFast.packedGroup 6 0x3acc2ad8b1f03b2129c1d6809b110a00042aa83eb0b3218942e284a321de2cb2251c5590aae15543168b2f0dd6047a24fc5590aae0dbe04d855d0d0a2c420ecc5570ab2026c577855d16220764342843083b3155c2ac88850aba2c442ad8b1f039a07ac06c86510962240436a864d089a10ac2cc83eb1609026e2ab85590aba2c443db81cd00020764582809b1656114c480926501b210c42e9910107f9026e3db855d0ab2155c588855b163e17ec76c842b25d207ac04d83fd165a3b342eb862d0c621b245978ac51eca1aa41b7854e83b3155c2ac855d16221edc2ad8b1f110a43d40ec838b1d5107663288ecd0daa193421583eb0b3107362ae85590ab6155c360895f039a2c7c5888eb503b2127c21592650bf60a220ecc6c112be15742ac8557039a2c44442855b163e00042aa81d909461edc1d68aef0c663acc0f381e101b224042268459160a2cac35c8543018e2c3a35cc5590aae42841c9803d037a152c597862d0c6a2cb49778ac48c6715642ab895f039a1b042ad8b1f0aba2c440ec87b70bf62ea22a1c5590aae26b459785510a6a30420ecc42b085a1b540f584b2839b1b040ec81cd0a860f44215842d0da2079c288454383b21b0443e842b0d82076443e854324ca257c2ab85fb0c6614fc35c846b22b2221c421845310f51ae62ad85570d722c9243ec3d103991ae62ad855724ca150c47f853f08a62c0a319c1cd03b2257c36080010ab6155c3198883165245643168635164e2b041e8855b0aae3ad4932842d11fe07ac07085570ab6258454a866d07b648bc50292a5159e019c1188b3e8c6711ac2729159111218b444541cd83b2257c360855b0aae073431986b910fa2ca4445896890fb0764360895f039a18cc35c85fb0aae22042a1853f17b221f44b448818d8207644af81cd0c661ae4300849f0f2f43441db46b98ab6155c759842b03ce036424f88ff16522bac2268fbd160518ce0e681d912be1b042ab86330d723acc44081e7111619f428846b983b21a162fd925e8c6713fc2ad855716522bac33e853f0a222c0c0f3844b1d6617ec59241cd92be13a436081d9039a29dc44041cd8d82076435c8685094626ac4af81cd0aae1b44876863310f2269456991590c5625441458125249118ce4af81d90d8218cc28986b913561a1425186d121da1e5c34685530a2217ec1d7845911ba282c53bc0150725282e0c1818503ba008c05c92c51e411e5e2fd86d1039a155c4438ad7136245643cb896a91bb1b440e685571086228446e9159112e1e5e315812514151ae6360895f03b2155c274849f08d610ac93285fb22b221e44218459110d1a7e21592650bf623fc22c8b248c6713fc2a1849f09d1150e215842d0da240a227fc5090a161b4481941d992be1b04000855d0ab6155c585887f03b22c643168b170c9213fc2a185090a161a040f285ab0965150e000855b0aae15744af8b0b03b22c643168b1709ca13fc57184b508c6424459b848d0f2e0efc5a744ff8aba155c4af855b161600040ec8b190c5a2c5c272887f0aaa150c23584ff0c6619a465a85c48c6717dc87545438a2615742ab895f0ab62c2c00081d9163218b458b895b09ca18d431986c1039a1ae42a18541134e04944d58ad506ba1a7c76783930082010c5ac802516f62db4506cc431dc126ae0c38fd08a87155c4af855d0ab62c2c00081d9163218b458b84e515c621fc360855315fe3a5487685b90d0107664af86c10002076429f90aa83b3155c2ae8543134e19f428781dd0ab6155c2ae8b0b096a256c09289ab09ca2c5c31881d915720c2c95449ab8cfa13c433486a692d311ac8ac495f8412257c27386f312d215f429c838c92d325a42ac855b14ed257e4b484b5000215642ad8a0d1642257c316863116462afc7cb86ed135604940ec830b04122a061b58382941b25a43608001141a2a0481a90aa950315742ad8b0c941b1bb45734969a0ea000425a84e109c62da490285590a722bc44b48559150125a600085590c5a25a45798a0c96d313841c64ae78a7649f48ed4a0b851640c2440c42b1d66127c1d681e70d021442342d1d308551a0634086850b311b0685586c107d2156c440855d171e155c83a8b0a91031b041f480010aba282c60684e109c62b9c5de8a0b0aba1b041f48c0d09c6220427083ef171e00042aa8b8b180e2da437b85c8981b282c36083e907de2e3c000855d0aaa155c43f8b170cd230345b48c11980e2e2e24290a1171530362ae85570d820fa45058b1709ca2b8c0008bbd8902123459b4b698a0a11ac5b44a0b87aa1b042ab855d07d2282c32b8b8f000218b458c867d1dd21722587c6eb0db5282e5c790748d832e3c83a8a0a83b31b040e681d90d7241f23cbc48d090a1e5c5ea4af380da2bca505c5590aae282c5968885171e00043168631165e2b1458783d1177a2f0637592cd0d4d2ef62ab85590aba2c4482986ef06d61aac368843101b20a22587ca0b09e12b4606c843094172e3c58780010aba15642aa855709ca138c4b3888516220fac3368669175217ec97b8a0b023e188c76a8ad106222ef42408bc09753155c2ac8aef0aba2c445958459120203642e2925f17512cde84890a1166e2e0c1df849f16ed2fb60208392961f15642ad855720ea2c7a579c31d15e52c36586862d161d2f662ae855b0aae2c0c5858aeb0896)))) (q (q (ReplayFast.packedGroup 6 0x2fec78e8be90aca0f3c1ec8bd7083e27aa03fd2db006d014601b803d227200dc5fd86071e3a2fa401e8c1d080a17342f287f70ff61bfc3de808d16a20f3c1ec80f917ae01fc20f8051223a2eb2046c03717f63c745f485630aca09145d68f7f17ae107c2308067126102062238a6e80a7005c1f84037811a2d44853841b011a2d445b3802f214e10041ec80370aca014c5eb83850416157c2b083dd221e2ecc60e8bfb011216742e785551dc202043038edb0fee1fec3b1871d04b202a405680e702da238c03f88e5008a19dc37e84fb020a0a3c0a1846702121f62040c08d16a20f642b285610b8a163404083fe8aab02242af85650ea61d3c38e87f901523b6c073860711d10cd622d89fe811b2d9c610859f0e062fa4046802f04421d4c38e910f176630747978bfa811b443c5d980890c36167c360802f04162cd42b185550aca09145d68f7f17ae0e14359877708021ae40548c1d17f61c5c2e78ddb0ed63d0c95a808d0e8e1a54348868f1dc20a3c2f985a306691dde2d6910f176615842b283f9183a005c11e8265256a2fea381cc210b3e2d9c2b185650e0609145d68f7f17ae0f740308b6703de157c2b181e30aca1acc3bb83d517f603fc609841f11ee12dc479477783de157c0f1856517f603fc20d88ee8e07022c1c386c1005e082c110874b0ea61bf4389871d020a2e34359807101520eec2008ef68d83158c2b280470092448a35cc02f04161c0c38d80a90d6703a45fd469f879a0e4a342c3d51ba9041608281030d09186e30e861b0d0b2edc87f8c088a87113c97f40bf882a00f405f4511a1ba088227fc52f03ee40fa24fc5212055126e32484aa88df1ad43598465093613e4236c7d70f9911ae1938a8087eb496c0af41858a7241d20c1c18503050fce192915087c30e8c2a143b586ae0ea61908f3886df19f435641d9830e1a241a841cd8c9213947664171879a0e3204dc6cb0d924b9a000c1d906de00041ec83a8800300040e6809b02e20f841b783cd0856499421686d5076a07ac06e80e11d9a05c42fd836f0136156c2ab888322b22c94237802308a60e2c58143b58ab6155c42188ff074611ac34243a98002073404d817107c20dbc2ad8557076a13fc7678f8d07520fd423e83f3168d0fd60b8836f039a156c2ab8b4b07e70f3498080e90a8623fa1f0c3e9072a01043dc87bb09fa0ed61da848b090a30121dacb8708fa2e0a1d4cb5f08fa2d8a0b8c36f01360734000855d0ab6155c58583f307ea05c41da83a90d720794767850e82e30dbc1e6855d0aae073404d855b161621fc1f983f507761564340851108d616642e5817117a22d2c5f18049073a1e543d383e1080a30520b8c55d0aae21fc2ad8b0b013600040e6836f07ea0fcc3408511090e05c43df846d169d05c62ae8557039a026c1b7855b161621fc1fa80010916121c340851108d616642e583cd077615640b88be717aa1eec024839d00821e541ca87a708020f820b8c55d0aae21fc2ad8b0b013600040e6836f07ea1a0428883cd07763b3c2368b5916ee2dec203817100921ddc1ce446d8ab6155c2ae8b0b08da3e34020853f093e2c62288c51103ca0f3425641838306008a1face8b07e615742ab887f0ab62c2c1b7809b039a000434f846b0d7216641fa83ef216d1ae62ad85570aba2c2c1d485bd0e82256c58b89ff11ee13540338b4a8d3f000404d836f079a3a2c1f9855d0aae21fc2ad8b0b039a12b425587410c921e944ad88f7162e0fbc7c684d50f7e03a45b143f588da11ac27e859907ea008c02087b90f75127e2ae85570c5a18d458b8ab925de04ca1f9c3d906dd0ed62ae855710fe19f43408b190b7a18b458b436f839a15742ab836f15c60ed47b783f3077a0f0c5a043f397a20efc5a543b58b560dbc1c8d0d107690dbe04d81cd000215542ab836f072211ac24f887922b21a1425383ad0d0216641f98eb303ce036436d88e70d3e2bd42298adb1f7a2be431686f515ed1a7e2aa85570fda1bc457c862d15ed1a168ac842b08620fcc0f586510b31127e1b7809b072211ac24f838d07260fa400a8633a2b210aa24fc09b093e0fa41c6449f87220eb41b7809b08d607342ae8559071a3dbc1c98401002a010c2cc85cb0c660f0c5f18ba3093e3052319c55d0ab22d0c59d8b53093f3ac41f043918ab6155c575809b093e0fa41c8855b0aae1a7a1c8c5ab0f2d0dbe04d836f07220fa424fcbd90b5642e41db439181360e4428881e70d0a3aca1c8c09b0ab6155c1b788830da21a042d5842a86df026c0e6854306de1b543688425210a12ba1b7c1cd0a860eb404d836f03d63acc1f4849f0d0200541c8449f839a150c1b784a9075a155436d849f0de2171224fc6f90b810dbe0e68543075a1ae204dc09b0aae07642ac836e8137155c0ec8559039a026c2ad8b1f0aba2c442a187b7075a127c31986b9895e19242e346338ab2155c442855b163e157458883ad018e1edc2aa84a91e4e1b6c37585c08a8712b425581eb0daa10c224fc5570ab2076404d81cd0002127c59744b183fe3c82251c3151d81127e2ac85570ab62c7c3168b2d0c9212ac4b387b715de134c602848517da2e1a04dc09b03b30734791409b839a00042ae85590aae2c4404d81d901b224042ab855915de0e4c2ac8557008200dc3df806912cd076604d838d0aba15642ab8b11093e) (q (ReplayFast.packedGroup 6 0x19b443885c70dba482c4349113108d2d5619285c290ff091c6be485ba5de0864109832716aa0b8a421c85d10c20d64426484190ba21cc1ad8860879f1b9c2f78f3b20110bce1e7885285e30ccc17882f31de90f3e42d828510b6308c437884110860f3c43f83f1064e0c9400d801500fa086441e886110ba217c423828d00ce31ca43fc01b0426085400a8cb29087308c437884106f23342420cc1d10b6303443f8841108521fe60e885b181a116c223887e99a3307442d8c0d042608546e48061107a219c4368cc7819a17bc37381fd1ea132ce03e8dc89083110c4204c238506216a41cc06b00da20e21e7c219042e0d341a781e70da20f3a60ec85b183a30861ea8f22983b307460fc5910b89307610a8217002a17f414081e107261bdc1ea85ea98333344663824518553056379857c982700541ca4c118bc621ca606c0e30c060f3a604c46d100d190e1ba86430dbe3e42603c06702c130167288d9f057e381a5fdcb1516a92fa603e8067189d2f9e14383f086ab061c1aa4be386424b9258bd2c9044d0d4636786c906c22c5c1a8439987321eb43e584230d7e46425ecccab016e05ea5ebc13f0e661dec0af88f5023a3ca25eac351069a176489a4bd1a5d6451424e4bbd88b6113c45c4bb78d061a1c97b4bb399be38747a18de8965f148429a8529165d2eb66748e470322352a1aac219042e1a241aa4ba9995606ea5d3c6e716d12e8e1188c6096ef190c5bb4b8f8a524952219c0c908652e36325830697171b842b74b8786c645425c1c30b16290fd62ac812507e92dee31f8b7a86cf0d9c57f4b7b862a493a0edc55d03b51fd631e87f5100d128e37184a296ef11948fe4b6d862646125b4c1fb23252d9e7c392c0966f0d8c59b4b6386f235525afc317063a28da5acc1fb24cd2d4e7bc908696a31ecc3c6843907be4b0c7df4b4f86ba3dea0edc5f503b52d2e186906a968f0e647e94b438b7e0a225a0c64b0cdd2cfe0f486da9677192c18147758eae08d2149c32d05261dd46594b3782fa0d3259ac20b005e022c7f74b2d85a20b3c6b84b299bfe0afc71f4b278056167486a8220964b16942884b238d9e1b1c33742358b4a08d243ec1fd01dd21ee43e887a96431b8c06692ec963f0c0411f4b1783ba0e0a58ac20106da3d52587c3271e712c363719112961304a431a921889af135c9654b0583ca077c0df4b038bf610aa57fc67f0d551ac607186b095f30b446c54af7864a192c182830303da052c95186da95eb192c18185ad24b105e60bc812d037d2bce22785e31afd2bc671c8daf0586392a0d4c013002206a40c44aef95de0b4443d4aef95de345c15d8d0895df0ae41698d8e95d724a426c8a2895cf1b6c282888295c7110c4f54adb887a2b2256bc207258d2b5626d813f062a4172569c091244d2b3e1af9286922f47ec48b8129128d2afe0da916e952b230c8c08a84950328042228a0e94db1bcc7874a0d899e2c92505c14912c12816564845111b126963248655065125a637790e692cf097c12d85d906a1258632484ae92bf022c05443fb81b2034c1fd4259865a438c12c4951888a257247fcd9b0492322a1e3c45523be1f9c3cf83c691e71bcc271906e91df1b9c22a84d91e0d0f1e22a83c68f2f1e5c34d48e591ca23bc452806d112123be0358069123123964de88b700ce24b2471c655240d237627e904e91170e8c5684789851a3bfc3c490389113056c8634887808e091c8594885813e176c12f4883823e11da208c411081e10047c68d3288231004208801307291046441840b08222214443840f1c3a121470a4887880242ac70788811c412216441840f0816104423f88851c3222047064885881e3852441c401081e102c2088593072a0044441847f1c3238341708e149107103c20090ab1c2d220627e847690fb0afc16882d51a6121ee43d82bd059e382243dcd55056e34d243cc4bb0cc1131631e84c50cc1209e09f90cb11e9066e0b6835d03350ebe2fd83af08611fee9458ed48f7f10647c6450d8c460aaa0e5c27b047903ce0ff81be806b00d428640ed81da072c07944fb87ca404427d47bd89ce3c8a3ddc2470cc11ee625a8f228f6f11447cf47a78dbe4a123cbd293104d1e5612d825d003a186a3bbc3a324c9092e3ad824a87e71bd41f9476b84b602649354703864246ba360c4d90ae51ae62f886b38dce1a4603b845b1e651a3e36e868e8b4716742d1438f9e461bec920838e8d1f08c48e0461b8b1a164c15492588be7087458443d7a09e1d9a1c7c3d7071d17a62c785c2852311948334107820e0a422f2d1d903e1168e0178a0c8aab15546788e5d081633d22aace7119fe101c73244678b1a170a1f8c5910b850f3e10b92d8841f41048b291ae828b192c18241438b560f342e340af815e1d4a084c5f5028904162e785e8806f00dc6568ba680ff083c04486fc8087010c1c94051889e29ba01bc051006e157c2b28bfb011a2f5c03f8b5107b203e4474408d8ac615941e68bc280ff00dc5fd8f1d17d2158c2b2841f14da00dc78e8be917f6107c1df80510abe159403f8b15011a2b9203fc0371e3a2fa45fd841f0abe15945378bfb077e01fc028845b104a2eb42d685c5011b0f5425b8c1280a3014403fc59d1839014630380371e3a2fa40288bfb00fe2d4401582210e9e1fe460e85cd217501fe01b805100fe) (ReplayFast.packedGroup 6 0x36fc1988369109a0df415685910fba21b410987711e0a3dcc064886707d219bc216887187a217123eec5390fb9084e39f87eb042608546bb801f06ae3fac7b684430b46219c1f48dc690bf0d8400f485d90722174186883b003e086410a837916da36fc15f8dd0907320ec10c801b042a005442f883910ba2d7459d8847062e2f9c41e807d16fd20e610a885f1076007c00d801510722e74438831d07e20a1c41e807d06f22dfe0338c6090772dfc41d801f06d621ca41dcbd710722f1c41d831d0b7e21c25ebcbc7050e2dfc1798231003e086410a836910be20f442688e3173a07d4434884710e2019c36e8822978f2dfc179823110be2e741f8483b96fe16442e3883b173b086410a8323167520ee41d82f2971f1b248374b7f85e608c410c801b042608542c8801510be238c4348b5d1676211c4388b5f09922f9c03e929d07aa171a5b6c2f304260854118830d1aed2d761bc801e8d43133c350416589aa059259bc1f7171d2bde31f8b6c95df0d5c57749078dea2bda360c1fb0d81131637184c491df07ec477486389ca4ba21d7c0e1075d11ae37a846a817f025c05f485b80022dfa421c00117f121060008b9c907f00045ae47c580022ff2393c00117b91c160008bf08e03000460046c580022fd206dc26505e6036a248c4d309211ade0fb8f748d4307cc922454383ee480a0b2c31b02c9127e7818ad0866707cc7d7432f87764972178c35f0f890b8e0f9921084e71b84350426f8ab61b12136c5ef23d509a622b8fda84cf122c740406b862a241a010c31b2351007e429806b04d2007c143883d1f2e21b4133886508a20084382426b882a0f34215426984d609a401082f30432085442982311b820a34606885c84d7007c42f83f307e1099e00f917300d50086010801f00d6304c05d854b2102423c655407381b23aca010c83d10a6007c03580730dd63c2458a826904d6099c438886b0ab205dc17980cb06ee006c00a807d0042211a133c2f301960c2c1bb8219042a21c4435885f0ab205dc471886904ce211a135c01f04d2006c00a885b07e601f442f82f304320854118885d108e0a340338c5e84d3086410b806b1ee22182010c1f9104e0cb40104267899205040fc8067206d095626d91a3062a2f5c3f3401f803e01ac0ccd20501d742ac79140bd8dda3fc2010c2f3042a085c118806718b9007e075886d003e155c42681f70432085c0358f7110c205b417983770426210c196832f10b6211c43886e509b60084185832110be18fc5eb882704d61fc2010c06b0432084c5fd82e2803f21b42ab884d03ee086410b806b1ee221840b680eb05e60ddc1098215003e35e46c3826904ce008443786e705e209b442f40218426006c00a8287107a214c5f48846803f21b442681f70432085c0358f7110c203ac1798215003e00846e08333050e08144378f550be21b9c1858529017a1dc413981d50b2e16542c88f89246d02f63c6873f0fd61b9c0fb8219042e01ac7b8886102da08542a18dd7033215bc432853f10d611fc24f402185e602f410c821511c621a4143886f0dce308c429884710e2090c1228822803f21b442681f70432085c0358f7110c203ac1798255003e0bcc01080bd9082217a010c219042a238c4348c2310a6211c4388243048a1b94411401f802a007c05e883d109a0864035868d004208546e08cd3014a37642ce8fb9055a0af4659407380e60bca136cc2307e103ae1798219042a09bc143886d10a620f406580eb0ee209c413686b70462217c4718c2310d2211c889887081d7214c143883d107e0bcc065884d03ee165c2ca85910fd61c9c07880eb08ae218c2df88710e021b9442681f7032a15bc26d884684df214c10c821700d63dc41798265042a0a2443782050be23d5413788431b76312441dc23110bd09be18582f310b60c84423887104de217a380c217003620ec3808c6c84df08c409f863f04dd215e0008bc68e0b084c10a8dd31b3609148538c8a8c3f187c84e8704908308c4429406b85e608640108215042e0054035828710ae214c439823110822cdc4268c0d107221741af8123196704c468e484180d60bcc42b885304620a1c10c821510c23034420885d051a3702606c85b07e1215e606885710bd303642f82f3181a17c41bb8219042a238c4298873108e218443486df0cea156c61188710c7a1fc440a831d25d5308e10c82151845312610982150b22085c6dd8d8304862d546f54c0d80d60a1c43748578432085410b834f069a1b3c8f2484983be0e0a422c231101d0d56100900280d70bcc1328289181a21b417983770432006c1098215042e0054035884510a621cc41e88390dc2032c0fe807d1092215c42f8231027e312462f8c5d056e0cb442e886110b60d5459b887110d6213426d926290af165c10c8595042a164447188692466215c91a8c23864a2cea42bc1410dc20c7431e91cb20ba1a5c928484985e6086410a8c63046216fc42f887111c6444c4344845907a214c41fc067107120ee1098215042e36ec1228d829073165c2ca8591246d01ae611883900d6215c033884880d7308c41c806b00d2211241cc83b107220fa611cc0d10da21cc37082f30b2e16542c8883d10c6032c0fe845701e21c943f486c1246d30366068872983b19b47914c0d9e720bcc1328289107a214c10485911e46))) (q (q (ReplayFast.packedGroup 6 0x2431145618012405a08ac0090229157e0049020809b0024026454f801220d22a6c0090fd911e60048f588813002476e440380123c9a1cec0091df90b6e0048eba83e3002475b41ef80121b6a0f6c00903e1002e004811f08f100160058005015107a62c2829483c7107c1ce41b9899e2b02095cee1005e427a046c58f0b8900de2d287468013423c00489ad03d22d32004c9ad03c6100c01b800903d206e420981ee80131b5c046830b0d9a19bc0f182490812100c01b855f0ac615844b6854d0a9e306c0f6818b0b3e0b6c4a18b8920fe002409542db8806423401b41ef8812305c5f28b650b462fda0f1c2db03c62e940f4c08d06162a0a0f1c2db167a0234201803703de078c2b281e902aa44ec0dc910b17322d6c07f8b9b220a2e7a0f4c2db21422dba046c1e916e602345fb8b4d05b62e940158409080600dc2b085650da62c2c5b280e9165e2f9420983f9182e021c05490991dc12cbe20485a3182d2c2e20181b9006d1b4e20180370da606e45b246d3881e305a0f6c3bb176a2d145e9408d811a2d5c0f6848b167107b6874847d169102360f481ed17d60c9c2df8b2f0812100c01b81ef03c6159404686d317b6300c88581b917de2dac07f841f01d22342369c409080600dc23e848b221606e436990e917e6302c5f085a316c11b4e2af85630aca2de45c08b7d0da6107c26784bd16152cbe16d8bab165e2dbc874847d17412cbe16d84090abe15940ab8941128a251c2218b9e83db07b42af8563129f4a6c25b84cf129d26be20c8ec683db0eec1e083c3176a2f3a0f4c1e9225226ba0f4c1ef03da078c0f483d5177e2a0e366855f0ac61b5c54149af83de07b4366855f0ac6078c0f486d70cde2f9a4a1c15b135d0b6e11582db0d9a078c1c182db0d9a157c20180370ac20dac97285508da710242af8563128a12dc4a142db9e0208ac16d8f2503c607a40dd8403006e1b4c366855f0ac244fa206c327045510262048379165d10265f88409055a100c01b840d17562ee45e682cf1722043c7478b6b20362d5c5ba80410272062c7c68c250802300c2ce80e923792dd62068bf117562f341678b9108122ee459782ad0da607a41228b7517612dce3368f5a881b2cbc2af856316e610345ee8bca881b11f42064b7397e22dca5bac2f90f2645048214b7385a20b4c5b784091726043c1569050881b2fc42068ba1181e0b445e4440d88c643a42064b2f97d20ab45e28b2f17760b441698b95045a2dca597cbe9178a2fc45ca82d516ea2dca130c01d04c110265f4840905760ae415b8b971721102614582ad165e1024115914288132cbc1608be9178a2cbc81e811d05161022597c28b17d22cbc5ba8b73207a10225cbcbc51e4a2eaa5bac403006e06dc8964b2f97d22eec5ba8b2f1e4a2e5a5f4cbe917e30ab41154be997d22fc45d582cd16dd2fc616482cb17212fa6850830b0dae1b345f4866f17d7157c2b1896c97d3306c1658ba497cf3d145df47758eea1d2a4d7c1ef03da078c0f489ae968b2d145a683bf17ed2cbe5978bcd056e2ee25efc5ad0b892d161e083bd1689187e196861e976b158c2b28bc2970b12541d04b2f857e0b445da49b3946228cc28c8a38881b15842b184091e3e10345c249af977e2d340aa8b88935b0f5489444038806144c36986cd0d4d100e201855f0ac22cbc4d685150a3e26ca4d6c5610abe2cbc4d7852713592a0e337896c8d5b004400e81368807100c1b68a830a3e1ab42af8a8897bb19b42754a8397be1ab620185610a4e14541b68a828807158435684031627149c28a8a828807100c2af85630ac229e42328a7c8807100c28981e303d206fc8748bf288071ab428981e9080642045898bdd17bf157c2b08a7c97bb157c28f8a88962714542b085651206111458949038a4e240a356c5130da61b3435644038abe100c5328561080614545314b7182822da2206cc0f05aa2e82204c40917222dbc15f8b708813452c5dc82bd1755100e8818403081a10245ef440397d6100c5ff4bd7899a3da25e3c6350a6a1a725cec53b1f352dfe36a86cb0cdd21267eb84370faa1f8c911435186420d4493483050d8e21225b6c32725552d76019901e9247248c26684cf124d248e49184d514210e462d383cd07211936326814909592d4616a8d2e966319f45984b3b8c9219ba579c6e70c2121ce6fe8d93057a34f242cc01510b121be09f81410b2921b600a885290d74afc49a84bd14f121a602d8e908b7b16f42cc48678dce3eb2432c0611e4121866d082c11b0d217e377836d1e1121760708022908f02ec8bc483da2ca3ad42db483b88b607f478a4839888e46d2326c4ab2082193415348298cfa1aa23b8c2c3043d02ce05980fe8eb314ac579469b83f201a47bc872c8b67010484945958eb208d22c8c02921c9148e2d785b287e330245bb43318a4617bc2f186df0ce62d44414869a85e7133c8c74213a1ee28da03ec6930b01005641d801f0036085400a8839042620f41bc884700fa0c445bf42139072165c2ca859104260c4491b426f87d201ca109c83b10ba217c430883905e6007c10a836b06f20da41438873109a21bc1f886750be21b7c1378869042621ac2928dcd11e61542109c28707e2217400f836b10e621bc36f88391076217c430867505e617c413788690c9208541bc8dcf1822219410b8db90432) (ReplayFast.packedGroup 6 0xb446c44bdb82c207ec9284899959210dc55d48978c462f6a44ac899112e22520dcc4bd037136ee37a8b3a99fb2ac4467845b155d2806225843514012ef67238cf7031e3582506ccfd031e35b246ec4eb1daa23743b340038d320654001458d8b1a17124b1ca0d12c625aa506c4bd14192a0649b84bd14f526c65338bbd14c926a64778a428c571b54368862b22b122ae45a845b1481228e4e68919139626e480c8970907326a4451844513610cd64558a81115620e419a4da5a2b210c26d0cf3f08f12d964be8a3906ba289a444c6f116c90f061e0888896e3130c5b84bc78a6a48922fac35f178d0f3e22183ce878b17d41e242f383f60bca5e2c1f31b4127be18d8bc481a713644f740b381a602ca633c62718cd368e0fb8ec4965f1bbc5974b9d8dda2e725ebc6e517ad0fd60f983f48f2f1b7c3cb4b35870e2cd20edc37703b52c261af8b08904f0dd44134da182824bc26cfc6e31f0915ae1ad856a9b1b19548d84d8b803e40926c3cdf91cb23794737808f1cc5361616782d11a89360e7e18f1e9aff2e548444d7d82da411a6bbc2d105763632182c305249a3a9a697d24d1fa933c608f84ae99a713640368c7e99a343c47fc8ede8c8b1bc4322866e996b007c83d4b6188162d825fcd2c917f121e631e8878822b04543a34cb3a592102264bcdd31b3609146454c6d8072433a633c33d0549318e59e823c94f31a546534a1f816202dc011468f950e24d45208a8914ae1a3c50f480f96160914407494f84622892269ca410462287a25fc94f097e29e449a44cb899624d42698a5698c31b9431891bb17ad29e625f84c714f120de0f9883698bf04b40978022926707fc05d80fe89d3159c27444bf929e12fc26c893298bb471c4354c51938e312626789188487090c12482471af1090e627824318c5309661c8d1d048a34322eec6cf0bb9306e4e191af1371305e124824318cd0ec68b383b09827238c8b287668763459483983b098231bc430a866716c9303e28f8a7c981b08f400b8b6e9817081c07f41838306142a5ecc01f17b206fa604c0b1016e3a9c01181ed022e0c221dcccab1e420ee2601d28f0e8130060158eee97ff2ffc6d18dab0782314a2e8c4010729140e26d911a811f1744047841f21a644aa1dec3bd1cb60f0c64b43bd877a140a5ffcda507860ef462845798b32194c2b1925888c3107c82f857908c12ff665282491b592fee02f817a97f31bac3544ba18ac60ba25cacba1172a0b2c6b247ff827e1ffc7a34bf785ba46225fac31506362a62343c6870d0616f25f9c6e30cc12f562d58650975707bc1cec39d17a917762ee87a48a070efc657434397561b5a0d4c3430a0606a25f8c0b1200d09762ec825c97df044c5ae43b980120ee212ec34104b9109e08f847480b7016c21381ec97d700241db4be9967a08e2352c6cf067a0c22351c6a30d492f9e367833d06092f9602a823e97c336646c282c11a152f7625a927497b711e411f464d838a19325eac6830b31265e29789969207145448148498a5621225e9c11508e91a9635281ee979f414c88646538ca6193c2cc450f8d02060c2874bcd8bae07ba5e5c4d5248d2f2692186c0978b13540938160977f41d42754bbb8ac63a7a5d5c33f03d912a60ad8baa80b7016c2544bb9825a41ea5dac09517aa096a5d8c01f0dd64b343544b1f8b6a2c7a5d5c1551a9d024e0499230974b1ba4354471583ce07840df45918e2a16425d0cb951a212e7e71682d51a6d2de65bc8e4a880719142014b9b859a3682060c091018103ee07d80f503d9125e3f387e30f9e1f5424b84990d76073c27c488d9736224c094888c97370494093889c97273d2c8604b6f8d022dba197c32f17252e6675484b2972f1a042844151822605425cac2c9059a36ba2e0cb8d060e16a42e04b918d321a5c73c432f865e2e44529432f865e11045374b93a44223025c8c44514ad2e262cf803121692e062ce859f1ae912b675484ac92bf00bc4af40af805e02bc929413b8c7e04ea03fd0c100fe1c5a5bed28d11ad2de616a8d4a96eb0b547274b5d8ac60a9a56dcb5d16ea10fc56d4b7596ba2aec22a8ab896e7185492f4b6f8bae0ffa283c507167d2bde57b88b296d71a04287434b8696098a5b2cbb703dd2d86045812a96bb2a945508443154512a6254901c96b7195c10e84cd0a4e3a1257bca33144a2bdc514413b84620c4c09d4b57a0f603fa571cfc3209d27be0fd806d078d218643d88611a1927b64f78b57115227b45688ae296af115421f88af15a227fa4f7c9ef141e22c421e8ad114012d363d2922896930dd409f912686a30a5c1b083508af71bb429d857a968b09d44424b3d80b201540f645ff83ce3c6c74c85ff0861225e221889680a310e40284b39858245320a4c4af029204da597c67f162f0d94355483789aa20da585c4db0dca475c75f8ad495cf02740f64ad3863a197a27fc67506ba13fa553c0cd0bde4002541c20102fa0d8c0dd49ad86ca2a6a434c9fd0a32280a004c00910d1250e0048b5c8a470024291488380122c5a41ac009154d1fb60048ad28ed7002457347478012220a2f2c0090bc91b6e00490228bcf00242f346d780121daa286c0090a1911ce00484728da700248ae40918012024208fc009023d1b360048f928c47002497d45858012458a2b2c0091969089e00482268ac7)) (q (ReplayFast.packedGroup 6 0x50c2e38dd51b4a16a443f81eb13960c1c8cb47ef926a24b422b88908eeb1fbc0738287102e32b492f85c50b5a16ac43f89ed138e27243ba89c0902f1fbc1438919129a38d46508249195a36aa3f7c8e5065e32823bac1fb1f49155e4e38adf1391096e52f91a31f02367a055ccad015508e61028f20815702ac11c825b0dea0a0c5a0879284db24d43f7893684b70f34010823904b602ac2df892b055a0a24132905304da271c4e488a51d6e27046d58e711be63cac1e7426d879a02ac2df828920a624ac13685571cb624ac05585bf079a0a24829826d0aae0c4437a8a95168222aa2abcc7f1c6a3aec03391f5152909b649a8937112224c4373845b1fb2252c71a4239815616fc495887f139224644e383bb00420ab41e6806301ce08b44e091bf04da328411c8daa80c70a244528eb704ca32846d58e711ca6377c26880630b3a2c9223acca11b5639c411cd17f1bbd02ae11c8f6700420ab44958239079a185430b82870b5a096c055886d050a2c8497287931f9215e41a8800f008a0064802859308ea272c4e38919138622944da8971137627043728377019605b42228efa88eb11d40998e8d0aae1dd418e921b150e3a544624775926a24e444889310dca398a2abce3d1b2a37bc7188ce51c7634fc105859d044a02241c29182847302ac495802110fe271c4e18239125621fc4e4891913960eec01082ad079a492c7408ca11b5639c47298ddf0eea45fa11cc87f123205044e586e503f6155c15682870c2e18544528239072e1dd42228451138226fc829843108560fa44da80c9138a4b941bb926312e11dd643f8e35194236ac7388ddf062a018c2ce8775044908e614388a5123205044e58bd1093a465c3e7828525ca0d444da897113760ddc06591fe815736ec0558239050a3d9a055c3bb12560084156887f235e272c4e3891913721b948cb80ab102e2c2c71e8d95103645fc3f580771d622722495ce910cc50c4e6e88939062624aa75bc289066b414c19a487f90fe4a7271fc20501fd16563018594965319241db4b21850e1be414292e5220e3f222cac0e30501096e13a8ae10b2a005c1a8825a8313005c0c48b3c89bf003c26f48bd9bfe1942086d2392262043408580fb2059203e0c480088b2b09d43c9426b80ce07e4590422d96fe2b42010c22d1652008414383190b2a31fc75b86151c6a3aec407806701d211142288ce5126209ac497480f863238fc14388c5112222cc372880f03f622d41e6904124c222f275dc93500ce230275bcb290632165463f8021045a271c758c287114a38d4074844508a233944e089bf0c2a09aa74ac44514e5398e222894b1fb1372e142916492df0b44714402196520c64010821b0cc638fa010cb29063200846e5891880432ca418c802112de398c4e4402196520c6411683bb0042372e73185959652198a010c9cb136e271c0fd84db0b86492c7b385ab1b9638c4740802122321652740c9c7237e116c56888a49cc73d9c94e4e3f845636526c8c27924d9314671c82bf1b252ca66c889b71d0236441158c511652365256fc97115be2702594c9b716462dfc71f8b2905aa34fc08786f50c462d72628cd9118a1396e6d58249194136467318d911cc608ac7488c7f253a20c43c9827d0032365437a828316ba2ca460bc92900ce22ca43fcc1710fd364672d8d9112513a4637a866f0c9221aa747c1471719334e59e8fc88c373f2400c861a952f144c97046519d4646cc03a422d8ca208b44db89c71d0226f448c84d918fe239414389c908aa38d2116c22d125228cc5148cd306222c8c5bf86f50c462892116c4cb152e0a1c472822d18fd2a5e2658a971d03396c731c6f516812a5e1158bdf2539252e1248daa861b2a5c731830d062e252a620c2871199194682d8319188231fa11cc20f0472459411d814d0ca1310670388e496bf11542f88fe093ef115c650422d99620b2c1668c57045a310218cc9f716be24e418c89289ccb16ac2e24e63923a0c3c4f04e519ca2396e72d8317061a24aa72dc919061e26e243fc87f18ad396606b921c9ca324a44db8d918622289254bca97127a0c444e94b9f973e3642716c929136e01b45144e198df24542154c1170551385637a91509c1f081437a83829a0b114c22788d6998b33140c78d0483b707cc0ed4e0d9e9a3ad2703c2870b91340e3368ad68a47148c1db4cdd9c060af46a54b7985a249fa599cb791b352c665998cdd1212111c58c4cdd8886116c47e4ccd9a0633746664dff89ca4102490c4d5124137ae27280749bcb113c21c8ab895df1ba497186a8811f34a468e8d47011e3522489c129024e244a430caef10c1148e79f85229bb3112495b443d950a10f453849518de626bc2be41af912a116c4a841a5835e06940f64dd787ae13aa6e9c2a923aa1b4a599c90d1666111458e4dd1a32e0c445224c9d886e29c25e6ca33099e24a24fcc8d71126130c4694881899e479a170c2e10b26220208ac5070229045e08b811303d90ff64ae83fc93ef272c8cf89188ba7174c2eb840908cd276e29c8c9c92bb174c5e648a7914e277422d89da92a727a44fc845513ed25364a9894d12ba10f44b54dcfa4122b426e6d15915a1371e2e78b9295774a5c4fc48d19576114c21c88d09577236421d8aba95632aa45588443155d37068db92fd11a2110c46b4dbf8576) (ReplayFast.packedGroup 6 0x112459f4b07960e3582224c44908962a1259fca6508aa299a154c2fb055207b2084ca29125228bc26381089423335c6189295199527a6299898e8fdf3aa406a426d850e09b20dbc5630fde07ba0d6c1b7196a06b223dc47b090e39b24a9c6e714210d2e4f48952813b027459f85d9069527e670689f887af0f5c76a4c9f843a45ec51c45358a6a14a42938992987744d45da8593054d2ac68f982ea955f0f548994535951214d44c643cb9f420f2a1a2cb75068e25f2154c09d068a30ec1544997945a28cc2218a34822f045c5584537890a327a296c9970a6e14b24cbcab3132e2aba558c2a723aa2d72140cfc10502165482c4109945a28bc5128109142d14b64d1852d159522665588de5113135767338da7057e384264ecdf91c9a38847418db11cf60ade2e782b693d337644f449a1880a3fca028d2bd00a232745424525a0c214924b5c9a11b1225ac6cd4bab97562ca2689cef905fa0762670c61712b9134e26989c698c31b842b9464d951244bc46341b1a0821932060c0c303620302606ccc919f60b5465f4c09913622d446388c520322242603c00f00320e9a1e5c3cb085914de2958537133d30163738b70874b0e946d2496980821df22edc2c3224a0aba131c5db04c517561b2896884ff175413f4bfb83fe30222eec6d50bb92f660ff8bd8979308546064bbd89b22f2234dc4590d35187e26491ce856f0adc30f4a7d899a3182292ca8914fa14944c6429f8c6610b414f885c952b0b0c8c682ae874f0e9c67e48a1952a02068fb80811181227e18e8c06907320e4450845b113d2eb65968195032632ea44fc839113e22825cfc08921363d0412b4b9b9b2207ba5bacbad17792cb669b8e2b03223382313c10f231a189c1514af1814a26fa130c26103dd26c64d88af108a2113c461415982b2056c61f427f84fe4872578c8c108a62a1228eca27145e28ac518851d14492b266fd8e9b17f60702327c58f0c9e4962161cac905862bc45cd8d0c95e30b1c1628d1695932e7c6c28d9905a6342a4b7c96f15e20b1c1658d9a92df2bc44b78d9285870b2416182cb1aa9282608b82a2924f2b24596922d1a2524864908a09097a249a490c4bb124129b62738a6c95c70e94300842a9593353c5ba8d9c954b2b245718aa4960f35b424684811ab9038675a916501c1239e58388e6975b30145d64d819a2236a42428dae9ac335b473584851ac135b66b28e6d090639da682cd6d1d0a121473d4903a19a05fc6824901920624026bbc111095934ce7378e73090239a247cc44b086a113447c4cfd90ba10c2564ccfd11b2115c5644cfd88b2115446b46378c6e087a66ec1e10bd50ec647183b0980b064c0ca8cbe9343337416782b71a6522764cf889d08b62682484ccfd1a96392c1608e029203242428f890084ab07ec12a48e7980a3a4c229844f11cd27ce7b189f305d134fe0d684de84830be412040e1885a10ac07092a49a0b3d5c866858f16d533f667e8d3305a6387267ec2b905763592678c1e703c206ea1a4c2fb05fa0d2459f81ec92d70ae4688480f803e0fa46d2880f1e7d225644a895b088e25aa42ec0dd10b9339665382451bc530165838e9715b92c6e1a3912513b92bee6c18ebc913f110c44f49d18be217bc4e84ae3919a116c55149dd95c649e20d6c1ad034607b24ecc8e315f21d9a305c6e30c162fca313c62716350d260f683490551275e753830893ab23ac57d844715d1147628e83f0866328dc4ef89dd13ae27544ec862d066108f66d0823c93e7047c7ab477593c227cc4b9877512392de6765896c8c4b3f0c827834f069a18948e64b3382fe142a2dac67f106904568b2823b17d2365c2da81e503ce04542594af9a09e3f0c75e4a05940a3012152c2a523aa20d2571cdbf24f528166bb8db7056e38924d3c9a7140a0aec57c4a059c460adc6da49a79c9e381415f8d9c914320e44508447134d27e68298ea30b29258e57190a88fdb1fb467e4347868e2cca0dcc96313f206e422d89448fdb3414502434796f236bc1698d1084c7027c1a38262834f06c40d38b3d0362069c3f642618bb20d1c130850c98d71854444480f83ce0d32291c523002e00644074c63a1521a248274ae781322b9a62dc449089a2302628c013230d2ca608786d286270c4c8c5476b89421daa323c64716511fbe1a387ee9897263444d8445130d2f56378886d11121b4a592c4571b912c2e58589c6964326f44e384571149194e1c1865324ed2c2e22289c095bf03a445249f194ca297c22288b8929b204432d405f83ca079c02f47a597aa16643d28cf09297167486a82249273321461b8935890a31f2495cc8505aa30da238c11f08e122ae45582cb056a312a455cc750562316a02bc3b71786015c1f58eb2912f28dc26684d5128921fe6c08db9048a31aa0c4c0190311205e4e489cd0bc626fa3f7c5d90d151dd680c89f08d6311e46314645840e4aba010cf2300410a9e08b82a68c0b31446fe45d78756017a116c5ab17d502ae340874680c707bc2b2860480bb180c35880e325a90086055892b0eea00842e48cad0b8a16b42d5887f045a018c48c4021925621b4055877500420ab430382870c2e18544728c7f195e32843f78cad18ae205c32285cb0b26175c43f805d1b4a414c02a8fc88baf26f44e3844921ad017602e88970bae20f240bccad21b2))))) (q (q (q (ReplayFast.packedGroup 6 0x13d44c54549931e152431e84c1121e468c3f38971102a0c745f9454993220fe448741818d96243c2fd898f131217b43de89910dc618f4264849711363e6c06c8971063a4bac3058bd110360e5c3e8842d20ce060423289851316178c29d8992892f1b8c889897081fb0e8c07e4429921e261c301897b0bf6263c3718f3523450f960fe84291d920f9448744758fc225ea214c7250fd2468c48743f987f2133c0fd856702f6076c4c28429131e11d4221889b130e036424b92b1132614d48f880790fce49947d887cf072e2624415897f06460f445bf4497899e159c214898f08ea226c22189870dce076c4c2817b0da225f424b8a9712e20c5c06c84cf03f615bc03c87e71f621ccc4c4814105e5125e4b8897d062e47e406c8567132614d488b80791f622622214c2870bf6312a1fcc4cf0ace125c4c782870bf610a444d898713261b841fc44978bda1b9c0fd84cf1f4511d637385ed0d2110a64c684cf03f60a1c2fd889b1896261c066897100ce03c439287e90ada144c8aa4425850e226c37283f99fb20f960338970830301ec4c883e91316109448780fd1312119483387cd20ea1f5c289854507ca264a07ec6cb0daa13848e1407b80f602e63de898280f741d448784290c0625ec2fd898f082e15144c986df00f6226c22c80cb03f201a45a9407ba11e302a03cc3e91316180c44283ed07ba243c0fd80d90bf6263c373884d099e15bc3f187d51f9e260405c807b00f203f40c040b987d2262c1ee85fb131e1b9c48781fb099e15bc3f187d51f9e260406c84250da21b2c36a8e3f0172105c1fc8b1713250fe61f4898b07da0f74426867307ca13dc4c48463173105ee4c1868308ae05ea039c98d03b6261403983e913160e3c4c786e708b6226c568888b121e0e5c4c481fb098615bc232849680e72634039889b07e3116c4c7838f931a0a1c44d845703b60e3c48743e587ba0fa44c583b18ce640321c7c2871896260c4c683b1050e312c2fd898d113607f44c18985096a25c403383d108560f741f4898b071e262427289910dca0c7428a881f17b61f9c3f191f90e661f5456a8fcf12fe0d444c0438f850e263444d8971071e16fc4c143b18bf625c41d8898910c64b7c95c899112f621144bf43b192e20a1c44d85bf071f2644372911285bf16fc4c842dd913614ac37081db03fa0f943f488050bc618320edc44f08a206b64c7817b850e226a099c6e50dc22a3a096c041040a04cc36d410b934e28bc51c8a33222e24a205ed08f00820de400f80bd040a042c0588b56821701041bc801f017a41ec1c08283040a0a1c78c810b026e0c8408a87ef0b91042e0208db7017b0a0c0968111021e304c194866d0a91013602680bd06f2042c07a81339bf604d2085cdbb009b02f483a804d05ba0b7c19383210082081409981f101b2076a026c2dd003e0b7c19382ad017a0ec40208205050e039c096810b143e02c40d080bb009a161459e8ea912422efc8ab847513924a844e3410b9b1626f205ec041023a0c2c289810b05ba0c9c00f80bd025a06d483d81ad027a05ec4e589c7066224620edc287237e35b20bdc205071e03fa05ec0412506042c16e817b05060b6419083b100820474102830b226204cc4b381f1069a032406c8f23096a02f448e89cf13d625cc4f089e703e60ddc2ae90c8817b05ec08582dd040a010409981f11e4612d406c8283064e0c8428984e103b626ec4dc89c3017a0fc44e2433189b607ec5b3815e82f7042c19383210a26010408e820506160a1c09981f101b205ec4928a13141e25e492b89e482f7248c0bd86e312a505ee4dc8919027e05ec4bb897508863f920bdcf89138d042e1bc801f066215247918041040a431409b813502f6042c8ad83f88a930104203d0931d960ca4505813687f3047418582871b690cc60208205050e424c09a9137026e1ab40da81f1050603643368329182613ac37d92410a7a15241fc881706623c946668d5d13ba101c4df43b1808208141dd8ba71b7204dc0f8828301b219b41d84db9864e36e21d8d093065244dc27683b10ecd36ee02082050db536d648c8db513852e9e79183bb0082047418582871232272426589c708aa1b9c5b88ba7138604fc4dc832121263b2a6dcc3bb1c0d36de1938136974f11545d34db59392271c8df8c049b6317640f74da9850e067a6d0c2871b41369e1938e0e929f285c4a789b69b4b3c8c331425b850e29a4533892f14ca014412d406392ba018a5cdcc55173536864948a29142e28d44778a329b3b0d5c70746378b3e18da6ccc5cd1e5936563248b989b27131c7ca4131807202ec0984b6396c635126c8c08300412b7629e907095b318b48dd91f091bf2b7446f844715b1361652c88b708b6295a180c3010475360e0fa80a5032d35b64dc89cb123209544e341db850e24644e589bb137227344b889b513922704371863f0cea05b409f81da876345941d84d618dca358265ac0bb021917662ec825e8daf3a6c7a786d6838307fc0e0812d025e06b2224c449196a2942506cd6d20c628326b6cd4f19d606447264d618dce2a2a61dc6bf234916d637481c90b6a2e92341c98308aa263a1a9ca35145a10fc514417d94120a9c0be868318760d4a66bd1c712a1332e20c86ae830306040114cb594b2113c52b4ba981762cfa3f7c3ab0fdd2cfe0ff8ba88893) (q (ReplayFast.packedGroup 6 0xc5c4be835116da1a2c4ed838c835b2fb449c418192e225ec4bf879306222e8a0b2c0c71136471c135898282c3031c681889a818f031c07386f300d6262425e8001109a19b420481610b7e16e4041868111ca262c23884651951058605c8eea818f039c05c8b43017225ec06581f901ce1bcc0358989097a0504000898300d20f144c380c720961cd439280f1089a261481a898b08ca020c2388c7c818f02e44bd806b1312260c1e2898701ce1bcc000884d02c2113422c8985131e40d42dc89711b220c442f3866512fe031c5db82090af2148c4ae842a82c302e44bd806b1312260c03480cb03f212f407887230f3e0f2205cc161050a263c05c899100d6125c4c440b9850a263c37d820900d626240a0800112e202e44c380e30506226c0fc8067183a3ce479184b509ce260c22c8165130a414c7509015045a148c19f828082cb0f243d0879f0e72200c0ae860d23f2178c1b58992817325c4142898f01720586141889a817301ac4c481f900ce033422380f10e421eb47ce80b881370c94107406b80d626442718f2280f313841d1809b19ba10c2035c06b0736260a035c06b035a261c26e83bb0002082479190750a2601e44c784590896226c4c28ad101b210bc7ee8539075a12940f683dd1326262c0b3862d1f7e10943ec4079a0ea144c37d81ad130e13741438285075e226c226806903f226142a285391326262c36e867302c201e431f897f02ca25f41a8823d0e05058618e897080f318b436e865d2392206c409813f0e6e20344bf89ef0d3a0ed44be406b877601e40b0889b00d207e40c0898f050a25ec06580f10e461ccc035897f13de25f44b8808306420c7463d41818776195c30385c882c30a1c4c785f1019f0a0c4bd407980f2226c143898f0e5a200c399875d102a0a1c4c786e325f225fc26e897100da0c74127825115a6058411780ce80f301a40fc807912fe128c035898f0e6a0a14392807b9d4a25ea03cc6fb041207e4034800100f208bc8d788e30e06158c4be8349019203c4391873313dd01e60348079019625ec142898f12e21cb418e880b049d01e60fc80690d3603c44c78721050a3c5c23a40018bda06044c180791322000403d898f050e17ec2fe889b130e25ec487806903f23b2439187210e661f3c78b806b23c61f844bf8989045e46bc18592890e0647e203dc07b000201e44c885ed0302260c3968803102a1b8c48792f912fe13743ae873312e201b418e8251049e13140b0822f1312033e16a870312f901ee0008079132217b40c089830e5a200c40a890f09ba0fda000c079132206044c186cb0bda213c425800102f606b44c689870bf6180c4c7897b08b2112c371837711362614103906f1f363f742768539096a144c4c9898b0c5a19cc88f87970c7618fc31c85df0bc225fc3a2814f0e12456c0b3807b103620443c68f171f7e3fcc14a80cf1f5101ee03c8991030205ec4c686cb130606b44c385fb131e112c4c2845911363f744c9862d20de12d41fb890e80f306044c186cb00f205ec4c6890f035a261c2fd8601131e1164225889b130a081c83788f31f3603647ee89db00f612d44c485131326262c216814108ca0e5c5f5849902ce1f343eb8f36835b110421f81ac80f301e44c683df040e423c0ef898719ae45220efc90f00f2263414884e3131212d40ef898f0302260c2f6826b0282364c3ce879f0d6a0f96401861087bf243c03c898d0522138c4c48141096a06044c1889b00d207e41ef89870733033476483990e410f7e0ef860305110a4603c8f23131909ae036897083bf01e44c68181130617b414385fb0bfa226c4c3897b019a243c03481f91d921c843d68b47084626241cb84e300ea077c96340798ace01e448741818d9617b448780790302261c2ae83e50522263c37184d507be264c316826b113641bc27083f91312144c0e9898b0a72261421c85e30c1e200c212c81507ef2b4c4b841d38c7a19cc23290670f9a1f3c3eb87f103a63cda135c90f00f206044c383e50522263c135897087bf243c03c83f711360f7c4c2854507f10fde1f2890f00f21b2c83792b109c22e741fc897d23f226244c585131de50f7e48780790302261c148898f08720f941ef88091b3d0f7e48780790bda06044c383e50522263c10480cd08721b443e887b308420f741ef898b0a7615ec28484e108c6419c4c44291850e243c03c83e50daa13541fc8425130a030c148853b13260fdc4c484e12416077c25784fd0aa90fde31686dd050e226c0fc8971063a019c30f4291921e01e40c08987050e226c212898508760f9426a85fd12f6262c1fb83df1fee39743d784e10f9e0a444c44425921e01e41fc853913161514487807907ca17f44bd83770302261c2ae85ed13261b7433982092416262431e846521790fe6487907500f10f961f28990830303f40c043e5921e1ef403cc98d00f20fe44c84079931a136c03c898f0bf610944c3407983f617b426b898300f2226c22d83e5085101e60fd85ed050e0fe44c7899112e2136c18e84f50a92261c06c83a31f622bb40ed89852522262c28a80788a931b9c281c4431f32367a27ac98903024ab488c41819312156c2f685fb0c06263c4bd837703022634373854903b6116c4c2889b01b2243c1fc899112e218f418e92eb0a062f4440d8811072e1f443a4929120ce) (ReplayFast.packedGroup 6 0x37146568d8f048a387420a812a827734d409d8e13071a0e541ea80110026388c244847f1c4a0b8470f413b810e37140238cad1b1e091469a8e1d071a05c41dd83d51c1644ac71185910f35025e07480968257104c66f8e271c4a03a42ce8954812f0e1c018820b0116257c037c7170e321c7437e870f0ea601ba044c66d2159021e0d380871ece0a140444087810e0a1c2df88e4810f022409d8e2704ea37a413280870ba61634709878f0ed21c241e68e1d1c16107c4d04087827619b4711808904fa10243358667042a16b4713812b19be09d46f485cf05fe09942cc86810b8a1e9408f8e1f012e1da43c782571c26021c1fe84170aee21aa04bc3bb0256337c044827d04f61e6404b8e131d663dfc7058049092a078c70e4097812e10541fe413b811209d46f48265034a337c09d8c751c4e32b46c78e0104920654015859d0b9e08843a587630f1e095c7098087082a31b469a82e7228d04ee09d81a5834a069e8478c74834b389c095c12b0111065665682e5055e26da09dceed19bd022665685ad04763f2400b805900aa022466f813b06420b9c1728c6d196a153a09dcfc900b216b411d813b1ece022466f8fc900aa016400c8017001e459410a8cad050e02a4883854f0402069c0d28fe710c2334c71286af02fe26ca09dc325028902267e58c75027602242088e268277389c8b28e0b1f9631d42d6823b064232b46c782ad1dc21d4c389802b1c020b9c12483c12142388a044ccad1b1e389c2ce813b1f92459404480451c1638041248e1d01d20efc4b2413b9c4e04ae13282751bd24ad470e408986f216b41808089195a363c713859d014208540158e09025637a40ed82890e9e089c4728ee11c3a2ecc96680e906b6231a095c5ad04760c04192837f07020276669809d0c2a3d9a054c61519f902266568d8f1c4e00ac07382ff195a363c2ce80a1011204ac05487170ec606547e4837900aa081409d886103da068c05c419584ca09d40ca4089811602241078e1284a322cc448830f116908b60748f2f0e224c0a107cb451bd106568ba8de88277337c70484111c4a1a640ca813b000237a410086d683bf0f5402141db81121d9438d87f91e9202b41ae810481ef173c2e68df0806700cc8ce8ed301ee1b320ebd1af22ca1fea0d6c5f115d9060600f8aee82f701b44944165803e2b220b0c02f216241e209dd09b1ff2041207ec92903f603f451a813b2232116c2278443116628ac51680d90c7a136c0fd86e510462f443308061072e206c8a992910fd6000474e8a308277195c18c40fd92521b9414388b3222626da05cc04105b5026e0e18a0d0001015e4368617079a16ac08f859912ba129c1db8057217101e607e807880f70794100837900f606ec07c894280f7013c0f581e50402179405e855e80ef05bc7c74073850e020a000c90f12e204ec4c7806b131a02e44c986e103f60004039807711360b7422d8067130a01ec4c380e31d663a841ee898b20c219cc27d81d1107501ee035898d0172264c37084cf1fb101de14180738276263c4bd85f112e201ac4c681fb00e6226c22d806715e61ca403d40738276263c05c899300d626340fd897b0be21d644c28161132225c403b8983000201cc5768af3096a130c40089891e2e026c445897f2242261a039c077130604ec4c780b900d626340008443130e01cc06c8ea120c1058605c899312e201ac4c681fb019f136c18e8ad880ef04ec4c7806b131a01dc47780ce80ef01ac4c6813b131e11541dd807712e104ee035898d0172264c370838f027626442df89830d821fa43928287113601a40fd828500f504ee035838f050e226c4b8806b131a02e44c986e109b607ec2b987e90e4a019c18e903b2429034e3f481d51f4d02e605c8970818f04fc18782f2817302e4069889b00d626342678001109a019c06389910276260c03b816112fe04fc87983110e5e479c3bc86b505ee08c4142897a82c31bbc964862280ef260c44d806700d6263426781fb131e1b9c03b83c71e6a2a9c1cb897b20a6261a09dc0b901a6031c4c8889b00ce1bbc035898d099e0004426813b131e1b9c03b87e90e4a402c0ea8fdf062225fc9718622827702e406980c705bd034e44d806b07e22632063c31d0172226c033806b131a1b9426787c91ffe07540e781d702a502e6035898d099e0a1c4c786e7018e260c0bd86c10fce205409d899109e202e48eb898912fe41044b8839701a504ee063898300d626340bd8205050e263c37384cf08d625c44be91f900da0c5c7ff40c780d604ec4c68287131e1b9c2678205018e2644235897112fa47e418b828316d22dc409f898912fe139404d413b850e263c4c6800103b6110c4c2898700e6036428a8ea11315031e00080b91312222c4c3806b131a0a1c4c786e7099e07ec28140b980d62634143898f0dce133c0fd926112fa0a0c955832112f625c409d897e80d725c40358989018e264437d82090172226c0fc863d097a019c18e8fc70e5e1cdc3e5881b20ce2f2c2328993131614ec2be40b9818e264405c897b00d626240008287131e17c43718971063a2f4443c83971036206456887d1100a261c833861108ca10e44c587dd1309031e0b281610172423c063864b0301031e063889b211e05940b091c7050e1bcc05c806b000225c42c6808d03de060457a8f63035a))) (q (q (ReplayFast.packedGroup 6 0xc2c14389c11392246420885ef00623c8c08489cb0dc6067c27089c30c7a05041f28733102a20dc5e5806b1f2e2732018c919138e07ec14389c90bde133c5764029806234440148c52831b01341bc830b05060a1c4da89c11392246406885ef082206344e386e703f6105c8478b3f00022dd428988670f621f8c78b8f7310de379a20bc91903f617bc26c8aec831b0de420889c10aba0a0c4da80d106ee013418582871e4606340cf4109864e04220c6c4b51232423c2708b3f13860004092814103e6352c0c68cbe88230a1c4e489c10bde157448c8205237e10e421f8f2320ea26fc4de8513202a1f7427087bd139a27144e189cb0dbe074a1fec06d049d0fe640e8a8c87ef0de41fb4109864a0de414187bd11e604241fbc9dd068e0de400f810f008241ec6dd43f1a3461f9c40a84db0dca1dfc31f87bb20a9092e5298a59143628ec18880d10462092c78241ada0b60a1c52b892d14b2286c0fd81ac874f2e1c0268a82854f26a450c42a3854e2182089c287054649bc152811322b50b861888231049d0b6e1918b8c85a70e54008801305c10ade2ce82b680a3014414382da85270b4c081861d052507960f381e480ef148403b401b80360e9a11ac20719ad072e2938234832b1b540ca405580aa072a1f3d08f126502ce84780b287bf186c3c9429f84320a7a1e2c76b084d0f061568b1a876f07fc5f843a7801e0e9a1dac3150ffd0ece2d592ce875f139445e43ad8ce6146427b43a188a610ec572439f89f211b4833438f899e15aa196c1d10f6d0c06017894a84c72a8c5508adb088a310211ac1fb099e2e2a116cae704bd08562788d9083d3019c81d87c8831f0104756415b80022bc44524107975a2cb4673818f1a8102fe8e8843c806300ac0188c3e81572c64293851f12022c442238b2a814f099c6824063995a0b9a001c003211e311c03183cd1aae01246b283d5077602ac6568d171702259407380a681170f540104063a11e311c0558d6500c635c41e180431a2e041c2e2925f0b9224742d5815b1a8a19ac04588a901d208b2045c0e720de27b2031cd6501560854334866500c639946ab406383d2351405f838d0802423c6238049077e018c6ad808b045b44cc66140bfa11e311c0558247017d018e8478c47071a105466180e91aea0efc02480ab260608b43868d2d0dfe1d5c05f911d046a1e1c20e82ef04ca01bc1318062842b02ac2e441e98156067a083d08f188e02ac12280bf97be3492045c08b004e03a40f491a68157000c8478c47050e02ac6618adf1ac902ae0558287017e34b401e917d1aea100400184151ab617348478c470c0e2c9a05fcd65000635d42e7908f188e0a1c3038cad1a2e2c9c4528405081e11442268d5b1986271c4de80bf0dee0f547874003a11e311c0018d45049202aa001d08f188e000c6928245015732b468b400380060a1419640039aea0eb41bc8d550b5a08ec17c806f05da3f2400c8017001e45946ab8301042a423c62386070c2a185c11380a91aca000c6618f011a2e2184015859d044a1d2c3b98107015635aa001d08f188e0efc20780e9000611846b98d5b0a020e3c1ff432d873e0cac185827504fa34b41d0806f065a2d8a1cfc39f075b16b45aa823a873f09f41cf85ad042a170c2e2868708110e7e13e83a1075a09d46968cc3211e311c1cf8d74875b3c0468b837905d221ec51343a185f2162c00c850d0cd6185c7b3439f9e8635921c7cce10ba50e1e2f3840900410e0e07c808285630ac4037435b81d20f0c4b2434996ea00021a1ca651172115c528433996fa110422b8ab8837b079c0f081bc83d31e4437f8049083e07a41cf42819f8216541d98280866b1b448b89168847b1be4142823c85fb06d435742df8de219ba16ecb13181e2a22146c28d13750b6e4f882db118210dc45d42db887611445374099813209fc2ec840885af10ac13f842c855f199463541e583ca0d0a14cc37900410a56377826a8523321415f8c7084d708141c1418d831a40ba12bccc51af1088601790c0841f0a1c4e4420b946e28cc07e8a2e83c7192c3ca83410672241a0edc4cf1efa2cda0b8c37302e1069e14c864e834b1b3c36484790601065636482fd16b9064637a8325168105c633b85590fe904ee00f8bf8825705040f9852100ee049430940ad9dc21d4c38e874b0f2200bc2e6808b07ce3eec05684f32211029e1448f23066900ee16b803a812f063c00040878b3e00ac1658249044501be0378087012e382a043ccad1b1e423c63a802b010e371412280a701ce011c70e806f2142388c1e180710e1a1bfc09d912b07422e1470984931c3e04447ab8e8b21c2165c0ff8b56814f04ac0538e0a82770104037412b810e37148478c75008e32b46c78245005638741df812b00e21c3438786ff0e9a44ac7098e8b1c4e494c66f412b80de4284711908f18ea38741df8cad1b1e00ac0438dc501d2337c0958e01110e1c3437f912b1d16384a095c06f211e31d470e80e919be1efc7138e25010e37146568d8f211e31d4122806f17ee382435786991399029e0378097879a2fb2037c1a7027610040438dc5008e32b46c782451a6a38740958e1300de389420c809719bd01be69a813b0256384c1c38401010e37140238cad1b1e09140188e1d041612247118aaf19be03a4045819100de029a095c401010e) (ReplayFast.packedGroup 6 0x280c48f89fb10d2445a11dc23b07be15e21c8c5fb072111e62cf8c0088eb32dc68a840b1a1d0bde46288b505ee2302056ce491b3633a40568e42884f329c3498ca4877b0f14213874716d6128428342d785920b5a19cc3bd1ce1098e19c8262869f003c34f42798cfe0d941a7827903dd054e22d81fd0dca019c26d831d15da1f247ff86c303aa073c0a9446d80ba0a22234c22b1b5d118625a8b78887b03d41db443790da17da0e9d08f004100be01781d2885f00bc5a44429805e40ba212c02f104d101601787f087c700bc39543c3805e1c2a1dfc02f0e85097612e8d8508ae116454243af8cfe487a17ec1b305f90bde372889109b607ec09f831505ee1f9c96083af118e0efc7c48000877f1bbc1b68f090a2a22fa1d7c63f12090bde31f8315027e1b9426d87330ef6205482e82f70f7622921cec919138e3c344dc418f865e0a1c634403f8aca171a017c03f005e3b3c41f403f908600fc380402f8e0200bc421803f807e123442d403fa142121c362402f8e021f1401f8841073a1c14147802f0e4d00fe38087c5007e077c362403f873a1c142ae828f0e4e1734205905f0f221fdc01788411e5a215c01f848b10b500fe088803e805f157482f87ab0eaa1c7c205839d0e0a00bc2b88ee1215e063c42d439d890a11f442d90a10d89063e156818b031d0e1627186f31675070606c83b7096106ee0e081ba86b7465451a42b98572365c603416380d207e43f387e90e661c940b181d5057500260048f52846f08dc2eb435986b235f215fc4e120dd029e1ad80a71ad2000a15ecbe1057e000c15e806e857f0afc5a8435b814e341400184811acd0c16091800485f70a2c08e807085d3475408f42d78596000a15dc1f91fc50ae68b292a515a105660ac921a81cb431407286da84ff0ae415d800284ef1b3c1ce42618c7e06dc75f8bf2836f07cc8ee4099821e0b640ca82770cd602641e1826108122ca40db82fb0d49026613b8279013106de33582d908122ca433f82d9021e06545dd8b291a2606da13bc2d9021e06541bf827704fd0aa66678c33048a336213fc38105ad09de17d82a915ce3e0c13b827f0c2e119a10bc61517a9026616c821701320c941bf8dbb1412304414442d79d3e2eec30a85e88543135c22a8c3a84830de4002421188b210fc476408f831604d404785f30005023e0c58125122624fa03fc01305420c12038ccad05d1001e829888505ad00160029133000a352c03f8d49000e01c41ec83d5079a30e46a78d47083e038404784191aa215a4108930b0fa63d9a108c8f713fe019c4ad408f80fe001c6a58d531a9210141ec8c3901c20f346a3841f00e227d4476806712b101fe7458004800f001401e8071000e015e20a83e2800f423c6568c25000a352c01e8d5300e23524202800707760f541e68d4f1a8e023c20f917d010a0b5c20c92d31aa215a44ff4007a266001665e8005211e30e2002cd4b00c232b46a98d0d000a494c61282491a6e0bfc0038d47079a20f40a182470b623f04336805712c1001e6568d0d1aa6001492982491a6e01846128ee100fe001c694407f80920e140748d53081e32b4686800524a6092469b8ee1055a0184612802f0b9e3d0c95a807f065609941208d30800f09d43c982f910c100160308d53195a3434017859d0e961d4c3b9871d1a96103c0748c431dc63cbc0028d49000e34a41ad83bb07aa259461283af0b5a09d47b08793217e186417682f906560844698435b8ea61c746a98d4b1e5e34a46568d0d1dc6001c2ce802f1886352420780e9000a41a43a587c1084a0d6c4b28d4f077e351c2d58f610c32434484a9097092635342348521071a104c6a8442580c232b4686801f0492309469b8dd517be199c5b988891e99108e030802087872b8413a8017034a36c21d7c0711a6e0924254888e848f16ac1e685c480e3352c2118247211e30e46568d0d00560eec07383cd1a8e01241d78d1d184a01c438686ff22560f0a1d7c24707aa353c1e682871ece16b48e383af10d5108e847874101ce091c8478c39077632b46868d530b3a209468e828707aa0f347b38d4f00ea31721e1ce8b1a91091e143908f18722f7c1238d4f078632b461289bc848f0a1c5ef8d1d033e34dc12384231a8e0efc4de4423850e39921beca5900db01b44e4425d9b0a471446141e584ea09741bd837d03ca1ac21d9c5fb07662c0a20ed08f0e810b4e18d91ac8213042494f427f84fe36c2147c41305a501fe5c9828f00fd002e0f3817f0015105e8b28dce882306c457d440d90ba10b21fac4c12581099e19385c2818303046754259991a32c434a8cae837708040dd40c19a021a5467f40a7814e099c24684831cfd024e04980fb0181092e1bf8f2100d506b67a6888503b22f3a0c6c7630ee6187412c4037870a00da068c9f9051101ae0358381050e067c068906f017e0632068c40d0b9101ae125803106160a0c143892d14b2294c50d80d100d6295c63481ad064e0c945148a3b1e0a04fc3b6873305e501ae1418a1b06ee0a1c52c892d06163c8c83a8fdd0fba151c03584b514ba29540f986df02de19cc1fa8b09027e3f121fbc40d1c0d092e0188283050e24b41fb821b04960c8411543f794a60a1c52c8a510872063614182870b92067c1938ad707ee3682018c0311e0206321f2cda91e4504265008aba8063)) (q (ReplayFast.packedGroup 6 0x9da0a6c14d0bad00de1068036874311341d0407f803a01fa00dc01900350e962c7880e843308645d5402f8a3e00ba1c7c00f0fdd04ae25e812a8707163c1d240f9855a2a52019c0f900650b3613d8288856b0ad41668d088567000c03782b30579065e3f387e50e663c440af81cf032d0a4e149921713a50936795824c80fb01f4627434586d62c3a181c6851b910b5e1e7838c858b070c1a242a783860d22146c08b0dee185415842699da23152045c3db011508462cf859d1cf1078e37d82091f1615f20bdc5bb0b31015e02b86048297423c79041478c9634ba089c2e908ed02e646f82111602110447840658d1a1b8403284d905e2000408980b9070607ec1568147064a0b5c4624147877623943708383114a13642b38423028e46bc117814b04ba1b0438387e682971be41428b8703ad051e1dd84e88173159c1dd8287017202fc224908f22a502e61dd806b050e080415686c10fce1d7405c86f50c96308c1418b8703ae05ec5c68303027a07ac0a3814b23362fec4328dd282f70a1c26c8567077608bc7e08e2f07fa12b48cc8817082e454a05cc6c10fce1d7426c83bb00d6108c2b384ef235e08bc1fe80b88227136403282f100021b842b383bb04d2078c36087e70e662054089817b148a43cc05c4113877601ac1438201055a1bd47078283170e044c6fe82a721e60a320f1c06504d20a1c22a81e3148509a603286e1070622d40f1c13f22290196187831713720c2c18d831704d20b1426c8567055a1a341dd89cb114a383c14384ad06ae078c4e485e3102e1154093838f000204d48dc85430e7634ac0328dc6871f0c5c18d89cb0dea02ec1d3838f13750b1614188a484d30c5c37084d900d2115c83682690a861f8c3f480a100021e1439282bb03a207545de811d05660b14541907713750e0e26c845702c641b2151d22b092d0a8612e92df1141092e009874680d70fdc03541138226035c50441f18dba478434e417b8c5e197a098c17b145101ae143806b0b9102e614389c7137a24644e589c903f60a82035c06b01b20a0c1bc8205050e0c9419383e51b4202e404682a2817336a41f2806b01b20a0c192842b064e092c1c18205050e07c405c8131009a02f422484bf2531092e847824a895b0a1c4e389bd123226d44e481fb16bd10ae8b28d9708611036215840d021e18aa1f5c3eb0c6511ee29a8182883f19b43424243a40a13c2070c5ab08f501f6124821b048601f418590ab004101f664982cb00fa30b401184150832332c6458c8901c232446478693157a107c64383cd0b6d01f62d68c9108023b843a787f900fa323c2098c890b46322a03ec48700fa323430383d50b8902960528000895348ac09a8026894b087400144238846423c63f41af835e225223dc3d109490a461488c4c879f423c045433da3f604d400242e5942e28cc45986b914690b762e28f3f0ac90ac62f3803e8527412448d4267850e091a0bcc1ef067a1b4a08dc9dd226e25ba042ce491c3637d46b18e790526397a02fc9c1139210e44df405785960ac2011c02322660f5476790a31d160f641e68cb50532046a011d13307aa3b3c02b91570045015e8518e8b04ce21b489983d5079a00f4820805724e602542ee84ab2262258c0384057816a2d3425685931216413c7ae807080473c0413390a3199610047678e8b10da015c89983d907aa0f341dd803d00be02d40108327040205e4011811b040225b4010886d0142047416c890303422ccc59e8085050a2ed416e8d86810b25b40428b19015623ec3168e84810b00841859299079d017e78082672146332c2008ecf1d1621b489983d907aa0f341dd803d0efa0b9402f8525021a021488380710b1621ac6c342e5a1c20b920c1ce831d0a166c64e405f88f6142c0c185ad00bd11ee2878b9709be0b967b18070853f11ec735847d1ced046e03880a70236413c3148f631f6641041554267a2660f641ea829880af44cc1e6803d095221b41338057081a0da462842679e0244cc1e6829f22660f347458ae31606099a14fc03d05ca3a2c14f4057807a015a254d133079a3a2c93244a78d26391a251c7570ee6161c8264499a0821942207c6c722e10d0697a875b05c107962ce8160804f34f40138cbb038f423c083caaf0041009e013908f186d009e6a18cad1a16167424c8d3b081e03a40138061014200841ea81c71a4e22147a6826503ca09d468d8245237a26fc209810683cb2dcc03081e51a360d0402382450a220e1c2d085c6838f350c6568d0b0b3a103c0748f2f038e1c7c12287fd1a363b6c3038bde8933350c24c8cad1a15126620780e9004e167466887a30c0e107c1238d38892f04d400142d7899a2b62140c5ab10e1063e0c782d71255063e626916d1869027e04f8281122102fe05f818e892b39d434a8e7684770c2c30b92e50632185c30a85b9090621b444492ef06160a1411d848924b23942249d0750a8e42aa244c61510da222430b88351d1e085a241c2870b7e020c30a86cf070d12060a091ee873305040fc806907310ea696485e6873311041cc433f86d60ea2140c125025224f204fc125024e265202dceb50502027c5cd8f4d067e016a23fd2df05110f7e3f187e90f0a1c948418336879f0f3c458888f115e301445643cf938e07f41ef9009079e1c945038a15124a1fa42618c6087bf) (ReplayFast.packedGroup 6 0x23d4145920514ce27244f4823114420a0c13c88c302d6292a0c1c137150a020c19f8a3482d700040b69013240a025209bca8b010628d400084db024a2f5c3f3873302d2290c19092ab026e230a0b4c315036d059e32a8a430c922a2c18a813f000207cc0b38a85240a299c4e489e9024a135441b83b50e621cd41188f110e4a288414188c300ce02547e68d8282cf2a2c18a813f1ac23e22041c08302b70c5c4e440838002020c54284cf055a04d409184a902b60c94521813f036e0de47c4872f067a1ad43bc827f05e9056e0008083150a29f45454083855a056c521830f095204d40008123240a0e6c0358a591186030c0418069012a309a0adc2ad02b60d5c79c8325151618c4151415b855a04d4376800102460cf41b2815b057e01ac14181d682b7481453380011186030c91e8241070a18c4545415185160a5c7d58a4a827340e43c083f4826f227c4e4412986c60fca052c317126d02560528a6680af181402b91a0803b0af415982cb05690046008801d027204a409b8095069104de1158625058a332c29a8b651c8d04a6008801d02722c1a07dc01d002208148478b5680b7016c829408b995a423c13b8f39053242ac83a85390116082479c920502520d8414c886d09520abc18c408b9e720a64045800120ea14e49028f39053212d414388e5026e246445289cd138a07cc07d812502de19cc217812b183504de104828711ca41d42098539050a1bec79c8419240a100414c886d0c0e316485083930c2a0a34746800f002606a43a3818f026e138c2dc82af07660dc4938806303da05442bc85cb12960e2209bc4ed21b246bc5588313095104a60c4823c82433ce4077c20102fe0d5401c81be80c3144c4e3819500c2028c4df853f01de028409088a5050e27248df845507d2499413780d9137a3ec484785af040a0ee2090c9c7014626fc22b845b161626f44e483e9160616fc0a140ef939a271c05189bf000207dc07788a508ae116c58589bd13920fa458183970746270c25b8b8b0fce1f943e787c71e2220ac0cd89b913760d444d589b708c62f1a077c9cd138e028c4df800103ee0a1c48c89c9237e049426781cb08aa0fa406c81970fca26f47d8908f06163c44010819d1b3a13aa051c451089e083c4524061832a00044e381f70a26059c45280610a7e26fc0ad8137014603bc0e880cb105a26d437382851391028e0fb87250fd2060a030c167114a06542798001138e07dc42888550a2627343708feb0fc61f943f48f170f5a3c44406872500c226dc1af873b0242061c4df85f50c6a04a479e86bd0ce209cc90081d102d6028c0788169136a06847db89c0834310843d893050092409a0b4c7e102d209c20c3c6e1065a3aaa030c9c702ce06542a98919000227347f587e51e2207dc4298513024a2d3c4dd836106a21a240c3829d03b2228c4dc829b064e04fc350806111ca00842728afd07de16f20b3c1950002271c0fb8513050e081448c89c910ce1f9478881a1139a059c4db8125169e26ec1b083511b4e228a0b3c9c7050e272437389190002144c1af82e302461adc0508167083a456c2ab41a1938e144c14389c910ce1f9478886e7123214fc4df81b3136e0d640d089bb039e0d946f3830b052906ce955832106160e720cac0010a2627142a88195114a06cc48c41a1a08e048c1ab882d014206820d9c9c7050e2724373816f024a133c7b487e51e22404c83280a106ae068614a814b840a052c01841958a26271c00089c502de15440ca89c908b63cc40d083570fd21c940d989c713923cc400087e30faa1f9c3e780e7123206ac4e185c908fe155a0dac45b0d42075441d41b381ce24640d989bd11ca0aec0ea86a08367214c57741ab80ee1aec1d341a18dce04dc35b41958aa200044e2816f138e04dc0ca8457137a16fc4e58f7706ae2ec20cac0010aa204dc4e2816f138e07dc2898919099e15b43f28f11229e0d5c3f981c9138e144c48c84cf0ada1f9c3cf86eb01ce15340f78679138e2464267885302f626f447283c8830731242b64137824a246207dc0cb050a26d2071c815080900ee484803b068d036e16c810f032a0862055ce731b560b44722409987e60264313409180ce0d0201cc03901c6024489b80db05fa06ac01c92ef0db606cc07a9093026e282c7808abf003e06d41238395082a103417780ab053e34ca071c03901c6008c84940e3804606ac01c86db01f603d40488abf065211840d981ab00721b6c78086ad01b644dc00f81b50342038c7fe82cd13ad03ee19481ab034206cc01c86db0d5a44dc00f81b5208a275c13d8cd281c7269c4d98e6f0156038c5da818281b7024401c80db0046101a06dc0db0b7e2fb206dc1b3007244dc0118f0101222afc05ac96d134e082a048c66d012206d45df40ab815628146e04091807206cc048801f1d5202d48524091882e00e4048909301b64bbc27840db834203ec0d9801f035607b401c80910222036c0da8289070216ec30a83bc812300e40d58091082e06cc00f84491b2a0f542784449882e19b41e884f0882f06d483a440b8d9215f21fec01d1aed0fde26090571ed60fd21f2c56114110bbe4818b3283cb39e47308daf03ca33ea081c10305de128a1edc4192149079620581e484f31bbc13c43a7897a12021ccc4c7073109de2498f2280170774005420d8d8e)))) (q (q (ReplayFast.packedGroup 6 0x20c5468f971706217c58a8a8514fe0c9452184c302820bcc7728b768107000403f8a8b25de28d449b815b126e000403f8a8b25de28d4093808300da299c01a8a7b0282445c54280a514b212440fc88c300d6383c0f18026814b020c49b800100fe2a2c9778a35024e00d453d9117150a18d454086f509ce471c56e88c314fe07e433984651392019c3e1408380da14c4533407f800201fc5428f97151a01b453380830a620292041c07f150a1bec49b830b0636020a052c00100fe2a147cb8a8d006a29ec49b84c90c7a029429e812106ae0da41b18a35149618bc33a81f0814b000403f8a851f2e2a3453f862d000201fc54280a50df62f8c5218f97151a1b7401a8a7b126e132482b881b0fa22dda052c07f150a3e5c54686dd006a29ec49b84c90c7a28d4169881b0fa20e9a03fc03514f618f449b814103f61b9403f8a8d014a290c3778be3247628d2052c07f151a2e0c372893703f601b4533803514f6050442f836d14fe145c19883f70272047414582c100e228d203fc6e5126e07ec01a8a7b099201b4533814116b214ac3f3881505a628d41b4807f14860c5409c82fb066101fe49b806d14ce2d6401a8a7b09921b943f3881505a628d43e7849d072e1f8c3ea852b03f605041a88be314961b2c1b9807f14fe21247e7817714e20f7421983c280ff00d453d893709921b940368a6716b21f9c40a82d3146a2f8c36383210f9e12741cb906708c6159c32b917121da237403d842280db24dc01a8a7b00da2a140fd84c300fe18f437280a5151a072c3168b7b24c224143f38a43146a0c2c3e7835120ce0e9c525846314fe13fc00092e50a82103a052c0a500da2a1403f86e5126e07ec01a8a7b24c228d4377836b06de01fc01a8a7b00da02945428a7f105e2cbc52540a5806a29ec03f863d126e01b454284c303f6144c29f92c114fe1f9c3e783a680ff00d453d893700da2a14261814115161bd403f8001014a2a340638a4b06ca2bfc289853f14fe05bc2378f690fce1f8c3e787d50355031e0528a8d151601fc00086f5006a29ec49b806d150a130c0a0816d019a033c51a836b018e11bc53f853f06dd033e545807f000200d453d893700da2a1426181fb0282048c067873302b6057a067ca8b00fe00040368a850e7a2cda066ca8b00fe000449b806d150a03340ed8a34819b2a2c03f800102da0dcc0528a8d0dea00d453d893700da2a1426181fb02822db4235836b11860774063856f10661f9c3f180cd0f9e1f545388fbd035629fa063c5130a361aac33e8a7e814b2a2c03f8001006a29ec49b806d150a130c6d187e51e2202940b6835d0665029601a8a7b126e130c6d187e70e661bd40a08a4b014a28d4193836106a209ac52188c313920c44033905c814b00d453d89370986056c178407fa5de28d449b806d150a0294546815b00fd029605292ef146a1bd401a8a7b1706152c58a885f06ce0c9453f8a4b0f12290a052d2ef146a0d5c70a80a522e62a32052c30b00da2a1403fc03514f624dc0a0911480db01b452c807f0f7a2a2a03fd205151a24dc01a8a7b0df641d47da85130a72000453f812508ca18b4247406da5a24814546800100fe01b453f407f926e00d453d87dd206a230c1cc8a7080db24dc01a8a7b0ce601b40954053889a296201ac937006a014c06382a1051100d602988c3006a2a2c0638a8503f6468c3f4872513920c740f4407b863a2722029c0351516031c54281fb00fe014c0358b15151a033c4e44053806a031c03f886d211e01ec14180a500a603640e082b9029902965218a8b150a0fc44e4405380f6290c01a8a8b018e2a1403f805107ce02ec0298b7b162a2a3203dd08f006a2a2c0638a8500fe21b40a7807b23461f8c78b87ad01a6013c53880a51442035c11b83b681a7423c1418a21014a12c453840a59fa63dcc7fa8397045e094c3b3870311c627641b18ebc80f701fc063814f009e014405d83e703ce0a0c32a81ff00a6334c1834053817a0de4678404fa11e454c3bb83a30bfe47b201ac07f018e00d4542804f14b24bbc0358a35162a0194546404f818e2a1401a8a5909b207ec03f88c304ba27249778a3500ca0294546816310be15b428a8a7e806b031c03f886d09ca272465692ef146a0294069813707a6014c6ff8deb093606c4144804f00f600d41508872826f034c03f80c709ca4bbc51a8cad00420de414482a125de277404c834681a701fc27292ef146a0804656908f00420c9405e83790506218459f80f502f9031e1cd8baf1e45020e9728a3480ff01fc0008083151a034c51a835f06f20cf203fc0d3146a020c06382090df63ce41b8807f14860c3c254407f8caa053c8d78ed500fe2f9c0bc833b04fa1ac2069c0c701062a3400081371e720d5c1b08a4b02da054452180d30f161cfc1994151818e08240a88a8b09c64b1a0a8c083151a4064000413781062a340008321064e290c80c8a8a818f031c54240d382a23b52063c00101062a3429781f30396133c09287e70fca1ccc3e38f11169e292c0698a35159e01940638bc715162964521846309ca3b2a069c001024a0d4452181b706222722041c00103e6020c51a8167026e1ba4193834516da19bc54288c3096a139412e88e50a521a84069856c826f04dc5428a8b02ce00040f9812509aa060c52183b502d21cbc39887791e22) (q (ReplayFast.packedGroup 6 0x38da014c06f05d60d1c2cd8029187e31bc62985cf01ea31cc57c8536805301bc1758347005202046c08af9028a045c1818daa81031a542cd822504921d3c0138ded0ff2173c07a8485020a37f4719840121561042037cdaf194e092471c4015a11e0054656806f1bc2325c04280810d2a33946d74081995a325c1a380f7004600441bf83810642037c5118a47010208c45448d2119aa09dc04b40df992e175435480df215204640a8815b048a344404b8cc881ef32b409692991472057c5d880f682bf091c0d880111e46084a07bc03f145102166568c971bc20d1c03880850d2a03dc94c812d81120f54514803f147103de2cd80f7022e09146de8dc30b9e03d208bc48b1a2103de2458c3e810b3394234406f995a0d1c2d68fc90f2645940d2800f00320be4953841f02163d9c6ea822701522ec45e48085022e4444001846900de37dc07b85831cc1045e725800509163912085c379002103d630e909d031a3fb203ac07510d503be1e68247069e191c16f40d585d60b9c1b090a8813342ac2f54081951e24ec12a8a4680db0a9406c8a0880af305c4db4011995a015c185866d064e004408e85b301020f340c0849b1e4602640368065025a144c435810a80db026402b866d01023c8c0c083cd0b7e423c1938cad0512414c06a89dd00da22cc4db8a391252019c21340998022010402b832701323aba06ac5bf114102065f6801182be058c02b908f0cce0c943368cad0b7e0f340b3801105061e4c0408b0501aa2f62040c16700221bd410280f5050600f48ab86af064e0c9400f8fa124ca045c4308081016648a405382e917a50206296889906b639d2008d1570d5e0c9c0409273018643d40084081840203ba008c081068e0042077c0ef0e2a2c146f58473014d004693980110185059e8ab86af064e070c0b3828920a6020415341678136455c3a08deb10d5058e02b908f064e0c943368cad1e46057c1e6816305061e4c7678741167e37ac000886b124e253c691416380ae057c1e685bf0cda3c8c2898327195a0a24829806d11420d1a036c06d0069057e02b806b0cda3c8c8478667064e0c9465686f516e623940af892710c212fc0e28bef095d057e51988b314522bac4fb4057995a383c84783cf00422dcc850805705860bac013829302be26bc021415f990a31dc70a8c810d2e064c35789a2829321ac0a483471799052602085b30291056e6538537187d05466908ddd090a378a0a6caa51b820f448294127922a0494093899e827330d46138c3d0b46311209bc4431459029619080a48257385c6f98e691ce2391415b8daa8103370441c8b19010206ba021cc7b18560e342098c8318f22fb40218c4d031e168a01fc86d0c2a00fc964908f070d00fe01f908f00420eec121812a826313c40e9412b87760e3201fc3bb071a18544368cb30dd60eec01f867d0d9e050c656908f240a1004303868d07262fb400980250e8e13c45ff84ab09720ce409586a3014d04ae2ce89270b023b9c11241238b1e164c20190d8824317c497941098db2000206bc09f0c42000a068c3a1017101f61e285052279019601c813480af0c2c0108cad003e42841c382eb0586015c0688293145222cc4db8f391c2a01f45198b6508ae2edc0344057861632b401090a105d60e1c37a8065027619fc1238bdf106a11b479c86af0a26015a032c30b195a008485082c305d6035c79c830d061601941288b251465035e2d690d1047d034637a801f027619ec5ef865281030d7c1824009995a1ba41d780d701a23e5c0408289162a19b41b6808d1e12072435791731eba4bbc1bf832503462ca44fc89dd0012132c24d851c81030db406b810905121ba41d780d11f2e2e9433c8b2307824bbc19285b513f2020401a8131145a28cc66388b2821319b458a40d790da120c44140d18dd22c541b6832502763e5c47488e70a960d9c068404f816202dc754804e81a737543c986f1034e10dc31140cf946e2bdc4db40cd993e0a8a063c86d02f50296142879280cb271c48c89b7139a01944de4095827e10a2040c96b136d01ee29c857680af00d4040805700db22cc51990fb145901a65ef8dc880a70d2c8a48108806b020c03d806d14ce01fc2998937024a00d453d84bd03e605040298b0f068a0d845468a4b169e1cf4399815d00d2230c8e3837c80d300d453d8937028201fc09281f3097a01ec0418053068a2a340368a670a662c3c1b08a4b169e1cf4399815d00d21ef452c4053810601ec03f8937024a00d453d84bd031601b45338135014a230c06180951982139c0298cbe814b28d4041807b00fe062c49b91c7139201ac18b84a8810701ec03f818b006a29ec49b8141150a020c4e480a5146a0c5c17984a90e5e0c943bc828314862d2c51040a5810601b4533807f0a662a1403d8937024a00d453d84bd03e60c9c70792ab06c22a345258b8b1e262d3a041ca8500da299c03f8533126e049401a8a7b097a07cc0c588c3136202542b687e50fd23c443928f0b1b0501ee0368a6700fe14cc49b812503e600d453d8141151601ec5428d6107ea3e2493087e506160c5451a8f1114860d44525816d169e360c54692ab118501ee5458937006a29ec31e807f024a12f40f9814100f62f140af84650e6e29fc40d8bcb07f101ee03d893680ff24dc01a8a7b000201fc54592ef146a) (ReplayFast.packedGroup 6 0xd4007826d0076198c0f98261009a05b45264049a11e1d0465581bb0642012414382ad003e01c40a5810b08ce081414183811e424aec02980890f4a3c8c4b68db280a7423c1028741050e119c11685c90776007c07d828b0002039c02980970552166c02c80891421016625a8da480a7423c10280ff01923c841438035001e039c001869500a60fec1ff8fc30fba20a4527826d00762a3c0b681f30849014e2cd86951d1a04e4029824508ea341c6ed8cb680a7346412b8cb90f52347a026c375012901261438bdf079e423c655820505060c845f44047801e423c1438052808b25a4175403b9482110c51f403180a2003e00a8cad001e00ec8478c53040a01ac1bc8031009a3c84688891902ae36ac02284012149011601d908f18a6344479080d91232055c6d589bf17520f2a01dc0150076011c0228049054d011e007908f050e022401d8f23002a01140248b3f00c100ee00a800f04ce0844073803d0046019402389af0832024c1dd82ff01e2134477880450075011e007801504ce011c9328030808f003c0118065050e3e8420a85d31d320de4079404586f2003e8478021001e016400a80f5211e0a1c07383d517be32b45ca8087008a314c6bd90db0e1a040c6c491330e8217046c080d50389011600a83d5050e2f7c6568b95010e423c07b83d5050e2f7c00a80e7008a378c023821118010116073859f1802011402384d1090a425c6ee4087a11e039c61f8d111a42000c0238478801f32b484780f500b205641ea838d01ea0164847815907aa040468880032266003c61f80870ea61c7400a80e70802088469580af05062212080c3d5211e055407bcca7215644cc847800f01ee12342098ca2815f039c6888d63015e356207bd08f01ce30fc6298ca519320b245b040f5879e32b48478021050e172471c925f048e42845ef80ad002a2b4471780271afe26dc8cc848505ce46bc6318e3280ab423c2d680551c7d03c600a908f01e20f3c4de40f1995a314c102828306f201340188c8b187e036479082cf136e24641908327137210ac4e5825518ca134c050d07507b63c8a04ec01f17522ee4499406f95962af422288da805300540148049013a215414388a510a2185c656860701420a9c0788379136e0dac9728361139a000432089ba809301bc02489cc81e30a9c1bc8d7e81430a1c4528285136a032c0fe908f0142008c43e89b70e4a1fa407884b507aa31844de803f139903c66568021053201941a3409d8a2600a414388a503fa03d44e68fe90fd21c9414289b5019603c448c88e50b7e0f3c1ea89cb06f2136c04e8e7081eb00fc08083cf01ed00a601480f502030de401f8bb101ef00544de4029850e03d41bc8015138e2734791908f00520f5447240f5811600544e340ef8072043201bcaf50f25003e0078cf5006e32fc2458cfa806f33ec114806919d200dc67182c7001e33d432c8049002a33e42cd804119921dc431b874f0b121fe42e88f2c806f00540348cf90b3633a40078cf51e4a3324168821f0e9e1fe423e8cf3090e33dc1478f8d19de10046cc400f801e077c664400f99f6003c67990a1090a32fa007ccfb002a42841ea908f072632fc617801317121d2c3ab800f1ec6413c31484a1006e37542e38cd50b42169c82682ed0556123477c8cf70aea13c201bd0a1043633ec00a8cbf171230343a8908f185e1e0c32b866d19c6055418f400f87aa0e4c007909719da1dcc8508cbf0b3e336c30e8b3919f212341768cf7051e33bc2e6803710623352072c5390835037e35680e4815b19a492f82b0810b42ac9028539010342b433482dc80eb01d4331406f802a01a43578041072a45cc902806080930124034808100de129c725408180de3922024cbed00d20054850804901020f3472086951cad02061e68e548093010404083d91f1a1efc7af8ca50802397c73c8049195a33e47248dad0b3e0b4404240818102423c014408180821efc7af80ad0102390c34a8e60815b33a434a8cfa81033e340208f5f0f7e01246568080813b391434a8e728103046c20080810d2a166c6cd80ad166a4b4c22e40819b5e07942ce80811669021659a81610103040476b406f9722125200bc0ef0285005600a801700d30de402c4017802a01a402c806f002e02947b34017803e2fb41e68cad05fe16b4850866b22c20c8c24c905310622f9400b827d13e5005e011801700820e5426f8d3f08360cd45b7840880df016417f85ad214201042d98081010a32b4095827500dd02168508059195a01041ca90c5026a4b4c58f81488103043c17c8eaf104208041f24069802a01a4085805880d342847918cad2142423c0404059a11e42840104029994a29e46454015995a423c00a8029050a0f3c0344029802a00a46d782850112045c6d54029802a00a402c80850cda4a6404e82450916329a04ec48b1bc5021600a8029050a0dfc1c080890bd60206331929880530a141bc80111ecd0056847801500520de47e4800f1d720082014c015195a00a202ccc3f1a220914690402986f2372200ad08f002a32b402c802907aa4a641ea8f230022198a014c02900df0e041bf81a50022027202cced10052042c614825e805332b46e48ae10f26006402c82eb079e2f7c6ea81450c96085a00ad08f002a32b46e48fc90f26459402c806f005223fc714406f97fa))) (q (q (ReplayFast.packedGroup 6 0x8c7678a3716b601ba024c0ef020d01064b68f01124e008c09384a51595007e907801f086a013a013c041190a320401390a1090e108a013c041190a3204246802680833b3c0248041195a017415690fd017501766568c4d1856320c2d18c7908260b5a024c049083242940104049985632b40138c85190631340c785a318f20a3c49a403f8dba18f41d387cb1299002602480c7001212d40088357145228cc02a80011c5a26dc01f81f7008a0d9401a8a2723be1b9c1e38cc702da1f9c3f187e925ba03643598397145a1d743c28725100a1af402e833701da1834117824c807f00fc05e40c780220dac06340539466014c02a40c7808a00441b680870a26015c519892900aa00040da8034810f1ba404386a6818b2a645628b77158102ee4558290816b164c078405388b600d2017c353016a02e4001863500a600bc2208b1c80a7116421f80528173245c22c8096816b0d4c04f80bb0c6a000a01ec0b901ee00f401a40a9826a025c252407586ee032c1df401b879e0f5400d85bf008a1be4791837902863b6458181eb1d1633c406380750aa6026a00dc617214203442fd8229214216ec2df801b1762423c01080db0286010476c8b03035a02a40f080dd022203cc2bf80b512da03147af847a81a30de40e940c786f217ec65680c70b7e0f5479180d0818f16fc063814301e103462b1811f174221841f0820a807b034405c8439007902c605880fe80771134225803a800b001417b406f800a01ba07fc005068503f6002864c81bf001406f40fb800a053202bc00500ad03de00288f881eb001459040d1800a0342067c005019d0026002800881e721b41fe40f190da0faa073c0052419036600282e481ab001413140c990da0832062c86d18bd02e600280b8815321b405440c3800a302205fc005113902f60028aa4817700144ea40b7800a1fb2059c005037102c60028c5a815f21b431940a3800a229a050c00511a10276002832e812f0014446409590da2222049c0051141023600288e4811321b4340408790da4b8a042c86d25ed020e002828880ff00144654071800a236a036c005119901ae00288c880cb00144694061800a235a02cc0051125015600288b280a7001447e404f800a22ea023c00511d5010e00288b6807b0014470403b800a2362018c005119d00be002890c803f001445c400f91aa001601e806b009e0194021802f08020014007908f003e12c4028401f8506007c021803d070200c42758046806300ec01840478086001401e8cad007225b449380230415010e791802f080242aa017c00500864b440028043007a423c83a806b1e4614f4017914907a2127a017c043007a01ac8e3800520ea14f41cd892f1f2e062c1438a6914be01fc5358a6314c217bc36f802e8087010c002803d211e011c05d8cab00a6013c1bc88471e4a010405e90fd09d602d2029c005007a0de40294047807a042c023404f821600f2023c92f000a062c01e800f050e0a0c12d88590076011c5308a69143a01fc53288450dc607ec51e9261064203f201dc00503fe423c0278f208063001405880b703fe0a1c21e8ea900b200642c283ab022a05fc0898766800b00f41bc800500621064002801100461abc0664031807a01ac01880d9000a03141c18379050e00442e1403180c200c2002c03d000a015433680650075015684780050532004401d404380d600f2002c0550baa0194002908f00c200f40078287040a0a0c1c08f2100e201b4192808300860a8c3188137146501c68478065000a00f43a0810b0fe646aa002c005007901961bc803c80c301847ee90ab0f690186050803d00d6471c1bc803b995a00ec0664005995a001202fc3dd07590166058908f071e10f2029d08f013a04bc5d44047938e028c4df404394e6110c543403d879e423c010803d001e0a1c60f80bf050e02341408dcc807b32b401e8207211e010c3228cab19a5010e847802107b641d201ec043211e011c01e8741060e1b241ea906e807b010c103803d03a642940598419081634ba023c043211e29dc023874118063b1a023d1af171a0c1c2768b8e8087423c0e39149008e010c83a800f050e017c7ee85471145011e47991c70086003c8478287139208d48a48645008e274496887dd1fba014c21f89bc80a7278c4fd89751406190c4fe4043840e014c8e38951211e0a1c02991c703a6081c60a8c0b0e822e340428c590656010c79c83611ca1010e84782870b1a003c60c80431e86396443f4053850e42b40e940458dd60a1c43685d5050a00fc30a805306f232cc5d88829211e239449688b7137a286c5248a5503f20ddc0658177008a0c8451d813f05c21d741f1404594b60a1c514923f0c620a8c0228cb080a718542ea8b1500c208ac032805900a5019601f886d1762048c2ed8a2880c3022c143836b02762ec410a40598c2a21b484783a90531014e18c84a8806700cc14380530832030a029c0330a96428a019c6af06f2014c3578033020d014e4368bc080930dac00840459f2e0024278403b800a423c3a08cab03760112002c005211e08e2002c04900760b64002908f0e8232ac0dd8001050e014c007812504d900ee190803b00e1012619080490077042c16c811d211e1d0465581bb00020a1c1858467040a0a0c1168f2101fe0d34064803b00a70224791403b850e) (ReplayFast.packedGroup 6 0x8c01483e9158a0f740198005146e003c00484e515962b044d983b0801f001451b800308b600ec011802907d22b141ee8033002226cc01d800308b6008c01483e9158a0f740028a37006600445658673001e13da008c011010e26b42898fce801f118c23283e11581002e5608945004e4aca001c005146e00e4001807103321ba400480870052008c0308b310a961b9c0078037003a01940e68b3b027a002c1858f88803b066403084b71ed21f9c3f187cf0faa06ac02c4003800a28dc01c803f001e000c37984e714da016404b813500f600c400e85e300f235bc25e8064807f00ec03080230a3e19cc01c8005146e002c0e584cf0fce1f8c3e787d5007e019403b8b77100e00dc035812900fd00fe27281cd07c20e8c0f5846300be10b201dc005005e28da01cc005146e00bc01940058082001401d8065000606640388657007212d402c821d007e06140074041800a00ec0328003033201c401885e30082195c10e84bb1d0d01060cc80710bc6195c25a80590a620874027803f0aea003c10180a88077000c0028041006200ec00e807900d901060028003033201c432b803909c24b440238135094900e67918002800b00e4002802900463edc00340058072116c0118033000a4b7c54885f106ee2b1401486e30cae251444b804100a62b2c339804317ea2a6431f80e3248d010e01c845b0cae00a4019804100a62b2c10e8005112e251401183a3257219540a783d71bae0c2c184801f045e019c5698761049d010632b803908b6001444b8945004600cc96f8a9101960e8c562803703ea05bc0938041257219540a783d71bae0c2c184801f045e019c44f875f049d01065fa804d1531001622d803915822b1401486e30cae084c2328041043a2b2c37780530baa00dc002852102e217b42f8860908e22a440218e7c80a70db48b940418072116c5628ac10cae084c232863d0dc6196c40d87d120ce002a01cc0390332114c32b804115662aac7919075096a24bc2f9808f007e000429e8aac8083010481a80391e464b4425a81350332195c029805b158e267409284a480b7066402d8ac3161a277a02dc657094a0874092803f1335014e0cc8657129248ac2524041807206642238453157a2aa455a90750a26151c29c8999156e19cc0b78465073e250201cc65700720e6c96b4039833211642298079153e29749688135013e1292017c7bd1e46428410486fb20ea00bc29c8098805f307410486fb070a3ce4003805b1786423c0178015011a466464a402f983a082437d83851e7241d4003805b033200e42a3802f06c20102023c047013d01460858012809f0874744400b928a016422d800a80933ad400340038006014a01dc003007500be001802e808f000c05c4045800602b2021c00301f501060018080806b000c01a403d8006091a01cc003007900de00180be8067000c05e4029800602da013c0030165008e0018996803f000c051401d8006028200dc00301250066001819e802f000c7b3401380061722005c003128d001e0018082800b000c54e807f08b62a6a001c0030b7e0114003801307aa0c84791908f06f2000c014801b001603f43318005018203a412c4013879e000a003c003008a16fc0668003079e423c00183cd0b7e0f54656801f0716403c0058029003610040228201000e0ab419080a506d2059420980fd000a198c01180e90181001e00f8003050a08041e685bf07aa32b41c5900f00360ca406f904112da082c1bc89268007005c0038013000601141428005011a416c00c868f026607f40148457125a28ec8f48a5a800f0c840034019800603d40144007800e005e00980030261001e1bc8013028601140148019002e004c0018bdd0b8e16a411385f921b2007c00580af086200e40038dfb074a13c422f809a8033000c04e4017995a000c00990d9065203e406740138216004c0398021050a005c65690a100320b9c00e86150052000c218809c803b00441b086f1003e07ac16d86150a1a158c07380b5010900660398021002e00a48508cad0cca004400980450006007c0058615012a0dc42448033160610c420981bc802f01cc14280210cca00dc7e48019042e0a147e480110f2616e4977835101a602241bd81888027372c1c88cad0022007402286f1002e03843328bed171a02541b882e70ac6004c155401da11e4bbc70c8dcb0042428411580e10c2a0e1c5c6802918ce08ec013801d1c5900ce031801d01a9004e0098392800700cc00190750073007c0a184131605000e01980030b52171a001c033003e3c8c276808b0616000c3dc8029201e4814020814f0002030c0468038808318540198c29003e1bdc0058227028612cc03e80e504960e4a001c033003e403c902808b050a3c8c85080d706421dd40018957008e2ba454980911599000e00f900f00663c8c85080030c5a296a001c109000500e6220893114e629d436e921280673c8c336808a8047002c3038caf1862326c62b85cd0601007e014801f003603ac07f80b10086114452b401f8052007c0118a51008610ec529402380523084028400ba11e0a1408383790c2a00cc100803922660f5437c85bf0b76008c767804f037e002c0534033809244cc08383d51e460a142df85bb003600a401983790082008c027c329134a3634064822680833c044b68041124e)) (q (ReplayFast.packedGroup 4 0xac2d2800b04461d2c3ab8233000d002e6d58e7301560b540348d5e80130f3c000400398420006028908f00420064656801317da0004557908f007a01140038269005e0994829801b000602348af4003800625ba002d0530035000e0348d7e80030b0c1758003000200ec01a4003802a26da000c9b71466015401a8001146e054c4944001801200140008a33006a1b9c0018e1507e624a402b830b11022892004ca33001600d402a8f310fca203400280010dce0d5c1b683631472289c33a87a72116177c4db8a33001600d402a8f310fd21c943f3873303fa002400280031252015c267900b01da0f7c0ea8b9f005a0572005ca330a2a149c0028001001a28e2004c0051466002428a800b0002003642f8a30801728cc00485271471002602a803514661b9c0018f351e61001602a8a33006a14a402b81b51251000e01d80230092001451b803b004600a4001845b088e11641f683e900121f643ed87df0f9e1dbc005800d000a28dc0018459088e116c01d802900460fb41f480090fbe1f643e787db0ede002c01992df25722a4400f81211531003601381910189002e562887510ee008c01984b509ca03145608945064a05041d381f908ca1afc005839720a62a443f08075045e4474025817502e6051c3cd80250019002601d800308b6) (ReplayFast.packedGroup 1 0x12000c00083cd000a001a004c0090216000c00b800b002a248a005c001002a32b41ea83cd211e39c47298ca11ce636ac6ef84d10b36))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25375 : (runProg 6 (evenMask 217) (s25375,get4 s25375 0) p25375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h42 h76 h84 h86 h88 h96 h98 h104 h106 h116 h118 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u116 (R u113 (R u98 Z2570 98) 113) 116)
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s25375 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3826,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z5289 u84 84),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1924,(R (R Z6651 u104 104) u122 122),Z1924,Z1924⟩,⟨(R u127 Z2849 127),(R Z7577 u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4642,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1181 u95 95),(R (R Z5410 u22 22) u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u42 Z2142 42),Z6825,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u127 Z3162 127),(R Z7839 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z406,Z4894,Z406,Z406⟩,⟨Z1376,Z5793,Z1376,Z1376⟩,⟨Z2329,(R Z7030 u122 122),Z2329,Z2329⟩,Z3320⟩,⟨⟨(R u79 Z656 79),(R (R Z5076 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z6144 u104 104),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2510 49),Z7190,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z887 u22 22),(R (R Z5324 u22 22) u86 86),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2001,(R Z6700 u122 122),Z2001,Z2001⟩,⟨(R u113 Z2952 113),Z7623,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z247,Z4764,Z247,Z247⟩,⟨Z1273,Z5543,Z1273,Z1273⟩,⟨Z2218,(R Z6864 u104 104),Z2218,Z2218⟩,Z3203⟩,⟨⟨Z465,(R (R Z4931 u76 76) u84 84),Z465,Z465⟩,⟨(R u96 Z1421 96),Z5855,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u42 Z2355 42),(R Z7061 u104 104),(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3392⟩,⟨⟨Z702,Z5112,Z702,Z702⟩,⟨Z1789,Z6212,Z1789,Z1789⟩,⟨Z2594,(R Z7247 u122 122),Z2594,Z2594⟩,Z3660⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4018,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z969,(R (R Z5348 u22 22) u86 86),Z969,Z969⟩,⟨Z2037,Z6743,Z2037,Z2037⟩,⟨(R u63 Z3036 63),(R Z7698 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4795 u22 22) u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1298,Z5573,Z1298,Z1298⟩,⟨Z2248,Z6896,Z2248,Z2248⟩,(R u63 Z3242 63)⟩,⟨⟨(R u15 Z519 15),(R Z4971 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1482,Z5995,Z1482,Z1482⟩,⟨Z2383,Z7114,Z2383,Z2383⟩,Z3458⟩,⟨⟨Z721,(R (R (R Z5200 u22 22) u84 84) u86 86),Z721,Z721⟩,⟨Z1827,Z6479,Z1827,Z1827⟩,⟨(R u116 (R Z2694 u114 114) 116),Z7321,(R u116 (R Z2694 u114 114) 116),(R u116 (R Z2694 u114 114) 116)⟩,Z3697⟩⟩,⟨⟨⟨Z141,(R (R Z4266 u22 22) u86 86),Z141,Z141⟩,⟨(R Z1074 u86 86),(R (R Z5384 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2053,Z6767,Z2053,Z2053⟩,⟨(R Z3096 u52 52),(R (R Z7802 u104 104) u122 122),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u79 Z344 79),Z4860,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1331,Z5763,Z1331,Z1331⟩,⟨Z2273,Z6971,Z2273,Z2273⟩,(R u63 Z3267 63)⟩,⟨⟨Z589,(R Z5043 u76 76),Z589,Z589⟩,⟨(R u96 Z1527 96),Z6080,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7154 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3515⟩,⟨⟨(R u79 Z744 79),(R Z5237 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1892,Z6608,Z1892,Z1892⟩,⟨Z2764,(R (R Z7381 u104 104) u118 118),Z2764,Z2764⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3831,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u96 (R u79 Z794 79) 96),(R Z5301 u84 84),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1932,Z6660,Z1932,Z1932⟩,⟨Z2862,(R Z7587 u122 122),Z2862,Z2862⟩⟩,⟨⟨(R u1 Z200 1),Z4714,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5414 u22 22) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u42 Z2149 42),Z6831,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u127 Z3166 127),(R (R Z7851 u118 118) u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z429,Z4900,Z429,Z429⟩,⟨(R Z1393 u95 95),Z5816,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2342,Z7040,Z2342,Z2342⟩,Z3326⟩,⟨⟨Z669,(R (R Z5082 u22 22) u86 86),Z669,Z669⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6152,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2518 49),(R Z7220 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R (R Z5330 u22 22) u86 86),(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨Z2019,Z6714,Z2019,Z2019⟩,⟨(R u113 Z2958 113),(R Z7636 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4774 u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1286,Z5551,Z1286,Z1286⟩,⟨Z2235,Z6869,Z2235,Z2235⟩,(R (R Z3225 u118 118) u122 122)⟩,⟨⟨(R u42 Z478 42),(R (R (R Z4938 u22 22) u76 76) u86 86),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5859,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u42 Z2361 42),Z7071,(R u42 Z2361 42),(R u42 Z2361 42)⟩,Z3399⟩,⟨⟨Z707,Z5169,Z707,Z707⟩,⟨Z1799,(R Z6231 u122 122),Z1799,Z1799⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z7272 u104 104),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4082 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z984,(R (R Z5353 u22 22) u86 86),Z984,Z984⟩,⟨Z2041,Z6748,Z2041,Z2041⟩,⟨(R u127 Z3050 127),(R (R Z7716 u104 104) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z300,Z4813,Z300,Z300⟩,⟨Z1302,Z5581,Z1302,Z1302⟩,⟨Z2252,(R Z6910 u104 104),Z2252,Z2252⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z551 79),(R Z4978 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1492,Z6008,Z1492,Z1492⟩,⟨Z2390,Z7120,Z2390,Z2390⟩,Z3467⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5205 u22 22) u84 84) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1844 u34 34) u52 52),Z6512,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u116 (R (R Z2699 u84 84) u114 114) 116),(R Z7336 u104 104),(R u116 (R (R Z2699 u84 84) u114 114) 116),(R u116 (R (R Z2699 u84 84) u114 114) 116)⟩,Z3715⟩⟩,⟨⟨⟨Z159,(R (R Z4290 u22 22) u86 86),Z159,Z159⟩,⟨Z1142,(R (R Z5388 u22 22) u86 86),Z1142,Z1142⟩,⟨Z2109,(R Z6777 u118 118),Z2109,Z2109⟩,⟨(R u116 Z3114 116),(R Z7818 u104 104),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z366,Z4865,Z366,Z366⟩,⟨(R Z1339 u122 122),Z5767,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6985 u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z619 15),(R Z5050 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u96 Z1538 96),(R Z6099 u122 122),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨Z2465,Z7159,Z2465,Z2465⟩,Z3524⟩,⟨⟨(R u79 Z750 79),(R Z5268 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1899,Z6616,Z1899,Z1899⟩,⟨(R Z2778 u22 22),(R Z7422 u122 122),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5308 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1944,Z6675,Z1944,Z1944⟩,⟨(R (R Z2884 u24 24) u52 52),(R Z7610 u118 118),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1259,Z5427,Z1259,Z1259⟩,⟨(R u42 (R Z2162 u34 34) 42),(R Z6837 u118 118),(R u42 (R Z2162 u34 34) 42),(R u42 (R Z2162 u34 34) 42)⟩,Z3188⟩,⟨⟨(R u65 Z441 65),(R Z4911 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1402,Z5828,Z1402,Z1402⟩,⟨Z2347,(R Z7046 u104 104),Z2347,Z2347⟩,Z3353⟩,⟨⟨Z689,(R (R Z5086 u22 22) u86 86),Z689,Z689⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u114 114),(R Z6168 u122 122),(R (R u98 (R Z1761 u97 97) 98) u114 114),(R (R u98 (R Z1761 u97 97) 98) u114 114)⟩,⟨(R u113 Z2533 113),Z7227,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z922,(R (R Z5335 u22 22) u86 86),Z922,Z922⟩,⟨(R Z2028 u104 104),Z6726,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u42 Z2981 42),Z7655,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨Z275,(R Z4781 u84 84),Z275,Z275⟩,⟨Z1290,Z5556,Z1290,Z1290⟩,⟨Z2240,(R Z6877 u122 122),Z2240,Z2240⟩,(R (R Z3229 u118 118) u122 122)⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4944 u22 22) u76 76) u86 86),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1464,Z5869,Z1464,Z1464⟩,⟨(R u42 Z2365 42),Z7096,(R u42 Z2365 42),(R u42 Z2365 42)⟩,Z3433⟩,⟨⟨Z712,Z5187,Z712,Z712⟩,⟨(R Z1812 u97 97),(R Z6292 u122 122),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2633 113),Z7283,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4189 u22 22) u84 84) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z996 u24 24) u52 52),(R (R Z5373 u22 22) u86 86),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨Z2045,Z6755,Z2045,Z2045⟩,⟨(R u127 Z3061 127),(R Z7729 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4818,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1306,Z5643,Z1306,Z1306⟩,⟨(R u42 Z2256 42),Z6920,(R u42 Z2256 42),(R u42 Z2256 42)⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z562 u76 76),(R Z5017 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1496 u95 95),Z6016,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2397 u106 106),Z7124,(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3493⟩,⟨⟨(R u15 Z732 15),(R Z5214 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u116 Z1852 116),Z6583,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u49 Z2719 49),(R Z7342 u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3722⟩⟩,⟨⟨⟨Z164,(R (R Z4306 u22 22) u86 86),Z164,Z164⟩,⟨(R Z1153 u24 24),(R (R Z5394 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2130 u97 97) u106 106),Z6806,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u63 Z3126 63),(R (R Z7825 u104 104) u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z378 u24 24),Z4873,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1355,Z5781,Z1355,Z1355⟩,⟨(R (R Z2294 u76 76) u106 106),Z7011,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z630 15),(R (R (R Z5057 u22 22) u84 84) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1551 u86 86),Z6120,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2478,(R Z7166 u122 122),Z2478,Z2478⟩,Z3542⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5275 u84 84),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1906,(R Z6631 u104 104),Z1906,Z1906⟩,⟨(R u63 Z2815 63),(R Z7467 u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5314 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u98 Z1968 98),(R Z6687 u122 122),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2912,(R Z7614 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z232 65),(R Z4748 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1265,Z5517,Z1265,Z1265⟩,⟨Z2211,(R Z6856 u104 104),Z2211,Z2211⟩,Z3197⟩,⟨⟨(R u65 Z450 65),(R (R (R (R Z4921 u22 22) u76 76) u84 84) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1409,Z5834,Z1409,Z1409⟩,⟨Z2351,Z7053,Z2351,Z2351⟩,Z3373⟩,⟨⟨Z694,Z5107,Z694,Z694⟩,⟨Z1770,Z6200,Z1770,Z1770⟩,⟨(R (R u113 (R Z2540 u97 97) 113) u114 114),(R Z7237 u122 122),(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R u113 (R Z2540 u97 97) 113) u114 114)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3974 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z964 u84 84),(R (R Z5339 u22 22) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2033,Z6737,Z2033,Z2033⟩,⟨(R u63 Z3019 63),(R (R Z7672 u104 104) u122 122),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z286,(R (R Z4790 u22 22) u86 86),Z286,Z286⟩,⟨Z1294,Z5562,Z1294,Z1294⟩,⟨(R u42 Z2244 42),Z6885,(R u42 Z2244 42),(R u42 Z2244 42)⟩,(R u63 Z3235 63)⟩,⟨⟨(R Z510 u106 106),(R (R (R Z4950 u22 22) u76 76) u86 86),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1478,Z5960,Z1478,Z1478⟩,⟨Z2376,Z7109,Z2376,Z2376⟩,Z3439⟩,⟨⟨Z717,(R (R (R Z5195 u22 22) u84 84) u86 86),Z717,Z717⟩,⟨(R Z1817 u97 97),(R Z6448 u122 122),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u116 Z2678 116),Z7295,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4218 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1048 u22 22),(R (R Z5379 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2049,(R Z6762 u118 118),Z2049,Z2049⟩,⟨Z3087,Z7787,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z335 79),Z4823,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1317,Z5753,Z1317,Z1317⟩,⟨Z2260,(R Z6931 u122 122),Z2260,Z2260⟩,(R u127 Z3260 127)⟩,⟨⟨Z581,(R Z5021 u76 76),Z581,Z581⟩,⟨Z1506,Z6031,Z1506,Z1506⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7145 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3505⟩,⟨⟨(R u15 Z737 15),(R Z5230 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u116 (R u98 Z1860 98) 116),(R Z6599 u122 122),(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u113 Z2744 113),(R Z7351 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3737⟩⟩,⟨⟨⟨Z174,Z4574,Z174,Z174⟩,⟨(R u88 Z1159 88),(R (R Z5404 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2135 u97 97),Z6821,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3151 127),(R (R (R Z7832 u104 104) u118 118) u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4880,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1369,Z5785,Z1369,Z1369⟩,⟨Z2318,(R (R Z7020 u104 104) u118 118),Z2318,Z2318⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨(R u79 Z645 79),(R Z5070 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u96 (R u88 Z1643 88) 96),Z6136,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R Z2502 u104 104),Z7177,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3572⟩,⟨⟨(R u15 Z763 15),(R Z5282 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1919 u97 97),(R Z6639 u104 104),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u127 Z2837 127),Z7479,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3828,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z788 79),(R Z5291 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1926,(R (R Z6652 u104 104) u122 122),Z1926,Z1926⟩,⟨(R u127 Z2852 127),(R Z7581 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4678,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R Z5411 u22 22) u86 86),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u42 Z2143 42),(R Z6827 u118 118),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3163 127),(R Z7844 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4897,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1389 u95 95),Z5803,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2331,(R (R Z7036 u118 118) u122 122),Z2331,Z2331⟩,Z3321⟩,⟨⟨(R u79 Z657 79),(R (R Z5078 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u96 (R Z1655 u95 95) 96),Z6147,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u49 Z2511 49),Z7191,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3585⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3874,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z888,(R (R Z5326 u22 22) u86 86),Z888,Z888⟩,⟨Z2002,(R (R Z6711 u118 118) u122 122),Z2002,Z2002⟩,⟨(R u113 Z2953 113),(R Z7626 u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z258,Z4765,Z258,Z258⟩,⟨Z1282,Z5547,Z1282,Z1282⟩,⟨Z2223,(R Z6865 u104 104),Z2223,Z2223⟩,Z3213⟩,⟨⟨Z471,(R (R Z4933 u76 76) u84 84),Z471,Z471⟩,⟨Z1424,Z5856,Z1424,Z1424⟩,⟨Z2356,Z7063,Z2356,Z2356⟩,Z3394⟩,⟨⟨Z704,Z5114,Z704,Z704⟩,⟨Z1796,Z6215,Z1796,Z1796⟩,⟨(R u49 Z2608 49),(R Z7258 u104 104),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4034,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z972,(R (R Z5349 u22 22) u86 86),Z972,Z972⟩,⟨Z2038,Z6744,Z2038,Z2038⟩,⟨(R u63 Z3037 63),(R Z7705 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4796 u22 22) u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1299,Z5576,Z1299,Z1299⟩,⟨Z2249,(R Z6900 u122 122),Z2249,Z2249⟩,(R u63 Z3245 63)⟩,⟨⟨(R u15 Z525 15),(R Z4973 u76 76),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1483,Z5999,Z1483,Z1483⟩,⟨Z2384,(R Z7116 u118 118),Z2384,Z2384⟩,Z3460⟩,⟨⟨Z722,(R (R (R Z5202 u22 22) u84 84) u86 86),Z722,Z722⟩,⟨Z1836,(R Z6491 u122 122),Z1836,Z1836⟩,⟨(R u116 (R (R Z2695 u84 84) u114 114) 116),(R Z7325 u104 104),(R u116 (R (R Z2695 u84 84) u114 114) 116),(R u116 (R (R Z2695 u84 84) u114 114) 116)⟩,Z3707⟩⟩,⟨⟨⟨Z152,(R (R Z4274 u22 22) u86 86),Z152,Z152⟩,⟨Z1075,(R (R Z5385 u22 22) u86 86),Z1075,Z1075⟩,⟨Z2083,Z6768,Z2083,Z2083⟩,⟨(R Z3097 u52 52),Z7808,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u79 Z346 79),Z4862,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1335,Z5764,Z1335,Z1335⟩,⟨Z2274,(R Z6975 u104 104),Z2274,Z2274⟩,(R u63 Z3269 63)⟩,⟨⟨Z590,(R Z5044 u76 76),Z590,Z590⟩,⟨(R u96 Z1529 96),Z6083,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7156 u104 104) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3517⟩,⟨⟨(R u79 Z746 79),(R Z5239 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1893,Z6611,Z1893,Z1893⟩,⟨Z2767,(R (R Z7382 u104 104) u122 122),Z2767,Z2767⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3832,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5303 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1934,(R Z6668 u118 118),Z1934,Z1934⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z7604 u122 122),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u1 Z201 1),Z4718,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1235,(R (R Z5415 u22 22) u86 86),Z1235,Z1235⟩,⟨(R u42 Z2152 42),(R Z6832 u104 104),(R u42 Z2152 42),(R u42 Z2152 42)⟩,Z3175⟩,⟨⟨(R u65 Z434 65),Z4901,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,Z5824,Z1394,Z1394⟩,⟨Z2343,Z7041,Z2343,Z2343⟩,Z3327⟩,⟨⟨Z671,(R (R Z5083 u22 22) u86 86),Z671,Z671⟩,⟨(R u98 Z1751 98),Z6155,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u49 Z2524 49),Z7222,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z914 u84 84) u114 114),(R (R Z5331 u22 22) u86 86),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R Z2024 u104 104),Z6719,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2961 u122 122),Z7639,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4776 u84 84),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1287,Z5553,Z1287,Z1287⟩,⟨Z2236,Z6870,Z2236,Z2236⟩,(R Z3226 u122 122)⟩,⟨⟨Z480,(R (R (R Z4939 u22 22) u76 76) u86 86),Z480,Z480⟩,⟨Z1447,Z5863,Z1447,Z1447⟩,⟨Z2362,(R Z7075 u104 104),Z2362,Z2362⟩,Z3405⟩,⟨⟨Z708,Z5178,Z708,Z708⟩,⟨Z1800,(R Z6232 u122 122),Z1800,Z1800⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z7273 u104 104),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4125 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z992 u24 24) u52 52),(R (R Z5360 u22 22) u86 86),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z2042,Z6751,Z2042,Z2042⟩,⟨(R u127 Z3051 127),(R (R Z7717 u104 104) u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4814,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1303,Z5583,Z1303,Z1303⟩,⟨(R u42 Z2253 42),Z6912,(R u42 Z2253 42),(R u42 Z2253 42)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z555 79),(R Z4981 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1493,Z6011,Z1493,Z1493⟩,⟨Z2394,(R Z7121 u104 104),Z2394,Z2394⟩,Z3488⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5206 u22 22) u84 84) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u98 Z1846 98),Z6516,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2700,Z7338,Z2700,Z2700⟩,Z3716⟩⟩,⟨⟨⟨Z160,(R (R Z4294 u22 22) u86 86),Z160,Z160⟩,⟨Z1145,(R (R Z5389 u22 22) u86 86),Z1145,Z1145⟩,⟨Z2121,Z6781,Z2121,Z2121⟩,⟨(R u116 Z3115 116),(R Z7819 u104 104),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R Z374 u24 24),Z4867,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1340 u122 122),Z5775,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6987,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z620 15),(R Z5051 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u96 Z1539 96),(R Z6100 u122 122),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2475,(R Z7162 u122 122),Z2475,Z2475⟩,Z3536⟩,⟨⟨(R u79 Z751 79),(R Z5269 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1900,(R Z6624 u118 118),Z1900,Z1900⟩,⟨(R Z2779 u22 22),Z7423,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5310 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u98 Z1955 98),Z6676,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z7611 u122 122),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4737 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1260,Z5472,Z1260,Z1260⟩,⟨Z2189,(R Z6838 u122 122),Z2189,Z2189⟩,Z3194⟩,⟨⟨(R u65 Z446 65),(R Z4912 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,Z5831,Z1403,Z1403⟩,⟨Z2348,Z7048,Z2348,Z2348⟩,Z3357⟩,⟨⟨Z690,(R (R Z5087 u22 22) u86 86),Z690,Z690⟩,⟨(R (R (R u98 (R Z1762 u97 97) 98) u106 106) u114 114),Z6184,(R (R (R u98 (R Z1762 u97 97) 98) u106 106) u114 114),(R (R (R u98 (R Z1762 u97 97) 98) u106 106) u114 114)⟩,⟨(R u113 Z2534 113),(R Z7231 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z940,(R (R Z5336 u22 22) u86 86),Z940,Z940⟩,⟨Z2029,(R Z6730 u122 122),Z2029,Z2029⟩,⟨(R u42 Z2982 42),(R Z7667 u104 104),(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨Z277,(R (R Z4785 u22 22) u86 86),Z277,Z277⟩,⟨Z1291,Z5558,Z1291,Z1291⟩,⟨Z2241,(R Z6880 u122 122),Z2241,Z2241⟩,(R u63 Z3232 63)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z4946 u22 22) u76 76) u86 86),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1465,Z5870,Z1465,Z1465⟩,⟨(R u42 Z2366 42),(R Z7100 u104 104),(R u42 Z2366 42),(R u42 Z2366 42)⟩,Z3434⟩,⟨⟨Z714,Z5189,Z714,Z714⟩,⟨(R Z1813 u97 97),Z6336,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2634 113),(R Z7285 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4190 u22 22) u84 84) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1023,(R (R Z5374 u22 22) u86 86),Z1023,Z1023⟩,⟨Z2046,(R Z6757 u104 104),Z2046,Z2046⟩,⟨(R u127 Z3062 127),(R Z7777 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4820,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1307,Z5668,Z1307,Z1307⟩,⟨(R u42 Z2257 42),Z6921,(R u42 Z2257 42),(R u42 Z2257 42)⟩,(R u127 Z3255 127)⟩,⟨⟨Z569,(R Z5018 u76 76),Z569,Z569⟩,⟨(R Z1497 u95 95),(R Z6023 u118 118),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2400 u106 106),(R Z7126 u118 118),(R Z2400 u106 106),(R Z2400 u106 106)⟩,Z3495⟩,⟨⟨(R u15 Z733 15),(R Z5225 u84 84),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u116 Z1854 116),Z6584,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2738 113),(R Z7346 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3729⟩⟩,⟨⟨⟨Z165,(R (R Z4310 u22 22) u86 86),Z165,Z165⟩,⟨(R Z1154 u24 24),(R (R Z5395 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z6811 u104 104),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u63 Z3127 63),(R (R Z7826 u104 104) u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z379 u24 24),Z4877,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1356,Z5782,Z1356,Z1356⟩,⟨Z2295,(R Z7016 u104 104),Z2295,Z2295⟩,(R u127 Z3296 127)⟩,⟨⟨(R u15 Z631 15),(R Z5063 u84 84),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6124,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2479,(R Z7169 u122 122),Z2479,Z2479⟩,Z3553⟩,⟨⟨(R u15 Z759 15),(R Z5276 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1911,(R Z6632 u104 104),Z1911,Z1911⟩,⟨(R u63 Z2824 63),(R Z7469 u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3863,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,(R (R Z5317 u22 22) u86 86),Z864,Z864⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6688 u122 122),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u49 Z2920 49),(R (R Z7616 u104 104) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4752 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1267,Z5528,Z1267,Z1267⟩,⟨Z2212,Z6858,Z2212,Z2212⟩,Z3198⟩,⟨⟨(R u65 Z452 65),(R (R Z4923 u76 76) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1410,Z5835,Z1410,Z1410⟩,⟨Z2352,Z7056,Z2352,Z2352⟩,Z3375⟩,⟨⟨Z695,Z5109,Z695,Z695⟩,⟨Z1786,Z6204,Z1786,Z1786⟩,⟨(R u49 Z2546 49),(R Z7241 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3982 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z965 u84 84),(R (R Z5342 u22 22) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2034,Z6739,Z2034,Z2034⟩,⟨(R u63 Z3023 63),Z7673,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z288,(R (R Z4791 u22 22) u86 86),Z288,Z288⟩,⟨Z1295,Z5563,Z1295,Z1295⟩,⟨(R u42 Z2245 42),Z6889,(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R u63 Z3237 63)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R Z4951 u22 22) u76 76) u86 86),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1479,Z5963,Z1479,Z1479⟩,⟨Z2377,Z7110,Z2377,Z2377⟩,Z3452⟩,⟨⟨Z718,(R (R (R Z5196 u22 22) u84 84) u86 86),Z718,Z718⟩,⟨Z1818,Z6452,Z1818,Z1818⟩,⟨(R u116 Z2679 116),Z7296,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4254 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1070 u86 86),(R (R Z5380 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2050,(R Z6763 u122 122),Z2050,Z2050⟩,⟨(R Z3092 u52 52),(R Z7789 u118 118),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u79 Z340 79),Z4825,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1325,Z5757,Z1325,Z1325⟩,⟨Z2261,(R Z6964 u104 104),Z2261,Z2261⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨Z585,(R Z5032 u76 76),Z585,Z585⟩,⟨Z1507,Z6036,Z1507,Z1507⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7151 u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3508⟩,⟨⟨(R u15 Z741 15),(R Z5231 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u116 Z1864 116),(R Z6600 u122 122),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2745 113),(R Z7363 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3738⟩⟩,⟨⟨⟨Z180,Z4606,Z180,Z180⟩,⟨(R u88 Z1161 88),(R (R Z5405 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u42 Z2137 42),(R Z6822 u104 104),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u127 Z3152 127),Z7833,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4881,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1370,Z5787,Z1370,Z1370⟩,⟨Z2319,(R (R Z7021 u104 104) u122 122),Z2319,Z2319⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R u79 Z646 79),(R (R Z5073 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u96 (R u88 Z1646 88) 96),Z6139,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨Z2503,(R Z7181 u104 104),Z2503,Z2503⟩,Z3575⟩,⟨⟨(R u15 Z765 15),(R Z5286 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1920 u97 97),(R Z6640 u104 104),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u127 Z2840 127),Z7567,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z5299 u84 84),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1927,Z6655,Z1927,Z1927⟩,⟨Z2855,Z7583,Z2855,Z2855⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4694,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z5412 u22 22) u86 86),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u42 Z2146 42),(R Z6828 u122 122),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3164 127),(R Z7845 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4898,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1390 u95 95),Z5807,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2338,Z7037,Z2338,Z2338⟩,Z3324⟩,⟨⟨(R u79 Z659 79),(R (R Z5079 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6148,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2514 49),Z7215,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3589⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨(R Z889 u22 22),(R (R Z5327 u22 22) u86 86),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2015,(R (R Z6712 u118 118) u122 122),Z2015,Z2015⟩,⟨(R u113 Z2955 113),(R Z7629 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z262,(R (R (R Z4768 u22 22) u84 84) u86 86),Z262,Z262⟩,⟨Z1283,Z5548,Z1283,Z1283⟩,⟨Z2224,(R (R Z6867 u104 104) u118 118),Z2224,Z2224⟩,Z3219⟩,⟨⟨(R u42 Z472 42),(R (R Z4934 u76 76) u84 84),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u96 Z1427 96),Z5857,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2358,(R Z7067 u122 122),Z2358,Z2358⟩,Z3395⟩,⟨⟨Z705,Z5153,Z705,Z705⟩,⟨Z1797,Z6216,Z1797,Z1797⟩,⟨(R u49 Z2610 49),Z7260,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3663⟩⟩,⟨⟨⟨Z88,(R (R Z4054 u76 76) u84 84),Z88,Z88⟩,⟨Z973,(R (R Z5350 u22 22) u86 86),Z973,Z973⟩,⟨Z2039,(R Z6746 u118 118),Z2039,Z2039⟩,⟨(R u127 Z3045 127),(R Z7713 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4797 u22 22) u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1300,Z5577,Z1300,Z1300⟩,⟨Z2250,Z6901,Z2250,Z2250⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z531 15),(R Z4975 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1490,(R Z6004 u104 104),Z1490,Z1490⟩,⟨Z2388,(R Z7117 u122 122),Z2388,Z2388⟩,Z3463⟩,⟨⟨Z723,(R (R (R Z5203 u22 22) u84 84) u86 86),Z723,Z723⟩,⟨(R Z1840 u34 34),(R Z6492 u122 122),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u116 (R (R Z2696 u84 84) u114 114) 116),(R Z7331 u122 122),(R u116 (R (R Z2696 u84 84) u114 114) 116),(R u116 (R (R Z2696 u84 84) u114 114) 116)⟩,Z3708⟩⟩,⟨⟨⟨Z156,(R (R Z4278 u22 22) u86 86),Z156,Z156⟩,⟨Z1129,(R (R Z5386 u22 22) u86 86),Z1129,Z1129⟩,⟨(R u42 Z2084 42),(R Z6772 u104 104),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u116 Z3105 116),(R Z7810 u118 118),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z349,Z4863,Z349,Z349⟩,⟨(R Z1336 u122 122),Z5765,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2276,Z6977,Z2276,Z2276⟩,(R u63 Z3270 63)⟩,⟨⟨Z591,(R Z5045 u76 76),Z591,Z591⟩,⟨(R u96 Z1530 96),Z6084,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7157 u104 104) u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3521⟩,⟨⟨(R u79 Z747 79),(R Z5244 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1894,Z6612,Z1894,Z1894⟩,⟨(R Z2776 u22 22),Z7388,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3847,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5306 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1938,(R Z6671 u122 122),Z1938,Z1938⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z7605 u104 104),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4733 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1236,(R (R Z5416 u22 22) u86 86),Z1236,Z1236⟩,⟨(R u42 Z2155 42),Z6834,(R u42 Z2155 42),(R u42 Z2155 42)⟩,Z3177⟩,⟨⟨(R u65 Z437 65),Z4902,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1396,Z5826,Z1396,Z1396⟩,⟨Z2344,Z7042,Z2344,Z2344⟩,Z3351⟩,⟨⟨Z679,(R (R Z5084 u22 22) u86 86),Z679,Z679⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u106 106) u114 114),Z6156,(R (R (R u98 (R Z1759 u97 97) 98) u106 106) u114 114),(R (R (R u98 (R Z1759 u97 97) 98) u106 106) u114 114)⟩,⟨(R u113 Z2530 113),Z7223,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z915 u86 86) u114 114),(R (R Z5332 u22 22) u86 86),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨(R Z2025 u104 104),Z6720,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u42 Z2977 42),(R Z7642 u122 122),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4778 u84 84),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1288,Z5554,Z1288,Z1288⟩,⟨Z2237,(R Z6873 u122 122),Z2237,Z2237⟩,(R Z3227 u118 118)⟩,⟨⟨Z491,(R (R (R Z4942 u22 22) u76 76) u86 86),Z491,Z491⟩,⟨Z1452,Z5864,Z1452,Z1452⟩,⟨Z2363,(R Z7081 u122 122),Z2363,Z2363⟩,Z3417⟩,⟨⟨Z710,Z5183,Z710,Z710⟩,⟨Z1808,Z6280,Z1808,Z1808⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R Z7276 u104 104) u118 118),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4126 u22 22) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z993 u24 24) u52 52),(R (R Z5361 u22 22) u86 86),(R (R Z993 u24 24) u52 52),(R (R Z993 u24 24) u52 52)⟩,⟨Z2043,Z6752,Z2043,Z2043⟩,⟨(R u127 Z3056 127),Z7723,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4816,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1304,Z5616,Z1304,Z1304⟩,⟨(R u42 Z2254 42),(R Z6915 u118 118),(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z556 79),(R Z5013 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1494 u95 95),Z6012,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R Z2395 u106 106),Z7122,(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3489⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u116 (R u98 Z1847 98) 116),(R Z6532 u122 122),(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u49 Z2706 49),Z7339,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3718⟩⟩,⟨⟨⟨Z161,(R (R Z4298 u22 22) u86 86),Z161,Z161⟩,⟨(R Z1150 u24 24),(R (R Z5391 u22 22) u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2122,Z6782,Z2122,Z2122⟩,⟨(R u116 Z3117 116),(R (R Z7822 u104 104) u122 122),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z376 u24 24),Z4868,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1341,Z5777,Z1341,Z1341⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z7002 u104 104),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z621 15),(R Z5052 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u96 Z1542 96),Z6103,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2476,Z7163,Z2476,Z2476⟩,Z3539⟩,⟨⟨(R u79 Z753 79),(R Z5273 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1901,(R Z6627 u122 122),Z1901,Z1901⟩,⟨Z2806,(R Z7427 u104 104),Z2806,Z2806⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5311 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u98 Z1957 98),(R Z6683 u118 118),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z7612 u104 104),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4743 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1261,Z5495,Z1261,Z1261⟩,⟨Z2191,(R Z6849 u104 104),Z2191,Z2191⟩,Z3195⟩,⟨⟨(R u65 Z447 65),(R Z4917 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1404,Z5832,Z1404,Z1404⟩,⟨(R u42 Z2349 42),(R Z7051 u118 118),(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3359⟩,⟨⟨Z691,Z5105,Z691,Z691⟩,⟨(R (R (R u98 (R Z1763 u97 97) 98) u106 106) u114 114),Z6188,(R (R (R u98 (R Z1763 u97 97) 98) u106 106) u114 114),(R (R (R u98 (R Z1763 u97 97) 98) u106 106) u114 114)⟩,⟨(R u113 Z2536 113),Z7233,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z941,(R (R Z5337 u22 22) u86 86),Z941,Z941⟩,⟨Z2031,Z6731,Z2031,Z2031⟩,⟨(R u42 Z2984 42),(R Z7668 u104 104),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨Z282,(R (R Z4786 u22 22) u86 86),Z282,Z282⟩,⟨Z1292,Z5560,Z1292,Z1292⟩,⟨Z2242,(R (R Z6883 u118 118) u122 122),Z2242,Z2242⟩,(R u63 Z3233 63)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z4948 u22 22) u76 76) u86 86),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1470,Z5938,Z1470,Z1470⟩,⟨(R u42 Z2367 42),(R Z7106 u122 122),(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3436⟩,⟨⟨Z715,(R (R (R Z5193 u22 22) u84 84) u86 86),Z715,Z715⟩,⟨(R Z1814 u97 97),Z6408,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2635 113),(R Z7286 u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4191 u22 22) u84 84) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1038,(R (R Z5377 u22 22) u86 86),Z1038,Z1038⟩,⟨Z2047,Z6758,Z2047,Z2047⟩,⟨(R u127 Z3063 127),(R (R Z7780 u104 104) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4821,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1308,Z5683,Z1308,Z1308⟩,⟨(R u42 Z2258 42),(R Z6925 u104 104),(R u42 Z2258 42),(R u42 Z2258 42)⟩,(R u127 Z3257 127)⟩,⟨⟨Z579,(R Z5019 u76 76),Z579,Z579⟩,⟨(R Z1499 u95 95),(R Z6027 u122 122),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2401,(R Z7127 u122 122),Z2401,Z2401⟩,Z3496⟩,⟨⟨(R u15 Z735 15),(R Z5226 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u116 (R u98 Z1858 98) 116),Z6587,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u113 Z2739 113),Z7348,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3733⟩⟩,⟨⟨⟨Z166,Z4405,Z166,Z166⟩,⟨(R u88 Z1156 88),(R (R Z5396 u22 22) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z6817 u122 122),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u63 Z3128 63),(R (R Z7828 u104 104) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4878,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1364,Z5783,Z1364,Z1364⟩,⟨Z2301,(R Z7017 u104 104),Z2301,Z2301⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R u15 Z633 15),(R Z5065 u84 84),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6128,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2492,(R (R Z7172 u118 118) u122 122),Z2492,Z2492⟩,Z3557⟩,⟨⟨(R u15 Z760 15),(R Z5277 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1917,(R Z6635 u104 104),Z1917,Z1917⟩,⟨(R u63 Z2826 63),(R (R Z7472 u104 104) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3864,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z885 u22 22),(R (R Z5318 u22 22) u86 86),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1977,(R Z6696 u118 118),Z1977,Z1977⟩,⟨(R u49 Z2921 49),(R (R Z7617 u104 104) u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4754,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1268,Z5529,Z1268,Z1268⟩,⟨Z2214,(R Z6862 u122 122),Z2214,Z2214⟩,Z3200⟩,⟨⟨Z459,(R (R Z4927 u76 76) u84 84),Z459,Z459⟩,⟨Z1414,Z5836,Z1414,Z1414⟩,⟨(R u42 Z2353 42),Z7057,(R u42 Z2353 42),(R u42 Z2353 42)⟩,Z3378⟩,⟨⟨Z696,Z5110,Z696,Z696⟩,⟨Z1787,(R Z6207 u104 104),Z1787,Z1787⟩,⟨(R u49 Z2548 49),Z7243,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3652⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z3986 u22 22) u86 86),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z966 u84 84),(R (R Z5343 u22 22) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2035,Z6740,Z2035,Z2035⟩,⟨(R u63 Z3024 63),(R Z7680 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4793 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1296,Z5565,Z1296,Z1296⟩,⟨(R u42 Z2246 42),Z6890,(R u42 Z2246 42),(R u42 Z2246 42)⟩,(R u63 Z3238 63)⟩,⟨⟨Z512,(R Z4969 u76 76),Z512,Z512⟩,⟨Z1480,Z5964,Z1480,Z1480⟩,⟨Z2378,(R Z7111 u104 104),Z2378,Z2378⟩,Z3454⟩,⟨⟨Z719,(R (R (R Z5198 u22 22) u84 84) u86 86),Z719,Z719⟩,⟨Z1823,Z6471,Z1823,Z1823⟩,⟨(R u116 Z2681 116),(R Z7300 u104 104),(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4258 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1071 u86 86),(R (R Z5381 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2051,Z6764,Z2051,Z2051⟩,⟨Z3094,(R Z7798 u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z341 79),Z4845,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1326,Z5758,Z1326,Z1326⟩,⟨Z2262,(R Z6969 u118 118),Z2262,Z2262⟩,(R u63 Z3265 63)⟩,⟨⟨Z587,(R Z5033 u76 76),Z587,Z587⟩,⟨Z1510,(R Z6075 u104 104),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7152 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3510⟩,⟨⟨(R u79 Z742 79),(R Z5232 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,(R Z6603 u104 104),Z1871,Z1871⟩,⟨(R Z2750 u118 118),(R Z7377 u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3739⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4610,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1162 88),(R (R Z5408 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u42 Z2139 42),Z6823,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u127 Z3153 127),(R Z7835 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4882,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1371,Z5788,Z1371,Z1371⟩,⟨Z2326,Z7027,Z2326,Z2326⟩,Z3317⟩,⟨⟨(R u79 Z647 79),(R (R Z5074 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u96 (R u88 Z1647 88) 96),Z6140,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R Z2504 u104 104),Z7183,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3577⟩,⟨⟨(R u15 Z767 15),(R Z5287 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1922 u97 97),(R (R Z6647 u104 104) u118 118),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u127 Z2841 127),(R Z7571 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z793 79),(R Z5300 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1928,Z6659,Z1928,Z1928⟩,⟨Z2859,Z7584,Z2859,Z2859⟩⟩,⟨⟨Z194,Z4710,Z194,Z194⟩,⟨(R u96 (R u88 Z1228 88) 96),(R (R Z5413 u22 22) u86 86),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R u42 Z2148 42),Z6830,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u127 Z3165 127),(R (R Z7848 u118 118) u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4899,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1392 u95 95),Z5811,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2340,Z7038,Z2340,Z2340⟩,Z3325⟩,⟨⟨(R u79 Z660 79),(R (R Z5080 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6151,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2515 49),Z7216,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R Z5328 u22 22) u86 86),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z2016,Z6713,Z2016,Z2016⟩,⟨(R u113 Z2956 113),(R (R Z7632 u118 118) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z269,(R Z4770 u84 84),Z269,Z269⟩,⟨Z1285,Z5550,Z1285,Z1285⟩,⟨Z2229,(R (R Z6868 u104 104) u122 122),Z2229,Z2229⟩,(R (R Z3224 u118 118) u122 122)⟩,⟨⟨(R u42 Z475 42),(R (R Z4935 u76 76) u84 84),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u96 Z1433 96),Z5858,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u42 Z2360 42),Z7070,(R u42 Z2360 42),(R u42 Z2360 42)⟩,Z3397⟩,⟨⟨Z706,Z5168,Z706,Z706⟩,⟨Z1798,Z6220,Z1798,Z1798⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7270 u118 118),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4058 u22 22) u76 76) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z978,(R (R Z5351 u22 22) u86 86),Z978,Z978⟩,⟨Z2040,(R Z6747 u122 122),Z2040,Z2040⟩,⟨(R u127 Z3049 127),(R Z7714 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4798 u22 22) u86 86),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1301,Z5580,Z1301,Z1301⟩,⟨Z2251,Z6905,Z2251,Z2251⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z550 79),(R Z4976 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1491,Z6007,Z1491,Z1491⟩,⟨Z2389,Z7119,Z2389,Z2389⟩,Z3465⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5204 u22 22) u84 84) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1843 u52 52),(R Z6507 u104 104),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 (R (R Z2697 u84 84) u114 114) 116),Z7335,(R u116 (R (R Z2697 u84 84) u114 114) 116),(R u116 (R (R Z2697 u84 84) u114 114) 116)⟩,Z3710⟩⟩,⟨⟨⟨Z158,(R (R Z4282 u22 22) u86 86),Z158,Z158⟩,⟨Z1141,(R (R Z5387 u22 22) u86 86),Z1141,Z1141⟩,⟨Z2096,Z6774,Z2096,Z2096⟩,⟨(R u116 Z3106 116),(R (R Z7817 u118 118) u122 122),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z353,Z4864,Z353,Z353⟩,⟨(R Z1338 u122 122),Z5766,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2285,Z6978,Z2285,Z2285⟩,(R u63 Z3272 63)⟩,⟨⟨Z618,(R Z5047 u76 76),Z618,Z618⟩,⟨Z1536,Z6088,Z1536,Z1536⟩,⟨Z2454,Z7158,Z2454,Z2454⟩,Z3522⟩,⟨⟨(R u79 Z748 79),(R Z5248 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1896,Z6615,Z1896,Z1896⟩,⟨(R Z2777 u22 22),(R Z7390 u118 118),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5307 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1940,(R Z6672 u122 122),Z1940,Z1940⟩,⟨(R Z2883 u24 24),Z7607,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4734 u76 76) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1241,(R (R Z5417 u22 22) u86 86),Z1241,Z1241⟩,⟨(R u42 Z2159 42),Z6835,(R u42 Z2159 42),(R u42 Z2159 42)⟩,Z3182⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1397,Z5827,Z1397,Z1397⟩,⟨Z2345,Z7045,Z2345,Z2345⟩,Z3352⟩,⟨⟨Z688,(R (R Z5085 u22 22) u86 86),Z688,Z688⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u106 106),(R Z6167 u122 122),(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106)⟩,⟨(R u113 Z2531 113),(R Z7226 u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,(R (R Z5334 u22 22) u86 86),Z917,Z917⟩,⟨(R Z2027 u104 104),(R Z6724 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2978,(R Z7653 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R Z273 u22 22),(R Z4780 u84 84),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1289,Z5555,Z1289,Z1289⟩,⟨Z2238,(R Z6876 u118 118),Z2238,Z2238⟩,(R (R Z3228 u118 118) u122 122)⟩,⟨⟨Z502,(R (R (R Z4943 u22 22) u76 76) u86 86),Z502,Z502⟩,⟨Z1456,Z5865,Z1456,Z1456⟩,⟨Z2364,Z7095,Z2364,Z2364⟩,Z3432⟩,⟨⟨Z711,Z5186,Z711,Z711⟩,⟨Z1809,(R Z6291 u122 122),Z1809,Z1809⟩,⟨(R u113 Z2632 113),(R (R Z7277 u104 104) u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4127 u22 22) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z995 u24 24) u52 52),(R (R Z5362 u22 22) u86 86),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z2044,Z6753,Z2044,Z2044⟩,⟨(R u127 Z3057 127),(R Z7726 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4817,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1305,Z5639,Z1305,Z1305⟩,⟨(R u42 Z2255 42),(R Z6916 u122 122),(R u42 Z2255 42),(R u42 Z2255 42)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z557 79),(R Z5015 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1495 u95 95),Z6015,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2396 u106 106),Z7123,(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3491⟩,⟨⟨(R u15 Z731 15),(R Z5212 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u98 Z1848 98),(R Z6576 u104 104),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u49 Z2707 49),(R Z7341 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3719⟩⟩,⟨⟨⟨Z162,(R (R Z4302 u22 22) u86 86),Z162,Z162⟩,⟨(R Z1151 u24 24),(R (R Z5393 u22 22) u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2128,(R Z6786 u104 104),Z2128,Z2128⟩,⟨(R Z3120 u122 122),(R Z7823 u104 104),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z377 u24 24),Z4872,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1343,Z5779,Z1343,Z1343⟩,⟨(R Z2293 u76 76),(R Z7009 u104 104),(R Z2293 u76 76),(R Z2293 u76 76)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u15 Z622 15),(R Z5054 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1545,Z6104,Z1545,Z1545⟩,⟨Z2477,(R Z7165 u118 118),Z2477,Z2477⟩,Z3540⟩,⟨⟨(R u79 Z755 79),(R Z5274 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1905,(R Z6628 u122 122),Z1905,Z1905⟩,⟨(R u63 Z2814 63),Z7429,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5313 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1959,(R Z6684 u118 118),Z1959,Z1959⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z7613 u104 104),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4747 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1262,Z5511,Z1262,Z1262⟩,⟨Z2210,(R Z6854 u118 118),Z2210,Z2210⟩,Z3196⟩,⟨⟨(R u65 Z449 65),(R Z4918 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1408,Z5833,Z1408,Z1408⟩,⟨Z2350,(R Z7052 u122 122),Z2350,Z2350⟩,Z3372⟩,⟨⟨Z693,Z5106,Z693,Z693⟩,⟨Z1765,Z6192,Z1765,Z1765⟩,⟨(R u113 Z2538 113),(R Z7236 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3886,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z960,(R (R Z5338 u22 22) u86 86),Z960,Z960⟩,⟨Z2032,Z6736,Z2032,Z2032⟩,⟨Z2987,(R (R Z7671 u104 104) u118 118),Z2987,Z2987⟩⟩,⟨⟨Z284,(R (R Z4789 u22 22) u86 86),Z284,Z284⟩,⟨Z1293,Z5561,Z1293,Z1293⟩,⟨(R u42 Z2243 42),Z6884,(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u63 Z3234 63)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z4949 u22 22) u76 76) u86 86),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1471,Z5959,Z1471,Z1471⟩,⟨Z2368,Z7107,Z2368,Z2368⟩,Z3437⟩,⟨⟨Z716,(R (R (R Z5194 u22 22) u84 84) u86 86),Z716,Z716⟩,⟨(R Z1815 u97 97),Z6436,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2636 113),(R Z7289 u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4214 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1046 u22 22),(R (R Z5378 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2048,Z6759,Z2048,Z2048⟩,⟨Z3071,(R (R Z7781 u104 104) u122 122),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z334 79),Z4822,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1316,Z5702,Z1316,Z1316⟩,⟨Z2259,Z6927,Z2259,Z2259⟩,(R u127 Z3258 127)⟩,⟨⟨Z580,(R Z5020 u76 76),Z580,Z580⟩,⟨Z1500,(R Z6028 u122 122),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7144 u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3498⟩,⟨⟨(R u15 Z736 15),(R Z5227 u84 84),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u98 Z1859 98),Z6588,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2743 113),Z7349,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3735⟩⟩,⟨⟨⟨Z167,Z4407,Z167,Z167⟩,⟨(R u88 Z1158 88),(R (R Z5403 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2134 u97 97) u106 106),Z6818,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u63 Z3140 63),(R (R Z7829 u104 104) u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z390,Z4879,Z390,Z390⟩,⟨Z1366,Z5784,Z1366,Z1366⟩,⟨Z2316,(R Z7018 u104 104),Z2316,Z2316⟩,(R u127 Z3298 127)⟩,⟨⟨(R u15 Z634 15),(R Z5069 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6135,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2501 u104 104),Z7176,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3559⟩,⟨⟨(R u15 Z762 15),(R Z5281 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1918 u97 97),(R Z6636 u104 104),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u127 Z2834 127),(R (R Z7473 u104 104) u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z886 u22 22),(R (R Z5323 u22 22) u86 86),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1978,(R Z6699 u122 122),Z1978,Z1978⟩,⟨(R u49 Z2932 49),(R Z7622 u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4760,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1271,Z5542,Z1271,Z1271⟩,⟨Z2217,(R Z6863 u104 104),Z2217,Z2217⟩,Z3201⟩,⟨⟨Z462,(R (R Z4929 u76 76) u84 84),Z462,Z462⟩,⟨(R Z1420 u32 32),Z5853,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u42 Z2354 42),Z7060,(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3380⟩,⟨⟨Z697,Z5111,Z697,Z697⟩,⟨Z1788,(R Z6208 u104 104),Z1788,Z1788⟩,⟨(R u49 Z2550 49),Z7244,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4010,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z967 u84 84),(R (R Z5344 u22 22) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2036,(R Z6741 u104 104),Z2036,Z2036⟩,⟨(R u63 Z3025 63),(R Z7681 u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z295,(R (R Z4794 u22 22) u86 86),Z295,Z295⟩,⟨Z1297,Z5572,Z1297,Z1297⟩,⟨Z2247,(R Z6894 u104 104),Z2247,Z2247⟩,(R u63 Z3241 63)⟩,⟨⟨(R u15 Z518 15),(R Z4970 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1481,Z5967,Z1481,Z1481⟩,⟨Z2382,Z7113,Z2382,Z2382⟩,Z3456⟩,⟨⟨Z720,(R (R (R Z5199 u22 22) u84 84) u86 86),Z720,Z720⟩,⟨Z1825,Z6476,Z1825,Z1825⟩,⟨(R u116 Z2690 116),Z7320,(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3696⟩⟩,⟨⟨⟨Z139,(R (R Z4262 u22 22) u86 86),Z139,Z139⟩,⟨(R Z1072 u86 86),(R (R Z5382 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2052,Z6766,Z2052,Z2052⟩,⟨(R Z3095 u52 52),(R (R Z7801 u104 104) u118 118),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u79 Z343 79),Z4859,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1328,Z5762,Z1328,Z1328⟩,⟨Z2267,(R Z6970 u122 122),Z2267,Z2267⟩,(R u63 Z3266 63)⟩,⟨⟨Z588,(R Z5042 u76 76),Z588,Z588⟩,⟨Z1519,Z6079,Z1519,Z1519⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7153 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3512⟩,⟨⟨(R u79 Z743 79),(R Z5234 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1873,(R Z6604 u104 104),Z1873,Z1873⟩,⟨Z2755,(R Z7378 u104 104),Z2755,Z2755⟩,Z3741⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4634,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1171,(R (R Z5409 u22 22) u86 86),Z1171,Z1171⟩,⟨(R u42 Z2140 42),Z6824,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u127 Z3154 127),(R Z7836 u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4890,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1375,Z5792,Z1375,Z1375⟩,⟨Z2327,(R Z7029 u118 118),Z2327,Z2327⟩,Z3318⟩,⟨⟨(R u79 Z648 79),(R (R Z5075 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z6143 u104 104),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R Z2505 u104 104),(R Z7186 u118 118),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3578⟩,⟨⟨(R u79 Z786 79),(R Z5288 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1923 u97 97),(R (R Z6648 u104 104) u118 118),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u127 Z2846 127),Z7573,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25375 ok25375)
