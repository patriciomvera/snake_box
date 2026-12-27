import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s22789 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136349106503696) (lf 57349) (lf 57349)) (node (lf 8486322024707295297670) (lf 8265060179407863906358) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 68725718491165) (lf 13288128520) (lf 68725718491165) (lf 68725718491165)) (lf 8657969249)) (node (node (lf 7453250302387237781643) (lf 1080947480969347096) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101717107957911) (lf 9298276037806919712880) (lf 101717107957911) (lf 101717107957911)) (node (lf 66528037642343) (lf 5503221780) (lf 66528037642343) (lf 66528037642343)) (lf 3359023)) (node (node (lf 1243008891726479364) (lf 9298140883638609985564) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 532543) (lf 122608834625572) (lf 532543) (lf 532543)) (node (lf 16040943791) (lf 127550328815652) (lf 16040943791) (lf 16040943791)) (lf 3162467)) (node (node (lf 846764701413228684) (lf 119861129461846) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 59928551710733) (lf 1564788) (lf 59928551710733) (lf 59928551710733)) (node (lf 1153058410315186360) (lf 8707755018878469062716) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 1080953531236483100))) (node (node (node (lf 1335443) (lf 7896125277042280857616) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 1117004865827602496) (lf 1433647) (lf 1433647)) (node (lf 12987084341976450695200) (lf 127550328897544) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3318163)) (node (node (lf 702640716170477700) (lf 8855446045267516456984) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 66524279136281) (lf 122606955347976) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315742763) (lf 909835981346619412) (lf 7315742763) (lf 7315742763)) (lf 3350935)) (node (node (lf 14429642887) (lf 13691682892) (lf 14429642887) (lf 14429642887)) (node (lf 13758963845) (lf 12819185706) (lf 13758963845) (lf 13758963845)) (node (lf 16175177961) (lf 891803991859052582) (lf 16175177961) (lf 16175177961)) (lf 3375473)) (node (node (lf 1826971) (lf 1080962878293278766) (lf 1826971) (lf 1826971)) (node (lf 8781650092016033906830) (lf 846753699786227720) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2072701) (lf 13288308806) (lf 2072701) (lf 2072701)) (lf 16912769148))) (node (node (node (lf 4765048839) (lf 9297861658262689251352) (lf 4765048839) (lf 4765048839)) (node (lf 1974447) (lf 7896125307828606435400) (lf 1974447) (lf 1974447)) (node (lf 1892515) (lf 6936723446222775697420) (lf 1892515) (lf 1892515)) (lf 3440913)) (node (node (lf 9731956871) (lf 138548935098396) (lf 9731956871) (lf 9731956871)) (node (lf 33539064422427) (lf 105012755857420) (lf 33539064422427) (lf 33539064422427)) (node (lf 68727060930637) (lf 129749620588564) (lf 68727060930637) (lf 68727060930637)) (lf 3260747)) (node (node (lf 3959660571) (lf 109963645616186) (lf 3959660571) (lf 3959660571)) (node (lf 118211393151111) (lf 1044940129259290680) (lf 118211393151111) (lf 118211393151111)) (node (lf 1675405039932162148) (lf 11409457194) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 3539321)) (node (node (lf 6510092321) (lf 113261777895488) (lf 6510092321) (lf 6510092321)) (node (lf 15101255881) (lf 93461307228168) (lf 15101255881) (lf 15101255881)) (node (lf 1153060609606910140) (lf 15570108498) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 1135017068199903304))) (node (node (node (lf 1138699) (lf 819754098428919832) (lf 1138699) (lf 1138699)) (node (lf 8929061901273685835922) (lf 9150593979034708475980) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7986815079) (lf 9395912716) (lf 7986815079) (lf 7986815079)) (lf 3473695)) (node (node (lf 10805715085) (lf 7527172387765978988572) (lf 10805715085) (lf 10805715085)) (node (lf 9224227823600260169882) (lf 122608834625556) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1080994218402152652) (lf 12616957988) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3408215)) (node (node (lf 33537051025429) (lf 113263120072776) (lf 33537051025429) (lf 33537051025429)) (node (lf 50033081278475) (lf 111063492870218) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577781975) (lf 8707709980683172020280) (lf 16577781975) (lf 16577781975)) (lf 89619861864464)) (node (node (lf 160535408844834) (lf 1008923976355545174) (lf 160535408844834) (lf 160535408844834)) (node (lf 51133398278219) (lf 93464662720520) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056431) (lf 129750157590620) (lf 2056431) (lf 2056431)) (lf 810733704497561616)))) (node (node (node (node (lf 155659) (lf 900818891184865296) (lf 155659) (lf 155659)) (node (lf 15570763942) (lf 8855446061760190873654) (lf 15570763942) (lf 15570763942)) (node (lf 794719) (lf 111056177938440) (lf 794719) (lf 794719)) (lf 17249050865)) (node (node (lf 42333143965709) (lf 8265042148516679974936) (lf 42333143965709) (lf 42333143965709)) (node (lf 100617327796375) (lf 1564767) (lf 100617327796375) (lf 100617327796375)) (node (lf 13282160193960349040712) (lf 11140382740) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3162419)) (node (node (lf 1677910023) (lf 9298239962830412316700) (lf 1677910023) (lf 1677910023)) (node (lf 1564859) (lf 1826852) (lf 1564859) (lf 1564859)) (node (lf 8855513644349823500462) (lf 129749620588580) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342691)) (node (node (lf 221199) (lf 138552827412566) (lf 221199) (lf 221199)) (node (lf 130305886871693) (lf 127556167467090) (lf 130305886871693) (lf 130305886871693)) (node (lf 8255266875) (lf 127555966140476) (lf 8255266875) (lf 8255266875)) (lf 1474627))) (node (node (node (lf 1409359877) (lf 9298077826646756917264) (lf 1409359877) (lf 1409359877)) (node (lf 11142112669538808283150) (lf 1117005965339246656) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 876645) (lf 76968230027276) (lf 876645) (lf 876645)) (lf 3178761)) (node (node (lf 918820095354028164) (lf 12080873500) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101717107974297) (lf 111063492804616) (lf 101717107974297) (lf 101717107974297)) (node (lf 16846266603) (lf 1062958370958917652) (lf 16846266603) (lf 16846266603)) (lf 3473729)) (node (node (lf 13745439023113) (lf 15033860192) (lf 13745439023113) (lf 13745439023113)) (node (lf 1679493) (lf 891817741525762098) (lf 1679493) (lf 1679493)) (node (lf 1990771) (lf 11140825126) (lf 1990771) (lf 1990771)) (lf 3506545)) (node (node (lf 1564815) (lf 1116988373153087534) (lf 1564815) (lf 1564815)) (node (lf 1761367) (lf 1062926485121237000) (lf 1761367) (lf 1761367)) (node (lf 70926889558125) (lf 1062958370959016006) (lf 70926889558125) (lf 70926889558125)) (lf 100066497396790))) (node (node (node (lf 11208417415) (lf 102264782405656) (lf 11208417415) (lf 11208417415)) (node (lf 11289920813158002606098) (lf 8265123239698251857992) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1089999768121016482) (lf 101164465455116) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3178773)) (node (node (lf 13892706443) (lf 918833290499686428) (lf 13892706443) (lf 13892706443)) (node (lf 94905178124558541550600218) (lf 846753702135431180) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13429788193594314408012) (lf 11140382756) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3408207)) (node (node (lf 6107389979) (lf 136351925076026) (lf 6107389979) (lf 6107389979)) (node (lf 1035945575462789254) (lf 14966816828) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8121147507) (lf 8560136024794692288562) (lf 8121147507) (lf 8121147507)) (lf 3416479)) (node (node (lf 10805780625) (lf 131953475846208) (lf 10805780625) (lf 10805780625)) (node (lf 16711868569) (lf 111055640756232) (lf 16711868569) (lf 16711868569)) (node (lf 1056887) (lf 15838576732) (lf 1056887) (lf 1056887)) (lf 1008926174237950042))) (node (node (node (lf 2885804043) (lf 1008905282778824728) (lf 2885804043) (lf 2885804043)) (node (lf 12349513906) (lf 8855446074954330406990) (lf 12349513906) (lf 12349513906)) (node (lf 6912794663) (lf 9396191244) (lf 6912794663) (lf 6912794663)) (lf 3195173)) (node (node (lf 1812111379) (lf 7600977378459460927516) (lf 1812111379) (lf 1812111379)) (node (lf 68723570860061) (lf 1826836) (lf 68723570860061) (lf 68723570860061)) (node (lf 1957999) (lf 108857825738788) (lf 1957999) (lf 1957999)) (lf 3359067)) (node (node (lf 33537319477261) (lf 136352864600136) (lf 33537319477261) (lf 33537319477261)) (node (lf 120410416455883) (lf 1062972121162809418) (lf 120410416455883) (lf 120410416455883)) (node (lf 2039929) (lf 111063023042616) (lf 2039929) (lf 2039929)) (lf 1116982327450206224)) (node (node (lf 1368103) (lf 1080987067951743072) (lf 1368103) (lf 1368103)) (node (lf 122060489179290) (lf 909824986230177800) (lf 122060489179290) (lf 122060489179290)) (lf 2023647) (lf 95667175669776)))) (node (node (node (node (lf 1138821) (lf 819734301314039824) (lf 1138821) (lf 1138821)) (node (lf 10994736874783047434250) (lf 1008916274136809536) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1843423) (lf 671752) (lf 1843423) (lf 1843423)) (lf 17248952545)) (node (node (lf 9887797112474035109892) (lf 8043699234030272217112) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 7010591510958326464662) (lf 4228022280) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16175145189) (lf 11408850964) (lf 16175145189) (lf 16175145189)) (lf 3424567)) (node (node (lf 5838659591) (lf 109962840309806) (lf 5838659591) (lf 5838659591)) (node (lf 11806492703664705601592) (lf 129755190755364) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13577380161132323242088) (lf 129750157590564) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3309929)) (node (node (lf 1319067) (lf 131956428636256) (lf 1319067) (lf 1319067)) (node (lf 61028197556295) (lf 127556167467100) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980599003) (lf 1044938474623041596) (lf 16980599003) (lf 16980599003)) (lf 13423108168))) (node (node (node (lf 2483200005) (lf 9298167898639304491024) (lf 2483200005) (lf 2483200005)) (node (lf 11745452199) (lf 1117010363385823296) (lf 11745452199) (lf 11745452199)) (node (lf 942187) (lf 1062926485121302540) (lf 942187) (lf 942187)) (lf 3326217)) (node (node (lf 5301739535) (lf 109961632350236) (lf 5301739535) (lf 5301739535)) (node (lf 12416622745) (lf 12818464776) (lf 12416622745) (lf 12416622745)) (node (lf 16040943787) (lf 671764) (lf 16040943787) (lf 16040943787)) (lf 3162439)) (node (node (lf 10330428900450345598996) (lf 12214337590) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 56630687899719) (lf 1044940128856637490) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986896947) (lf 97867943788586) (lf 7986896947) (lf 7986896947)) (lf 3277173)) (node (node (lf 2214830097) (lf 100067638247478) (lf 2214830097) (lf 2214830097)) (node (lf 16577650887) (lf 97859890479112) (lf 16577650887) (lf 16577650887)) (node (lf 68727329235005) (lf 13556662346) (lf 68727329235005) (lf 68727329235005)) (lf 113260637044800))) (node (node (node (lf 13745036271623) (lf 113259898847256) (lf 13745036271623) (lf 13745036271623)) (node (lf 133602945179827) (lf 8043708269816829296716) (lf 133602945179827) (lf 133602945179827)) (node (lf 7047258149) (lf 103363488743436) (lf 7047258149) (lf 7047258149)) (lf 3293461)) (node (node (lf 1187857) (lf 1135006072613863452) (lf 1187857) (lf 1187857)) (node (lf 103916399583387) (lf 9396019212) (lf 103916399583387) (lf 103916399583387)) (node (lf 132507057873101) (lf 1062942977795899428) (lf 132507057873101) (lf 132507057873101)) (lf 3539279)) (node (node (lf 14698127515) (lf 13825065024) (lf 14698127515) (lf 14698127515)) (node (lf 180326886875206) (lf 122608834723910) (lf 180326886875206) (lf 180326886875206)) (node (lf 7986798679) (lf 11946131506) (lf 7986798679) (lf 7986798679)) (lf 3383707)) (node (node (lf 303139) (lf 927851486481334344) (lf 303139) (lf 303139)) (node (lf 2040009) (lf 127550328438792) (lf 2040009) (lf 2040009)) (node (lf 909407) (lf 15838642284) (lf 909407) (lf 909407)) (lf 5756068777307456864272))) (node (node (node (lf 9597722763) (lf 7379517368183718068248) (lf 9597722763) (lf 9597722763)) (node (lf 31339772796967) (lf 8855446081551400173658) (lf 31339772796967) (lf 31339772796967)) (node (lf 15638257831) (lf 1044912086343974924) (lf 15638257831) (lf 15638257831)) (lf 3326245)) (node (node (lf 5570256915) (lf 8855355975473992138780) (lf 5570256915) (lf 5570256915)) (node (lf 139100906021045) (lf 127556167467028) (lf 139100906021045) (lf 139100906021045)) (node (lf 7584210991) (lf 111056849027108) (lf 7584210991) (lf 7584210991)) (lf 3318163)) (node (node (lf 51131384569869) (lf 119860458373196) (lf 51131384569869) (lf 51131384569869)) (node (lf 1053962173398221003) (lf 1826898) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 13872528070710259515448) (lf 127555697705016) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 10469269532)) (node (node (lf 10847144907794593103878) (lf 1008906378532094006) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 68725987057755) (lf 1062947375842476040) (lf 68725987057755) (lf 68725987057755)) (lf 9445859000902036996286) (lf 9664200720)))) (node (node (node (node (lf 1204359) (lf 1008885487811166224) (lf 1204359) (lf 1204359)) (node (lf 1053944579064422562) (lf 963882476215304256) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1843297) (lf 950280) (lf 1843297) (lf 1843297)) (lf 3219847)) (node (node (lf 86321394720901) (lf 8265069170114444247064) (lf 86321394720901) (lf 86321394720901)) (node (lf 9076653868811560468630) (lf 12818087944) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16175145161) (lf 1062947375842476052) (lf 16175145161) (lf 16175145161)) (lf 3359035)) (node (node (lf 12282175639) (lf 12215287862) (lf 12282175639) (lf 12282175639)) (node (lf 581699) (lf 14966636582) (lf 581699) (lf 581699)) (node (lf 1657395039200706664) (lf 103365233573926) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3244397)) (node (node (lf 1826977) (lf 138554572243056) (lf 1826977) (lf 1826977)) (node (lf 1071978770998051014) (lf 129755190820972) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846250203) (lf 1044938475428446268) (lf 16846250203) (lf 16846250203)) (lf 14631067738))) (node (node (node (lf 2617319431) (lf 7526974227183351070744) (lf 2617319431) (lf 2617319431)) (node (lf 131403384971431) (lf 1135030259721961536) (lf 131403384971431) (lf 131403384971431)) (node (lf 1990885) (lf 76971317166092) (lf 1990885) (lf 1990885)) (lf 3293453)) (node (node (lf 5301723143) (lf 119857237147676) (lf 5301723143) (lf 5301723143)) (node (lf 1531963) (lf 129755190755336) (lf 1531963) (lf 1531963)) (node (lf 1941613) (lf 950292) (lf 1941613) (lf 1941613)) (lf 3342663)) (node (node (lf 101165808427158) (lf 131953610063926) (lf 101165808427158) (lf 101165808427158)) (node (lf 98531217821732469624815622) (lf 12819300408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 137455464243378) (lf 11409178666) (lf 137455464243378) (lf 137455464243378)) (lf 3375481)) (node (node (lf 4362346521) (lf 1116992775226589238) (lf 4362346521) (lf 4362346521)) (node (lf 1843415) (lf 163848) (lf 1843415) (lf 1843415)) (node (lf 141304224653501) (lf 1044946171204354122) (lf 141304224653501) (lf 141304224653501)) (lf 131952334995520))) (node (node (node (lf 9739988966106397196292) (lf 131951596797976) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6863008549520194945170) (lf 8265105227498765598796) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15906709733) (lf 891789697536802828) (lf 15906709733) (lf 15906709733)) (lf 3440925)) (node (node (lf 1224996691971784716) (lf 927827290380304412) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 7010609527555859234970) (lf 1044940126306500620) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139104396091597) (lf 101161244229668) (lf 139104396091597) (lf 139104396091597)) (lf 3277139)) (node (node (lf 14698111115) (lf 16107044928) (lf 14698111115) (lf 14698111115)) (node (lf 1663051) (lf 108864469893190) (lf 1663051) (lf 1663051)) (node (lf 16712130775) (lf 1062947375842738226) (lf 16712130775) (lf 16712130775)) (lf 3506559)) (node (node (lf 1368227) (lf 981896881033134156) (lf 1368227) (lf 1368227)) (node (lf 15101141145) (lf 1062940778772611080) (lf 15101141145) (lf 15101141145)) (node (lf 2105583) (lf 127551134302290) (lf 2105583) (lf 2105583)) (lf 7526956208386795044880))) (node (node (node (lf 11476787339) (lf 900803493190172696) (lf 11476787339) (lf 11476787339)) (node (lf 65424633159703) (lf 9298276025712291807322) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577781927) (lf 1062926485658894348) (lf 16577781927) (lf 16577781927)) (lf 3162411)) (node (node (lf 97866870866067) (lf 8265105201110486532124) (lf 97866870866067) (lf 97866870866067)) (node (lf 138551150198964) (lf 14966226964) (lf 138551150198964) (lf 138551150198964)) (node (lf 16175194347) (lf 15570108452) (lf 16175194347) (lf 16175194347)) (lf 3473761)) (node (node (lf 103914654638221) (lf 138552156323916) (lf 103914654638221) (lf 103914654638221)) (node (lf 1053962173398212746) (lf 15570821224) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16712130793) (lf 1062950674377703480) (lf 16712130793) (lf 16712130793)) (lf 900809546141335580)) (node (node (lf 12282290311) (lf 7896107283534492270646) (lf 12282290311) (lf 12282290311)) (node (lf 68725718605853) (lf 12616957960) (lf 68725718605853) (lf 68725718605853)) (lf 8658067521) (lf 117657408552976))))) (node (node (node (node (node (lf 155653) (lf 138548129792016) (lf 155653) (lf 155653)) (node (lf 1515687) (lf 9150503894947532996662) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441861148) (lf 108857825738760) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8657969217)) (node (node (lf 1155085) (lf 1116976278525181976) (lf 1155085) (lf 1155085)) (node (lf 135802102669491) (lf 122606687084582) (lf 135802102669491) (lf 135802102669491)) (node (lf 66527500755017) (lf 6174310420) (lf 66527500755017) (lf 66527500755017)) (lf 3457327)) (node (node (lf 1243008891927830532) (lf 8855446047466539712540) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 516155) (lf 111063492804644) (lf 516155) (lf 516155)) (node (lf 16040911055) (lf 129749620506660) (lf 16040911055) (lf 16040911055)) (lf 3228003)) (node (node (lf 103364630364300) (lf 123159664394326) (lf 103364630364300) (lf 103364630364300)) (node (lf 59929625468941) (lf 950367) (lf 59929625468941) (lf 59929625468941)) (node (lf 8389615723) (lf 111063291478076) (lf 8389615723) (lf 8389615723)) (lf 11678277678))) (node (node (node (lf 729663413244969092) (lf 8043699229632225706000) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 25841409253391) (lf 1135019264605519936) (lf 25841409253391) (lf 25841409253391)) (node (lf 1585337444088922144) (lf 129749620588552) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3326211)) (node (node (lf 7526974222789667537028) (lf 9150593950447406153752) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 66524816023577) (lf 105015306240008) (lf 66524816023577) (lf 66524816023577)) (node (lf 7449960491) (lf 13288128532) (lf 7449960491) (lf 7449960491)) (lf 3375425)) (node (node (lf 14429905047) (lf 13825900622) (lf 14429905047) (lf 14429905047)) (node (lf 1876169) (lf 105014769713194) (lf 1876169) (lf 1876169)) (node (lf 17248952557) (lf 8707755006783841157158) (lf 17248952557) (lf 17248952557)) (lf 3441009)) (node (node (lf 1237135) (lf 918829986595995694) (lf 1237135) (lf 1237135)) (node (lf 50033618214931) (lf 9395339272) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727732084845) (lf 129755660517446) (lf 68727732084845) (lf 68727732084845)) (lf 12080930880))) (node (node (node (lf 79187223900077411688054791) (lf 95667712540696) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1974417) (lf 8043699260418551283784) (lf 1974417) (lf 1974417)) (node (lf 1990891) (lf 747674510131773452) (lf 1990891) (lf 1990891)) (lf 3457297)) (node (node (lf 11745239183) (lf 783712101364776988) (lf 11745239183) (lf 11745239183)) (node (lf 32439015923739) (lf 105012755988492) (lf 32439015923739) (lf 32439015923739)) (node (lf 110016824881924623630630988) (lf 1062977062656868372) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3293515)) (node (node (lf 6107144219) (lf 112162668904506) (lf 6107144219) (lf 6107144219)) (node (lf 1035945575865450695) (lf 1062972119954849848) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1675407238955417700) (lf 93466273742890) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 3187075)) (node (node (lf 10805813401) (lf 117659824472128) (lf 10805813401) (lf 10805813401)) (node (lf 16711950551) (lf 97859890610184) (lf 16711950551) (lf 16711950551)) (node (lf 139105000063164) (lf 15838576722) (lf 139105000063164) (lf 139105000063164)) (lf 1080977171206242382))) (node (node (node (lf 1006739467) (lf 98966247571480) (lf 1006739467) (lf 1006739467)) (node (lf 103916265447603) (lf 9298167931624653324364) (lf 103916265447603) (lf 103916265447603)) (node (lf 7047274567) (lf 9395994636) (lf 7047274567) (lf 7047274567)) (lf 3490079)) (node (node (lf 87970662170764) (lf 8043681221830785957916) (lf 87970662170764) (lf 87970662170764)) (node (lf 1548349) (lf 111063492804628) (lf 1548349) (lf 1548349)) (node (lf 1135039063399416012) (lf 103360267517988) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3424599)) (node (node (lf 33537051025421) (lf 119860189937736) (lf 33537051025421) (lf 33537051025421)) (node (lf 58829979607051) (lf 111063492952138) (lf 58829979607051) (lf 58829979607051)) (node (lf 16577781943) (lf 846777892800528440) (lf 16577781943) (lf 16577781943)) (lf 79169334018064)) (node (node (lf 1315106069256880132) (lf 1080981570393604182) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 104576584825608357357961242) (lf 1062942977795899400) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056415) (lf 1062977063193772136) (lf 2056415) (lf 2056415)) (lf 702640711002193936)))) (node (node (node (node (lf 286739) (lf 918833289694380048) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 1008908577555349562) (lf 1400875) (lf 1400875)) (node (lf 778331) (lf 111056849027080) (lf 778331) (lf 778331)) (lf 17249050849)) (node (node (lf 9887580933094851559428) (lf 9150485864056349065240) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 135801968418983) (lf 12818571346) (lf 135801968418983) (lf 135801968418983)) (node (lf 13282196222757368004680) (lf 91265639432212) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3227955)) (node (node (lf 3691192343) (lf 9298275991627431346204) (lf 3691192343) (lf 3691192343)) (node (lf 1564855) (lf 12818546724) (lf 1564855) (lf 1564855)) (node (lf 1974385) (lf 7785381924) (lf 1974385) (lf 1974385)) (lf 3178857)) (node (node (lf 188431) (lf 123159932829786) (lf 188431) (lf 188431)) (node (lf 15906480269) (lf 129755190755410) (lf 15906480269) (lf 15906480269)) (node (lf 8255135803) (lf 129754989428796) (lf 8255135803) (lf 8255135803)) (lf 12215148598))) (node (node (node (lf 2483101701) (lf 8265069165716397735952) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594852390) (lf 1135020364117164096) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 942181) (lf 9395404812) (lf 942181) (lf 942181)) (lf 3211529)) (node (node (lf 918820095555379332) (lf 100066027552796) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 136901614297269) (lf 122609103093768) (lf 136901614297269) (lf 136901614297269)) (node (lf 15906726091) (lf 13556596756) (lf 15906726091) (lf 15906726091)) (lf 3506497)) (node (node (lf 31337759301641) (lf 16107602032) (lf 31337759301641) (lf 31337759301641)) (node (lf 125358017413252) (lf 909832140035276850) (lf 125358017413252) (lf 125358017413252)) (node (lf 8255348851) (lf 11141021734) (lf 8255348851) (lf 8255348851)) (lf 3539313)) (node (node (lf 8191210140627507527822) (lf 7527172397661583638574) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 65426781003847) (lf 76973598670856) (lf 65426781003847) (lf 65426781003847)) (node (lf 70926889558109) (lf 108859436449862) (lf 70926889558109) (lf 70926889558109)) (lf 102265520652346))) (node (node (node (lf 13355901063) (lf 10201071640) (lf 13355901063) (lf 13355901063)) (node (lf 11289920815357025861650) (lf 9298140907827865796680) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1876069) (lf 828739302753501196) (lf 1876069) (lf 1876069)) (lf 3195157)) (node (node (lf 11745222791) (lf 927840489754443804) (lf 11745222791) (lf 11745222791)) (node (lf 103916399648939) (lf 891817738975625228) (lf 103916399648939) (lf 103916399648939)) (node (lf 13429788191944845590604) (lf 91265639432228) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3440975)) (node (node (lf 10537361555) (lf 138550948364346) (lf 10537361555) (lf 10537361555)) (node (lf 1035945575865442438) (lf 909835989198389318) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8121147495) (lf 8707709977384637136946) (lf 8121147495) (lf 8121147495)) (lf 3441021)) (node (node (lf 15100813465) (lf 136351522422848) (lf 15100813465) (lf 15100813465)) (node (lf 1843401) (lf 294920) (lf 1843401) (lf 1843401)) (node (lf 1056879) (lf 950364) (lf 1056879) (lf 1056879)) (lf 1080983768276009050))) (node (node (node (lf 5033287691) (lf 1080962876816883736) (lf 5033287691) (lf 5033287691)) (node (lf 12617949362) (lf 9298167932724164952142) (lf 12617949362) (lf 12617949362)) (node (lf 16040927463) (lf 1044912086343893004) (lf 16040927463) (lf 16040927463)) (lf 3227941)) (node (node (lf 3422724115) (lf 7896125283639350624284) (lf 3422724115) (lf 3422724115)) (node (lf 68723839311901) (lf 12818464788) (lf 68723839311901) (lf 68723839311901)) (node (lf 7584211051) (lf 1044943972181000228) (lf 7584211051) (lf 7584211051)) (lf 3391835)) (node (node (lf 33537050976269) (lf 138551887888456) (lf 33537050976269) (lf 33537050976269)) (node (lf 129206509478091) (lf 671807) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528440393833) (lf 909828285302128696) (lf 66528440393833) (lf 66528440393833)) (lf 10939990040)) (node (node (lf 30239724199943) (lf 1135030263480287328) (lf 30239724199943) (lf 30239724199943)) (node (lf 137453853434010) (lf 11945787400) (lf 137453853434010) (lf 137453853434010)) (lf 2023615) (lf 12080775184)))) (node (node (node (node (lf 1204357) (lf 9150404794865009737744) (lf 1204357) (lf 1204357)) (node (lf 10994736881380117200906) (lf 1117002666804314176) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1827035) (lf 753672) (lf 1827035) (lf 1827035)) (lf 1157563659344281824)) (node (node (lf 86321394720907) (lf 8265060162915189489688) (lf 86321394720907) (lf 86321394720907)) (node (lf 9076653869361651925158) (lf 12817956872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16712016101) (lf 93464662720532) (lf 16712016101) (lf 16712016101)) (lf 3473719)) (node (node (lf 5838921751) (lf 112161863598126) (lf 5838921751) (lf 5838921751)) (node (lf 96718788228421268288241696) (lf 12818743332) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1657386792662171752) (lf 93469628776486) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3342697)) (node (node (lf 1319063) (lf 136354475212896) (lf 1319063) (lf 1319063)) (node (lf 12322920488879339945998) (lf 129755190755420) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980598971) (lf 1062952873400959036) (lf 16980598971) (lf 16980598971)) (lf 13691543628))) (node (node (node (lf 1155205) (lf 85772107743256) (lf 1155205) (lf 1155205)) (node (lf 16040452267) (lf 1135026961187029056) (lf 16040452267) (lf 16040452267)) (node (lf 106994141370981130044981282) (lf 828739301008506892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178765)) (node (node (lf 3154239499) (lf 112160655638556) (lf 3154239499) (lf 3154239499)) (node (lf 16711622837) (lf 6174531592) (lf 16711622837) (lf 16711622837)) (node (lf 16846250187) (lf 753684) (lf 16846250187) (lf 16846250187)) (lf 3211591)) (node (node (lf 10330428900450345598984) (lf 109963377180726) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 56630687948871) (lf 105015306780722) (lf 56630687948871) (lf 56630687948871)) (node (lf 7718199347) (lf 101166478721066) (lf 7718199347) (lf 7718199347)) (lf 3309941)) (node (node (lf 4362346525) (lf 918834391621926966) (lf 4362346525) (lf 4362346525)) (node (lf 14430036119) (lf 103358119706632) (lf 14430036119) (lf 14430036119)) (node (lf 68726792364093) (lf 13556744266) (lf 68726792364093) (lf 68726792364093)) (lf 117658683621440))) (node (node (node (lf 40133852209159) (lf 117657945423896) (lf 40133852209159) (lf 40133852209159)) (node (lf 102816619585683) (lf 8265069198701746569292) (lf 102816619585683) (lf 102816619585683)) (node (lf 7852630117) (lf 8560136003903971360780) (lf 7852630117) (lf 7852630117)) (lf 3326229)) (node (node (lf 9346855575561) (lf 819740898383806492) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001394393259) (lf 14966423564) (lf 138001394393259) (lf 138001394393259)) (node (lf 139104127639757) (lf 846774590507466788) (lf 139104127639757) (lf 139104127639757)) (lf 3162451)) (node (node (lf 12550627475) (lf 14362001472) (lf 12550627475) (lf 12550627475)) (node (lf 1646791) (lf 108864469696582) (lf 1646791) (lf 1646791)) (node (lf 7986667575) (lf 127555295051826) (lf 7986667575) (lf 7986667575)) (lf 3408255)) (node (node (lf 319523) (lf 981894682009878600) (lf 319523) (lf 319523)) (node (lf 1646745) (lf 129749620129800) (lf 1646745) (lf 1646745)) (node (lf 115457138689183988937637950) (lf 127550328897618) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 83572547584016))) (node (node (node (lf 10403029131) (lf 7527091320773662916632) (lf 10403029131) (lf 10403029131)) (node (lf 31339772698647) (lf 9150593986731289870426) (lf 31339772698647) (lf 31339772698647)) (node (lf 16040911047) (lf 1062926485121892364) (lf 16040911047) (lf 16040911047)) (lf 3162407)) (node (node (lf 5570453523) (lf 9150503880653881835548) (lf 5570453523) (lf 5570453523)) (node (lf 139100906021021) (lf 129749620350996) (lf 139100906021021) (lf 139100906021021)) (node (lf 7449960495) (lf 111058459639844) (lf 7449960495) (lf 7449960495)) (lf 3375457)) (node (node (lf 85835946946058649289785356) (lf 123158993305676) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 981897982156300426) (lf 753727) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 13872496543863466164280) (lf 129754720993336) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 10940022812)) (node (node (lf 10847144912192639614982) (lf 1080963973643763766) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 53332555816989) (lf 97864319909896) (lf 53332555816989) (lf 53332555816989)) (lf 2105473) (lf 109960827043856)))) (node (node (node (node (lf 1335431) (lf 1080943082922835984) (lf 1335431) (lf 1335431)) (node (lf 1053937981793255562) (lf 981896874993221696) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1585337444088922204) (lf 6174687240) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3227907)) (node (node (lf 112709673787525) (lf 8265123213309972791320) (lf 112709673787525) (lf 112709673787525)) (node (lf 1515577) (lf 6375637000) (lf 1515577) (lf 1515577)) (node (lf 9150666052579048063176) (lf 12348489748) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391803)) (node (node (lf 12282159251) (lf 12483723322) (lf 12282159251) (lf 12282159251)) (node (lf 614467) (lf 122606687240230) (lf 614467) (lf 614467)) (node (lf 132507192107241) (lf 846767995585265702) (lf 132507192107241) (lf 132507192107241)) (lf 3260781)) (node (node (lf 1269911) (lf 138555109113976) (lf 1269911) (lf 1269911)) (node (lf 999912930287337614) (lf 76967156219912) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846250171) (lf 1062952873937961020) (lf 16846250171) (lf 16846250171)) (lf 15033720928))) (node (node (node (lf 4764803079) (lf 8043483061248158040088) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971407) (lf 1117024657037197376) (lf 131403384971407) (lf 131403384971407)) (node (lf 1876131) (lf 76971988254732) (lf 1876131) (lf 1876131)) (lf 3326221)) (node (node (lf 5301985295) (lf 123155772080156) (lf 5301985295) (lf 5301985295)) (node (lf 33539064487979) (lf 129757338238984) (lf 33539064487979) (lf 33539064487979)) (node (lf 68727060930667) (lf 127550328815636) (lf 68727060930667) (lf 68727060930667)) (lf 3490121)) (node (node (lf 1269787) (lf 136351656640566) (lf 1269787) (lf 1269787)) (node (lf 127007486189767) (lf 14966784056) (lf 127007486189767) (lf 127007486189767)) (node (lf 13724936103172250681444) (lf 11409260586) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3424633)) (node (node (lf 6509830169) (lf 102266661503034) (lf 6509830169) (lf 6509830169)) (node (lf 1761481) (lf 6174179336) (lf 1761481) (lf 1761481)) (node (lf 140754468946156) (lf 111058459787338) (lf 140754468946156) (lf 140754468946156)) (lf 131948912074816))) (node (node (node (lf 9740205138888510980100) (lf 136349643374616) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8929061901273753084066) (lf 8265123241897275113548) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1908965) (lf 891789698207891468) (lf 1908965) (lf 1908965)) (lf 3490077)) (node (node (lf 1224996691971784712) (lf 963856087936139292) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9224227824150620029098) (lf 12818087956) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139104127590605) (lf 1044936275599491108) (lf 139104127590605) (lf 139104127590605)) (lf 3293523)) (node (node (lf 14698373275) (lf 16643981376) (lf 14698373275) (lf 14698373275)) (node (lf 50033081294923) (lf 122608835002438) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712130743) (lf 8707908135768241799218) (lf 16712130743) (lf 16712130743)) (lf 3539327)) (node (node (lf 1400995) (lf 1008918478797406284) (lf 1400995) (lf 1400995)) (node (lf 16711753881) (lf 909820588183601160) (lf 16711753881) (lf 16711753881)) (node (lf 2105567) (lf 129750157590610) (lf 2105567) (lf 2105567)) (lf 8264825971336519286800))) (node (node (node (lf 11476885643) (lf 918817891968090136) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407855638) (lf 9150666047623862812768) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15503777959) (lf 93461307228180) (lf 15503777959) (lf 15503777959)) (lf 3195179)) (node (node (lf 15944596496403) (lf 8265123215508996046876) (lf 15944596496403) (lf 15944596496403)) (node (lf 138551150198940) (lf 122606686879780) (lf 138551150198940) (lf 138551150198940)) (node (lf 16175194319) (lf 15838576676) (lf 16175194319) (lf 16175194319)) (lf 3490145)) (node (node (lf 846764701413228684) (lf 119860592590926) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1679437) (lf 15571083368) (lf 1679437) (lf 1679437)) (node (lf 16712130745) (lf 101162855137336) (lf 16712130745) (lf 16712130745)) (lf 918823944650850332)) (node (node (lf 15503646887) (lf 9150485880549023481910) (lf 15503646887) (lf 15503646887)) (node (lf 68725987057741) (lf 103360267517960) (lf 68725987057741) (lf 68725987057741)) (lf 8658034801) (lf 119856431841296))))) (node (node (node (node (node (lf 90119) (lf 8264925050528321617936) (lf 90119) (lf 90119)) (node (lf 1908903) (lf 8855401025763917086774) (lf 1908903) (lf 1908903)) (node (lf 12839492374438441746460) (lf 1062958370958917640) (lf 12839492374438441746460) (lf 12839492374438441746460)) (lf 8657838145)) (node (node (lf 42332338626571) (lf 1134990677303099416) (lf 42332338626571) (lf 42332338626571)) (node (lf 101717107859607) (lf 105014769737770) (lf 101717107859607) (lf 101717107859607)) (node (lf 66528037642313) (lf 127550328438804) (lf 66528037642313) (lf 66528037642313)) (lf 3506479)) (node (node (lf 1237015) (lf 9150593952646429409308) (lf 1237015) (lf 1237015)) (node (lf 516151) (lf 1564708) (lf 516151) (lf 516151)) (node (lf 16040911023) (lf 7785300004) (lf 16040911023) (lf 16040911023)) (lf 3260771)) (node (node (lf 103364831715468) (lf 131955757547606) (lf 103364831715468) (lf 103364831715468)) (node (lf 15906480331) (lf 1826932) (lf 15906480331) (lf 15906480331)) (node (lf 8389615707) (lf 12617138236) (lf 8389615707) (lf 8389615707)) (lf 1474595))) (node (node (node (lf 1089541) (lf 8265060158517142978576) (lf 1089541) (lf 1089541)) (node (lf 61026049810471) (lf 1008919572671742016) (lf 61026049810471) (lf 61026049810471)) (node (lf 140752589668512) (lf 7785381896) (lf 140752589668512) (lf 140752589668512)) (lf 3408135)) (node (node (lf 918813498284261508) (lf 9298167903037351002136) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1405189058732695576) (lf 108864469516296) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 7181262891) (lf 108857154650132) (lf 7181262891) (lf 7181262891)) (lf 3408193)) (node (node (lf 7896026202252887867526) (lf 14362771542) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1646725) (lf 1062954526829281322) (lf 1646725) (lf 1646725)) (node (lf 17248952553) (lf 891803993469665318) (lf 17248952553) (lf 17248952553)) (lf 3457393)) (node (node (lf 1564823) (lf 963865983540789294) (lf 1564823) (lf 1564823)) (node (lf 12470512451469747699730) (lf 76971316969480) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727732084829) (lf 13288505414) (lf 68727732084829) (lf 68727732084829)) (lf 123157383241824))) (node (node (node (lf 11208351879) (lf 12080840728) (lf 11208351879) (lf 11208351879)) (node (lf 16107552912) (lf 8265060189303468556360) (lf 16107552912) (lf 16107552912)) (node (lf 1925283) (lf 8707610877302113878028) (lf 1925283) (lf 1925283)) (lf 3490065)) (node (node (lf 13892722831) (lf 7527055294175667142684) (lf 13892722831) (lf 13892722831)) (node (lf 67623924949035) (lf 860280996711710732) (lf 67623924949035) (lf 67623924949035)) (node (lf 13429788193594314408036) (lf 846767993437601828) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342667)) (node (node (lf 3959644179) (lf 123157785346106) (lf 3959644179) (lf 3959644179)) (node (lf 963883583378350214) (lf 105015709433912) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1675407239156768868) (lf 6936804531906789441586) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 3219847)) (node (node (lf 10805813393) (lf 119858847760448) (lf 10805813393) (lf 10805813393)) (node (lf 15101255833) (lf 101158828146696) (lf 15101255833) (lf 15101255833)) (node (lf 140754468831420) (lf 950354) (lf 140754468831420) (lf 140754468831420)) (lf 1135020366734786638))) (node (node (node (lf 2885787659) (lf 900818891721736216) (lf 2885787659) (lf 2885787659)) (node (lf 103366442524850) (lf 9150666036628746534988) (lf 103366442524850) (lf 103366442524850)) (node (lf 7047274535) (lf 127552744914956) (lf 7047274535) (lf 7047274535)) (lf 3522847)) (node (node (lf 1204243) (lf 8265042150715703230492) (lf 1204243) (lf 1204243)) (node (lf 35738222026781) (lf 1564692) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135037413930598604) (lf 1062952873400696868) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3473751)) (node (node (lf 18143888187405) (lf 123158724870216) (lf 18143888187405) (lf 18143888187405)) (node (lf 99740291179273090748661770) (lf 1044946177043005514) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577650871) (lf 108863999754296) (lf 16577650871) (lf 16577650871)) (lf 900809545336029200)) (node (node (lf 1315106069256880132) (lf 1008926175378800730) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 104576584825608357357895706) (lf 93466273333256) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2056383) (lf 7526974222785304559632)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927840488949137424) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827831894059) (lf 7527172404258653405242) (lf 58827831894059) (lf 58827831894059)) (node (lf 778327) (lf 1062960569982205960) (lf 778327) (lf 778327)) (lf 17249018097)) (node (node (lf 81000833945388945089052676) (lf 7600977376260437671960) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135801968418967) (lf 105012755791880) (lf 135801968418967) (lf 135801968418967)) (node (lf 16175145191) (lf 1062940778772611092) (lf 16175145191) (lf 16175145191)) (lf 3309875)) (node (node (lf 5838675991) (lf 12081020974) (lf 5838675991) (lf 5838675991)) (node (lf 1564847) (lf 127556167467044) (lf 1564847) (lf 1564847)) (node (lf 62129856946281) (lf 1062977062656868388) (lf 62129856946281) (lf 62129856946281)) (lf 3211625)) (node (node (lf 778255) (lf 131956025983066) (lf 778255) (lf 778255)) (node (lf 129756131049612) (lf 129757338239058) (lf 129756131049612) (lf 129756131049612)) (node (lf 16980599027) (lf 12617416764) (lf 16980599027) (lf 16980599027)) (lf 12483584058))) (node (node (node (lf 1409392645) (lf 8265123208911926280208) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567594852366) (lf 1008923970718318656) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 876647) (lf 76971988123660) (lf 876647) (lf 876647)) (lf 3260681)) (node (node (lf 1171471) (lf 102265050841116) (lf 1171471) (lf 1171471)) (node (lf 12416639129) (lf 1564680) (lf 12416639129) (lf 12416639129)) (node (lf 15906726059) (lf 111056849027092) (lf 15906726059) (lf 15906726059)) (lf 3522881)) (node (node (lf 18143619751945) (lf 16644472952) (lf 18143619751945) (lf 18143619751945)) (node (lf 1630279) (lf 14966734898) (lf 1630279) (lf 1630279)) (node (lf 7852679251) (lf 1044926379995136038) (lf 7852679251) (lf 7852679251)) (lf 3178869)) (node (node (lf 1318945) (lf 8855446057362144362542) (lf 1318945) (lf 1318945)) (node (lf 12618104422856248672278) (lf 2416082952) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329366109) (lf 1044943972181180486) (lf 68727329366109) (lf 68727329366109)) (lf 981886984287633466))) (node (node (node (lf 13356032135) (lf 109961363914776) (lf 13356032135) (lf 13356032135)) (node (lf 102816619602099) (lf 9150593976835685220424) (lf 102816619602099) (lf 102816619602099)) (node (lf 7315726437) (lf 828739303424589836) (lf 7315726437) (lf 7315726437)) (lf 3227925)) (node (node (lf 13892706439) (lf 981883685282988060) (lf 13892706439) (lf 13892706439)) (node (lf 103916399648923) (lf 909832137485139980) (lf 103916399648923) (lf 103916399648923)) (node (lf 13429788193594314358860) (lf 11408850980) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3457359)) (node (node (lf 10537361547) (lf 13422362688) (lf 10537361547) (lf 10537361547)) (node (lf 1646665) (lf 13289119814) (lf 1646665) (lf 1646665)) (node (lf 8121147479) (lf 8707755013380910923826) (lf 8121147479) (lf 8121147479)) (lf 3506557)) (node (node (lf 15100813457) (lf 138550545711168) (lf 15100813457) (lf 15100813457)) (node (lf 2040033) (lf 5503221768) (lf 2040033) (lf 2040033)) (node (lf 1007727) (lf 129757942218856) (lf 1007727) (lf 1007727)) (lf 1080987066810892384))) (node (node (node (lf 2885902347) (lf 1116991673835913240) (lf 2885902347) (lf 2885902347)) (node (lf 12617973941) (lf 8855419057754612645974) (lf 12617973941) (lf 12617973941)) (node (lf 16577798375) (lf 1062926485121810444) (lf 16577798375) (lf 16577798375)) (lf 3260709)) (node (node (lf 5570207763) (lf 8043699236229295472668) (lf 5570207763) (lf 5570207763)) (node (lf 1423205656265465884) (lf 6174531604) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7584211047) (lf 1062958370958917668) (lf 7584211047) (lf 7584211047)) (lf 3490139)) (node (node (lf 51129237020685) (lf 113263388508236) (lf 51129237020685) (lf 51129237020685)) (node (lf 129207314784459) (lf 1564754) (lf 129207314784459) (lf 129207314784459)) (node (lf 70926621122665) (lf 12348702776) (lf 70926621122665) (lf 70926621122665)) (lf 89620398735384)) (node (node (lf 56628540203047) (lf 900819985864589366) (lf 56628540203047) (lf 56628540203047)) (node (lf 1126021967331803290) (lf 97862038208520) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 1958111) (lf 100065222246416)))) (node (node (node (node (lf 1335429) (lf 918813493921579024) (lf 1335429) (lf 1335429)) (node (lf 129204361715851) (lf 1135017065582231616) (lf 129204361715851) (lf 129204361715851)) (node (lf 1827031) (lf 15570108424) (lf 1827031) (lf 1827031)) (lf 3162371)) (node (node (lf 112709673787531) (lf 8855355973274968883224) (lf 112709673787531) (lf 112709673787531)) (node (lf 9076653869361651925142) (lf 6375505928) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15638241481) (lf 11945787412) (lf 15638241481) (lf 15638241481)) (lf 3506487)) (node (node (lf 10268893331) (lf 123156980039726) (lf 10268893331) (lf 10268893331)) (node (lf 11806492703664705601568) (lf 14966226980) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1657395039200723052) (lf 97867675353126) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3178861)) (node (node (lf 1319055) (lf 138553498501216) (lf 1319055) (lf 1319055)) (node (lf 12322920488879339913230) (lf 12818743388) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315739) (lf 103361878392892) (lf 16846315739) (lf 16846315739)) (lf 13825761358))) (node (node (node (lf 1105927) (lf 702645109048705048) (lf 1105927) (lf 1105927)) (node (lf 11745419407) (lf 1080987063388209216) (lf 11745419407) (lf 11745419407)) (node (lf 1892581) (lf 909804095509135372) (lf 1892581) (lf 1892581)) (lf 3195149)) (node (node (lf 5301723147) (lf 113260167282716) (lf 5301723147) (lf 5301723147)) (node (lf 16711622809) (lf 12818546696) (lf 16711622809) (lf 16711622809)) (node (lf 16846250155) (lf 15570108436) (lf 16846250155) (lf 16846250155)) (lf 3260743)) (node (node (lf 12416393367) (lf 117659958689846) (lf 12416393367) (lf 12416393367)) (node (lf 56630687883271) (lf 891817741928415288) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577880243) (lf 103365502009386) (lf 16577880243) (lf 16577880243)) (lf 3342709)) (node (node (lf 6509830173) (lf 1008906384169500726) (lf 6509830173) (lf 6509830173)) (node (lf 16577650839) (lf 108856348934152) (lf 16577650839) (lf 16577650839)) (node (lf 114852675792889672121417788) (lf 127556905664586) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 119857706909760))) (node (node (node (lf 13745036271621) (lf 119856968712216) (lf 13745036271621) (lf 13745036271621)) (node (lf 133603213631667) (lf 9298086866831360507980) (lf 133603213631667) (lf 133603213631667)) (node (lf 7315693605) (lf 846753703544717324) (lf 7315693605) (lf 7315693605)) (lf 3424537)) (node (node (lf 18143082815497) (lf 7527091322972686172188) (lf 18143082815497) (lf 18143082815497)) (node (lf 138001394393243) (lf 122604942409740) (lf 138001394393243) (lf 138001394393243)) (node (lf 139104396091621) (lf 11945787428) (lf 139104396091621) (lf 139104396091621)) (lf 3195219)) (node (node (lf 14698111123) (lf 14630469696) (lf 14698111123) (lf 14698111123)) (node (lf 15638012103) (lf 1044943978019749958) (lf 15638012103) (lf 15638012103)) (node (lf 16712130803) (lf 129754318340146) (lf 16712130803) (lf 16712130803)) (lf 3441023)) (node (node (lf 352291) (lf 1008916279774150728) (lf 352291) (lf 352291)) (node (lf 2039961) (lf 7784923144) (lf 2039961) (lf 2039961)) (node (lf 2105595) (lf 129749620588626) (lf 2105595) (lf 2105595)) (lf 6715299469142098378768))) (node (node (node (lf 11476770955) (lf 8264961083723387158552) (lf 11476770955) (lf 11476770955)) (node (lf 30239992635415) (lf 9298167939321234718810) (lf 30239992635415) (lf 30239992635415)) (node (lf 16040911015) (lf 76973599326220) (lf 16040911015) (lf 16040911015)) (lf 3211559)) (node (node (lf 12013723795) (lf 9298077833243826683932) (lf 12013723795) (lf 12013723795)) (node (lf 139100905971869) (lf 129755190755348) (lf 139100905971869) (lf 139100905971869)) (node (lf 7449927727) (lf 671780) (lf 7449927727) (lf 7449927727)) (lf 3408225)) (node (node (lf 85837127663781805736280076) (lf 131955086458956) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1053955576194228362) (lf 1564764) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 13872528070710259417144) (lf 12348981304) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 10469531676)) (node (node (lf 12282355879) (lf 1116992771199598646) (lf 12282355879) (lf 12282355879)) (node (lf 68725718605901) (lf 12348489736) (lf 68725718605901) (lf 68725718605901)) (lf 8658067577) (lf 112159850332176)))) (node (node (node (node (lf 1204363) (lf 1116971880478670864) (lf 1204363) (lf 1204363)) (node (lf 1053944578863022218) (lf 1008918473160097856) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1585320401457348640) (lf 129749620506632) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3285391)) (node (node (lf 112710479126669) (lf 8855419023669752184856) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737953558553) (lf 122606686879752) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925227) (lf 12616957972) (lf 1925227) (lf 1925227)) (lf 3506491)) (node (node (lf 14429642899) (lf 1474624) (lf 14429642899) (lf 14429642899)) (node (lf 680003) (lf 122606687518758) (lf 680003) (lf 680003)) (node (lf 16175194349) (lf 8707709970787567370278) (lf 16175194349) (lf 16175194349)) (lf 3342701)) (node (node (lf 1269903) (lf 98967723966510) (lf 1269903) (lf 1269903)) (node (lf 1071978770998050958) (lf 76968229961736) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846119099) (lf 111063962566726) (lf 16846119099) (lf 16846119099)) (lf 16107462768))) (node (node (node (lf 2617368583) (lf 8264843990133075312664) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959233624260750) (lf 1135039055815114816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1925351) (lf 1044912086343516172) (lf 1925351) (lf 1925351)) (lf 3162383)) (node (node (lf 81605370723237347941498886) (lf 131951865233436) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 33539064487963) (lf 12818743304) (lf 33539064487963) (lf 33539064487963)) (node (lf 62129722712141) (lf 129749620506644) (lf 62129722712141) (lf 62129722712141)) (lf 3162443)) (node (node (lf 1946378259) (lf 138550679928886) (lf 1946378259) (lf 1946378259)) (node (lf 118210990497927) (lf 105015709155384) (lf 118210990497927) (lf 118210990497927)) (node (lf 13724936103172250681444) (lf 127554758180906) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3449251)) (node (node (lf 4362346513) (lf 109963242963008) (lf 4362346513) (lf 4362346513)) (node (lf 2040023) (lf 127550328307720) (lf 2040023) (lf 2040023)) (node (lf 1153060609606910140) (lf 1044946172009840714) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 138549404860480))) (node (node (node (lf 9740205143286557491204) (lf 138548666662936) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8929043885775664726162) (lf 9150566957436944203852) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1941733) (lf 909804096717406220) (lf 1941733) (lf 1941733)) (lf 3359007)) (node (node (lf 1224996691971768328) (lf 1008892084880932892) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 9224227824150620029082) (lf 105015708942356) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298240007368016167116) (lf 1062950674377408548) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3342675)) (node (node (lf 1286173) (lf 16912449600) (lf 1286173) (lf 1286173)) (node (lf 58829979623499) (lf 13557555274) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577880279) (lf 103366441533496) (lf 16577880279) (lf 16577880279)) (lf 1335363)) (node (node (lf 1466531) (lf 1135019268364009548) (lf 1466531) (lf 1466531)) (node (lf 1117015867253129368) (lf 11408850952) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2105535) (lf 1062977062656868444) (lf 2105535) (lf 2105535)) (lf 9150269686876188377104))) (node (node (node (lf 13624369291) (lf 981868287690801176) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407757334) (lf 9298240000213807661152) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076870068535266164902) (lf 111055640756244) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244331)) (node (node (lf 1243008891927830546) (lf 8855419025868775440412) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 138551150149788) (lf 105014769303588) (lf 138551150149788) (lf 138551150149788)) (node (lf 16175194287) (lf 950308) (lf 16175194287) (lf 16175194287)) (lf 3514795)) (node (node (lf 87971467575436) (lf 123159127523406) (lf 87971467575436) (lf 87971467575436)) (node (lf 59929625469003) (lf 15839256684) (lf 59929625469003) (lf 59929625469003)) (node (lf 17249018089) (lf 1062950674914705464) (lf 17249018089) (lf 17249018089)) (lf 981874339434151964)) (node (node (lf 15503515783) (lf 7896125297933001785398) (lf 15503515783) (lf 15503515783)) (node (lf 53332555702301) (lf 1062952873400696840) (lf 53332555702301) (lf 53332555702301)) (lf 8658034785) (lf 123154966773776))))) (node (node (node (node (node (lf 155655) (lf 98965710700560) (lf 155655) (lf 155655)) (node (lf 1908921) (lf 8855419040162426601526) (lf 1908921) (lf 1908921)) (node (lf 1826911) (lf 13556596744) (lf 1826911) (lf 1826911)) (lf 17249050873)) (node (node (lf 42333143932939) (lf 7896107267041817853976) (lf 42333143932939) (lf 42333143932939)) (node (lf 135802102669463) (lf 122608834625599) (lf 135802102669463) (lf 135802102669463)) (node (lf 13282196226605860044900) (lf 129749620129812) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3522863)) (node (node (lf 1677910035) (lf 9298167905236374257692) (lf 1677910035) (lf 1677910035)) (node (lf 516143) (lf 778276) (lf 516143) (lf 516143)) (node (lf 16040714415) (lf 127550328897572) (lf 16040714415) (lf 16040714415)) (lf 3309923)) (node (node (lf 270351) (lf 136353804124246) (lf 270351) (lf 270351)) (node (lf 13758980237) (lf 12818546770) (lf 13758980237) (lf 13758980237)) (node (lf 8389615675) (lf 12617220156) (lf 8389615675) (lf 8389615675)) (lf 1474723))) (node (node (node (lf 872488965) (lf 9150503874056812068880) (lf 872488965) (lf 872488965)) (node (lf 61026049777679) (lf 1080977167783411776) (lf 61026049777679) (lf 61026049777679)) (node (lf 843877) (lf 127551134302216) (lf 843877) (lf 843877)) (lf 3457287)) (node (node (lf 918820095555379338) (lf 95667980976156) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12416639157) (lf 122608834625544) (lf 12416639157) (lf 12416639157)) (node (lf 16040960235) (lf 108857825738772) (lf 16040960235) (lf 16040960235)) (lf 3440961)) (node (node (lf 1253401) (lf 14631207002) (lf 1253401) (lf 1253401)) (node (lf 1876173) (lf 105014769909802) (lf 1876173) (lf 1876173)) (node (lf 1153054011731837160) (lf 11140743206) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3482023)) (node (node (lf 1826967) (lf 1080959575597252654) (lf 1826967) (lf 1826967)) (node (lf 12470512453668770955282) (lf 76971988058120) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727732084797) (lf 108857825837126) (lf 68727732084797) (lf 68727732084797)) (lf 131953476264048))) (node (node (node (lf 13355835527) (lf 100065759117336) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 9298077857433082495048) (lf 1466419) (lf 1466419)) (node (lf 1990819) (lf 6936777489418304241676) (lf 1990819) (lf 1990819)) (lf 3522833)) (node (node (lf 11745222795) (lf 98966516006940) (lf 11745222795) (lf 11745222795)) (node (lf 94905178124558541550665754) (lf 860285394758287372) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13429734148749317144652) (lf 891803990382395428) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3359055)) (node (node (lf 3959644171) (lf 131953878499386) (lf 3959644171) (lf 3959644171)) (node (lf 1035941177416278150) (lf 122607895478328) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2023543) (lf 846774592655032370) (lf 2023543) (lf 2023543)) (lf 3391869)) (node (node (lf 15100813469) (lf 123157382692928) (lf 15100813469) (lf 15100813469)) (node (lf 14430052505) (lf 108856349065224) (lf 14430052505) (lf 14430052505)) (node (lf 1056891) (lf 15570108508) (lf 1056891) (lf 1056891)) (lf 1080981569252753494))) (node (node (node (lf 5033271307) (lf 918833290231250968) (lf 5033271307) (lf 5033271307)) (node (lf 103366442524850) (lf 9298140911126400680014) (lf 103366442524850) (lf 103366442524850)) (node (lf 7986798631) (lf 129751768203276) (lf 7986798631) (lf 7986798631)) (lf 3178789)) (node (node (lf 1543675923) (lf 9298059818845317169180) (lf 1543675923) (lf 1543675923)) (node (lf 68723839311931) (lf 778260) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135039063399366860) (lf 13288128548) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3539287)) (node (node (lf 33537319477269) (lf 131954818023496) (lf 33537319477269) (lf 33537319477269)) (node (lf 99740291233316286277107722) (lf 1062960575552520266) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 9150697582724241866934) (lf 891813886792613944) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1080953530431176720)) (node (node (lf 1315106069256880132) (lf 1135026964945403994) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 137453853434058) (lf 846774590507466760) (lf 137453853434058) (lf 137453853434058)) (lf 2023663) (lf 8264843985735028801552)))) (node (node (node (node (lf 1106053) (lf 1008905282241953808) (lf 1106053) (lf 1106053)) (node (lf 10994520702000933650442) (lf 918844280247222336) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 778319) (lf 111058459639816) (lf 778319) (lf 778319)) (lf 17249018081)) (node (node (lf 9887797105876965343236) (lf 7896125281440327368728) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 135801968320663) (lf 122604941836296) (lf 135801968320663) (lf 135801968320663)) (node (lf 16712016103) (lf 891806189405683732) (lf 16712016103) (lf 16712016103)) (lf 3359031)) (node (node (lf 3691175955) (lf 11677466670) (lf 3691175955) (lf 3691175955)) (node (lf 11806208975238779568160) (lf 129749620351012) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13577380161132323242088) (lf 127551134302244) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3228009)) (node (node (lf 86441664369572614215221262) (lf 138553095848026) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1695823) (lf 12818743378) (lf 1695823) (lf 1695823)) (node (lf 16980599019) (lf 1062952873400877116) (lf 16980599019) (lf 16980599019)) (lf 1335360))) (node (node (node (lf 2483134469) (lf 9298140877041540218896) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567594819598) (lf 1080981565829988416) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 942183) (lf 1044912086343385100) (lf 942183) (lf 942183)) (lf 3293449)) (node (node (lf 3154255887) (lf 10469507100) (lf 3154255887) (lf 3154255887)) (node (lf 16711622839) (lf 1826824) (lf 16711622839) (lf 16711622839)) (node (lf 16040943819) (lf 1044946171204288532) (lf 16040943819) (lf 16040943819)) (lf 3547567)) (node (node (lf 31337759285257) (lf 16912908412) (lf 31337759285257) (lf 31337759285257)) (node (lf 47834058006599) (lf 105015306502194) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852679219) (lf 1044926380800540710) (lf 7852679219) (lf 7852679219)) (lf 3195253)) (node (node (lf 2214830105) (lf 9150593962542034059310) (lf 2214830105) (lf 2214830105)) (node (lf 12618104422856248573974) (lf 93461307097096) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329366077) (lf 1044943972986585158) (lf 68727329366077) (lf 68727329366077)) (lf 109962102112320))) (node (node (node (lf 891803995751956615) (lf 112160387203096) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 100617462112403) (lf 9298167929425630068808) (lf 100617462112403) (lf 100617462112403)) (node (lf 7852597349) (lf 828739305035202572) (lf 7852597349) (lf 7852597349)) (lf 3277077)) (node (node (lf 13892968591) (lf 1008905283047260188) (lf 13892968591) (lf 13892968591)) (node (lf 138001394393267) (lf 12818939916) (lf 138001394393267) (lf 138001394393267)) (node (lf 139104396091627) (lf 1044928579017981988) (lf 139104396091627) (lf 139104396091627)) (lf 3490127)) (node (node (lf 12550643867) (lf 13690830912) (lf 12550643867) (lf 12550643867)) (node (lf 57729259986953) (lf 108864469614662) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121147447) (lf 11946049586) (lf 8121147447) (lf 8121147447)) (lf 3359103)) (node (node (lf 1008894837687255184) (lf 918844287226576968) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1843353) (lf 6174310408) (lf 1843353) (lf 1843353)) (node (lf 974959) (lf 15570206824) (lf 974959) (lf 974959)) (lf 1135030262339436640))) (node (node (node (lf 5033517067) (lf 819738699360550936) (lf 5033517067) (lf 5033517067)) (node (lf 1499191) (lf 9298140915524447191126) (lf 1499191) (lf 1499191)) (node (lf 15638257863) (lf 76973599244300) (lf 15638257863) (lf 15638257863)) (lf 3309861)) (node (node (lf 5570224147) (lf 8265060165114212745244) (lf 5570224147) (lf 5570224147)) (node (lf 103916399665309) (lf 12818546708) (lf 103916399665309) (lf 103916399665309)) (node (lf 7584211023) (lf 13556596772) (lf 7584211023) (lf 7584211023)) (lf 3293533)) (node (node (lf 51131384569877) (lf 117661435084876) (lf 51131384569877) (lf 51131384569877)) (node (lf 129207314800843) (lf 778322) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528306077753) (lf 12348784696) (lf 66528306077753) (lf 66528306077753)) (lf 1008895936929988632)) (node (node (lf 56628003266567) (lf 918834384642506806) (lf 56628003266567) (lf 56628003266567)) (node (lf 53332555817037) (lf 97862709297160) (lf 53332555817037) (lf 53332555817037)) (lf 1958079) (lf 102264245534736)))) (node (node (node (node (lf 1138823) (lf 981863889644290064) (lf 1138823) (lf 1138823)) (node (lf 837765199679471754) (lf 927853678659469376) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1827023) (lf 15838576648) (lf 1827023) (lf 1827023)) (lf 3187075)) (node (node (lf 112710479093899) (lf 9150503878454858579992) (lf 112710479093899) (lf 112710479093899)) (node (lf 9076653869361651826838) (lf 4228153352) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16712081641) (lf 97862709297172) (lf 16712081641) (lf 16712081641)) (lf 3211577)) (node (node (lf 10268893319) (lf 136351119769646) (lf 10268893319) (lf 10268893319)) (node (lf 11806492703664705568800) (lf 12819152934) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1657395039200723048) (lf 8707664934791293583398) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3195245)) (node (node (lf 1564833) (lf 136355548954736) (lf 1564833) (lf 1564833)) (node (lf 113813078204559) (lf 127556167565416) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315707) (lf 8707908141265799938108) (lf 16846315707) (lf 16846315707)) (lf 14362632278))) (node (node (node (lf 1006706695) (lf 7379400274593406222360) (lf 1006706695) (lf 1006706695)) (node (lf 16040452263) (lf 1117015860944044096) (lf 16040452263) (lf 16040452263)) (node (lf 1925349) (lf 9395535884) (lf 1925349) (lf 1925349)) (lf 3244301)) (node (node (lf 3154239495) (lf 117658213859356) (lf 3154239495) (lf 3154239495)) (node (lf 1116994424628740248) (lf 127556167467016) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 15772246187) (lf 15838576660) (lf 15772246187) (lf 15772246187)) (lf 3293511)) (node (node (lf 12416458905) (lf 123157516910646) (lf 12416458905) (lf 12416458905)) (node (lf 98531217785703672605851654) (lf 909832140437930040) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846315699) (lf 909820591002435626) (lf 16846315699) (lf 16846315699)) (lf 3252619)) (node (node (lf 2214797329) (lf 1080963978207559734) (lf 2214797329) (lf 2214797329)) (node (lf 1108007568553853078) (lf 111055640625160) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139105067180221) (lf 13556940874) (lf 139105067180221) (lf 139105067180221)) (lf 123156241842240))) (node (node (node (lf 40133852274697) (lf 123155503644696) (lf 40133852274697) (lf 40133852274697)) (node (lf 133603213598867) (lf 8043744298613848326220) (lf 133603213598867) (lf 133603213598867)) (node (lf 7852564517) (lf 108861046964236) (lf 7852564517) (lf 7852564517)) (lf 3490073)) (node (node (lf 10035172900632860393480) (lf 918820090991345692) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 102816351084699) (lf 76971988475916) (lf 102816351084699) (lf 102816351084699)) (node (lf 132507057823949) (lf 12348489764) (lf 132507057823949) (lf 132507057823949)) (lf 3227987)) (node (node (lf 12550627467) (lf 15033172032) (lf 12550627467) (lf 12550627467)) (node (lf 1908937) (lf 1062958376529264710) (lf 1908937) (lf 1908937)) (node (lf 16712130791) (lf 11946328114) (lf 16712130791) (lf 16712130791)) (lf 3473791)) (node (node (lf 417827) (lf 1135017069340753992) (lf 417827) (lf 417827)) (node (lf 16711950537) (lf 91265639432200) (lf 16711950537) (lf 16711950537)) (node (lf 2105591) (lf 1062977062656868434) (lf 2105591) (lf 2105591)) (lf 684626312492679184))) (node (node (node (lf 13624254603) (lf 8855256894083166552088) (lf 13624254603) (lf 13624254603)) (node (lf 65424633258023) (lf 9298239996915272777818) (lf 65424633258023) (lf 65424633258023)) (node (lf 16577781959) (lf 1044912087149379596) (lf 16577781959) (lf 16577781959)) (lf 3309863)) (node (node (lf 12013756563) (lf 8043744272225569259548) (lf 12013756563) (lf 12013756563)) (node (lf 103916332548252) (lf 129757338238996) (lf 103916332548252) (lf 103916332548252)) (node (lf 7449731119) (lf 753700) (lf 7449731119) (lf 7449731119)) (lf 3440993)) (node (node (lf 103914386186381) (lf 136353133035596) (lf 103914386186381) (lf 103914386186381)) (node (lf 1053962173263995018) (lf 1826908) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 13872528070710125199416) (lf 1062950674377621560) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 89620667170844)) (node (node (lf 15503581351) (lf 7527172402059630149686) (lf 15503581351) (lf 15503581351)) (node (lf 51133398229021) (lf 909830483788398600) (lf 51133398229021) (lf 51133398229021)) (lf 8658067553) (lf 113259361976336)))) (node (node (node (node (lf 1335435) (lf 1134986279256588304) (lf 1335435) (lf 1335435)) (node (lf 8633913991695749628042) (lf 1080976068271767616) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12987084341976450695200) (lf 7785299976) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3293443)) (node (node (lf 112710479093893) (lf 9298140881439586730008) (lf 112710479093893) (lf 112710479093893)) (node (lf 66524816023607) (lf 105014769303560) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315742795) (lf 103360267517972) (lf 7315742795) (lf 7315742795)) (lf 3277117)) (node (node (lf 12282159239) (lf 13423247432) (lf 12282159239) (lf 12282159239)) (node (lf 1679561) (lf 909832139498405930) (lf 1679561) (lf 1679561)) (node (lf 16175194345) (lf 108862791794726) (lf 16175194345) (lf 16175194345)) (lf 3285391)) (node (node (lf 1564827) (lf 1008905284255219758) (lf 1564827) (lf 1564827)) (node (lf 1071978770998018190) (lf 801717702841434120) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9298289549712696230074) (lf 13288226886) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 16644333688))) (node (node (node (lf 4764852231) (lf 8855139800492854706200) (lf 4764852231) (lf 4764852231)) (node (lf 1433745) (lf 7600977402648716738632) (lf 1433745) (lf 1433745)) (node (lf 1990887) (lf 76973598867468) (lf 1990887) (lf 1990887)) (lf 3375377)) (node (node (lf 9731956875) (lf 136349911810076) (lf 9731956875) (lf 9731956875)) (node (lf 67624059232307) (lf 14966226952) (lf 67624059232307) (lf 67624059232307)) (node (lf 68726792478797) (lf 127550328897556) (lf 68726792478797) (lf 68726792478797)) (lf 3244363)) (node (node (lf 1946378251) (lf 12482773050) (lf 1946378251) (lf 1946378251)) (node (lf 127008023109831) (lf 105015709237304) (lf 127008023109831) (lf 127008023109831)) (node (lf 1675407239156768882) (lf 129753781469226) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 3506553)) (node (node (lf 6509830161) (lf 112162266251328) (lf 6509830161) (lf 6509830161)) (node (lf 1761433) (lf 129749619998728) (lf 1761433) (lf 1761433)) (node (lf 140754468946108) (lf 753746) (lf 140754468946108) (lf 140754468946108)) (lf 981894680869027912))) (node (node (node (lf 9740205143287027277828) (lf 8264925054926368129048) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8929061900174174208146) (lf 9298140910026889052236) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 7449944167) (lf 909804098328018956) (lf 7449944167) (lf 7449944167)) (lf 3440927)) (node (node (lf 9731956877) (lf 1116978477548437532) (lf 9731956877) (lf 9731956877)) (node (lf 9224227824150619963546) (lf 108864469516308) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1135039063399416036) (lf 101162854842404) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3359063)) (node (node (lf 15944730714125) (lf 112163608428616) (lf 15944730714125) (lf 15944730714125)) (node (lf 58829979639883) (lf 14966931530) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577880247) (lf 846777891189915704) (lf 16577880247) (lf 16577880247)) (lf 10939924496)) (node (node (lf 160531180961796) (lf 1080977172347093070) (lf 160531180961796) (lf 160531180961796)) (node (lf 1794139) (lf 93463991631880) (lf 1794139) (lf 1794139)) (node (lf 2056439) (lf 127551134302300) (lf 2056439) (lf 2056439)) (lf 85771570872336))) (node (node (node (lf 13624500363) (lf 1008889885857677336) (lf 13624500363) (lf 13624500363)) (node (lf 101717107957927) (lf 9298276029010826690656) (lf 101717107957927) (lf 101717107957927)) (node (lf 1908841) (lf 294932) (lf 1908841) (lf 1908841)) (lf 3309867)) (node (node (lf 1243006692703223812) (lf 9150566931048665137180) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1564735) (lf 108864469516324) (lf 1564735) (lf 1564735)) (node (lf 16040943823) (lf 6174687268) (lf 16040943823) (lf 16040943823)) (lf 3539297)) (node (node (lf 103364831715482) (lf 136353267253326) (lf 103364831715482) (lf 103364831715482)) (node (lf 51132458688525) (lf 15839518828) (lf 51132458688525) (lf 51132458688525)) (node (lf 17249018041) (lf 108864268189756) (lf 17249018041) (lf 17249018041)) (lf 1008895937198424092)) (node (node (lf 100617059360903) (lf 8043699250522946633782) (lf 100617059360903) (lf 100617059360903)) (node (lf 68725987057693) (lf 909835981346619400) (lf 68725987057693) (lf 68725987057693)) (lf 8658034753) (lf 131951059927056))))))
set_option maxRecDepth 524288 in
private def p22789 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7447314737894a394a393c3191c011bf60188e1283cb07440f246f18c0e16fa0efc1d103bd0c5e1808316845b0c1c116421383aa084a108c1d504211bb60de8df486730c6419c427d860a09f20f9c1d303e507c60e981f0845f0c1c1174229860e08a21b2c31b06c908ae183822a83c307440f0424b83ae092a357c3011bc90c4e180831286230c04188430f86020c3a1d2c31d07490cde18c833687cb102c1f24393881e0e4a31ec6af0c791ab635786ac8d0f1abc34346478d5e191a0c7c6fd031d196e37e865a8d9f1bf436746bb8dfa1bb2322c6fd0c891a8637e86ba8caf1bf432b400d8d420032338c6a10ce118ee350863a8c631a84318461f8de2187a377c6f10ddd18e637886388db71bc436d46238e4e188a392c7270e491b3639386cc8d071c9c34146e38e7a1b8a398c7490e8d1bae3a486ea8d371d2434d47018ea21c02312c7510c491ba63a886e88dbf1d4436f46c78ea21b1a34cc7510d311a3e3a8868e8e3f1c7c398469f8e3e1a7a35fc7370d7d18de39b86368d2f1d1434b46638e86198a05ec743017918563a186148da71d0c36945d38eae174a384c75b0ba51c1e3a985d28e0b1d642e947038eaa174a380c74f0ba510ce38284328ccb1c0c21946638e0210ca330c7090865197e3838432831f198c0c7465d8cc2063a31ec665031d189e32f818e8c4b19740c740bd8c7a02f2021c6250085188e3138042801b188c006461f8c3e003230dc61b0019185630a800c858f0c0c16342c986060b221f1c40b07c50eb620683ac875f10341d74395881e0e521b3c31b06cd0e9e18e83a6883f102420f441b8812106a20ec409083939ee0e08e7a97f70c245fd44cd88261332734c3091cd13a1e0df84209c6b181471a4e8588aa079a719c3031c6538e62098e38847b0c3411e43a1882e0e8210bc1db042d086e0ed821a8433076c10c43e788260f9a1cdc41707350e6620b8398873f105c1cf429386160a4a14bc30b052d0a66185829885c30c2417042db86120b6a16cc30905b108060ec8200843b076c10e425983ba096212ec1dd04b90ede20a83b685230c2c148429586160a52130c1dd04c1096e0ee825a84bf077412f421f83b6087a1f5c41307d50fa620983e887db104c1f64425882210924e5c1db1395385e1858e169d071bdc32ac73d0ca91a4639e86909d0319443994e7f899e1354224434b809a11ec1a54e7d83ba164c2c682608197032c06380229cf71024302841e9cf316442df4e778382346a5fdc59305b5108e204842297671bdc39dc73d0e752e865d08bb302de05c45cd4bb3977605ac5d34ba197662e840b68bfa9ceb175c2ef85ba9293252445f4d1b8812181420f8e37062925264ad82e51291310e6458c4302d6346a16ec30905b939ce0c8819b027139c60cc81a7027139be73581c3033605fa736c47908ea17c2124c1d7049139ae0e181389cd3164c16e41858c120612388c05d0d7b1c44317c6f10c5d1a0635e86809ccf02bc11742df86120b7a732c3090b260b7a4e5c4b700fe0872107c1d500ca083a4dcc5050a021122436c1d500ca084a430c86110da26c415189b890db0a7415089ca90c321b4430829f10c5398e07680311c26383407f46518de21942329c6a10ca5398622c84711c850e7620880c50739397e2788307015e08b2210c4090c02108272ec4531cb700ac0f14e5988a616bc2654e5788aa12840ea806503ce084433c86669cab390c30385f09ca701bc10846898e861a22728c97309822652727c1c91c9b0314071427b860a09ea71ac3011c69392e03b83729c931d443404e47832e06a40714e458c02102427783950a2e1af43634e438b1e39062c6844881570fcc4b840a7814e00440554e3f80ee0dd271ec5910b81171620b80cf0b8938ee03b83769c7316541f54e378d561bee37e86fa9c6b070418b4e338b16052416344f98612166c0c2c4f90be1060e0c181910309079622881e49c63078c717c05b1c5b19a4315c7450c5538ae2c985f09c5318242dd4e278e3219aa712c5ad0706132a711c5ad0a85079e0e8802f03cd388624f84c69c3f05740804e1d8942131a38cc7370e31386e2d785429c3319bc0f14e178aca048c14a4e1581da0402709c45703cd384618e852d01da0e9a707c1011c1b19b4327c71f0c9d382e019832a9c0704342a681330e7f15d432b86fd0e7d1ce6182810b0a9e09f42ba868f0ea21ce2266c59107d513262bc857d0be110a626684290991188624f837d09951866227862b0c5e1864310872f0e221504217848a8ce7380c33945c58a0e0e722e1c5c30baa1712704c4170739381e33b86b78de21ada702c5d30a2e1d3c35ec7510e411ac63a186bc8c2f185c3584e038e861c2a36cc38b19f519e63a186788c3b187436c4e0188c60cda386c6190e191ace30c86b29bff1af43a187148ceb1d1433a46c38c421b0a6fec7430ce51a2e345867d8e6e19f206ec0dd1bf71be4321c7270c85139e0e2809902f9047608e81210045138e273843709c537e608f811b0045045608b8115004537de2c8815107d537d605780da862b0c0418a4df38326066c0c04df1829a05441bb4def832a06740c04ded84fe0ada0f1c1d103c537ae2ee85d5029e0b726f4c045009206aa6f3cde71bd2009c0158c289bd3379c5d6802f1735379e014802d00622e726f2c1c10625) (q (ReplayFast.packedGroup 6 0x2b14359875b141e28344d589f71486238451f8113029206cc27b80bb16aa1a1411746b3832e067c0be8b53169e1acc1f088ec8eb70cbc1a78a5117120f845c8433987222c5c7cc8197033e0ce41e98e0b1f360efc1e7817d14ae290452c820511d61acc1f98b1e8dab0a741508a2086730e4458b8f99034a0c2c2f583b7143227f4447829d040a080c19c46b395962cac56f433996822cf456e8b35168a0d3c23180ed007614b419c4391962e2b0c1958b2907210ce619c8631874a187435a43919f322d34556803b035217bc1cf8acf069a0d5c7cd8b7916da2b945ba8b811c96118c076852d0052113c5ae83e106fa0e9c36e86d50c621acc386805d00b61c9c244848b025a02c41c885fb0eb52ca65948b1696ab103c05d818e8fab1f5414f87d696533e642f781a91f360e7c5ba837306fe2d72563c0eb1ee12b0e7cc830906160c340078011002600940198201087a10fc238826115862b1c5aa8adf15fe2ca422880eb03c619bc3288101165705b45a94ac795ca0c241858261158e2a6455180eb03be19bc328810102da2ad2563c30906160984186821f1f360ddc562837f00ce2b1c5854b1f869e2e42563c1d100760c64184830b04c22b1c30a80ed01d62cba581c457172d2b66333866f0c2a1944043810095870c24186821f15b22b2c5468ac315820d3c01d837503ca0e3c33386170e4d2b3636d866e958f199c7aa4ac595c62d2c58f8aa916062cac18c81d500ca00ec0758f9d1ea92b0656c8ac115962b1c5668a8d15862b1418c81d701d600ec03781e51f3b187c3374f9b8bca067c1f54b3781da080c59b8f9516053e66185830d1f2f11ec02682009f2b00c40978f7086e70c2c186837106e63e4e21e801704013e4622a81e31c4e18827c7c67103c53e36033866f0c7202427c5c06f094a0d9a7c4c2e9127d1ce6297803103c6199c34480eb049219b438f873d0a8615042fa87389f0f12ac26e4f8588b60d5c7054f838e3213127c0c38b06553dfe4ad829d12753df6184830d1db13dee07f8e810a813de603280908c6f18dc3354f7782fa0bda7bac075042d3dce0b681009ee303fc70681e49edf0d3c2318f6d80760ce27b5c03101fe38340f14f6988de0d227b3c53301e60e927b2c1e31ec715047b0c71f0cd93d7e27885149ebb0c0c2c387009eb71a3c3514f598c063ae60de8eb89dd714dc7754f578b0e16d27aac03103bd3bbe05d8eee9ea7153408683ae9e3306fc0588f19084506060e281809ea30174716ce2d03c53d3e0ad859d07d53d3605f80c100453d2e0e58f089e933a7418b4f478ac60a627a2c3ef06b636ca7a1c6051e813c060df8f009e8306fc2114f3f821a15341d64f3d8ce2198279dc24704d53946728899084fb0a84085854f04f922e645c898f07e6230245cc3f107fe22e279cc123076d21061f888409c4b16147124f378a9a15c279ac4c1133524061fd83fd07de2402799c85d09822162741c1bb1d053cc6184814f03553cbe0a782de86db05441b683ec9dfb015c77e4f2d83ea08f2795c507019e0e7a768c1131da13ca624d82089e4f1a6c3524f2580ea3c8e256821a9def0bcc77b4e9383823a4a759c58b1d653be63808ef89e43044c2a9818f0d2a09ea77dcefb01b137ee0df8dfb01b537d6204810d1bea108a78fc03903e53c7602b81329e3712d410e4f1987263c5e36686f89e2b052c0be4e258bee3892768c55304f51b2e76886ca9e2718f43684f11833a3822787c03908ca3792786c2130072187c33f4eed86123bb2711ce23083d3c2e32a86a7062d3c2630584249e0f090c2714f058dc61bda781c31502ea196c3554f018162036277fc6df0de6108a164c141059105360a5814d00450b2617482c89dfb042c0994efb8c861972364c6eb0d913be639085149def053c7324ef58bae177c2e0463b8c761c72779c55d0be13bc61ad8eef89ee0e4a776c59705ba3bae29a85f09dd31c343344ee78b360b7a772c6151dc7199c0f14eaf85d63aba770c0af01b13b7e2f3823c9dbb17dc20f4ebf85d63afa164c58705913b6e30884249db312b410c4ed78c22399a76ac3150b6a1cc43524ed38e063b4637183ae9d9f182c73346358e1a18d2766c1bf00ae3a0e2118e8302653b2e2788eb68e2f1c3438b4eb78c063ada764c60b1d1137ee6fd84229d8f068c09c4ec58b160d6c1f24ec39bf20a5a760c0bb07293afe0d983ff1a353af62a98113075d3aee08c82949d730c5474e80d884af165c0a9825705c13ade7508eb59d161452759c14907c93ac608c82969d5f17e418a4ead82a20fb2755c47b06913aa60ce80e29d4f050c1fc8ea58b0a0f92751ce2709953a1e74385148a33056c2ce83ec8a2714642e585129d4306cc74fc60306293a7632286aa9d37070474cc605062a3a5e3558e958df6108a749c60506293a4639285169d1f01dc0544e8d8b220fb2745c6ad0e553a260e684249d0f39842114e67838e1092731c6570d55398637d87288eb31d6406d4e5387720d22718c4f7045d389620f85b51c471cc437a4e139bf6036a700c7310b6937d631286f29bcb187c32f40dd81ba3a1a382c18f0e091d6e06c85150eb3191c395475789f6149a3aac0b101b51d4e10582c88ea300ac718473985421ce23a7c4531c451d2622b8e1a8e8f114c71241858b1e06123a2c3071ccd1d0e0ec8e608e7b) (ReplayFast.packedGroup 6 0x1c7c12483a51c2a150c2a082a103de05942fa84631c05010e0888bcb08ae010c04380f1087a12742968329064a0094007831d0dba19841d283a9069207bc19a83330662078c56c8a3f09fe0e620f7c325001e10f41d4834901e200945ff8e1b180504460128bcb08ae3e3a05bc06706fe0e42043c1d103aa2f4c2568bc0808703c4012804303a2021a021c453093a14b418e80b70086198a05bc02501e2199c37e80879792386c5e74043808600942298abd01e210f42968329064a003c18e86d3074e0e941d48349016e021c30a833517fe2e24601408780ce2f245f48bf717b62ffc5c782cb0662021c50640b788161ac41818e330b16052434e86bb016e18540338bc907ca05b45c740b782220cd45e38bff171e2c9c0b280b9031d010e0128453157a1274296831d03aa02dc0218662816f075424e86670dfa02da021c06503aa19e44368043042103c624e852d064a0094007831d095612dc2e9824701e22eb45e98bc101da114c0ea8065157a19f44368211016e010c33140b78e2a1932021c31d0da618541d383a5022202dc0f783351c661a6c02140f18ba6091c01284b709561274296831d03a2115c2a881e301da03c4333866d152a2a445df8baf0cf2198c38f87491cae21b42a1854109ea161c2fa854b0e0e1a6c16345d38c36154407980ed1761154622b800f004a0c9429684ab096e078c336871f0a82150c2fa866b0e32074424e831d0cce198c369843d074e0e9420583a90b0a0d2433f874717c215440e880651cae185418384f5022202dc0f783350c46174a33fcbe3180a019419a86148c37003c0128325096e12ac24e852d15362eb454b8bd317822f0c076845303aa019434582c30cfa084430d87190c9b1d1c5e7461b81da14b418e86d70c9a199430d83a51c2a044405b81ef066a05945cb467d887a127418e867f0cfa1b6c30f8665074a0ea419a8e948d17092c3458b2e9d2b0d245e34e1b80ce03b40b6837f07c2040432486b10da60d9c70cc431074d383e31c8e18973311bc1a34b978c4619725c8c0ed02da0f847bc83a70da618ca5c7ce0f1d092e2629680ed02da0f8470a83a70da619225acc34917691a3636d868c96af179c2934b5382d638525a7c4ad09c92d3625684e0969705ac5a2ce0f03c52d0625b8376966f019c1c0808e966b119401c81f0871f14b4079838f06712c9e033849f164d2cce231834f00760cda55ecabd02d61ccc3288e14965f12844364b2b88ca3c7a594c463069e122a593c38106c9194e36e865301fd2c962b28f38964703cc12581e30d12199a590ceaf163f18943514b1783663c0a0f6c03503a60c2418681ed03d6198430a849d043f018410f4b138012092a588c4ab09c92c36173891c8e831ab43a0471b8e3e1c6a2b8c5710e822c2e356831695ff17fc18b494b85d6252a57ec3e1074d2b7e30a864895bb004c00e80a495b7005c0524acb802600740544ac5807204bc02c4ac3861a14841224abd8a5a386a551cf8f0e6927f621c844309c91b962b78540894b12843a3439187c20d9a01acaad094a2df4582839108a22c5c0f086670c2e2a8c334870d0cde18bc33c8f99169a118c37281d1006a0d3c01d848909160cdc02d85fb09de0e144fe873716b91b963728b16956319c40f044a5957a129458b8f99169a2c842508ab0957b2c5c7cc8abd16992b060f084c79c4e131a55ecb5d093e2ac2372c6e516412ac65b6839108c60c64582845103a2078433386630a5a2e0238ec4c71f1e1c72552c30d04891af602d86bd09112a8e582802f006a0e2c567439187222de254fc46309111ace01886b315252a6607680fe94270a743f649ed93da0a845094a8d87ba14b42b4854094bb1adc32f4a59810e185252bc2a1054624c2520c43d09c91b96184830b061a08647c982168d9b1b343724a21886a10f427049ff8e1a121a4fecf5f0d021d124fbc03b00b926ae018812f1ea112f625e8662911f00ec097805c8e73019404747278ce20792252c309061a12dc03f821e871f2b341d243398056079201acb171f320ce4225845b08ba0c34185843504020c2421b8017043e10e400c8261111e00d4252838f15fe2d645ab8f9b00562d4c1bb85ad1f222d2a252cb0d172e2cc45c4873915e10e3e184830d043e0e3c57e8b27164a00ac4d58b2303ca3d843a7438f88c60c640ea838f16262c444d584a10cc627dc585438f83aa0d3c231831900560e3c5998b9909422e3c0f185331e790e3e0ea8463063226ac0f286670c2e198c39384a509420e3c1ba8b6693ef1cb43a749ab8a5e14b4597488f957a2ae45528ab715322a7c55184a10632118c0e8852f0cc6199c0f046959dd212221c8c205162d0ce658b830b061a0ce4238835704020dce007832a86730ce444783d30672223c19c8b171f320e440d485ef073e3e6c1e883cb06e61a54554488f9c160cac0128ab715262a3454c8ab1156a0794076816d1c1d1d6e44b86d58daa280a359c02b00522b6a19ccb171f3217bc0d4839f06723e6c1b9433986720e441ab8b1707a63e6c1e883cb0eb61a5618586b31436224452d8a5d13fe17fc0dc827d1d2a1a523adcae316ca2cdc5b046b396ea0f845b6433986720e4458b8f99061217bc0d482ff032e067c185830d1c160cac0078011002600947cd820102fa10f421f8471043e0ddc1308ac10742))) (q (ReplayFast.packedGroup 6 0x94612882929eff253414e893294af295c7bf4fe18ed611227efc79f08913f763cd84489fb7094414a4fd9853e3b522bbc5e10bce1a442bb4ed184a23aea2e4c0b10d9515de76882470a7115ce2bb85c90ae53f5e0da87e29d0301e410d46c99d021b247474f5781761b2e08986ca9c47388c7ab4ef185463bc2365c32f0aa61b2a7eac91d054621127e9c0ed15293c4e1598f129fa30b2c10c4fcf8bfa108a7e6c08911613f2e1268e169f93048c14c4fc782260eb27e2cc650ade31a2287c4850a1d3f0e78b8b268d971b2c1ca4fc187fe0bac3574fbf83763b127dcc10d1f713ef6126821084f7042c13d4fbb890a07047624fb9865e15341d74fb78c02108a20dc60108353ed62428ec49f67062c1ca4fb185ea16fa762c6011d8a108a02fc02b00bd2d460628b509f5f0a7448c4b5180e601dc5a88f93073535ee2d985af1af52bf621d8afc9c5f00ac19c834f007638ba7d6c123052d1a8635087289f07305c6e6834f1b453e067c1866a81e311a407846eb81ee3e02352c6eb0d49383e0178e0f0e713eae16582689f531a4413d4fa785960bea7d2c1bb1c493e8e2fe86d69d23056c170473f8a9e1cfc7484fa188ca2cd4339c67309113e7e1eb83d9056d3e6e18987410ae93e664e48efd13d13e4e02583b306913e06166825e9ee3153c08587049ec317f47afc1bb08453cfe1c083929e7301cc0bb80a89e6f25a4151894c9e430a7c4234f138bb2179c24985808a1f17ec2874ef183723bc2781c92f0982248277fc32f075d3bf60e08ef08d5f39ec71b86ae9de3181474b86ae95672acc49246d78dae108a771c1f5052d3b860fa8110966f18e459b4ed58a9e15d25d9cbb30845143e2a7850f0aea3b4e39d87229d8b1be4392850e847308e42844eaf80ea0292755cadf02013a0e0868e82849714bc075824a9d5304040048090957b03ac55e405980560162560c45515812c8e2998b229d2b10347904df5837637d2372c44f0dc914ee229853a9c4b0fc47124ac780622b1a748c1b71df92ec62358bb0968b06d45a241d78612075a5a9c02d16a52d561838b549d1f02ec7784e8182923b12734c1bd1dc1346e0df8d1a972f047c5cb411182320442716c1b31d5d1cde0ea87368dfb074437e46af8c0a1aba6fbc4131bed38ae0ee81db1c370be470cc2fd029e0b82701c033070e3a3a5ffc46b08da17c25fbc45b1c1509ee2a7827a97d305441f54bdb80960d125e1c19b032605f25d8c4a708b211225d7c04703552e5e0fc8296971f071406081aa97132f745d18c171cae2f2a0f8c46503e10166716805896b33bac12f4b51882e03140d54b4b837204c25a2c3f3083d1f460d981bd03721f42597c4ff08912c9e05884ef07292c7603a821c963717642f085ba9603071404e8e4c95fb045409c408f816202d4319808e91470a7c14e88a295f717f479b4ad980621c1a55ec52f04912ace2fe81bb1dfe3cfa553c3e116bd2a760768afc952f03b47b54a9580622d1205bc3e11c3202da005c49f00152a1e00e8013014126ae18f80a48d6f1adc337488f8052223a44dc35307b922467068a9c88c311447ca80071355117e34a81e2885f00c45a544278062078a1a5c46308ca2a54574846308ca22441a5846108be109c21784070052226c0f186670cde19b436986510e3e2a5c07683a501fe0e9c2a08543021a15b42c28ed2950705bc2d887068697105420b8a8706962a0a325c62b0c952a7601880fe95371c642614a97882a105c58d834b16a12a5620a8417154e0d2c54e489b882a105c44d4a9180ea086a53bc45d00663e02506c413082e0e1c72540dd837e0372484ca0d121114ee2d6853a948314b42a04a3f80721d42506ca7707e629f247bc245040608f2079c0f304952296256821c913711942318afb06962c02361c1c10c0a0c5c71b8e7a8d833c4c1c9465f816237ea005c3e1063602dc36086c30c3a197c00583a69123105420b8b1d06962d6a20ec74d083921b625684de90831804743474d9cc214523a5c45103cd1d1e0208469066d1c1e29686231c291b5e5d985748d3706ec09886550dee108a345c56907b919fe21a8a408cfb276c46483f313b119862098417017301fc25b8378816b02d405c86148c9b0fcc44846239d02150a30dc295052e09442e9c1fb089107be0f785d311360ffc44f45d387e60fe4452458b882a104c1f883ff11ed13d627a83168b0f398428b45518c060c4227ace910d51017e716805e87cb03b456a43918826105c25583708267153408685ff05460c5c35386550dc61cec09983af069e15d219ac5f90b0a3b52198c04d1d5508461788e6883df20ec420883c83af18247154111855a0a5a043c1911d51010e3078e88807f2f2c0438043007e00945c7816d182500fe01280871832115c0218b4b03a214b418e86fd0e7a199c337866d0da6194438f83a7074a38542a18541081604340b2815f02da17d42c2854d0b6a1d2c3a686e30d760ebc1f280670c3e00fc559818e81e301040f84043810e306422b80430a5a0ca4012801103c6199c36983a707be0ddc5db83e11775010e021808781da2ee2021cc1901e214b41928025001e010c5d68bb703a2115c0338ee3087a127418e86d30cc618541d283a9066a2d62021cbcb1832115c02181d7093a14b4012831d0dfa1cf4333866f0cda1a2436986630ca2) (q (ReplayFast.packedGroup 6 0x8f281ac9cb04793b7e76f8298808f011c1a25033837a0c52340c4f1045e1a04439503189e21454340822e90e717ec4394fad89ee3bbc7d6822e9f6713bc2fd84850a2e1c8c39486e31f6540be7a480d8a05b081c09c4f2983b2110421d8f289f671b3c7d9502b890a15d2812c4ef1e6d408627781028f231e44011501b886a10f426f50198692011c7044b0d92362c344974ff58952137a7f1c5e10baa149a440c5fb11013efe2ff81178382045a7d6c6cf0d093ad624684911c85040e3018eb5062103f6081800301f93e767ce81de947b18042fb8a3c95b3115c56c4ac580522b1211cc4b1047120762fe881c9287164c4a147e3836e1f8a7cdc5fb204909462af825084f70a8413d4ec189ee3b02768c55f1da12e462b28fac86db16641b64a3b86fe2e42047c063011d1b0620786c0916728ec7db489d929e2274459408d82da0404004808c9b3f37046cf834f18211d360e68e4c883718043a6841a883b180420e4e8b9d1615da585c60303722c2c395423988ea08e279bce8b1d3d04ce0dc81329d173a2c7da4837906e256256fc06503aa2b7a790c16b0e0d3b162288de297db14b42978bec9d2f14bc2a14e618a5a150a27fc4ff1c76409a727c03908aa1d4231bc63703bd383e22a81e295f700ec01c8d1e946f28dc4a648a395f6228a536ca57109528ee3008586946f22c41728940940f06cc3ee494994ae3c8442d494385e20b7a46fc3b707b9228e810901a913b0b944a145738bfe15cc18b4837906e22f2441c015003e02a2440cfb7090a161a439c4850a2d1dbe0e081b90edd01260248b1a90df3cdc426481388ae05b456c47cb9bfa199c0f2478188a2383a2e9c78107e61f2a2bbc603062d0e2614f82a310e5084620d8e610a25045e74b8e348093090c11f84a70aee204c10881c9009211ac28480c51c9a0e241cd85d307b60f241a481170271174e1e990188093179c253881309b615dc11f82110ba6072402445ed83b20822108c5e10bb23ec440984db0aee129c2f385d3048608442f6847f097213a4437902111063b14440488388fe12e42748fbf12b121be76489568bdb204c2bb823f0486082425384750bda1424060804d070a0e6a409c577048608fc25384e108b221bc0e4881290df15dc437887585ea09b2437c4a7048613847898211176612e4274895b12ae408443a45778422090c15982a7056215dc41f8ec9063e12e4274886f110628ec46f8a370c0206bc743486f853612e4274886f113a28d44f8850f142122760dd88758bfa3f3c37c87250a2a2562437c88110f2143c43746598dc61962424c09d0305084610885778bc217647d8421184220f4c253823f0486212410882b1039215dc2358509018a393c1c4839b1f2604e22bbc2110562072411f88490bce129c26d85d3009304e402482088423212418f82108a2317642f3858084232ecc57d884909b608fc12184a7097217842ec84e90bce21d42e9821108fe11ac80c8509018a16fc1718511132239dc74986a7117a0fcc1de88a317623fd45368a07113a0a742bb48a380361f2c1a4836907351446301851110ef3a2c74f483785ca251a108c5e7047e090c43a821117662bec25c85e10bb216fc2c082e312921aac37d883690eb08445d98afb047e090c14d82b310ee1aac37d8feb05c612e441bcfe3135e29ec76589048ba7186c7f68fdb200d15c62ff85690a9e228c2b8421184220c7c42442118bfe2ecc57d8243097213a42f385d3062e0c5414d82a310ea20dc108883c8ba715a45d9884909b6129c2f38f9b0ba60f727edc095013637e230dc2a71fda186a2e9c2a71fda048c7d68fdb0ba521d6151829f10e93e6e35586fb048617fc5d98afb08463e6a803c1930346038a7cdc6a70e763e6a409c209102604e27f1c6050845252657d887705363f8c10889491d263a7c53d4fe394ae216a7dac6030a2921de18b8603132d2126121883f894e1174270483d85ca212241bc837107a3ed441f487590e221d47da88769f3717fc49b89651fc626425d9c5d91d112bee81081b9036620f21f1c58502860fe41f147418bfa2ecc57d45738e8215ca40ec5ff20551f8e0dc81af0fc51b5e2fe854d0dad204e08c80489023093480382dc8fbb153c14f8f9a8fab1f743ea82a3054220423eec81d0fba0a7440940f38a5e03ca815c5f51471388e1ff8e22862717fc189502987e6286a813c0c5073540962fe85ff14693e6e2ff8f9aa04703040274049809217b2810c1c1036a06ec41a501f88e60d0a80ec0c1023e013a526c01b002e003c0fc8df9009d222644482a3149927e6086810b13f1406e43f81af11b92196151886480bf115402f501988b23fa2806c40107f2296a2f6c5ef0bc217b42ec900ca02f01cc03881aaa02b00cc0505013808e0d1a7d9c54d065e3ecc1d750118962086a807c07b035540367368200a0170ac4737500984be0a62108c24d0422401e0cd8294a00b003c00b80a8a00717d41fd841ea003136458d4fff820a0a627fec3fb07e227627fdc79108913b461548ed09ff310fc221850886b7248c1ad89269fef22a4172891a9f533ea43134ff586d20f9a7f9c4a709bd3fc60a782ef049a0b727f7c31f1fcd3fb60ec81dd05253fae2f085d90b7d3fa6235849a9fcf129c2704b2f8a062cba7f2c8bd05d62662128c2a703ea09427f1c4851fb1) (ReplayFast.packedGroup 6 0x7740ed855105d60b640a787728ebb0ac4132467b83ba076415790c08ceb1dbc3db81bb0ed915463b4878e8a63151c7ff4467838605fa15fc54d0e0109d63c18275047e1d7a13ac2750f1d0af62778601037e3a1a13ac5510f9a1e0c15e80b104e90af63e3879484eb1e0c2a887b90f8613bc3028301037e10240ee81d903b61d743c386751a2634c466682bd057e09d40c78efb0e0a1b04394802f08ce14c479e90ee84eb07740ec810504ea1e2c15382908ceb1ee43c185510f860b9c3d0876709de0b8c0ee81d903b60aec68a8cd50cea1cdc1c986d10c8e3fac780823d010637ba33ac67b0cf219d433380f103c2114472247cd837e3a623dcc7830f7215423e1c2410f391ee60df8e9905c61f0c3c645518aa21e6a13bc2c504ea09dc38247b3a0a60bda3d4c60920f9174e2e987cc8ed30b9c3c645518f0615440618bb3206d1d9e17187c30ecb1e3c3b0c77305ca1e32365c1bd0aed15463c190f903ba1b2c30790f30aa20f2c1e78f2904d60ada2a8c6cb03b607643c185d9047a06740ca80ad21e6183c2f990f90f8e3b7c17183cb07723ca414d817d01061ea43b387610ed21d942a887b1890a41023d4ceb90f661ec43dc87af21261ea276fc1dd0d9617540ed81d90f06176411e819d05c2182c17d46cb8f063d641e586ca8f8707740ed82d905b606742f090368d9743e421d84410d960f3424d46cb8f8e43e40ee81d903b610940d681910326065481b8edf09d21784104829b1cce005400f80a1088a0ee41f58379071a12e436587671d161d82365c7c301621b2a3e1c7c31d161ec287cc1d903b613f430890f7847a43d60ca8424a1e707740ec81db0bae176414c81a3047940960de9024a1e316441f34ffb85ce40ca7acc43b002a0f2c19547c7819e141c81b47b38f8e3d643d946cb8f2e111c21d844508821e543c586cb1ff54316205814303624312877c4ef1f6943b676b8244a1d7090c27050e989de070479b50e787fa39da872c1dd04d1436e0ad90daa1c707740ed82f117f53bfe280823c8dbf071c0be4395865e1b1c36f83950b9e3bfa79dc25305c12fce043809902992fb63488a4f9e7609ea16ec2dd05b212d45484a49838213bc27a48e5949e23941fc8a488a672fb45f98533183d43866e285331aad437e6288d8702da327286ec1b5036606c440c50db83ba076c2ce82e0a1b31f4418744f58c0613d2585cb0b218d435e30684970b01435630385808d2f1a5c33450d38c1a0912868c1f504112c8618081431641433e2c982f10de143362ad82969bcb177c2df473f8bf61cfa1d1c1b90aed0cce19983a31bc9400e0dd90028e7f121439f4b1785d62c5a865c5f91e9143261978ec0a18f180c28b4b458df62d12851c02f214543160448efaa18706842f850c18ab60a4a772c1d1005e019c7724ab195621cd279ec1d108aa127c79e81e2a17f00ac38ec4550e39425e12682930522177c84b50bd87c23e2a85dc3ef0d9142e60df80d8a16f13bc42050b5837e036c859c6430df24112858c19b032605fa857c4fb07314236126908c9e4f3c9c7194fab9f5609b2856c1c31e6142ae2db867e9f9f129c25485f090d726dc435829d139105860b080e902012c4e15d8b1304251b360df8fce875b153408684ef01620e4c36683ac9f9315947e450a988f6080c70b82009f9b3f343f950a780fe12dc10d50a5887e10e424d50a38a5a3d92850c3831aa140ae2a6902a868313ec1a0839e9de71054779509f9dd609827bdc52d01da3dea84ec2cd04c12d4622b81e2873b073403b839d0bde140c5a8509b838a05fa820c5fb0d4e1aa439d8725208215d284cc305021618f284bc19b05b92c5e2fc814307f22c5a807c21700f2403a2c3c4f10c02161c8224f0b83723c2a84ac4ab06ed424e27786caa123123c249844894db111421d84e4929325245364f359e6a265a847c43d086e126a81bc1db206d42362ad8294849f093c14844c788aa131c7424b37966e19ba845c46509111f6e0dc81bd0fb541462fe90509eaf13dc7ab44cb8942132a844c63b1ef1421e0ea80650c292a8e22b8aa31cc1421622c852109bd420e29683a69f0f11747c34ee988a20ce47748b289c6f411471b8576a10305440e3817ea0ff0c3428285f0a0fb1364293415988de0d0a0aac15902a941e683c839e82ab0554011507b838a393239fc2a10e7d0cee19d8503073d41e60d183b6a0ef147c7f445958b2a1664224507589f63822839c0c5073d41c67f4849b20df11bc1cf455d88da1574224506d8a3a17c236dc6db0e6541ae27d90698c1a149a1cbc3972025419e03b80a4a0cb01c403b8e08a0c70e2c05350618c221d5a0a2c67900da084c0a28614a0bf127c1b34f059f6e3c141d744c58b5e114c2624fad81763eb27d4c0e901ce03ac7d4505d8616156c2f84b4180fe2d0282ac04d20a9416e17a85c2a0b315642c050578c2213ec2128195073d37a66f48200a0ab11ec1a34f1b85a63c6a7b2c4571ec9414e2c982e09c6302ec71841178c0a045a828c6ab209f1bec7a0504d88b2126a825c5570aaa1122824c31703161a9c32a8f1ca08f12b458e4f49837a3d2406d5035848a033c28390350b893c760db8f1c9cc7398c2bb50458c023d02821c6070b7541062e785169c6b0a8c71a503f838a05f281ec343203e40ee23b85f0a0732ffc24d503783b2)))) (q (q (ReplayFast.packedGroup 6 0x279200dc75f0f0e04ec1b482f50ee604ec1b490e305ea1e3c3238275015e0b8c223843b088a11043c6814100361a1434e86ab20660c3c2e385cb0bfe0b1c1178fdf04e219ec3c5401ba1c61e340a0813b05ea191c00f8015014209d40828221048a1bec223843b088a110400d8f431fb9006e30484fb0cae008400d801f002a035c04487930f523d2c24b84990ed61e7c3c882bf05463c7206bc6450cb609d4057813b05c60c1c0b980d715a2063c212812903961daa323c1bd03621dda1b4c7a10ebe191c2d0810502761dfc376870106d20bec86d876c86d304ec1718447087611142208369037a17e418a86ab209e3f721b4c7b707e21ed41b4875782a20fa2380c77f0dda04ec171844708761114220878f1cee3f72376c1050036110482b83cb1ca5191e2d081050f26191c3bf8a6d08760054308875709320caa323c78f02760b8c3cd83fb1ced18ce3198f788a8f180428b440f899637fc7c5427989e22102082c1050f3604ec1718e9b0f1d04ae1718e9a820b1dfc52e810502760b8c13a830703ba007c0ed80150142151c3af87730f2a02bc0d8840f04f23c247a5878f071a06443b5835920a63bbc3c686d102821ab4323863d061e04ac3764279803e111413c4547803e111426c827986ea09d4183875f0ee61e4c05790f10f320afc86241058ebe2974558813b05f6436c13a80af060e10ec22287990ee61e843ca878f081616140a181b11c5a13dc2fc8b210d460414380854704f2186c3c54ab185fa04ea52ec275044243b2025c04b175d28f606680229387024c04c811488cf054423349b188ae2ac437248db80ee00cc1c380a508ba12ac87540018002001c07f48d994ba0cda469c0ed074d230e02780228fb726744de89c113623d5c4e147cd9186234c46c8f5711b50616224818509351f060e88f9c8eb306dc02b875910e511ce239903a8f7f381c07847af8b5a10a238dc4a50e3614ea3bcc7790f7e1ebc58b87c08f93147429187c7833e430a160c1b505811f0e0de83168f7317e47fd47ad89e2431a3d5c04d21511e762fd902a8f2f16442dd4783838238da3bece2b02751dbe0a98f3a8ecf0aac8464341819a0d023b2c0f721391d860178b508ebb1144213460583821f6a127c11b049d15461c28f868a63181451e44ff80ea3c6a065c22104ea032a266c3051ee10236016808c858317dc71142bb89fe41ca133c3051d2905262ff8fd88277099c0a4813b0aa2090c767879b0ebe06fc74c878e84cf111421d877f0276099c04e84e10b861542133c183027505260a4813b1092111421d84cd0a1613840ee81db0aa22fec3c6814901a204ec13a830703b23b3c3cd84090c02099c16082bb1a2a355466a822308aa2fac01c8059037637d421187970dfe3f2484c878a84cf076c6668787088a10ec266850b09c234fc22a81d91a2604ec2a88ecf0f3609d4278814901a2111c2208bdd0072016451f81bb1102099c7ef44cd82920b16121879c83d703147044149858a1d7c3c784cd081605240de8275015e0c1c0ee81d90f0e07ac133876b0f3e17fc15183170d56063c085810d0f163f243cb44cd8aa21dfc3048e790f31099e0ee82b304cd10367b0827397da1bda0f5c1dd0eb904ee3b9813b0ebe07ac7648550827707740ed855117f61e3409d878f04e607ac0a1840b04ea06c40578307057e18940c785310d461a1434e878b20660c3c71985cb04e21d1215fc1dd03b210343c58fc90ec104ee0f5813b058a0afc3c5840d82161332162c55103ba076c5fd878c857f1e3c0a0813b057e09d413981b1015e03440f58551060e077400f81d9002a02843c58799058a13643c98089188e310456482710ecd04ee3c78273036207ac0ee81d91f9204ec3b08531081a1e5a3b0c797021a13361e7876a827715440ee81db17f604ec0a084cd0f5914c613a80af060e07740ec86250d4640cc18785ff053643043cf42c58c1638f215fc27501a21df2139c27305ca1e3a139c1dd03b615445fd87610f5507ae0f581dd03b615445fd876483d71e6c3b981b503ba076c2a88bfb0f1a05043b781eb03ba076c2a88bfb0f1a334c162827503b23314111822504e61e2c3c7840904ea0c1c0ee81d90c0a3a4c35586a3031e14c4380427384ea088c1128409060e1ee20f5c79b0ee606d40ee81db0aa22fec3c681410ede0afc0f581d91a3107ae068840903ba076c2a88bfb0f1a09d4183822504461e0c3c581eb0f1e181474982770d56063c08582731a8a081c5f38d4908a201623c1c275044607740ec8fc90f2e102413a8307088e10ec22284410f1e3a4c355818f020a043414882ad1fc10afe3cd8773036a07740ed855117f61e340a0876f04ea083400f80150ebe02843bf850b0f060afc62380890f2613642638d4a857f09d4112875f015e102418382c5057e1e2c3dcc2770c0a1e3a15fc40904ea0c1c0ee81d91f921e5c3c786051d2619ec35182bf0f3d1e0e2858015003e02843af87730aa2076462080890f2613642638d1c8edf07740ed855117f61dbc3c7477f84ea1df611082448edf1d8469a476d8ede0ffc3b6476f8efa0fc43bf476d87f21f223b4cbed0d4d1d9e58f830e84f31a8c72486ab060e02bc0de874504f2063a2a8c7a10aa21e3c2fc876705360c443538787054e0ac4159878b0ed62fb43cf47678f0e077413245518f1e) (q (ReplayFast.packedGroup 6 0xb84234856695570b440d5459f8b6e16e4197457f8af615fc197430d8a6e167a061c30d022a030a553cb9107b92a3e5478c508c47188c0804aa19c821392537cbf914de3622547cd871b06327405b8d84951b412c2c04a6f869e35fa536cfc51891296e2df85df08fa390a16eca5b0bbe435210bc07505ba085a52fca1b09bd0a2e0f4803508d20a2c342844894bb07a401a81ab1bf2162a52dc6070b79294e1de833094a306740ca817e9477177c2ea85809437412c2084a0d80660e2c0524a0380522a0a13fc27f1f2d1af601c84650d7927967fc8bb0939b176c0524979882608024b8c0e101be06aa480c19d034603e2429ce430b75211e4238843109a21447ab885291f3246448e829f125922464488f5491eb0bf47d3826891db238c33748e98b2a0f9a471c02d0ca218e4754489f81ea049241dd0cd052e11b424d48298b6616c46e847af9c4e1eba411c5ad15451fd62568fd08f6f14b47b147b5805e2cdc74247a188d209723cfc2e711591afe25983788ccb00b451d40b781da05b401680b70c920402219c52d15390d56229849f06360f84296866508661afc30e83548f3733dc0b68c368f330ffc1f888e28f2b055c0a9802280fb01f41bb4793853a0a8c50144f989f240123c8cf4d01c51e3e0ca8ec68f1b0c2c08c81aa8f17386416d475f838a105a061c1c9018606aa065c0cb04791d0e11890a68e3700b40b68e148e0301ec0d546db92ce257c260896a811b11643a18ff4809702340254473811a11ca0c2c08d03090b1e04682c68d0b02347e74661811a42b2264c08d0991195e046900e8c9b023484f45f1811a41fa2f4c08d16b1178e04690388bb7023480b45c7811a40f22c5c08d1bd1154e046905c89f302345c744d7811a2ffa0ebc08d03ad11a60468eea882f02347984415811a3bb2209c08d1cd910460468e548697023427c432f811a17c20d5c08d035507c6480870083df0a8c08b41a188d2198a0ccc6690e1a2a7a046cb77011a049c0d040ab938a271c1f889cc811b023459d819915d202ac18f8b7b161211443ae8f6b0cde19b407686510e3e03f40b68b8503e215bc53b85450b5a2e320d3c1e9041106860cc808d0156176c20884150bd2160418f83dc8333023405581a703320684209813916e207bc1c5838502fa2ba4557858b16be2b4c1f084d683df02340f7832f082e2aea197cb71011a07bc2a9834b065e171c2c58ae88b8f2dc4296841101560c7c20a8199034e023409c83dd0ad22aac3308a0d15421c6c547458b811a04bc59d4553968e154c57c441795ee04bc5a141ef8bb6178c2dd81ef06972e142d68b7e83df02ac0d081990822069c0468139082607bc0be838716e22a9c44f432f8bb6178c25c85bb01560c7c1a584150826105c1f08a67149629bc1978b5b15c214b454e86db0e9d02de35886d3016d154e0978abe811b080c04644d782da20ea203c3d3056d0f960178f648723249c49483f1125d0d5682f800921050d2e20a841706aa0562133c4571d2d07ce0158aa2811b081c055837b0bc6176c5bd8b190b8e02345848ae90062099c2dd8387170a0d2c54185b103e62e321a5c0ab063e00c41bd81e30cce19b433586d30e3e1c641a58391086214b45c685ad0a8a130c24289d71692098c59643918e9e2da454e8b8c869700c40f1866d0e3e104420a8ac70a5e049c345854084cf2c64046838b015507ce0f0866d0cd61c7c38c854308623962046cb7b0b8e2c245c2829b011a2ba40f8c0ab063e00c41f281e31ed619b4093871f082210545468ad4811b2dec1a580ab06f6104420a81990342101c574816d005e05f454a81e3000e03ac07486670cde19b46fe86510c721c7c0f881f301fa023418380af036e099c7d488f90b161512055c391082225cc2a986850aa6104c1c880ab0c9a1d7c26b85e30bb616fc171878b0cae3bf23c5d02911ad193632688388caf0a6c3af85db0bc616ec26a84cf07220a7415181a70bd2435c30d8a028aa70e44209878b0aa6195a3c5c39112411dee12187f48eef20a41f888228aa7178c2ed8fb0815702ac2a98199034205fc1718e7105623bf41c889be8ed7286c1f88a228aa70a6c73840ab8156135c1c885e3034e176c2f4875f0ef60f5447985530536235c14f868511aa3b4414b85bb03f639fa2a9c0ab0722235c3af85e30bb63bf417185be81570e4420980aa89af0e440cc81a109ae05f43bb876b11e2178c3af85db0aa613bc2df82e30b7612e41c8878b1e6e235a3c5c3910382235a3bfc3d511e51dae26b876b15d11dde57481a10332135c0be8391082223bc3b5c16d15a51d7e1c8841108261c045318a5b07f223ba380c6ed11ea0fc447646ed87e60ffc52f469d81ae2772342c3910822104c33e465792e20fc44bc44d79f0a104c20b8e4b09ad191e221843909c1135e5748b7b09ae2aba2a9c3910822104c20b8a5114a60fcc47443918aa60e445af455387220dfc2a98357155e2ba45bd839109af2d7c5c28b7107c203b484186dd0ce20ce458443918722135a2a9c55314ee2b4a2e5c00f15b5171e22784511629154e5bf837d16bd135e20984171c962dfc1c18ad2888f0fec36144418bee3b321b4c5531f8d0b1e291906c857f134426b844884e3134c26d904a82e714bc22985af0942150c39686790d122c4a082c12f1ef5035e7fe89db07ea) (ReplayFast.packedGroup 6 0x38a2738ce9b1ce13a760cb8f769c27029c569c0a5002e2b4a6bec057037e384c7af4d7b90660a744554a1194221f4a4cac95d022e26526bccd7b1afa16c46bc4a1390ae255c14e89369423284c3f849bd9efe213238ec4a10e3921964de886512591efe3df8746911322245084e698fe2045c3fe47c38f863a747344fa98fe2200415187d29f4f06540be4f8b9d363e2a7cec59305ed3a3e4a8890f1d1e25527c5c8af01121fc27c0c47d16293cbe121801b162a177c7974a7387f229ca71ece3d04d91c4638884888f5f11543d781e282b340640ac4d698b5e1c1a5edcf8103c51a5e1c08d68854b0a9434b81e2868741541a1433d867a013a10ac215047911de6b98d331cae312214bc55f052d0d0e5c8834317b611dc14b4f87969a3f9c11e4f7b8a0e033c11e4ee79dce11227b8c32f08e6159a7b3c55f0525151607a82608a7f01d4054442b8a8a10ac29f464b8c9603f27b1c32500453d6603a823320213d1659781ea81ef03dc16f4f4381ea097a53dc577062e3e6c53d4f3d822e256275dc4431d7539f673e85be88bf1144232845e9e7722ec0a089449e6333bc1c08cfa988f311c66a4f2988ae378a166c281059a06aa12bc15304ad3bce0ee814c946305e40bb81aa81eb03d451845b38b66342a257c59309ad0dc625783709a3b275408b89bc95a303dc07a8d1d04b512be2578ad09ddb0fac1bb4eeb8822167c09d4ee58616156c3424a8d8c0e2a3270cce1912992cde1858b369dbf361c631816b19652dfe1368b7f04d13b4628c82fa9d9b17840248a7c9d8f25dc427894f03de25ca761c5e70bc214e45974ebb8872137a75ccb2f073d3aa62af89c49d3301242cf48fd883223f2590c1b31641381e2558e068187024c06149e58a36279274bc45509951bb61fe86ec8beb17ec2fa42bf857e090c00d4e9589aa133c121801b0891104e0f484129d230c6c7724b2188162c820a2c1d502893a1e1828fa885d70bac4ad49a984d21d9413649a5934a1b5c4d44295852a3fb46fc4bdd97ba076414849c59fda3b0a4ddc99d137627144e390bb138139fe4e38e7190d20a744da4a3181ee06aa503c9c7136a24b450388ce94533e5c1db4a19888612d4445832e93eb26a44f7c9f514623d5c51449a393de268c50c8a0f1eae285a736c969129a0a7c4994e599faa24b272ac4d50c1239fc7218ef29ca7215c4c982a312ad392e609812f196521e630481e9006a076443c4b1396260cba715c92f1c562472160c2e9058137d66fa89289c8b22c44b589651f822532720c965022e253271ec26905e2098271bc0930132008a559c929125a2acc4224e3392ba0fec4a74e239c46212a3afc2fd0ebe0be24a5c3ff13350bae45f82eb13350b96172894a9c570bac4544e27822e264a2e0c6090f5213642f085c09c47217417588329c3325ac17588b09c0f11741c284e5065616440089094862317fc1884dff92e63a6c4a74df5923a24bc7e088a88f671ecc17e4def8abe11f2669c14d19a537a64a68e9b12c9104e01a84129b0724a408b891c869710f422185670695260e49b89831eae25f26b8c17712e12c5e4b5894d11622c5c4b14b1186363cf2170c08705c20e32525c03316b50b8685382e091cf0e1458848e5869e2f2a3ccc8e50f32239c1f98a4a81c70734071468b87521a2a0aac15507d12fce09d8bf302fd355626a84cf0a4614845464d4b861637e401181ab01ee0a626a4c09d1a8b021c81f4d3f84ba386a515c24d145534d61fb83f3148934c674483dc8ac3158423e4d1d861206aa68ac5dd0bde149a339c4650ce62caa51fc451147d2d5e2eb8b569a270a040924cd38f2a0bea662c38d06550416014810498a30e1c5fb4c478a5e33f21b9c343068a10d41b94c41948a39dc507488b88da159a43cc1fb13d91d6e3ad888b10e20a7c43c49fb88d209aa4f6c4cf09aa390c59b47938b6e12a4272475b93da0a7415189fa8dab07a401a8201215625e21c4c75b0daa0e2443d46d58f261b525ffc4ab1c112f9e0d18e0897bb157c14a4bb38abe3aea5d7c2cb04b6110c58e4b778abe0a6253ec2fd16ee0bea4f1c45916d1277e22c84e0936f17ec2ba45f58bfa17d453e49a1934226dc4ef8f5713c52ba6170859715d12e3e05d86c0971b1164826901b0b7216dc2f14b85825e32da5bfc24d05f52dee13180f891fb24241ff83f111f9166e2cb859b21212c56184832f0d1b0d2c58a40f381e61a347b34aab9556195a5bbc26305c12dc664d8d6d189235a405b8d6e96d31a1426f4b5f8b3a3a42569c17915a52d6e2ed80a896b3136c269855e96a30a0412e4ab1802e2ac22c5c4350b152d260258348968f104c2c54b4387760492203c3d1080d2cee267860909aa16dc59bc55f065d0aae15585808187088413a81770132030a596c55b0556435251cc6070aa528ae1548eba944728e45118a2b1e8a28ca58fc2b10f1d2c662548b158b2e1122589cef30ac2112240fc3ff1191205e40f88171c4a2062584c45d169d2be6508805710fd2bde0dd87d684af095c1708ae98b3611223c9c793054227ba570c56f1b4a0d3c60c456397ea35c41a78d648abf158c2af844895b705541f649ab806626aa56ac3bb0acd2b4e56e80a5024a176a568c4b3065d183e30784249593159c1974abf895a112255dc31f09c52ac600e8124876b0ed41ee4aaf865e))) (q (ReplayFast.packedGroup 6 0x1e8c20087cc8f47277440f89da8f1b1e8c77e87a48cc3045c45741c991f207222c5cc4111c234d45214547866208f47bd901e855308fc85341c9923e406483f8547022e25440dacf5712a50456491892512323d5c48640c3822a06d4049809d0132030c0e483d315fa382a08ac3d3036a00cc0e480c3027204640d2819b047e0aa408a809517ee382c2c582088553076c0ee813b21ca1eca0dac1c90186401c09c40f986620822061c1b50392260c04e80c303ba270c1e98e0b0872037c33080f902fe067c0a58f430552098207cc26302ee1e3412d40c3836a260c04e81c907a60f3c09a8a771c1610dc21c843b018605fc233826b0b86053c12b8b1d02e5030e04c81c902ee030c07c8a911e9a28c43c685dd0bca16ec1588d3e930735140da497391a234342298d0e91a31144227844d1a211f3646883fd13d51666802815487ef262c1fb8972855b3d3c4e5821d0b320f9a0dac3d305620f541e783bf05360ab411f87cd14ee380c0da85c31be917ce64e8bf91b1a33846c28d871b1600a441141b581be090c17182fd05ee2c6c73a83090b26382419785f3036a34723e6c1c91c9a1f3476f87db022e233a3e6c2e3048626822a3c98320fd06d62a38efd036a1f3424289f48f9b289c4d389f31eae28ba2a3c92d155e27a20dac1170f9a06d42a389ef134926d622e89b497e724ac454891f123a243449684f1090a06cc27a4af788ba2d32564c95b117e25dc873899289db26d42764ac783c6383c7944abf82da10124d0c92d0fb6347408b89a1155f12145034a6385fa0bdc2c99042940b25bc4bb895f12ea3ecc4b649559b8e33dc63187811a7523ee6718d47193e2b1c6c844ed9fe6406c276460592be258c1fa896a8aeb181447d454788461b5c37b86f90e761c9476a8575140a173c2a3487f8c0a21fc0db881890ff181447d887e883f107c35786f30dd225544ae8ea7115d28ce77e8e3293cf319c65b816b1b1505ce6c38dcb1b9235440b98d3a93c313542678def09f126d651086471fce159c2cf490b919a386a483c1ad02fa228a3b5c9b51d7a278234ec76b07f61a7247dc1bf15ed140e00d80230a0602823d0cd4b0f4119f633e8928906b1a147f04831923a1b0c494482f89523dc434247d18fa220d212bc2571ff520b62098200904b0d4c1cd469d8ed60fbc51942578d3a035c1f789e683e3095c0f888ef120e0fd447d47778eee20b441888248eef20bc3bb483187ea20c2200c3fb0802233a417c3fb07de20ba480c23d1202032a376c451152917d6317800700b9172e6d08c1319ee3ba46e34503829a03e2042c08500a21f0227cc30b121512c627c85ca86ab0df41aa42578dda298a010c02104ad0cfe281833e842b10642fa40c7818e085211dc4b1047529760ed8abe8f4f006c12187a6858b0b1400d4333863a0cca13bc30304ed28661848aae91b30c6446c49ed89622862485c60913d924160e28bf28557156c15548ff83b22972145c1dd051513b675d8ff50c262b22275c4eb09da198a12ec25d120a242c1f888fe92870c7c4a14f3d9e7a264283fc90f022e24523e5cb3500561f2a82ecee303463cb280bc1f5019529e649788a907fe24a2539c2031ef6091212eca7307fe0fcc53c40f784ba03dc12d4edfa02e3b7a1fbc3f7117540a6425811710ad40664988117126d3c8656e80a71dee09824a1d07f040e417483f845d09c212ac5a68fe704d60a9c27185a10c8e0914101823d033a031c4a18a0d04c2379c072902920322a3c0b78f20a0ff09b482ec3d320b941f6104906d83ea09127fbcff7123941761e58a1e847708ec740505781960912827cc9b1aea335c56c8d6c943f24b450ec845125207bc48e4a17942e28724e4c1f51721267650f899d1392271a7fcc5d71ff1410667b8dcb18c6428c6df4fd7837e3f5a58ccb1905bd186e2af861aa01b03d412c4a63a01a298a81ecba3007e30421ccc3990736176487a41a9835217bc704503b869e3682466c30b05061a1233ec67d07de0ff446650399c120e6c2818348814729440514a3d947a2cbc70450378dd605f2819c16d1fa53c8681481010c9e19b40ef8f2119fa40ae2278cf8a05332e463f8aa319613c8679081e1186e00b463f4f2183be338461b8c7f19ea3c8467e438f9b9636fc6a88dc718260e3c67b50199b9636fc5518cf6a02f05c486f4ed385060b3c1974d4b8612096253ac451085d29365268d4a94c7298c1fb8a7482e305bc0b88c2a8c97192c02e4a7394e629fa28ac5fb0a290c4e3e88312939309e44e449bb937626fa4dbced3136d1da63b48316950316c455145f58bea17dc3008a80a02340441974a3d819228f2022c045073d379607a864c943f045c4f48a1f133d15862eb8de4867f0cfc2b0501188261422807ce430b7d3ffe6fc82989ffb05ac63843c387ae0f0c1a24a1f89e23a2a50bca1f216e285a7fdc0d713d53fe62ef85e70bd62c4a03ec4ab00f92b46568825c9fc311cc22442db849a28ac2ef82da9c7f12cc71f4f8b9f163f82388c03908ca1c427f0c7fd011222ea7efce430b793f760a488aa9fb3045473547019ce605f203cc0790e011e3e3c7823c9dcf10547734a9b953619aa7e8c09f012e04527e7cb5f214e14627e6cfcd12bd3f1e2b7844f02093dc61d88f709f8b25344a082e712d53ec602b8bf49eff06f43ee4f779d6a) (q (ReplayFast.packedGroup 6 0x73654884370095040e17c82e3048602743c585d51cce040a04dc0df0ebe0b8c04980990536030c15b8df90efa1754733878c80970f4470540438086012c04d82af039a030c070803301522d6c1de8ab08137012c02180490406038404d81cd8716170a04dc09b01860adc1408a4a82a719f4418409b81860adc09d809b1fb6158414c409b81860adc7e480c301a200cc054807513e63b241ee835313d1012e0218049009608fc17b859305363b2482184b90186228c121899c8097010c02480c30406037c07082f7056e0b3406182b71f923b241ee831f05ee00cc79c80a900ea414a021c0490096010c121809b055e037c0708ad11d7638ac2f9409b82a6026c04a80490086077414d80c3056e37b4141823f01be038452683530835054e0248153079a1f320a9c0490096010c0618ded0f9a38ac12184e302a5010e12180430716138a021c0490186012c09d8043055e080c7e481cd1fb60a642eb831f1a6107363e68e2b02a5010e02480c3056e010c3e6404b85fa01260e68ec90092098c025884905c10c4680d886d13c90b8617081cd839a0122170c04b00920acc15383cb04c60a6c17080e30e9a03044fc874d07720d441888e1886a303444f442e184c60a6c1c583b91d1217641c381eb0be60c442de42d5838a0b5212ec3530872382a025c049054e0acc101804b039b098c159840c8097098c0e6825d00960b56043817a8097098c12e81cd03ba037c07a8e3705aa012c0a7826108720f2c70542d583ba073407a8e372162408a12ec26305360b54170874d01c6030412e42e185c20f2c3a6824309c6290c1dc83118186090c711876905d50b8612184e314de0f2c52142d5a00a0734061803316b60ee444f425d879627e20a9c0d113d2338468c8bf91b16393c1a6837300660e74054404984d6054c11f80491d920b8c15982a704ba0c7c491425d85660a9c14d834d0a9d054e15382b3047e01240a98d4504d60bec7e7826b05f6021c803837b05c60a6c061824306520c9c18f8b7b05aa228c17082d31fea0e341ac825d0f322594298841e84bb030c451824301a2255412e88b9126e255c40f87dc85c3021c1218bfd10da0b8216ac087039a3a243c885d503b62ff20a9c2a7056608fc101804904d6037c18883870716027404d809501c2037c13580c3064e0c7c1ee815303b60474555415381860f741d482430c2609ac17d851901c2037c041829b076625c416a8153076a0ec4197853909d20d443cc838e86a30e3c06188a3048609741a88a3d0eda174c44087ce86a30974196824306a223f43648a34876b0bec28c80d113d6409c28787788767030c1ee829b01a2066c08e83b507663b343bc90790a1f3e0c51780c3114609742b8876d090a1f3c3e28a490f79130660c8dcf069e3692188c29b0106027417d83870a323a242ec8e0905c60c7c58b83b90186090c4238311130e25fc48b8f5712750126024835304d6143c024823f05660a9c260874d06e5143e135804907ef00cc7058f39086a3e4c4b84049847e09ac15982a70536143c17a82f1009224d44a290731d920b8c0688a2f07ee0d6406188a31d8e1a8452f907f203240a41fe84f1021626b21fbc0871d9241cc1718e8d07ed251606180e1200a2b2c0198b4316b524d676482e30a9d24265518dc08a1f08fc15982a70536143c13582e304860f2c08146db869e315a287c26b0536143c74485d920e60b8c14d83b90486138c06889ef0db6030c12189350622211a450c1bb0382218a1fbc0c31146090c5648ec71f360fda206c29b054e1032364c0c31146090c08b89091142042c50446a191763a6c4574103a0fe37fc79e84f10205130614d80c30a1e0ada081c99509821b240814351890a21cc350835086e70ee41b9493592b625dc4cb897f1e6a4082206c0c3048640646209029081a24d40dc8956926b31042068bed12ae1a9c53d476992a604cc0dc85ff0ed224d220dc0c3048624b4486891d123e24ac422848509e22c2a08ac115123d0fde1fb8e9b08463c5c74741038836040c4ab46c9820628cc4ab43f7922a25f44c583f70d9225124d6c30712fa3cec5c74909822e29ec5348903135a29c4355814316a915c6061824311fa242451a8a090b5a15c22a7d07f2032297c49184f118821214439854f136d3106713895a93d727ac0d5450f85c6030c763907f2032297c49184f10a1e13044ca82f511462b24242888109ea255a287c50f0206256a188c953062204cc3d8898492a725644a88fb312a52ff681f8a7c97f716b47304bf183a2118c1aa4b9f9a0e0d3c67449d987c20df44ec4b199fca25624fcc3b9068925767c4895c910f07541aa487193f2221c089887095fb2e7c8508bf0955f16e42714a5f8186090c42c8991132e3bc44ac4a438486034436d8e19148633922deca371c32164c30585bc88e711cc1a44a4397fa365c7178d80945f371c6098da11c5e33da513ca91042e110c56846538ca638424f9c9f31c5527d60ec804d004527ce5fd8ff693df368c60b8cfb1c5e37324f5d02319a527a66708d8917f238bc6bf49e582762c624e1c5091dd50b663d982d8934f1164121823f091e279452f49a583d200d434289a18b7216dc2cf82372021260e09d8e430de1248e7368e40903f264424289928f9b38ac4948a791cee24723d2cedf11511e8e7fc83b68803) (ReplayFast.packedGroup 6 0x2a7c5998f6f075a27da287c45d070a138227ec221214d06662288339069e066216ac451069e00ec16a44f5840609a2265c55b21a9131e0b680fc895f383407e442d9d0a131c334842d13fd122e1c38e0a8883113424487171c39107e250849f1a6d106e59986b70671105e3048526881b04ec303848f09263f7a204c02303f209821fbc45517b50f6681b8182873b07dc11e4235848a08d410443938b760e4c2c7858d21210e564dc8244872728ec2dd436386862c921b0c3cd17190d7e0178f8d03cd0cce4b0894d0fe640944b340b59ef218ec265405b908a06ec2fe84190ad21e243c283a90a9a04341ca892b1faa3d845598f050e823a0c36b869b0de6118c227852d069e00ec01480ed0d8e1ba405a86290c921cb402d8e151cc20ffc1998b3311b21ae435a800d0c3a04fc46983631d490cce204878509de3c647ae835912361464493836106be0cca05ac0ed0052118c30b86d309d6198c59988d306be02d41c9439584861fac422839d123901f616c8b5f00f90a362ee85e50b7d043e1468de480bb017441983cf021e22ea15fc7b10d9508a616d9097041607a4114410f915e045c14d84190d420b8c13688a880bb22a408788bb00ba23042fb82bf117a3d7c37f86ad115e0e8c14d810f1176017446085f71ebe1bfc35681270ee622bc35083951af60b8c17388bf0ab622b41e1c8110baa0aaa1dac5f7076a110215fc10f11761984454810f1176017446085f70376108c37f86ad078622fc30682430fbe01744608127115e0afc6bd43c3915e0a8c087811711750176457810f1176017408b43b38a5e03ac311405d824e01743b982a31af622fc1d98a38876b062c6fd43b3915216342c7909116590e56457810f1c6a22ea16ec10d1e390afe02e85530ee61ee445682ab8b360aaa088c5810a4e15542ab82be821f0f2c458810f079a22fa087c3b9116e04cc45740db815e13c43ac4091836e015c2ff82a320923d2202ec0db1162043c45f805d117a090c27d87df116a0444419809100ae06dc3aa86410dc63ee41dc88b68223017445e84fd114e13ec45a82430fbe036c45884e90bce0b7445d83c5116e43242e486d111561a1c3a281e902210b7602e88bd09fa229c27d88b504861f7c08788bf01b622c427485e70bfa3d0432f86f70de61cec72486c70e8a3b040f4834f115e04447ee405d821e22fc06d88b109d221cc39486fb05ba1f7c1ca883300ba3ecc45b83c5208a22ea1cac2dd0fbe043c45f84e901b622c443987290c8a015c0db87590eaa02bc1e142dd821e22fc06d88b1090a13a40618833115e06e415184f4821f043c1e688ba829302c43aa83950c7d043e20c809107aa20ca06dc10f01b60f6445d40db87ee036a06cce8b0d5619143678f3f01b1043e41983cb0121036e45f83db117e20cc1eb80919176036c0a488bd021e02443ef41499176036c45f824309f60f4416e40db876622ea02ec8b50a0e229c057883301b622ec02e83b52171036e28388a709f622f427485e707b20f1445888b710e61214340872303d21cec3ce829b1d6222ac0a488ae80bb20cc45a8507114e02bc27d88bd09d2179c0df888111620f1c45b86cd0b0e1bdc37986f909021b8c72486430e8a036c0f48039004e017408886291156185c19b8ebc87ef0f4c1d98832876b190c37c86cc85bb1f7c45a88b100ae197c30085fd117a0ed445f410f848622f40dd81270c0210642f084e90bce3edc42086f909721c9428b847f076622fc45786a1022e0b8c14d8d7b11520b74408879f118102460dd860109d21dd43b8904510821bcc37c86ff1c921b1c32187250a2e113408788a70a0e22d432f8f19164e3c0402a838100ce2ca431a8090821f11340dd8409060e02bc3a28e5f2172036c01c84650942009c032805709161c2c6fe8615028a3c7c087863c8787229c28388b4876b179c86b829b0cc10ece0f788ae873b414471a438f9c8e010a1bcc92907de249a08ac115065d007e222801f06f10d4614e89b2836b25444a6890f036a24c2045c02f0c6e022a170c4591436413216ac02b1ea10b3622484af163901167cb804504010aee73e826a85330cfc72a403f983600fc5d3428184d627ec1308ee71cca19fa12ec0572051085e30584db201d073639f893c82e72e9c638834f18b5052e45088690372271a08ac4b50435040e2d78aa28087081c02140c18b9e3e8a04dc45b0655024e2788f36809313842558f44808701240218ec900970a6c6c1404380960124021809305aa1f32049c04b0092010c11f83cb05aa38ac14d80e301821d3416a824301a227a41e18bf28097010c0248d4505f9010e02480c30086026c101804b01260adc04e82430b8615847f58a2108ba3baa049c13b01be024c04c809d038a090c6fc8971082e052c2e185610c8e4022025c23f0086026c7678093013201241718d7102060abc04e81150646012a08ac607013a29dc1fb83bd0f2e0aec08a41038536030c15b878d1bf1026e0218049040608fc04d8103055e071406f8173201a2b440a78597144e0b7a0b9c173042e053c7ba4173838a040c3078243013a138c84d815104ae05ca081c13b01be02740498099038a030c15b8df912e2105c0a6901d020609747a1410381863f2414c85d71d12226a04dc23f0086012414d809b055e037c04e81c5039a040c56884390095))))) (q (q (q (ReplayFast.packedGroup 6 0x566237815883b73d2c0ed4231835e06c40d987d683b70f3430580b9079608c4784819509b6054c25681db0466179c7fc855f048a16fc1718f7d02a612e41409047139638242e383330b42367c14c8de71546130214cccf911ca339a140c5bf05e20adc1c7423382a6182c05c83cb046209147be8233065d08c626d84ad03b6177c2f085931c8608644e588a50b8a005c1dc8345046211f205cc3cb1efa0d8478481950c16136c7678f7d095a076c7f582e1087e11bc26b82cd1d7216442c980b9040e09b47fb8a8e82a708fc0a9421b9cfe2104435415384b23b642c990a7095a3df40ed828105b2181c378829904361164264857909ae054c4e1421b9db2164c37884ad0436005c7be82ba85b30a04256821b002e3df416c8357063e2884100804304110b6676484ad0436005c7408f250186076c1ee900705b21164838855d1732237a16ccf7d1db23c94021900701863b241ee8281095a086c00b82bb0ac228a410442bb8b2616e44bc820885033b2414084ad043601ec061829909960aec2b08565017f02fc1ee42bb9db20a64140820903f611742c984ad03b6112412a853885333df402142819efa010c85384ad06ae3b240ed84590abe3b642c9821b002e3a047be80c3050210fc85282551386385c81c428188b2076c5d88a5d147211c4553425d9ff2412c1ee425988ba21b20ebc4a70a11073e22e88e6839300ac0188bb88387097473441a983861c020a9c5c50fea3b0a09bc3e106fa103a091c7270d8902265d186db18c901f626c81cf09aa0cac120851d0026003c03986090a4201f410488790daa060c15d87a480fb13640e784d5065600441208f230a3a004c0078073099e1484121801b0406022403e813709f227840eb8123068904de26c84d506560044791807d0a3a003c2678243003604dc1a2815320960adc1e781c882a7054c2b8859f0305054e2f5819f032e05f42b84137877e0ef415b407d8a3a136426a832b0026004430482810f4201f409b82990bca06a203ecef705b201f478841378536136409b83cd04b216dc2c8818302a50966121801b09aa133c82586f1058e1f2474e413789b21354195801304b2003c2678609056e049c1e782dd026e16fc17b817d033a37c481c42dd8b6e16440c189f30cfa23ea140c4d909aa0cac00984cf0c12090c00d84f9166e075c7038be6811313640e784d5065614740098073099e182412182b1054e0acc15d82e30b6e0bd4044828083531354267860909b2090c00d8ff916260cfc0d48e950be60dda140cec700363e2c1ee8acf1625022626a84d9039e18241958013054e0aec17a85b705c60acc1588203053600441208f230a3a003c03985a10a42090c2858425077206540cb8473073e0a0404485f713464364353865512de187416e88968c3b04cc42745f7904e1f6440a813310410226121805d01121fdc3f687e91eae1fe2044c08918d230dc6158c610a2e2e8a2f7c29b1d9e360a0ebc43f0486006c2af8f4703ae097a14cc24300360a622b8c4d5099e18240eb82f708fa17da0e7c05b07a60d34039860904860d4c1e5857103d200d410182410a3a13d443c826d08d21d9417a85b7039e2d1a2b8c4d50c12168429082430036142c120851d14b60bc476c82819bce082413185710bde0a04296852f1a9d17be6f385ef0c1f30f45518c6a8bdf24246428ccf1a022f446758d070e3603b418e803b15bd15c66f38cfd1b9e079422886690e1a122454f84651a490a0622785430e6a1cbc338870d03c6122454f8465198d016e1e583d107760f4c02d417f83061e92039c52100e617ac2f7803503d229dc0bf835308f905fe039824309b2029c0cf819702fe0bd42f7860906162b743d085e50bd614e474a40738a3a090c26c80a715ba135426786090a42006c53b83d307760f444d58353006601cc03a860f02fe0a042b8460f84861364053801b16762b4a140cecf02f2296c0fd828100b517f60ce8fa68bef090c00d84d90ae117ce2ca87c71c71176e624816d1935175e70b828b172105c617181710a8f060c02e404786623dec02385468bab125c2be848f201e146a2e9c1a70069173e6bc8d631abe16b46b045c99a2a2a9228dc45920360a3424d44ed8bde17642f3851b13c50fbe52a8a6707de29aa1c7c23104110a362be857913c50a1e0248087051a02fe1dd83570b7202fc1e880491c8e0e3c2db820908263514143438f84860c7c4da42878486117418f8af7050e0a2c27a87b2850f11747f740bf871e012602480bf0b92101a024c31f04860a34323845d09c2111402483251e720d5c1e883bb0486191c51082090b72090c0f489a5006a159c1478970817f0d5c1a680bf021f034401a8b0516f228fc55640bf851a3a6418f82f515960bc412186470b7202fc2b280431c7902fe192831f015202fc121845d1e723f9c1e583d109da03844b8810f050e09a2146c28d07960f441dd80c304da016a2a2cd5d1b1215bc6c6428d851a010a204c0f50a8a102414485da8b930c2c021404984860122017c02f0e71143e255850e860b06bc0d9884a86030c1418089308b7b117418f8b4c80b724b4494805b1249165e3ca8e648b0335cc34b8c488507175c14187a0808b0cc479580448ae3153c2df84e48a9f12a4550454d8f560cc2298c16b00b9149e22b8e5a8a2f00a455143ad9652) (q (ReplayFast.packedGroup 6 0x8e62028c831a161c1c67f42179d6a16ea046d0010f5102061938ec900363b3c305850509a60e141c584d9084a06440c98195042e2d64046832107ae20941a9894303b616dc17b80810ede08e4461408d811a247a10bc08d123e182c2828425032a064426c8ecf1d920f5c1ab83c11f3e250c0ed85b705ee0914104839d046e286205ccf9d0b75023605c834d1d920f3428284d90772023410b81db008e091210bc60b084a064c0c88ec900362d6426c838509a60c9c7678399042e16fc59b82f704722ddc12a839484732cdc2798475047226e412a8ae8842f16dc10b408d8c163b2400d8b5909b2134c194832704f63fa42c9808d040e0a4a282c60b0b76164c2e18ecf05ed0a4e7548293003a0a5205cc60b1d9e02e410b82f70b2616ec1c28ec909b209142e28425032a064426983270036076c829839d089214d42c485c904110e76282839c842f3b2400d860b0b86085c2e08feb048a10940ca81db073902e6764801b0c1617442e182171fd6148405c847121ee09122e8c34d1d9e182c17b85930b76172e29083cd082117261e682b6851b0914153905c8367256c42589590e7e24c20d8c05d036606c43f84035806a0a32204c0350811146e01a851a8b3f00d42ea4079806a01e2166c035059911ce01a84728b2f00d44d34589806a26822c1c0351da515fe01a88348aeb00d441744fb806a384a279c0352021135e01a89cc81eb00d407a44cd806a2da2264c03514610dc601a8370898f00d42cf44b1806a27b2245c0351625121e01a8d7088d300d45a44427806a2d6a208c03517190f0e01a8b4686e700d42bf4355806a12c2197c03512e1061601a8184858f00d41634309806a1a1217fc03509910b9601a8656859300d43264295806a17a213dc0350bc5094e01a84d6847700d42344233806a1042112c035065d06ae01a81aa841b216c242885883db030c12240d9837a13bc05880d90d95070e02e82e512b906966b78dcb0b9615bc6e3419f8bbe1a32060c881090a03020c6c01304a60a520acc38720cd051e2eb8f96808700d4021413f8276156c1e1412d89f605648574115836e398c78e40e7806a08ec08a40b38eba19b438f856f0b5a10aa01ac03501ce174a039c067093e3c3a01acb81006a039c5bc4035955a01cc58280b3006a11940d283390cd21c342438e47033d02ce0398b05006a00e40d2829b01662b9419c80590cce37f45958b35015e2a2456780d51d0e2242059c56d00e6070c2428b05005600d40d2829b00ae078c3338dfd1656042c059869b025a04fc1218575103104fe723881a825b3c2c5a540b3806a00ac0f186671bfa2cd459586890ce215b401c8465025a04fc29780eb049602cc1b983170d461a640a38223044a08ca0a3c1e30cce1a2412580eb0cda1c7c13382c9152902ce01a81d30cc618540f684f3041a16240a380b3150a133209fc12d006a00ac0f186671bfa2cac0858b350cda1c7c2b5856d007211940e982ff04f61a4c34786910d061a8c18b8373061206341aa85d1044e3a1c3138615027e2a520c6c03503a60bfc33184f3045a063438185830a850c2601a81d3061208941aa8663041a24fa1b9c7bb04861d8a1aac2ff0a5614b4545870283872c140158035007206940e181e2846700d4544823283871d4433480d10e1a422c0cfc50b154901ce58281a500e629dc01a846503a6067c0e18b93156a2d8c19c831b093e199c331852d170d070e0cf86b300e629dc0e18ab9155216b47c841c3833e01cc53b81c317162bd45b3852d06170ce45668a9c833f01cc2f2819f00ee122c1c384371dd9070e2d6803508ca070c5b0851715c5070e01a81d306aa2db20d2c0e708a22c0a082c1c31c81039e0738e470209065e22b8372820b081c0cb81a502722c1421384c71d0a19bc32884550b2e1724082838316e90416039830b020a238c2b4816d0faa1d6c55a8b87172a015c39e45c9967e1c6c59e410591c605b455a8b87020a2e522cbca9315de2bac65c85ad03e5131e0738ace884f2b0c5be410f825e131a073cb0500e629dc5be8c5116ba127c22a8aad15ca043c5fb837b151215d404181a505fe065c103902d16720a0409784271ed6001c333800901ce03a43588efb01620d92087c07314ee00d40688207160a2ab45be8b3915ca00e4097845500b101ce5828357069a01cc08785c880e7165c1c58073154a012427140738b2e236c1c5803503a60c24185850b048601cc506906315ba27f4030815d04c217745788b65166200c4075831b1d5600e455b45dd869a00d4228908b0e2619c435981e48b2f2b3c72385971549171e03e81ce8b2f142c1a6803509322de42328b0508a21a543a5423184621f8c3e845758bba065c21245718c623db22afc56f1651157609681290e090e061c08e2080d300dc03486148a1336446ef85af1bb91406280816f02da314a280cffd1b2113e6076865289ab045c17644cf82de05ac63a44ad8b6233020d0c3190341129e0e48c7f00522f2a23ec45d0a1e23a221fcc650706371a207c4551f1e1b721b9c0310dfa3dac2fa866e800f3dac003805886c336d41be8dc685c3384436e82dd8ce21bf216cc0c304863cca161c13b0b2d0aee1a983728507179c141428190fe10642ba427782a63aba063c501018d054e12181528383070420c88a301863f5a119c2c304ed) (ReplayFast.packedGroup 6 0xa6c08d82450ac202fa08dc07d0b8502fe8588ee28033006482d8e588133121c08d8e368033006404c808709cd006614d8149078a0bd42dc81531dee090c3238a2103ae179c05f8019023e07e414a8290817f052414d82431442191c1e281d70aca3b3c0a680bf03363bcc148414d838a0764147814d090e06ac78a8f4c83af08fc1e282431fda131c0eb845d165d0f162b08b971209052614d887510c1043608681b700ae052218bc0e700fa105a16dc0e7062d08a646b822905b6045c477431780fa0c8216dc8d705b60f3c41c42db882a0c5c475813307962382114c8d70536105414f82a311aa20e44648229079e23ba114c0c30fca08a44788e9b208a0b8c44e86f3212e0b6c72481f50416397c4624229882a030c3f285ff048223140578f411d361bcc171889d1c9208a218bc41511ae0c5c15183c910710c5e20a831711de3efc46b4317862e090c3f283c711c2105446b83c5012220e218bc8d7082a0f1441c82a30bfe06e418b83c711c21ec447843c7882a0f2c47788d7078e07bc41c441589220a6c20a811711ad124646b877f1072105424888d5053a045a248c8f3082a235c74d82e3113a04fc464448d8536045a20ac8ef079a23ca1e4c3c911e60f1414f88ef11aa23242b28a2b113a3a6a1cec39d2121100e4c88e9b12b1063604f809703190fde49689bb0bfe174a1f5c6ad07d50dbe2a98373105a08221b5c4d5080506360c6802286c7118c601434188ae016210cc4550dfa16b454d413190021fb409887fc823b16b41fb40e781ce081c248849709321484121801b023a0d8c1508f7704310a86121801b1dae091c1ee421996fe067e17e8e2b030b3274096cd871b1a36141a58ce0823b039c12085250a3e081c2488497093214842468243003611fc08e819f1ce60f3c7bb8247025a061410c4247835239ac7e88e0a84330bec0e1826d140e3a6c3ed419f823a0904292851f040e124424b84990a421234121801b07ba3b5c2128f77032204b40c282fb04da21842e7892e830b090c00d819f143104b625888f50892105410c411d877e0ee41218499040e125c4a481851cd1039e292851f040a081c248849709321234121801b01ce382c019838720ca0284474812d20ea42bc76b8fd914a20d0408e8b9107620b8c2818b15048e0a840c2c94912463ec481440e78482149428f8205040e124424c8521091a090c00d836b013600440098f77030a04b483a90af172206740ca83b102fa2c5407382c90bbd061629082430036126410382050a3e1494120836b1eee026c0098491092e123485381851dae060c0d483dd17220dbc3d085dc86df09a417782c8830b090485385210486006c10382050a3e14941b58f77091a124424b85df047611241b785e304da2dfc0c283b9077e07c44a48d6e8bc70bf43d245df84d217743d2436b8922125c290848d0486006c23f838d06d6429c224823b1eee3d9c13485dd030624644968e2b0fd63dfc48e45dd8486006c17c819f1c350d2e018834a87f330642d68c1686971bf433786510cce1b4c5518e1107f238520c2c243003612342488449092e12641a5888b030a0bea2edc05d0bab176c6b745d3822e203c3e1899e8ba341cc185455d844209d44dc42e185c215722e4c2e10e09171e1708ef88b830b84702459d85c242622c8c2e11d0d150e17087028a530b8432e418f85c2063a279c2e10c4911d6170863c87d70b8438443938c0e0e4a1adc35b12410a863f887fd0fde1fec7938e9284ef09dc3238f2084e728ec37841bb94421164826854f05fd054674d869c82631f4c150810b03761fc40a8880304e611d432a83eb026201740b78ef088eb1fc43538e3487d71a443f582f5149d09ce15086af1cf60b8c37b8691149e1faa0a8c2a10fd605443fd83f10d5e39ec171827282a30a847e0805d02a20fac2ce87ef05ce3bc2238c7fd0186215a205c96b1006015c42e4405825e2a5a170cb8315ce102c58382e116dd0f5e0b688ed0df90f062e3850e8093012453b439d896a0bfa1ccc27121a90e56781892a8653030c121886b116639fa190cfe31c510c2e7958244859b06f4817427b89de3ada11cc4551d46078a11bc01b048a26e447b4217846e091205cc0b90b8502061e7808083b70794563408d88ae0eca040c60b084a065410b808d064e3b2400d8ecf0b4202042698385071609140ed839d089214a41228de7047209ec166830b0526183a185ccbb15463212166cd071546374a149c16d00b909ee13d8cb88473379c110841906f60b3411c8cb905260794333866f0cf21bbc55f8dbb0e6e350a149ccf31a0a02dc6854239859a379c20c837b089e150c39687330e6a1ac4377867103ca08e4149879b18fa31ec85e8c82859b379c166844f0a861cb439a86d30ce207946148c3518762a7461c42cd99722eac6378c5f187e0c2c63a427b9b7a31dc6ef80b71bb102063058425032a085c0468081064e3b2400d85c30b76214c178858f0642087427f807f0719085e764801b0c1609ec26c821684f70d5c1e68ec9064e006c305849b214a11bc13d90f51d7109ee193849b08e2182c7f490a5211e3b2400d8ecf04f62a1c166803320ad09ee193849b08e2182c13d85910b263fa4764832913961afc008801d20ad0ca6305832709363b241c681db084a0654190c39d04890a4e67f816d1901))) (q (ReplayFast.packedGroup 6 0x379c190800b006e023c0648a811972133c07681010c9e19b47aa40c986a60c8405a80bd001600dc0478c9d01da0d2c62a8d9902da1bb2047ccfd19c2379c0648c85089e023a064d02b150500de0c1831d08ba0cac0088de7007e00dc61d8ce31906342c6838b5302d603b4296844f0c9208a43698e11074a0f7c1d49095066233c4665806706ba0f2201bcde7065a00dc64e8d951b2203b437e8aa30a5a115c333866d1ed61b4c38f8e11074a29042c28f530ada38043704037806e32e46ef8c7501da29d201bcde7065a115c06480ed006e10bc3278c710cda0ce2064c52d0306379c6168cbf07ca26c42b6856b1936017455185a70b4230b43b086670da619e4576845702d2058c1748b23192e032400480ef169e324c109820f094608842e4827f0446310a064cc2d08ae14b41d383a507be0ea484a8331195a310c01c8e90806f14b418e80ed1c2a2d4c0b080ff0a02059c56b81290672199c3698f651c220e941ef8f53212a1b9c62e803708e902f66df8c6106a602d422e832b00220c8405e837f1b82032467a8dc5182232c46d8845102da0ce42558377152a19bc33683df1e9e03ac32886ef0d3e353c0878d6d028604b42d8836a8287098c17b40c986a602d422e832b002236c425583771c0e2fa205ec3211b82371405e822902da32c205ec353030605742278cf5016a117419580110f262fa484a835f1b6102d60058cfb007b09cc005c03d19fa00f467b83530016382c21a8f93006601ac005803d19ea0d4c705844b011f129c63f8a8319c101ae79c8355065e0d1c05280a70192132201ec3530016382c21a8f93064200f201bc03700d61f02031c7490e6a19c472e86fd177500f601e8cb11b8a2dac6088dbf1b8216b419c80b30cce19bc336866b1ada37f4328871f0d3e1c643a781d904ce10c42a4852b0ada353c031812d02de131417680fd0a1a0fac1d140639b7e304413182031a4e018c5958db104de0df45d78e971a7100f60e48e0b086e112c041832d007a023c65c8dcf183203b47ca8d7503c62a54333816f0da6363405a90e1153a234c6db83df1c7502d6705843904c61bac0318db707d22762031ce0b086a018a047c32d0106382c225803d0392208a031c3970992380a01ec1c91826372c65981e30a2e14b40768a950cce19b42d78f6b035e1b4c38f8e11074a29040a18f530cb205d2005c32109720d4c1968de7032e0f1c18e800b1b8e33dc6098dcb18c632cc5b988d10672074428b852d01da199c54a873d208216a42d186d302be0594094856b074a0ebc1d486e70dc60cc423a85431a52034c031803d011e089c05e400b878a379c20684530a5a16b405f8bcb19f231fc3cd8fc719ae02d410182ad199233bc232800a816b02d466642ad80fe0ab45a040bf8b5a14b44098bb9017e32d2206ccfd1972115481940bf867219b43d7871f017e14ea1e4c1d31e1d0f1e6df819718c232c467a83d71b89065e0cb8dbf070631820cbc3531bce0c741e3819707720cc46318cf703a23a14333866f0ca234a46098cb31c2a00e40768a58878f0e0c1e2cc2b18d20d2c61b419789720d4c190843f11a2379c1e28dcb19ee304c29683e50ad2074418e83530672199c36983c707520cc455184bf0cc60f742328483024e065c64543c7874a03b465943c5897223446f38c2d18ea30ec076852d1ed6103c08fcf65024e047a1e1c04304110ca6617834b18ed0c9e2ec8e0886430d4c22d846f013607e400783bd1ed10a3e6f1834b198509ce6e882719b92370c1a58cb684670854211421b848a081477f41f981ce126a024c2430092138a0eec0e704890566019815883b3114c21585410b5a14b46df41d788ae10120e2cce50696363a0d5cc9d0b5e12b20bbc5ad1b0d05362cd82fe8293422470e411f8d160e9208dcb4d00fa2d3a05fc48512bd027e4bf88510546254204cc1bd036e212a04bce3110a101166e485af1b95006614d8019008a090c00d8d55012d011600c83d1003f011404f80bf00320a6c102801f0ab62e5c33d90cd0132401a00fc045003e027c05f801908fe0bd4767886b05360e4c13a867509e20ca200fc045013e02fc23f82f505c6007c00c86071d9e12e44ef8ee51cfe21ac30085130e521cac37d86ad1ebe3a4c43140bf8032181c14d84cb1476082411f81c5078605dc043409f803e006414d809e808b007c00c829b008a027e3038273092615e4206830909c1011614d8019008a12e404b404585ea0bcc1718ecf05360a0400c8607013e02fc73f886b1ce2086c85b8fb709d21be4392851308fe435482c85571382011481a40bf848a156c08d409f853629dc04b401f9d9e006414d801f09a6136c04f801b151a09c425c84d9091e260c11984e905c6100c171828110823cdc4ab409f803e136c26980190536027c5468b010b2d027e00f84d90972006414d8ecf03b2077413a813b0cea430417a8e7f04f221aa00fc0190c0e0a6c3cb8097013a2c0404f801f0719027e00c829b0725025e00d839280330a6c0a48019017e027c04b809d023e39d404f8097013a047c4e28205064241b208fc01b09b22d6483689c4817f0a6c0a48019017e047c5ac84d309b6077400d900717b9047e73a80bf9a8a0a6c0a48019017e091408dcbc31dc502fe073820903f613643048fed064e214a00cc01905ea396200cc0190292) (q (ReplayFast.packedGroup 6 0x3f9c5108001023e0cac0dd847d002608240518b7120da0e2471e8247079e19f208fc111021a117451086471fce047c2638942823f0d5c1dd907d0acd0446086801b08ba28842a7850f0016191c2708fe70b42000457b8203040e08dc1b98de7048a06740ca8f0907da05f41148edf098e16e4088832507762404466856682230b8c2c5829909822a8c6cf410d80863c1c0008087207e08a422e84e10952143c7f381eb018612e476489070baa3b7c171810d142e0a741518e9b140228e4530410d912a223443d90e91125040e03a901480ff3c6c27f801100fe3312065c01d00ea032a080c45708aa374207fc80310ba25ac4cc81cd133503be306811081db0bf40c240d9983630940798bee811f12ac04784e481af3b7c1144073863601ca066c77b12e903263039059066102f62ff85fb12b102d64c3885b100225a4086897e81531edc37e4073804e113403940778a521a0c116406f888a10ec270406b83062e84114406388b207e202dc43d086e07e2029c2ff04a607e2024cb9d174a2eac1a58b9a807731346258c4f069630ca01bc44f1fa5008e609903b1b8d0006038803b21620124101806b007600cc005806f009e2b74019803b0276008c03b805b009201ac01d803304d60a9c00085c305b609da000c03b006609ac037800106460f4403883cb006e01ac75780490536002c02989430a46147433f8f2f0591014e1cd8083094e018c09680530eee20a451183ef022e02c453f881d059901ae021804880770124021800b006601c403581a302b20e6c7578049006e000409a808307960eec1e8832309f60a1415380a904ae00ea054c29b05e60b6c1fb88f71f0e2c6a024c0bd00e205747c2800b000200dc05480d10486030c02489ef145e0f2c06482e305ea02d2054c033006e000405e807100d605747c283d307960eec05184fb0152032612b80d70032413a05ecf8504da000401b80bd0796028c16d8256817b09b47c28001006e0f2c1e880a304ae170c0248942815302a413440b582a23942051ccb31ade36fc6098dc71f8e372a038c0a300e1029e11282cf0529028e053800101c2030c0198f850776028c8028acb084e049405a804304d102d613180a985120822051c3bb01c2037c061826d04d603d48028d13084d01c600083cb006e3e14005867d014e0344517405b80b60002037c0df00e2028a029c0531b9101b667e8c7f19f633846b48cf480c732dc65c8c7f193a040c6584037801600dc5f487570bc2018c71f40378066220c8028e0302a900060058e0b086e000401b875717d201dc1ba85e100c741cc0ac4037800200dc0ae8e0b089636fc6598fd319ed014e6c38dbf19ee372c2968062806f382c21b800b0002014c01b8f851c7605743028d9f053213042d6898f15b201a61f08caa80a7382c21b8a7700662c6c2e18df71d9e0bd4171806b1c76068c1d0803b06f237fa01dc35b1b650006705843b087229dc7c28033001600042e180a71e72380c0688ec907d200ec33e8a2e8077038406f803305e2010c1e1840904d100067018e0b087600cc2cc800101062c5a000c0371c16112c7c280330016367c29f80010076014c5e78bd117aa2f245e08bc708c6221a029c03100a630946078c2717ca01bc1be83e10246417a029c0310a5a014c6108c0b06c62c42029c52d007b1d3c16e8734807732e45d68bbb176e2ef45f88bb4800314fc05480610532130400080291942329c64785ad026d00a61a78cb480030c7407681d10052078c333866f0c2a19440298000806f29dc7c2800b006e029c06889ee806f00dc7058439089629dc7c2815d216201a401e803b0b42129c65b87071ba101a653b8f8500163e0a01dc037216205747058439089629dc7c2803d00762efc7e98bd280773e1453b8e0b089610e401b815d216200f401d8d0d051e377201dcf8514ee382c2258439006e0574858803d063a42c40ae8e0b086e112c53b800b016a0bbc58e80bd190e34245878d1119da334407680290e0e14b470a8463007607542d585a50ae219243258eab075601a4331806d09460b8205ec02b0672199c33686690c2e1c7c3868fd319722bcc6608ca90a5a2a8c2a0846300760cdc54f85ab0b4a15ac27785c6816b42c453b800b016a342417c8f4f0c0902d60ae8e0b089629dc7e98cc1195238bc4e789d701a20fd40ac875713a500f66818cbd1bae30742308d77152a03940758d5904c62d4201bce0b089629dc7c28033001600f40ae806b01de36a46eb8c1d069e170c01b406b890e05e426b4037806e03bc6d48dd51bb6340c65e8dd7183a118c01d85b108c20ce43a88a470cce19a430b870d142a0cdc06c8488807b00cc06680a6806f02f46cd400b86a6002c1908037006629dc705843508963e4c01e80b500d60322066c0e1084d03260668de11972366c0b780c8819b02f4066810101fe321c0b78d0882032efc0b78c2281ff14b401581db1546199c0d586d301da047c7b540ef819202f4066c0cd190e2efc0d581f2819b3f4c6848a0317a503266888fd3197102f66c981c5193902d615d8353006e382c21a83b90692033400b8f93086e00cc05484c9038e42042128e3b064d00f60058353006e29dc01e8d02806f0d4c05a845d0656003c00a80370f2602f42918aae817b11cc1d882c70c8e15fa047c07d09c100de05e8353016a) (ReplayFast.packedGroup 6 0x4ce05a804b00fa00dc14d8e44816b0414025807d006e03b4082804b078201f401b824302c608c41208523053612e415982a7084a0ee40c8819507d241d402e80b5035e06d402e83130d561aec0e28151131204cc42e41c5930204cc42a415182a20f8c1f08334835f25344b0887112d61fcc4b180b1164105a667c8dcf1b820d2c6e340f397ca03cc5ef4105809600dc1718243009f418c06b40378096013c0b18a7708ba0904101851d0a46090c00d80e71dae060c2fe828105c606bc0e79075006e0acc2bd82f91f020cb415782b305360ef408282af05661f6a082c30f0d4e1b8c77e876a806f013c0258ed7035e073c0b1875707ba29dc22e85fd20ea060c171824317860574120801b01ce0a6c25c810509a21e8c1968169038630545dc8c19182200dc5e541c38502070c40b8af900ae2214712887c83870c3c77e86ab0d9e070c760882b00ae22620e1c85f100a02444d74105809e012c76b8a7708ba058c121829b0656041481e41af80fa012a027c04b00fa013c086c38b0001013e025845d0482147429182430036039c0c1831f0cfe27f458484e50a9e04341848353178617f4101804f06de2b520bfc1f10045012e021845d0406070c5a684e1048a031c77f8a0d0bfa010c025845d03862d3410184e1038a091477f819d02fe20fc2dc81af05ee1ecc2c18406838b070c00080d683870c7c025417f835e010c22e84e310da3fcc1c5817f0406091411e85fd05f906be021804b048a080c159894304c60c7c2de8325107e2402096cd2b19fa373c3e58c18809706bc021829b00960ac415982a70386045c734812d1881070e02581af05660a9c491404b835e012a0ddcc7f185632d43c08c90835f010c0d7808108ba3fcc436838b037606bc040845d09be07141a683cd00b63aec80d886d1fea0d3411b8a73033a404c53e82df038629ba0e2c1af010211747f9886d071612e418f81bb1c3229cc19941bb8bfa23da0d7c45d09c6191c5a6860b1d9210940ca823683570d2c63041a79b8e008c54f8da083433fdc2c98e2a832f065c15985ee832f3b3c1ea8019020a2fd20c5c58f0b1a424451d418598fe328c65a82d51771058e1e782b505620a6c0b1417394ee05fa0b4c96512d621347d2896282cf11647f381ba82cb155429c400f801e005c0ff89c482c724744968fbf1251056e22a8ec482ab09b412d413f850e090c55d413988de018a08bc165022e057409f897513220ff409c411792b2045c4cb805d027e25d40aa815b003226640b383fb02c5059e0aa805d02b600644cc85f910b206e41628117132e24ac14e893902c2251c17383150d561bec1e68edd13210586177824d1fe237ac155415b822e265c0b0815b1331058602e8ecf02c1056e0ad8163879a26420adc13f02b5045e02e8163130a055442c8117132225640998166822f25640aa811702aa216409f897520061bfc3568e3512b104fe4ac813f02aa21640b1898502660c7c4b3413f932e05a44ac81651322055442c817305c60614361829b00320a744cc892b12720b9c09f8946830b05cc1718959030a26340c5899905ce3d3c4a3418b8c0e39e20c2c16902ca26444ac815507e2045e4cc8019022d05ce0b2840282d305944c8805d125604e41ff8999219e20dc201413992b2058c4c28e7702721b0a0b2c16502cf0f2c4b3416582aa21640b1898512b204cc1e6899682ab0f3c4c8816512b23a4c35586fb01861ffc366815482cb26444ac848d12b20b8c4c88163130a045c737813882c7058c1df885882c725641dc8991077a07bc4cb4161822e26420adc44712e904e64ac892b106e2c6409c815b1f7a24e414e829f10b20f6c4cb415b8336056c1e9885882b70a8c0b0413992b201744b3815b0322066c09c88590266058614e89970ece24e20adc9591f7a24e414e829f10b205561ea8996827325640cd815b131a0fcc361829b0271054671686a51d4d050e3a28f0d045903be28880ee826f118c2328d20826b02b40c48753047904b615f81b28243048419e4125889e157a091c1d30341032e00880ca823f11642cf411b888615d208ac24d0521033617e82fb059e09a205fc4510549026602b90cb0316045201fc03f1bfe0b8c1368920807f0f3c073801f20c20904285803f109e25dc4b680cd129e244c04c80b105462bfc27b86a31c92069c117406b9cae34ca01fc3d1003e00041e6806b08b6026c1ea80bf13b6219c4e7803f00ae202c4df80e7040a401c08b883b06a100fe01f8c11179630645dc8ba307f2204a05fc3cd04da0b8c6ff406b879a00046f3800b003e01ac05f8a4480d715a451d904300d6379c08d80bf9b3e02242608f83053202fc051411b85c63a6c507406b84da060c03589dd139e08a42008b9f0a12279c0b988d11e0610b2088c41304110436153890a81af3b7c2a3401f803e0f4c1e883cb1d8d007e00f851d0a42035c1208317041219fc291845d0a3a0cac00782010bae13942548553051600447918e0b054213d470d87a4805300a465140d788ba382c06b845d02361174195801f0f260b1c17180130a3a0dcc18b89fd0cfe04341538567077237fa086c2831c35035e0c180d6803f138c088810d023e0f341e8850f08ba006c3238a210a9e3f9c17f84cb00020cac23e83d50026028c5b8801f1c7a19f208fc1110a1e1174086801b0c8e)))) (q (q (ReplayFast.packedGroup 6 0x2240f3866b0e320e0460381991b3a01f41c6800a801b01f423f8119001a0a64005838d08fe046400682991796002c1bd8c7f0112009c12080cb00fa234428590a70f360524666400d823201f40e18c7f023202245e580270482032c03e88d10a1600fc092870b0e261c3c35887191c3a333410190a7199233bc0e980390d7a19cc7d087110636019c24f8365001a0354069810b09ee03a403b403f98fe04640448bcb004e032c03e88d10a16335c01f812f0e22332405b8441199a1d0c1c640b788fe04645e5850b0112009c03e88d118fe335c09787111992118c6738353016d046608c8c7e824b080c8458cc8823333dc065807d11a2090c2858cfd0b5a0564677849f06fa130c08ac7150da610cc67a40cb80fa33ec03e8cb700fa37246e8834b1b85031e285800b034d02de03e905520d602da044cc3718d230ac0d58c6280ff01f4271407b9396116c1ab807f198a0bfc00880c680f301e405b81ed10dd01de183807680f30884092829b1cda022402d807b019601e444440cb83ea04647708b1f022a179c10e8f2c80f70884092807b12c901e614d8e6d00f221ba063c05b0439022614d90d11cd901ee14d8e6d04ea04940bf807b0bce17647718193084901ee73681f50536031c03d81930112116c104407b9cda07d414d8011049e405c0658e6d053601ec78486df16fd01e60fa824f02323b840e585e7028e004403c9016828f3b842f381f5023204540a3878e82ff21941e789d4824b244448f812510dd051e10e805b0411049673681f50536106408c81151cd628dc6f440b7816e21bc48f8de900fa0b8c80585c31c3102de1e7886e811307d414b407d828e04940738029069a29dc044807d039e00842b18023098205fc0978c07016e367a0bfc02902da03f43288d9f0e6614b405b86e51b6900a60148bb8829705b425786fc828f008400a84d9063e0e2c0a381a9079e38646f44147802a0c7c291838b09a2136422e82430036008406b82e31bd2399c76d805d05fa064c2ea861b137902ae73880aa824b0084073820906a60cc422e847b004214742918241028d03360408014811b00540668021024a09a422e84d3011a24b43c38a8c811b0334010808d1d92030c1348a1c811b0334077807d024a29dc2d0802104d2117400d801509a62a346f3892d14da247c08b848519f2371c6e78d53196a05b404640c194ee060c0108ecf032e24b453b82e303aa06a468e814b02fe3e6400f80570182203a0b2c4ef1f750496092801b019a005426980ef09b229dc06b84110b6e0594848412581de29dc0108269010e35140a987b301ad033606680ef863e0052066c1d9004209a406686111cce067a066c1d90a42076400a84d1004209a428587a708ba03bc09282410199049670b8bb307b90336010820903b20084134812514ee41540668bc3123e38ac17e8a6e819b07640929055004209a453b801501de117429180cd002e07f479185dd01ad0336100882d08f2237c735891f034203345374125802a0e14268802108ba42bc2e2907503462f747cb812483b3138c1c5845d10da3fd401082691c36035a0eac1a9003102a66598dcb19ee36fc22b80a882b7115c0ad41cda14e34f2084c1070212187a0c7c141031d07167368e44838730dc67d838319ed06d653185c2835f38ac0a78b0c832321dc289417f90d23bf443141778f620e8a05ec603017a256a022c04502ee3632022c829008905a660c8da519fa0b546e7415788b607e20a8c5a30b8104ce236846b098e406a092c021041104860c586f0823704fc4a140f38486045a047cc411c820304047895681db25ac4a082c112c9023e2bb87b11881012e06182d9109d01261a58db0803f005400f83850092309465c8c0f016e307a024c0150092007c1c2804b1772304c05b8c108097302c5db834b1811012600a801f070a2f245d68bcf016e2f3200fc015071601245d34015802a000400f8c1317460dfc603845d011d009614c8cf919fa15bc30c804a802b009400a8021007733e467e8cf519ae3f1c63f4025802a007c000802106ae026c008802519fa33d466b8c3718fe33dc097837f09f233bc1ef9094802b00ec00f800101e600541e080ec821f05a465a401586ae026c073801502cd04161a58d6c81e736fc6e5852d08ae00ec0f985270b4219b438f85410ad2371c22e83570a42016c26e403b804211fc051801f00160004010845101e600ec293856f0cde19b433486510e3e1c345208125194a043c62c403b88a200ac64d86fd069600ec333866f0cd2359c1ac86170c5e1c341a783ad1c5d03ce6ba8cb908a2101409782d51b5500ee64d803b06960dfc6b540ed81da0dfc1948c6a81db36f4657834b1b71036625b8efe816b13c43df40a580660292027cb85182d012e5e58ce7111e31fa01bcf130ab900860258021048600dc0274021809601f405a803708ba080c025824300360bec17e82b3054e098c06c8b4f0f2619fc4fe82c714fa00842b3819d02ae04847b140d9863e02d6025810500fa00dc076804b048600dc08283c120c62a3c15382b30266117405a810500960f0403e8163048600dc83182410406147429180e7053612e417d82630a320364268811b02fd036628c82b907ba0ea4121801b04ba122c7c08b1505a60cb419f81c30a662e8c6088beb01b203cc60386651771) (q (ReplayFast.packedGroup 6 0x25417e8ead07160f640d485fd038e052479680a301562dc200ec015003a117403e8ebb011a3fcc26f8ff510da03dc0b9807d0042046c772855b20ba02b200ec021011a136c2b080610b1a025c2c9815504be004c00e81fb1389018603e84b90de216fc496860b0236022c53b80c11dbe045c46588c702ca233a027ce2b05fa1512026c061009a024c13d804e80c3018448e408b80fa12e408b808b13aa0af44e840638042018c104416780fa3aea05bc2f705fa09542c984db09a602dc2dc85f100b1058603e815d819e0252098c07d012901a603e80f4809701f426f8ff317fd000e65c8cb3196a32c463f844f14821cb439a86d30ce207940018de72106012c0344005800a04c2033c00500cd0026002800881830014060401b8036062a0acc005032d054e00d816081ff001407f414d803605320a4c0050435051e002830a827f0014831413b800a0772092c01b0319048600d839c823f0014205411d800a06c208cc005042d041600d83988207001414640fd80360e4a07ac00520d903ce00d811e81d3006c2cd40e7800a08d2071c01b15190386002833281bf001447b40d5800a0a02068c01b1ecd032e00d8ff8819300147e640c7800a3ea2062c0051421030e0028e68817f006c24540b780362d62059c00521b902b600290d2814b006c2ca409d800a40d204bc01b1c850256002824481270014403408b800a2022043c0050fd501d600287fc80df00143f8405f800a200202cc01b0891013e002880c809b00143f04045800a206200dc0050035010e4a5899280730c0c0c7402f801a045a013c3d114a500160218004800f0c1402e4005805e001405080d1040a129c01c800717963324562862d0c9e2a6467a4007840a00e425380071832009c6094007840a03440038d2b158a18ac33481de800f034422b8006807303445dc8c7f191232e401c8340805f00140508357048601345dc8c7f1972115c293866d0e3e00bc0378cb1009e2fec725402f8142013463f8cb9008a02245dc85270cde18e4068837b005e32440a982a900b101165dc8045009e392c2d681f3196101360978bcb1832392c013c34b182100160508005004e002c02680d1177232d463f8e2f1945009e050823f0412001401380d106f601345dc8cb518fe38bc6518f9706a615341a180c500be00cc070809501ea27d202fc0d1011206ec3a18058809b009c027812f182a2f2c0978e4b01663062013c0d102a6011400a808906f6352472582930375001611f80c31086009c10481e9000a013425c80f309e2030c42586031f6a40c439480ad030e1bec071809310ae05c4210404d8112030c02c884b1a8a022407980c301a2017429880751d4211c4351874d1c92025a002c243004e0224002820903d203cc06180d106b2143c7d6884b10a241ec726874d00ba06b442b804d00ea2ee465a8c7f0376061402f82d9069a032410640758a6205b473b404d89e232dc765816f0839009e11f80a5004e012e1c38000804f03840198083000a08240f485ed014203cc06184f100961aac35186a90cb639243928e31045e061c0c4884b10a23ed40f59027004e17642f0804d00ba01d40ba842515b6215c1f98854809703cc2788033000a08240438e490e42012a043c0f309e207a4718822f030e03cc061884b10a23a7c81382e3009a01d4482805c80eb0b8c0ae883d0586388a025c045014203cc061884b1f6a009c02e8ea105c6170c71140278186006404e804a800b08240f4823f014203cc061820b02a61d0c05b84f1045639243518721000a00cc06f80e100ea2a447ba843d11fe066c01382d104ca2112002c4a7010e02240638059000a0b8c0b5818100b901660688c7f196e1ed4655400581e613c40028cfb1b9a14547da80be800b022406180051e620e34427400581e6030c068845500b2212c0028ea10115031e0688bcb182e1ed460340b7847e0296061884280e7074c039406f80de059a050ccd71aea326c0828d6e80ef04ec090406791ba1f9c4818061837a0642022c13f14ed002600480611c3e028201fc3bf0661009e16b82e4801b039c120807d001a373401f8045004e003467c807d1b9a142c560404580fa00346e6836100fa00346e6824307060564632403f801a371a013c49f094207346da400d848200fc04480cb004e0e0c1bd800d00fa11fc46881e70cd21c340634027801a00fc044807d11a2009c0f3866b0e32032c2858e1d085234ec2d68d40807f009c1218159094e0034065850b007e01146db8dcb1832107c1be90be808b011469d871d06f60002022c11d086200f201fc4a7001a032c2858cb9195632cc24f811c804f11fc03e8b570486009c7ac9069007e01141018f7500ea11fc00d8103014a019c7d5856315c224b2022c0271eea2a441218075007e10f424e800d019601dc2538e0f0cde19ac3288719014a032c03e88d10a160dec261834d00fa11fc7ac906900ea032c5ab8243003600cc081815d029e011416582ef02f23ffc15b8127077e03f4234802880ef11fc104403f804e01d4548849d007e003406582430a16129c22f8c89014a0dec69482191a5500fe23f802700fa3dd45ab82430036080c01f810300ce0034065807d11a2142c2538e0f0cd21c3454f8c01194611846b24067809a06347cb403f80ea0292013d0a7001a142c03e88d10196) (ReplayFast.packedGroup 6 0x3c22d85e101d214dc00c80590966331400980a700fe0b2200ec02f018640a47208995013200744ab402380f22522006c02f1292394c063800d208a3f0c04f401b87060f5a00cc01b096a0294186401784d2000a00ac0951ba1003e1368003923a000c1e58003001e0f34496400f923e021c0018091079e2112001c91d0006005450f8017001e06d453c400f9252123400b802f010e005450f88450f0a1e24494800301fa24bc1fd89210f063a6c0128faf05c62c34486855b001e3b8c0928df2802f24a400a8845005e021c50f8093121a1b0c7d7855b05363b8c0c9800f1a36013c00c8b0d035e0b8c001817b0106049406e80851709005604389290006005c68d86c301260b8c4868023009e38ac00a88f880470a6c7374017802e000c2e1812b1251005e494839114f204ac23340159dea3b82008c081002a141401883b901023b3c038860b084a06541e78033079a00441e58b1b1cea018403f8075008e022c1b8806f12921602008c3cb010200cc5a08ecf00e2182c21281950b42170c58d85bb1c123c6c008801701120d14064809b0532367c2608023102600a2019c60b0f2e00c6004810d01ad002600183cb0006172c021804b006a002403082e30972043422e81cf00a200e42e2807700760154011805d02da00a2004c003079a01840228021071d00060248cb9021a374467e80310066383c333866f0d6219440048049021a374400083871b6e127c6e5837b06ce0f846e24095996e370c6e68c171f8e35ca024c001070e012436c8c7f19ee33bc22985ad022a188201ec5ad006200f42188238809304341388001021a04041c3837b005e02542d68049093e072411c4049809232aa04ac1d1015236fc5b98db3196607842fd831d0a5a127c018866709d6198c11c84810a960542032c45300c9024e110806080c713bc05a400d801a018a046c00d01fd022e00685d0803f003400f4085801a0e5203fc00d020501f6006820c80f3003407a4077801a038203ac00d01bd01be0068a0480d30034532406783a2118c2268339033212f4333404f85c6013a032c16d0b5a0eca027c04f1c5500ee01c803b02ce000c01081c70bfa05f479689a880ab4154809823c80a30434044402d82da00b47bc402589e202bc18381bf1f6e42d413c8587004a1bcc37f805100aa392472f874509420194034814500ce18ca034c59d09e62cac084867680cf02bc0a0813d0285018e28380cf03ea3cb42e2833b013a03640318495071d018e02c825501a10186006809480a70f4402986070006056405c40538566000c07e404f80ee00842e1404d80f2247a022c07d0821010e0668002807701f4436403980fa3fca01ac07d203500ae0158084803f06cc037401d80ae0ed2001c0030776000c1de801f00720074001802109720efc01d803500fe3f2c0e24035897201f408b8039003e017405982330df21c942898035090a010a01dc07d022e000c010896510ae264c03a873f01b624dc4e48914806b045c10a8fb7083a084437a85cd090a1cc44cd82eb0b69007e01c801d00fa007c177814f08ba0c4200fc07d012a00d400a8039009a0114001807d1d7600841c58551011a06a42e28205178641540348261021e0edc072801f16e2156401d886f1f2a00a2026c07d04b1011601c8021008a13b41044045802a08f40ce8195071605f201cc039004200742db826c807300e401085b904da007201cc01509a6000c26d80cb00fa025405f85f1023200d41de8062806b0eec001401d802a007403e8095070a1712012d0b32171000e0228039000601f401a4003808a01f4026856900720054010820906620e2c2a8801f01122dc40d28003004a04bc0a58168809b0f44022c0ef007201f4309804d1d76406c022404d807201f480d8062808b03d42b3845d099900e601c804d007201f40ae803900fa01142838094808b01142db85b90072005426d802100a603e41cf40458072011400a816109b6134c01080e313063fac8374045807201f402280951e56011c09c807d00420e3c04a404580fa046a01cc0390042013a01cc07d022e0054171801d05ea008401c810500c201f425c805d023a02f40228f371d3e13bc355897b168a25f2022c4b912ae42dc4a84039803a0bd4171807d08fe019c08b801509a6136c00e807d012a04cc02c825108fe0bd417882e30972144c0c887290df63edc46e8a25141628b44f880450162044c01c406780fa12e405981c100cd0186077801500fa018422c808b026602941c283e681170184079807d004204e404a8f2b009d01fe076805c80c3005403e806100fe022c22e84de811712ac1b68ed080ff005426d84d30042018403e80950412039c198811903ee0e7c2638059003a14d4134406180fa008410480e7066204641cf804f84da0072026c07d06a6051a025c02100fa146c104801d009604c40138f2a8097013403f801d08ba0e2c2fe804a809b01f428d8021009e24b200ec08b069a0184046801d002a134c04985b70b720084026823b00a6044402c404d897201f4045834d00c200740608015022e134c17180210bce1624104847f0099022e03080971d9e022c6c183d30031025e09f8021123e176c1e8807d011a007400a83d3012a02dc4a4409380c2136c00a406188ba023400e807d10da3aec26f84ab00fe3fd47f982e30042))) (q (ReplayFast.packedGroup 5 0x260058009002d002e001800b001209aa005c001002a004c0108de703b6199c6fe815b0406002400c837b15fa002c00d8bd917522efc60280eb0632010407890871d2208845f190a71819006e60c837b00161a246f3852f01120e0c5dc80eb04960ae46fe8bd718060c64020812301e2421c3e0849d0442087c5f04019802a008460b8015183200545dc803d1825005600a802100360064009843e803700541bd800b002600846f381db0cce37f40ad8203003600b40198031191a348c075831905aa00ac71740338cd21c343338dfd00420a6c0048c991a2e35345958b3506320b5420d8e2f165206dc05d85910055006e101801b1a56004c0108de703b600cc333401b8042080c00a803506f6002c0098de703b6199c29780330036347a01ac00921420222019cdfd0061006e18c8066802b008400d8015003100b60108de703b6199c6fe802c8033004c6e640158026005400d80211bce076c33786510406006401980eb1ee63722019c6671bfa00c464640198042006463c402d840600840188c448037005400180130042379c0ed86670d1237f40ad82e304060ac4159829b0036253c427800b03720c3c35386a90caa1c94044802d006600d469785731b5e03c43d68068806b19b438f86670d1214bc55e803d0fba36b4696853d00d212ec091403380060a6c009802103b6199c344894f0562213c17181b9061e1a9c32a802d01d61aac367800b0c2e056c101803309822bec695812d1b4a1d1c7488eee8067000c14d80130042076c3338689129e0ac442782e303720c3c3538655005a1aac35d86e300161b4c30b82030a5e2af4125803d026e2c447598e1106d23dbc6d3402d99722d2c297810b020e092200dc089002600b401980350036373a01ac0131b8d00ce0098cb4805b022400980211bce076c3378639040600cc65c8dcb071a04b40168221214e3502019c0130042379c0ed86671bfa080c019803d006234a2019c089002600846f381db0cd61c643338dfd04060e346598c89094a2cd427e8c90802b004c0108de703b6199c6fe8203001200546ad8d170063024c59a40158012355c0048c95007a3542004c0030002035c004801504c60184009838f0442000423b401584c60184009838f000208845c48089002a395c6488d4103ae34e2014c0370ab6048482e402581aa023c017401386ae004a00ccc3118da0d2c6394013840e004c0ab846d001e011422d9077002e0004102801900c20884044878f20ba252466b806b1ae5006600082cb00f5004e1e680530006004c17f83d509d200bc23f813b01aa007401b82511166284a009c48f006215e42be80170002) (q (ReplayFast.packedGroup 4 0x8c06a8003069a00bc729820908fe003400a8063116500161e88003800e0044001800f002e047c005805b210a0012005c017005e082400d81e900f2002c4a6884d126625a40dc85771eb609f2005c00b00f9003e001802300260822003c003004a252401583dc80070f3400180530039000e06a8007000626f40628a13005e1804102847f1f6e22cc37985cd09d21a640a6800f05c63a6c425893f005a35f2001c01f0005001e0038209004e0022003c053000e26f400e400792ca25344b58ebf00ba00c47e28de8800b001c00285ad0031000e001802900c1003600680608063054c001402d826a0182004c009053100ae4e48060803f018412880028037002466d40198012336200bc009178900560048cc8800f002466e40058012337a000c0030566001400380010305001e0018263094e000400a40058002002467d80090006005c670800502c60a9c00340178006098c6f38014800f170c04680090b5e16ca002c001000a00246f38973002e3382002c0010006098c1e58163054e080c14d8009069a001c1a98061005e0c0402e8005044240a462380891796332467c8c7f19f6339c07d812902be01cc06980630d821efa00bc009011231fc0b5806c802b002466a808919fa31fc67d806519ed002e017812700ae295c00f817700bd) (ReplayFast.packedGroup 1 0x9800107a600041e780030002058c0028209007e0022002c04d1c81000e1ea80018006008410380008007000c1e580a1000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22789 : (runProg 6 (evenMask 217) (s22789,get4 s22789 0) p22789).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h40 h68 h82 h84 h86 h88 h96 h98 h104 h106 h108 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u108 (R u106 (R u98 Z2164 98) 106) 108)
  have u122 := (R u108 (R u106 (R u98 Z2176 98) 106) 108)
  have u74 := (R u108 (R u106 (R u98 Z2177 98) 106) 108)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s22789 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4797 u22 22) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z969,Z5621,Z969,Z969⟩,⟨Z2368,(R (R (R Z6849 u40 40) u68 68) u104 104),Z2368,Z2368⟩,(R u63 Z3272 63)⟩,⟨⟨Z244,(R Z5009 u96 96),Z244,Z244⟩,⟨Z1370,Z5872,Z1370,Z1370⟩,⟨Z2652,(R (R (R Z7047 u74 74) u82 82) u105 105),Z2652,Z2652⟩,Z3536⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z5186,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6200 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2847 127),(R (R Z7280 u82 82) u105 105),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3765⟩,⟨⟨(R Z721 u110 110),(R (R Z5403 u22 22) u86 86),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1934,(R (R (R Z6650 u40 40) u104 104) u122 122),Z1934,Z1934⟩,⟨(R Z3119 u122 122),Z7703,(R Z3119 u122 122),(R Z3119 u122 122)⟩,Z4178⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4870,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,(R Z5723 u96 96),Z1129,Z1129⟩,⟨(R Z2478 u40 40),(R (R Z6878 u68 68) u110 110),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3326⟩,⟨⟨(R Z294 u86 86),Z5051,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1404,(R Z5972 u68 68),Z1404,Z1404⟩,⟨(R u49 Z2707 49),(R Z7137 u74 74),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3613⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5331 u22 22) u26 26) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u98 Z1751 98),(R (R Z6322 u40 40) u104 104),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u88 Z2898 88),(R Z7366 u110 110),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3826⟩,⟨⟨(R u79 Z750 79),(R Z5428 u26 26),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2029,(R Z6720 u68 68),Z2029,Z2029⟩,⟨Z3177,(R (R (R Z7778 u40 40) u104 104) u110 110),Z3177,Z3177⟩,(R (R Z4310 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4920,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5755,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u113 Z2533 113),Z6921,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3394⟩,⟨⟨(R u79 Z331 79),(R (R Z5087 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1455,(R Z6030 u74 74),Z1455,Z1455⟩,⟨Z2767,(R (R Z7168 u74 74) u110 110),Z2767,Z2767⟩,Z3666⟩,⟨⟨(R u15 Z621 15),(R (R Z5353 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1809,Z6482,Z1809,Z1809⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R (R Z7473 u40 40) u104 104) u122 122),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3864⟩,⟨⟨(R u15 Z768 15),(R (R Z5534 u26 26) u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u108 Z2273 108),(R (R Z6749 u68 68) u82 82),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3227 u110 110),(R (R (R Z7820 u40 40) u104 104) u105 105),(R Z3227 u110 110),(R Z3227 u110 110)⟩,Z4586⟩⟩,⟨⟨⟨Z194,(R Z4966 u26 26),Z194,Z194⟩,⟨Z1287,Z5812,Z1287,Z1287⟩,⟨(R u49 Z2596 49),(R (R (R Z7016 u40 40) u104 104) u105 105),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3464⟩,⟨⟨(R u88 Z393 88),Z5148,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1499,(R Z6136 u74 74),Z1499,Z1499⟩,⟨(R Z2802 u86 86),(R (R (R Z7241 u40 40) u82 82) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3718⟩,⟨⟨Z677,(R (R Z5374 u22 22) u86 86),Z677,Z677⟩,⟨Z1886,(R Z6606 u105 105),Z1886,Z1886⟩,⟨(R u127 Z3061 127),Z7641,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4006 u96 96)⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z5573 u26 26),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2300,(R (R Z6789 u68 68) u110 110),Z2300,Z2300⟩,⟨(R u127 Z3254 127),(R (R Z7851 u110 110) u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4754 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4816 u26 26),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),Z5647,(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6857 u68 68) u105 105),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3292 127)⟩,⟨⟨Z262,Z5017,Z262,Z262⟩,⟨Z1381,(R (R Z5927 u40 40) u104 104),Z1381,Z1381⟩,⟨(R Z2670 u20 20),(R (R (R Z7061 u40 40) u74 74) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3553⟩,⟨⟨(R u15 Z517 15),Z5191,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2855,(R (R Z7288 u82 82) u110 110),Z2855,Z2855⟩,Z3774⟩,⟨⟨(R u15 Z732 15),(R (R Z5407 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1960,(R Z6662 u105 105),Z1960,Z1960⟩,⟨(R u63 Z3139 63),(R (R Z7715 u40 40) u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩,(R (R (R Z4259 u22 22) u26 26) u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1150 u24 24),(R Z5730 u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u49 Z2510 49),(R (R Z6884 u74 74) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3351⟩,⟨⟨(R Z298 u86 86),(R (R (R Z5074 u22 22) u26 26) u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1423,(R Z5998 u68 68),Z1423,Z1423⟩,⟨(R u113 Z2731 113),(R Z7143 u74 74),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3617⟩,⟨⟨Z567,(R (R (R Z5336 u22 22) u26 26) u86 86),Z567,Z567⟩,⟨(R u106 (R u98 Z1756 98) 106),Z6414,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨Z2912,(R (R (R Z7379 u40 40) u104 104) u110 110),Z2912,Z2912⟩,Z3831⟩,⟨⟨(R u79 Z754 79),(R Z5462 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2189,(R Z6729 u68 68),Z2189,Z2189⟩,⟨Z3188,(R Z7785 u105 105),Z3188,Z3188⟩,(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4940 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1259 u26 26),Z5779,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 (R Z2540 u97 97) 113),(R (R Z6975 u40 40) u104 104),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,Z3412⟩,⟨⟨(R u79 Z341 79),(R Z5106 u26 26),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1471,Z6059,Z1471,Z1471⟩,⟨(R Z2777 u22 22),(R (R (R Z7181 u40 40) u82 82) u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3682⟩,⟨⟨(R u15 Z634 15),(R (R Z5361 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1815 u97 97),(R (R Z6508 u40 40) u104 104),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u63 Z3019 63),Z7585,(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3875⟩,⟨⟨(R u79 Z789 79),(R (R Z5539 u26 26) u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u108 Z2278 108),(R (R Z6756 u68 68) u82 82),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3233 63),(R (R (R Z7828 u40 40) u104 104) u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4694⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4975 u26 26),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R Z1338 u74 74) u82 82) u122 122),Z5832,(R (R (R Z1338 u74 74) u82 82) u122 122),(R (R (R Z1338 u74 74) u82 82) u122 122)⟩,⟨(R u49 Z2610 49),(R (R (R Z7021 u40 40) u104 104) u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3489⟩,⟨⟨(R u1 Z411 1),Z5157,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1510,(R (R (R Z6144 u40 40) u74 74) u104 104),Z1510,Z1510⟩,⟨Z2806,(R (R Z7261 u82 82) u110 110),Z2806,Z2806⟩,Z3733⟩,⟨⟨Z685,(R (R Z5380 u22 22) u86 86),Z685,Z685⟩,⟨Z1899,Z6624,Z1899,Z1899⟩,⟨Z3071,(R (R Z7660 u40 40) u104 104),Z3071,Z3071⟩,Z4042⟩,⟨⟨Z917,(R Z5581 u26 26),Z917,Z917⟩,⟨(R (R Z2343 u105 105) u110 110),(R Z6810 u68 68),(R (R Z2343 u105 105) u110 110),(R (R Z2343 u105 105) u110 110)⟩,(R u127 Z3258 127),(R (R Z4784 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4827 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1046 u22 22),(R Z5713 u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R (R Z6863 u40 40) u68 68) u104 104) u105 105),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3298 127)⟩,⟨⟨(R Z272 u22 22),Z5024,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1388,(R (R Z5957 u68 68) u74 74),Z1388,Z1388⟩,⟨(R u84 Z2686 84),(R (R (R Z7075 u40 40) u74 74) u104 104),(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3575⟩,⟨⟨(R u15 Z530 15),(R (R Z5317 u22 22) u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1628 u24 24),(R Z6226 u82 82),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2881 u24 24),(R (R Z7292 u82 82) u122 122),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3799⟩,⟨⟨(R u79 Z742 79),(R (R Z5412 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1989,(R Z6690 u110 110),Z1989,Z1989⟩,⟨(R u127 Z3153 127),(R Z7727 u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4274 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4900,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1156 88),(R Z5741 u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u49 Z2518 49),(R Z6899 u74 74),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3359⟩,⟨⟨(R u15 Z309 15),(R (R Z5078 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u84 Z1434 84),(R (R Z6006 u68 68) u105 105),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u113 Z2739 113),(R (R (R (R Z7152 u40 40) u74 74) u104 104) u105 105),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3642⟩,⟨⟨(R Z588 u44 44),(R (R (R Z5341 u22 22) u86 86) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1773,Z6438,Z1773,Z1773⟩,⟨(R u49 Z2927 49),(R (R Z7416 u40 40) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3847⟩,⟨⟨(R u15 Z760 15),(R (R Z5510 u26 26) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 Z2223 108),(R (R Z6735 u68 68) u74 74),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3196,(R (R (R Z7797 u40 40) u104 104) u105 105),Z3196,Z3196⟩,(R Z4522 u96 96)⟩⟩,⟨⟨⟨Z146,(R (R Z4944 u22 22) u86 86),Z146,Z146⟩,⟨Z1265,Z5791,Z1265,Z1265⟩,⟨(R u49 Z2545 49),(R (R Z6985 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3418⟩,⟨⟨Z353,(R Z5114 u26 26),Z353,Z353⟩,⟨Z1481,(R (R Z6075 u40 40) u104 104),Z1481,Z1481⟩,⟨Z2782,(R Z7200 u82 82),Z2782,Z2782⟩,Z3688⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5365 u22 22) u86 86) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1839 u34 34) u40 40) u44 44),(R Z6580 u105 105),(R (R (R Z1839 u34 34) u40 40) u44 44),(R (R (R Z1839 u34 34) u40 40) u44 44)⟩,⟨(R u63 Z3035 63),(R (R (R Z7614 u40 40) u104 104) u110 110),(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z3881⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5543 u26 26),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z6761 u68 68) u82 82),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u63 Z3244 63),(R (R (R Z7832 u40 40) u104 104) u122 122),(R u63 Z3244 63),(R u63 Z3244 63)⟩,Z4733⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4981,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1343,Z5863,Z1343,Z1343⟩,⟨(R u113 Z2624 113),(R Z7031 u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3496⟩,⟨⟨(R u1 Z424 1),Z5162,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1533,(R Z6158 u74 74),Z1533,Z1533⟩,⟨(R u63 Z2815 63),(R (R Z7268 u82 82) u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3756⟩,⟨⟨Z691,(R (R Z5385 u22 22) u86 86),Z691,Z691⟩,⟨(R Z1918 u97 97),(R (R (R Z6632 u40 40) u104 104) u105 105),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R Z3094 u44 44),(R (R Z7670 u40 40) u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R (R Z4125 u22 22) u86 86)⟩,⟨⟨(R Z940 u20 20),(R Z5604 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2351,(R Z6816 u68 68),Z2351,Z2351⟩,(R u127 Z3263 127),(R (R (R Z4788 u22 22) u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4855 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1071 u86 86),(R Z5719 u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2454,(R (R (R (R Z6868 u40 40) u68 68) u104 104) u122 122),Z2454,Z2454⟩,Z3320⟩,⟨⟨Z284,Z5032,Z284,Z284⟩,⟨Z1393,(R (R Z5962 u68 68) u82 82),Z1393,Z1393⟩,⟨(R u84 Z2692 84),(R Z7105 u74 74),(R u84 Z2692 84),(R u84 Z2692 84)⟩,Z3589⟩,⟨⟨(R u79 Z544 79),(R (R (R Z5327 u22 22) u26 26) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6268 u40 40) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7346 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3813⟩,⟨⟨(R u79 Z746 79),(R (R Z5416 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2024 u104 104),(R Z6710 u122 122),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3164 127),(R Z7731 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4294 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4912,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1168,(R Z5749 u96 96),Z1168,Z1168⟩,⟨(R u113 Z2527 113),(R (R Z6911 u82 82) u105 105),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3378⟩,⟨⟨(R u15 Z318 15),(R (R Z5083 u22 22) u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1447,(R Z6022 u68 68),Z1447,Z1447⟩,⟨Z2753,(R (R (R (R Z7157 u40 40) u74 74) u104 104) u122 122),Z2753,Z2753⟩,Z3651⟩,⟨⟨(R (R Z612 u68 68) u74 74),(R (R Z5349 u22 22) u86 86),(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨Z1789,(R (R Z6466 u40 40) u104 104),Z1789,Z1789⟩,⟨(R (R Z2961 u105 105) u122 122),(R (R (R Z7468 u40 40) u104 104) u105 105),(R (R Z2961 u105 105) u122 122),(R (R Z2961 u105 105) u122 122)⟩,Z3858⟩,⟨⟨(R u15 Z764 15),(R Z5519 u26 26),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R (R (R Z6741 u40 40) u68 68) u74 74) u104 104),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3218,(R Z7805 u105 105),Z3218,Z3218⟩,(R Z4542 u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4949 u22 22) u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1282,Z5803,Z1282,Z1282⟩,⟨(R u113 Z2568 113),(R Z7003 u105 105),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3454⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5140 u96 96),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1494,Z6090,Z1494,Z1494⟩,⟨Z2793,(R (R Z7234 u82 82) u110 110),Z2793,Z2793⟩,Z3703⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5370 u22 22) u86 86) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1871,(R Z6598 u122 122),Z1871,Z1871⟩,⟨(R u127 Z3050 127),(R Z7621 u105 105),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3885⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5554 u26 26),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 Z2286 108),(R Z6777 u68 68),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u127 Z3250 127),(R (R Z7841 u105 105) u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4742⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5002 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1361,Z5868,Z1361,Z1361⟩,⟨(R u113 Z2635 113),(R Z7036 u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3517⟩,⟨⟨(R (R Z455 u74 74) u105 105),Z5179,(R (R Z455 u74 74) u105 105),(R (R Z455 u74 74) u105 105)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z6168 u74 74) u122 122),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u127 Z2834 127),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3761⟩,⟨⟨Z711,(R (R Z5389 u22 22) u86 86),Z711,Z711⟩,⟨(R Z1923 u97 97),(R (R Z6642 u40 40) u104 104),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u108 Z3105 108),(R Z7683 u110 110),(R u108 Z3105 108),(R u108 Z3105 108)⟩,Z4150⟩,⟨⟨(R u84 Z951 84),Z5611,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2358,(R (R (R Z6832 u40 40) u68 68) u104 104),Z2358,Z2358⟩,(R u63 Z3268 63),(R (R Z4793 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4798 u22 22) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5623,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2371 u42 42),(R (R Z6852 u68 68) u110 110),(R Z2371 u42 42),(R Z2371 u42 42)⟩,(R u63 Z3273 63)⟩,⟨⟨Z247,(R Z5010 u96 96),Z247,Z247⟩,⟨Z1371,Z5890,Z1371,Z1371⟩,⟨Z2655,(R (R (R Z7049 u74 74) u82 82) u110 110),Z2655,Z2655⟩,Z3540⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z5187,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6202 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2849 127),(R (R Z7281 u82 82) u105 105),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3769⟩,⟨⟨(R (R Z722 u74 74) u110 110),(R (R Z5404 u22 22) u86 86),(R (R Z722 u74 74) u110 110),(R (R Z722 u74 74) u110 110)⟩,⟨Z1944,(R (R (R Z6651 u40 40) u104 104) u122 122),Z1944,Z1944⟩,⟨(R u63 Z3126 63),(R (R Z7705 u40 40) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R (R Z4254 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4871,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1141,(R Z5724 u96 96),Z1141,Z1141⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6879 u68 68) u110 110),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3327⟩,⟨⟨Z295,Z5052,Z295,Z295⟩,⟨Z1413,(R Z5978 u68 68),Z1413,Z1413⟩,⟨(R u49 Z2713 49),(R (R (R Z7138 u40 40) u74 74) u104 104),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3614⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5332 u22 22) u26 26) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u106 (R u98 Z1752 98) 106),(R Z6334 u110 110),(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R u88 Z2900 88),Z7368,(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3828⟩,⟨⟨(R u79 Z751 79),(R Z5455 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2096,(R (R (R Z6724 u40 40) u68 68) u104 104),Z2096,Z2096⟩,⟨Z3182,(R (R Z7780 u40 40) u104 104),Z3182,Z3182⟩,(R (R Z4378 u26 26) u96 96)⟩⟩,⟨⟨⟨Z113,(R (R Z4937 u22 22) u86 86),Z113,Z113⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5756,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u113 Z2534 113),(R Z6928 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3395⟩,⟨⟨(R u79 Z334 79),(R Z5091 u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1464,(R Z6034 u82 82),Z1464,Z1464⟩,⟨Z2774,(R Z7170 u74 74),Z2774,Z2774⟩,Z3668⟩,⟨⟨(R u15 Z622 15),(R (R Z5354 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1812 u97 97),Z6488,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z7485 u110 110) u122 122),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z3866⟩,⟨⟨(R u79 Z785 79),(R (R Z5536 u26 26) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u108 Z2274 108),(R (R Z6751 u68 68) u82 82),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R (R Z3228 u110 110) u122 122),(R (R (R Z7821 u40 40) u104 104) u105 105),(R (R Z3228 u110 110) u122 122),(R (R Z3228 u110 110) u122 122)⟩,Z4638⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4968 u26 26) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1315,Z5813,Z1315,Z1315⟩,⟨(R u49 Z2597 49),(R (R (R Z7018 u40 40) u104 104) u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3465⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z5152,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1500,(R Z6138 u74 74),Z1500,Z1500⟩,⟨(R Z2803 u86 86),(R (R Z7244 u82 82) u110 110),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3719⟩,⟨⟨Z679,(R (R Z5377 u22 22) u86 86),Z679,Z679⟩,⟨Z1891,(R Z6614 u110 110),Z1891,Z1891⟩,⟨(R u127 Z3062 127),(R Z7642 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4007 u96 96)⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5574 u26 26),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2318,(R Z6791 u68 68),Z2318,Z2318⟩,⟨(R u127 Z3255 127),(R Z7852 u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R Z4757 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4817 u26 26),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R Z5659 u96 96),Z1023,Z1023⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6859 u68 68) u110 110),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z268 u22 22),Z5019,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1382,(R Z5931 u105 105),Z1382,Z1382⟩,⟨(R Z2671 u20 20),(R (R Z7064 u74 74) u110 110),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3557⟩,⟨⟨(R u15 Z518 15),Z5192,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6218 u82 82) u110 110),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2859,(R (R (R Z7289 u82 82) u110 110) u122 122),Z2859,Z2859⟩,Z3793⟩,⟨⟨(R u15 Z735 15),(R (R Z5408 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u98 Z1969 98),(R Z6666 u105 105),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u63 Z3140 63),(R (R Z7716 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4262 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4879,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1151 u24 24),(R Z5731 u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u49 Z2511 49),(R (R (R Z6894 u40 40) u74 74) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3352⟩,⟨⟨(R Z299 u86 86),(R (R Z5075 u22 22) u86 86),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1424,(R Z6000 u68 68),Z1424,Z1424⟩,⟨(R u113 Z2732 113),(R (R (R Z7145 u40 40) u74 74) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3618⟩,⟨⟨Z573,(R (R (R Z5337 u22 22) u26 26) u86 86),Z573,Z573⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6418,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u49 Z2917 49),(R (R (R Z7382 u40 40) u104 104) u122 122),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3832⟩,⟨⟨(R u79 Z757 79),Z5464,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2203,(R (R Z6730 u68 68) u122 122),Z2203,Z2203⟩,⟨Z3189,(R (R Z7786 u105 105) u122 122),Z3189,Z3189⟩,(R Z4470 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4941 u22 22) u86 86) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1260 u26 26),Z5782,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2541,(R Z6976 u105 105),Z2541,Z2541⟩,Z3413⟩,⟨⟨(R u79 Z343 79),(R Z5107 u26 26),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1478,Z6066,Z1478,Z1478⟩,⟨(R Z2778 u22 22),(R (R Z7184 u82 82) u110 110),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3683⟩,⟨⟨(R u79 Z645 79),(R (R Z5362 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1817 u97 97),Z6570,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u63 Z3023 63),Z7586,(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3876⟩,⟨⟨(R u79 Z791 79),(R (R Z5540 u26 26) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u63 Z3234 63),(R (R (R (R Z7829 u40 40) u104 104) u110 110) u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4698⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4976 u26 26),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u122 122),Z5834,(R (R (R Z1339 u74 74) u82 82) u122 122),(R (R (R Z1339 u74 74) u82 82) u122 122)⟩,⟨(R u113 Z2621 113),(R Z7024 u105 105),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3491⟩,⟨⟨(R u1 Z414 1),Z5159,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1516,(R (R Z6146 u74 74) u105 105),Z1516,Z1516⟩,⟨(R u63 Z2808 63),(R Z7262 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3735⟩,⟨⟨Z688,(R (R Z5381 u22 22) u86 86),Z688,Z688⟩,⟨Z1900,(R (R (R Z6629 u40 40) u104 104) u105 105),Z1900,Z1900⟩,⟨Z3073,(R Z7661 u105 105),Z3073,Z3073⟩,(R (R Z4058 u22 22) u86 86)⟩,⟨⟨Z934,(R Z5583 u26 26),Z934,Z934⟩,⟨(R (R Z2344 u105 105) u110 110),(R (R (R Z6811 u40 40) u68 68) u104 104),(R (R Z2344 u105 105) u110 110),(R (R Z2344 u105 105) u110 110)⟩,(R u127 Z3259 127),(R (R (R Z4785 u22 22) u26 26) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4836,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1048 u22 22),(R Z5715 u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R (R Z6865 u40 40) u68 68) u104 104) u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R Z3316 u96 96)⟩,⟨⟨Z275,Z5025,Z275,Z275⟩,⟨Z1389,(R (R Z5958 u68 68) u74 74),Z1389,Z1389⟩,⟨(R u84 Z2688 84),(R (R Z7078 u74 74) u110 110),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3577⟩,⟨⟨(R u15 Z531 15),(R (R Z5318 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1629,(R (R Z6230 u82 82) u122 122),Z1629,Z1629⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7300 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3800⟩,⟨⟨(R u79 Z743 79),(R (R Z5413 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2001 u40 40),(R Z6694 u110 110),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3154 127),(R Z7728 u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4278 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4905 u22 22) u86 86),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u88 Z1159 88),(R Z5746 u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u49 Z2524 49),(R Z6905 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3372⟩,⟨⟨(R u15 Z314 15),(R (R Z5079 u22 22) u86 86),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u84 Z1435 84),(R (R Z6013 u68 68) u110 110),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u113 Z2743 113),(R (R (R (R Z7154 u40 40) u74 74) u104 104) u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3644⟩,⟨⟨(R Z590 u44 44),(R (R Z5342 u22 22) u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1782,(R Z6446 u122 122),Z1782,Z1782⟩,⟨(R u49 Z2932 49),(R (R Z7427 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3848⟩,⟨⟨(R u15 Z761 15),(R Z5512 u26 26),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u108 Z2224 108),(R (R Z6737 u68 68) u74 74),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3197,(R (R (R Z7799 u40 40) u104 104) u110 110),Z3197,Z3197⟩,(R Z4530 u96 96)⟩⟩,⟨⟨⟨Z150,(R (R Z4946 u22 22) u86 86),Z150,Z150⟩,⟨Z1273,Z5792,Z1273,Z1273⟩,⟨(R u49 Z2546 49),Z6989,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3420⟩,⟨⟨Z354,(R Z5116 u96 96),Z354,Z354⟩,⟨Z1482,(R (R Z6076 u40 40) u104 104),Z1482,Z1482⟩,⟨Z2787,(R Z7216 u82 82),Z2787,Z2787⟩,Z3697⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5367 u22 22) u86 86) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u108 (R u98 Z1846 98) 108),(R Z6586 u110 110),(R u108 (R u98 Z1846 98) 108),(R u108 (R u98 Z1846 98) 108)⟩,⟨(R u63 Z3037 63),(R (R Z7615 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3882⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5546 u26 26),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z6762 u68 68) u82 82),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u63 Z3247 63),(R (R Z7837 u105 105) u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R (R Z4735 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4982,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1349,Z5864,Z1349,Z1349⟩,⟨(R u113 Z2632 113),(R Z7032 u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3498⟩,⟨⟨(R u1 Z426 1),Z5163,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1536,(R Z6161 u74 74),Z1536,Z1536⟩,⟨(R u63 Z2821 63),(R (R Z7271 u82 82) u122 122),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3758⟩,⟨⟨Z692,(R (R Z5386 u22 22) u86 86),Z692,Z692⟩,⟨(R Z1919 u97 97),(R (R (R Z6637 u40 40) u104 104) u110 110),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R Z3095 u44 44),(R (R Z7671 u40 40) u104 104),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R (R Z4126 u22 22) u86 86)⟩,⟨⟨(R Z941 u20 20),(R Z5605 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2352,(R (R Z6817 u68 68) u122 122),Z2352,Z2352⟩,Z3264,(R (R Z4789 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4856 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1072 u86 86),(R Z5720 u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R (R Z6870 u68 68) u105 105) u110 110),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3321⟩,⟨⟨Z286,Z5047,Z286,Z286⟩,⟨Z1394,(R (R Z5963 u68 68) u82 82),Z1394,Z1394⟩,⟨Z2694,(R (R (R Z7111 u40 40) u74 74) u104 104),Z2694,Z2694⟩,Z3591⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5328 u22 22) u26 26) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6272 u105 105),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2886,(R Z7349 u110 110),Z2886,Z2886⟩,Z3814⟩,⟨⟨(R u79 Z747 79),(R (R Z5417 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2025 u104 104),(R (R Z6713 u68 68) u74 74),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3165 127),(R Z7732 u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4298 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4916,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1171,(R Z5750 u96 96),Z1171,Z1171⟩,⟨(R u113 Z2529 113),(R (R Z6913 u82 82) u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3380⟩,⟨⟨(R u15 Z320 15),(R (R Z5084 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1452,(R Z6024 u68 68),Z1452,Z1452⟩,⟨Z2755,(R (R Z7160 u74 74) u105 105),Z2755,Z2755⟩,Z3658⟩,⟨⟨Z618,(R (R Z5350 u22 22) u86 86),Z618,Z618⟩,⟨Z1797,(R (R Z6468 u40 40) u104 104),Z1797,Z1797⟩,⟨(R Z2986 u42 42),(R (R (R Z7470 u40 40) u104 104) u110 110),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3860⟩,⟨⟨(R u15 Z765 15),(R (R Z5521 u26 26) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R (R Z6744 u68 68) u74 74) u110 110),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R (R Z3224 u110 110) u122 122),(R (R Z7814 u110 110) u122 122),(R (R Z3224 u110 110) u122 122),(R (R Z3224 u110 110) u122 122)⟩,(R Z4543 u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4950 u22 22) u86 86),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1283,Z5807,Z1283,Z1283⟩,⟨(R u113 (R u98 Z2570 98) 113),(R Z7005 u110 110),(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,Z3456⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5142 u96 96),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1495,(R (R Z6102 u74 74) u82 82),Z1495,Z1495⟩,⟨Z2796,(R Z7235 u82 82),Z2796,Z2796⟩,Z3704⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5371 u22 22) u86 86) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1873,(R Z6600 u122 122),Z1873,Z1873⟩,⟨(R u127 Z3051 127),Z7630,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3886⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5555 u26 26),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 Z2288 108),(R Z6785 u68 68),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u127 Z3251 127),(R (R Z7842 u105 105) u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z4747⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5003 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1364,Z5869,Z1364,Z1364⟩,⟨(R u113 Z2636 113),(R (R Z7038 u74 74) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3519⟩,⟨⟨Z460,Z5183,Z460,Z460⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z6172 u82 82),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u127 Z2840 127),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3762⟩,⟨⟨(R Z718 u74 74),(R (R Z5392 u22 22) u86 86),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1924,(R (R Z6644 u40 40) u104 104),Z1924,Z1924⟩,⟨(R u108 Z3107 108),(R (R Z7684 u110 110) u122 122),(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4154⟩,⟨⟨(R u84 Z952 84),Z5615,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2362,(R (R Z6835 u68 68) u110 110),Z2362,Z2362⟩,(R u63 Z3269 63),(R (R Z4794 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4809,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5640,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2374 u42 42),(R Z6854 u68 68),(R Z2374 u42 42),(R Z2374 u42 42)⟩,(R u63 Z3274 63)⟩,⟨⟨Z251,(R Z5011 u96 96),Z251,Z251⟩,⟨Z1375,Z5895,Z1375,Z1375⟩,⟨Z2664,(R (R Z7050 u74 74) u82 82),Z2664,Z2664⟩,Z3542⟩,⟨⟨Z512,Z5188,Z512,Z512⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2850 127),(R (R (R Z7282 u82 82) u105 105) u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3771⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R (R Z5405 u22 22) u86 86),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u98 Z1956 98),(R (R (R Z6652 u40 40) u104 104) u122 122),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u63 Z3127 63),(R (R (R Z7712 u40 40) u104 104) u105 105),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R (R Z4257 u22 22) u26 26) u86 86)⟩⟩,⟨⟨⟨Z35,Z4872,Z35,Z35⟩,⟨Z1142,(R Z5728 u96 96),Z1142,Z1142⟩,⟨(R (R Z2504 u104 104) u110 110),(R (R (R Z6880 u68 68) u110 110) u122 122),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3342⟩,⟨⟨(R Z296 u86 86),Z5053,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5994 u68 68),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u49 Z2719 49),(R (R Z7139 u74 74) u105 105),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3615⟩,⟨⟨Z562,(R (R (R Z5334 u22 22) u26 26) u86 86),Z562,Z562⟩,⟨(R u106 (R u98 Z1753 98) 106),Z6342,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u88 Z2903 88),(R Z7369 u122 122),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3829⟩,⟨⟨(R u79 Z752 79),(R Z5458 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2107 u42 42),(R (R Z6725 u68 68) u105 105),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3183,(R (R (R Z7781 u40 40) u104 104) u122 122),Z3183,Z3183⟩,(R Z4406 u26 26)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4938 u22 22) u26 26) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z5757,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u113 Z2536 113),Z6930,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3397⟩,⟨⟨(R u79 Z335 79),Z5093,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1465,Z6042,Z1465,Z1465⟩,⟨(R Z2775 u22 22),(R Z7177 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3670⟩,⟨⟨(R u15 Z630 15),(R (R Z5359 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1813 u97 97),(R Z6490 u122 122),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R (R Z2991 u26 26) u42 42),Z7567,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,Z3868⟩,⟨⟨(R u79 Z786 79),(R (R Z5537 u26 26) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 Z2275 108),(R (R Z6752 u68 68) u82 82),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R Z3229 u110 110) u122 122),(R (R (R (R Z7822 u40 40) u104 104) u105 105) u122 122),(R (R Z3229 u110 110) u122 122),(R (R Z3229 u110 110) u122 122)⟩,Z4646⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4969 u26 26),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1335 u74 74) u82 82),Z5814,(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨(R u49 Z2598 49),(R (R Z7019 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3467⟩,⟨⟨Z406,Z5153,Z406,Z406⟩,⟨Z1503,(R (R (R Z6142 u40 40) u74 74) u104 104),Z1503,Z1503⟩,⟨(R Z2804 u86 86),(R Z7246 u82 82),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3721⟩,⟨⟨Z682,(R (R Z5378 u22 22) u86 86),Z682,Z682⟩,⟨Z1894,Z6618,Z1894,Z1894⟩,⟨(R u127 Z3063 127),(R (R Z7653 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4010⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z5577 u26 26),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2319,(R (R Z6792 u68 68) u122 122),Z2319,Z2319⟩,(R u127 Z3256 127),Z4759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4818 u26 26),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1038,Z5663,Z1038,Z1038⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6861 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3295 127)⟩,⟨⟨Z269,Z5021,Z269,Z269⟩,⟨Z1383,(R Z5954 u68 68),Z1383,Z1383⟩,⟨(R u84 Z2680 84),(R Z7066 u74 74),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3560⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5313 u22 22) u26 26) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6222 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2860,(R Z7290 u82 82),Z2860,Z2860⟩,Z3794⟩,⟨⟨(R u15 Z739 15),(R (R Z5409 u22 22) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6668 u105 105),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u127 Z3151 127),(R (R (R Z7717 u40 40) u104 104) u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4266 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4894,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1153 u24 24),(R Z5739 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u49 Z2514 49),(R (R Z6897 u74 74) u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3355⟩,⟨⟨Z300,(R (R Z5076 u22 22) u86 86),Z300,Z300⟩,⟨(R u84 Z1428 84),(R (R (R Z6002 u40 40) u68 68) u104 104),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2733 113),(R (R Z7148 u74 74) u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3619⟩,⟨⟨Z576,(R (R (R Z5338 u22 22) u26 26) u86 86),Z576,Z576⟩,⟨Z1765,(R (R Z6424 u40 40) u104 104),Z1765,Z1765⟩,⟨(R u49 Z2920 49),(R Z7392 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3842⟩,⟨⟨Z758,Z5503,Z758,Z758⟩,⟨(R Z2212 u44 44),(R (R (R Z6731 u68 68) u74 74) u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3194,(R Z7791 u110 110),Z3194,Z3194⟩,Z4494⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4942 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1262,Z5784,Z1262,Z1262⟩,⟨(R u49 Z2542 49),(R Z6978 u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3415⟩,⟨⟨(R u79 Z344 79),(R Z5110 u26 26),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1479,Z6070,Z1479,Z1479⟩,⟨(R Z2779 u22 22),(R (R (R Z7195 u40 40) u82 82) u104 104),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3684⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5363 u22 22) u86 86) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1818,(R (R Z6574 u40 40) u104 104),Z1818,Z1818⟩,⟨(R u63 Z3024 63),Z7603,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3878⟩,⟨⟨(R u79 Z793 79),(R (R Z5541 u26 26) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R (R Z6758 u68 68) u82 82) u105 105),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u63 Z3238 63),(R (R Z7830 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4710⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4977 u26 26),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u122 122),Z5854,(R (R (R Z1340 u74 74) u82 82) u122 122),(R (R (R Z1340 u74 74) u82 82) u122 122)⟩,⟨(R u113 Z2622 113),(R Z7025 u105 105),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3493⟩,⟨⟨(R u1 Z415 1),Z5160,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z6153 u74 74) u110 110),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u63 Z2811 63),(R Z7263 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3739⟩,⟨⟨Z689,(R (R Z5382 u22 22) u86 86),Z689,Z689⟩,⟨Z1905,(R (R (R Z6630 u40 40) u104 104) u105 105),Z1905,Z1905⟩,⟨Z3082,(R (R (R Z7667 u40 40) u104 104) u105 105),Z3082,Z3082⟩,(R Z4078 u96 96)⟩,⟨⟨Z935,(R Z5598 u96 96),Z935,Z935⟩,⟨(R Z2345 u110 110),(R (R Z6812 u68 68) u105 105),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u127 Z3260 127),(R (R Z4786 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4850 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1065,(R Z5716 u96 96),Z1065,Z1065⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6866 u40 40) u68 68) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3317⟩,⟨⟨Z277,Z5026,Z277,Z277⟩,⟨Z1390,(R (R Z5959 u68 68) u74 74),Z1390,Z1390⟩,⟨(R u84 Z2689 84),(R (R (R Z7100 u40 40) u74 74) u104 104),(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3578⟩,⟨⟨(R u79 Z539 79),(R (R Z5323 u22 22) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1630 u24 24),(R (R Z6232 u82 82) u122 122),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7325 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3810⟩,⟨⟨(R u79 Z744 79),(R (R Z5414 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2002 u40 40),(R (R Z6698 u110 110) u122 122),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3162 127),(R (R Z7729 u110 110) u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4282 u22 22) u86 86)⟩⟩,⟨⟨⟨Z88,(R Z4910 u96 96),Z88,Z88⟩,⟨(R u88 Z1161 88),(R Z5747 u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u113 Z2525 113),(R Z6909 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3373⟩,⟨⟨(R u15 Z315 15),(R (R Z5080 u22 22) u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u84 Z1440 84),(R (R Z6014 u68 68) u110 110),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2744 113),(R (R (R Z7155 u40 40) u74 74) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3647⟩,⟨⟨(R u108 Z601 108),(R (R Z5346 u22 22) u86 86),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1785,Z6458,Z1785,Z1785⟩,⟨(R u113 Z2953 113),(R (R Z7437 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3849⟩,⟨⟨(R u15 Z762 15),(R Z5517 u26 26),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u108 Z2225 108),(R (R Z6739 u68 68) u74 74),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3201,(R (R Z7800 u40 40) u104 104),Z3201,Z3201⟩,(R Z4534 u96 96)⟩⟩,⟨⟨⟨Z152,(R (R Z4947 u22 22) u86 86),Z152,Z152⟩,⟨Z1274,Z5795,Z1274,Z1274⟩,⟨(R u49 Z2548 49),(R Z6991 u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3434⟩,⟨⟨Z364,Z5118,Z364,Z364⟩,⟨Z1483,(R Z6080 u105 105),Z1483,Z1483⟩,⟨Z2790,(R (R (R Z7220 u40 40) u82 82) u104 104),Z2790,Z2790⟩,Z3699⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5368 u22 22) u86 86) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u108 Z1852 108),Z6590,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u127 Z3045 127),(R (R Z7616 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3883⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5547 u26 26),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R (R Z6763 u68 68) u82 82) u122 122),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3248 127),(R (R Z7838 u105 105) u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4738⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4987,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1355,Z5865,Z1355,Z1355⟩,⟨(R u113 Z2633 113),(R (R Z7033 u110 110) u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3500⟩,⟨⟨(R u65 Z446 65),Z5164,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1545,(R Z6162 u74 74),Z1545,Z1545⟩,⟨(R u63 Z2824 63),(R (R (R (R Z7272 u40 40) u82 82) u104 104) u105 105),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3759⟩,⟨⟨Z695,(R (R Z5387 u22 22) u86 86),Z695,Z695⟩,⟨(R Z1920 u97 97),(R (R (R Z6638 u40 40) u104 104) u110 110),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R Z3096 u44 44),(R (R (R Z7672 u40 40) u104 104) u122 122),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R Z4127 u22 22) u86 86)⟩,⟨⟨(R u84 Z948 84),(R Z5606 u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2356,(R (R (R Z6822 u40 40) u68 68) u104 104),Z2356,Z2356⟩,(R u63 Z3265 63),(R (R Z4790 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4857 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1074 u86 86),(R Z5721 u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6872 u68 68) u105 105),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3324⟩,⟨⟨Z288,Z5048,Z288,Z288⟩,⟨Z1400,(R Z5968 u68 68),Z1400,Z1400⟩,⟨Z2700,(R (R (R Z7121 u40 40) u74 74) u104 104),Z2700,Z2700⟩,Z3595⟩,⟨⟨(R u79 Z551 79),(R (R (R (R Z5329 u22 22) u26 26) u86 86) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6292 u122 122),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u88 Z2889 88),Z7351,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3817⟩,⟨⟨(R u79 Z748 79),(R (R Z5420 u26 26) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2027 u104 104),(R (R Z6714 u68 68) u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3166 127),(R (R Z7769 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4302 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4917,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1181,(R Z5751 u96 96),Z1181,Z1181⟩,⟨(R u113 Z2530 113),(R Z6914 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3382⟩,⟨⟨Z323,(R (R Z5085 u22 22) u86 86),Z323,Z323⟩,⟨Z1453,(R (R Z6026 u68 68) u122 122),Z1453,Z1453⟩,⟨Z2756,(R (R Z7161 u74 74) u105 105),Z2756,Z2756⟩,Z3661⟩,⟨⟨(R u15 Z619 15),(R (R Z5351 u22 22) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1800,(R Z6470 u105 105),Z1800,Z1800⟩,⟨(R Z2987 u26 26),(R (R Z7471 u40 40) u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3861⟩,⟨⟨(R u15 Z766 15),(R (R Z5532 u26 26) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z6745 u68 68) u74 74),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R Z3225 u122 122),(R Z7816 u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩,(R Z4550 u96 96)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4951 u22 22) u86 86),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1285,Z5809,Z1285,Z1285⟩,⟨(R u113 (R u98 Z2573 98) 113),(R Z7012 u110 110),(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,Z3460⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5144 u96 96),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1496,(R Z6122 u74 74),Z1496,Z1496⟩,⟨Z2800,(R Z7236 u82 82),Z2800,Z2800⟩,Z3706⟩,⟨⟨Z671,(R (R (R Z5372 u22 22) u86 86) u96 96),Z671,Z671⟩,⟨Z1879,(R (R Z6602 u40 40) u104 104),Z1879,Z1879⟩,⟨(R u127 Z3056 127),(R (R Z7636 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z3911 u22 22) u86 86)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5558 u26 26),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 Z2293 108),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u127 Z3252 127),(R Z7849 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩,Z4749⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5007 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1366,Z5870,Z1366,Z1366⟩,⟨Z2645,(R (R Z7045 u74 74) u82 82),Z2645,Z2645⟩,Z3521⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z5184,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z6174 u82 82),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u127 Z2841 127),(R (R (R (R Z7277 u40 40) u82 82) u104 104) u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3763⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R (R Z5393 u22 22) u86 86),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨Z1932,(R (R Z6646 u40 40) u104 104),Z1932,Z1932⟩,⟨(R u108 Z3114 108),(R Z7687 u122 122),(R u108 Z3114 108),(R u108 Z3114 108)⟩,Z4170⟩,⟨⟨(R u84 Z953 84),Z5619,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2363,(R Z6837 u68 68),Z2363,Z2363⟩,(R u63 Z3270 63),(R (R Z4795 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4815 u26 26) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5644,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2401,(R (R (R Z6856 u40 40) u68 68) u104 104),Z2401,Z2401⟩,(R u127 Z3291 127)⟩,⟨⟨Z256,Z5015,Z256,Z256⟩,⟨Z1377,Z5918,Z1377,Z1377⟩,⟨(R Z2669 u20 20),(R (R Z7051 u74 74) u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3543⟩,⟨⟨(R u15 Z513 15),Z5189,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2852 127),(R (R Z7287 u82 82) u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3773⟩,⟨⟨(R u15 Z728 15),(R (R Z5406 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u98 Z1957 98),(R (R Z6658 u105 105) u110 110),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u63 Z3128 63),(R (R (R Z7714 u40 40) u104 104) u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R (R Z4258 u22 22) u26 26) u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1148,(R Z5729 u96 96),Z1148,Z1148⟩,⟨(R u49 Z2509 49),(R (R Z6882 u68 68) u122 122),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3345⟩,⟨⟨(R Z297 u86 86),(R (R Z5073 u22 22) u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u84 Z1422 84),(R Z5996 u68 68),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u113 Z2727 113),(R (R Z7141 u74 74) u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3616⟩,⟨⟨Z565,(R (R (R Z5335 u22 22) u26 26) u86 86),Z565,Z565⟩,⟨(R u106 (R u98 Z1755 98) 106),(R Z6346 u122 122),(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R Z2906 u104 104),(R (R (R Z7377 u40 40) u104 104) u105 105),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3830⟩,⟨⟨(R u79 Z753 79),(R Z5461 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2108 u42 42),(R (R Z6727 u68 68) u110 110),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3184,(R (R Z7783 u105 105) u110 110),Z3184,Z3184⟩,(R Z4410 u26 26)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4939 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1235,Z5760,Z1235,Z1235⟩,⟨(R u113 Z2538 113),Z6960,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3399⟩,⟨⟨(R u79 Z340 79),(R (R Z5104 u26 26) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1470,Z6050,Z1470,Z1470⟩,⟨(R Z2776 u22 22),(R Z7179 u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3680⟩,⟨⟨(R u15 Z632 15),(R (R Z5360 u22 22) u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1814 u97 97),(R Z6492 u122 122),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z3018,(R Z7584 u110 110),Z3018,Z3018⟩,Z3874⟩,⟨⟨(R u79 Z788 79),(R (R Z5538 u26 26) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 Z2277 108),(R (R Z6755 u68 68) u82 82),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u63 Z3232 63),(R (R (R Z7827 u40 40) u104 104) u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4682⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4970 u26 26),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1336 u82 82) u122 122),Z5831,(R (R Z1336 u82 82) u122 122),(R (R Z1336 u82 82) u122 122)⟩,⟨(R u49 Z2609 49),(R (R Z7020 u40 40) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3488⟩,⟨⟨(R u1 Z408 1),Z5156,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1504,(R (R (R Z6143 u40 40) u74 74) u104 104),Z1504,Z1504⟩,⟨(R Z2805 u86 86),(R (R (R Z7258 u40 40) u82 82) u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3724⟩,⟨⟨Z683,(R (R Z5379 u22 22) u86 86),Z683,Z683⟩,⟨Z1896,Z6622,Z1896,Z1896⟩,⟨Z3068,(R Z7654 u105 105),Z3068,Z3068⟩,Z4038⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5580 u26 26),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R (R Z2342 u105 105) u110 110),(R Z6807 u68 68),(R (R Z2342 u105 105) u110 110),(R (R Z2342 u105 105) u110 110)⟩,(R u127 Z3257 127),Z4764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4822 u26 26),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1044 u22 22),(R Z5708 u96 96),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6862 u68 68) u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z270 u22 22),Z5023,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1387,(R Z5956 u68 68),Z1387,Z1387⟩,⟨(R u84 Z2682 84),(R Z7073 u74 74),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3572⟩,⟨⟨(R u15 Z524 15),(R (R (R Z5316 u22 22) u86 86) u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1627 u24 24),(R Z6225 u82 82),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2880 u40 40),(R (R Z7291 u82 82) u122 122),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3795⟩,⟨⟨(R u15 Z741 15),(R (R Z5411 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1977,(R (R Z6670 u105 105) u122 122),Z1977,Z1977⟩,⟨(R u127 Z3152 127),(R Z7721 u105 105),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R (R Z4270 u22 22) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4897,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1154 u24 24),(R Z5740 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u49 Z2515 49),(R Z6898 u74 74),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3357⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5077 u22 22) u86 86) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u84 Z1429 84),(R (R (R Z6004 u40 40) u68 68) u104 104),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2738 113),(R Z7149 u74 74),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3620⟩,⟨⟨Z579,(R (R (R Z5339 u22 22) u26 26) u86 86),Z579,Z579⟩,⟨Z1770,(R Z6426 u105 105),Z1770,Z1770⟩,⟨(R u49 Z2921 49),(R Z7396 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3843⟩,⟨⟨(R u15 Z759 15),Z5504,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2214 u44 44),(R (R Z6733 u68 68) u74 74),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3195,(R Z7795 u122 122),Z3195,Z3195⟩,(R Z4514 u96 96)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4943 u22 22) u86 86),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1264,Z5785,Z1264,Z1264⟩,⟨(R u49 Z2543 49),(R Z6981 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3417⟩,⟨⟨(R u79 Z346 79),(R Z5111 u26 26),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1480,(R (R Z6074 u40 40) u104 104),Z1480,Z1480⟩,⟨Z2781,(R Z7199 u82 82),Z2781,Z2781⟩,Z3686⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5364 u22 22) u86 86) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1828,(R Z6578 u105 105),Z1828,Z1828⟩,⟨(R u63 Z3025 63),(R (R (R Z7612 u40 40) u104 104) u105 105),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3880⟩,⟨⟨(R Z810 u96 96),(R Z5542 u26 26),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R (R Z6760 u68 68) u82 82) u110 110),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u63 Z3241 63),(R (R (R Z7831 u40 40) u104 104) u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4718⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4980 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1341,Z5856,Z1341,Z1341⟩,⟨(R u113 Z2623 113),(R (R Z7026 u105 105) u122 122),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3495⟩,⟨⟨(R u1 Z421 1),Z5161,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1532,(R (R Z6154 u74 74) u110 110),Z1532,Z1532⟩,⟨(R u63 Z2814 63),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3747⟩,⟨⟨Z690,(R (R Z5384 u22 22) u86 86),Z690,Z690⟩,⟨Z1911,(R (R (R Z6631 u40 40) u104 104) u105 105),Z1911,Z1911⟩,⟨Z3086,(R (R (R Z7669 u40 40) u104 104) u110 110),Z3086,Z3086⟩,Z4106⟩,⟨⟨Z936,(R Z5599 u96 96),Z936,Z936⟩,⟨Z2350,(R (R Z6814 u68 68) u110 110),Z2350,Z2350⟩,(R u127 Z3261 127),(R (R Z4787 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4854 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1070 u86 86),(R Z5717 u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3318⟩,⟨⟨Z282,Z5027,Z282,Z282⟩,⟨Z1392,(R (R Z5961 u68 68) u82 82),Z1392,Z1392⟩,⟨(R u84 Z2691 84),(R (R Z7103 u74 74) u110 110),(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3582⟩,⟨⟨(R u79 Z543 79),(R (R Z5325 u22 22) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1631 u24 24),(R (R Z6266 u40 40) u104 104),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7330,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3811⟩,⟨⟨(R u79 Z745 79),(R (R Z5415 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2016,(R Z6706 u122 122),Z2016,Z2016⟩,⟨(R u127 Z3163 127),Z7730,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4290 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4911,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1162 88),(R Z5748 u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u113 Z2526 113),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3375⟩,⟨⟨(R u15 Z317 15),(R (R Z5082 u22 22) u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1443 u96 96),(R Z6018 u68 68),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2745 113),(R (R (R Z7156 u40 40) u74 74) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3649⟩,⟨⟨(R u108 Z610 108),(R (R Z5348 u22 22) u86 86),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1788,Z6462,Z1788,Z1788⟩,⟨(R u113 Z2956 113),(R Z7467 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3854⟩,⟨⟨(R u15 Z763 15),(R Z5518 u26 26),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2241 u105 105),(R (R Z6740 u68 68) u74 74),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3212,(R (R (R Z7802 u40 40) u104 104) u122 122),Z3212,Z3212⟩,(R Z4538 u96 96)⟩⟩,⟨⟨⟨Z159,(R (R Z4948 u22 22) u86 86),Z159,Z159⟩,⟨Z1280,Z5802,Z1280,Z1280⟩,⟨(R u49 Z2550 49),(R (R Z7002 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3437⟩,⟨⟨(R Z374 u24 24),(R Z5139 u96 96),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1490,(R Z6085 u110 110),Z1490,Z1490⟩,⟨Z2791,(R (R (R Z7231 u40 40) u82 82) u104 104),Z2791,Z2791⟩,Z3701⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5369 u22 22) u86 86) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u108 (R u98 Z1858 98) 108),Z6594,(R u108 (R u98 Z1858 98) 108),(R u108 (R u98 Z1858 98) 108)⟩,⟨(R u127 Z3049 127),(R (R (R Z7617 u40 40) u104 104) u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3884⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5550 u26 26),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 Z2285 108),(R (R Z6775 u68 68) u110 110),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u127 Z3249 127),(R Z7840 u105 105),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4740 u96 96)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4988,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1356,Z5867,Z1356,Z1356⟩,⟨(R u113 Z2634 113),(R Z7035 u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3505⟩,⟨⟨(R u65 Z449 65),Z5178,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z6164 u74 74),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u63 Z2826 63),(R (R (R (R Z7274 u40 40) u82 82) u104 104) u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3760⟩,⟨⟨Z705,(R (R Z5388 u22 22) u86 86),Z705,Z705⟩,⟨(R Z1922 u97 97),(R (R (R Z6640 u40 40) u104 104) u110 110),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R Z3097 u44 44),(R Z7676 u105 105),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R Z4146 u96 96)⟩,⟨⟨(R u84 Z950 84),Z5608,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2357,(R Z6831 u68 68),Z2357,Z2357⟩,(R u63 Z3267 63),(R (R Z4791 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4858 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1075,(R Z5722 u96 96),Z1075,Z1075⟩,⟨(R Z2477 u44 44),(R (R (R Z6873 u68 68) u105 105) u122 122),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3325⟩,⟨⟨Z291,Z5050,Z291,Z291⟩,⟨Z1401,(R Z5970 u68 68),Z1401,Z1401⟩,⟨(R u49 Z2706 49),(R (R Z7124 u74 74) u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3602⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5330 u22 22) u26 26) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u106 (R u98 Z1749 98) 106),Z6318,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R u88 Z2892 88),(R (R Z7363 u40 40) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3823⟩,⟨⟨(R u79 Z749 79),(R Z5427 u26 26),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2028 u104 104),(R Z6718 u68 68),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3175,(R (R (R Z7776 u40 40) u104 104) u105 105),Z3175,Z3175⟩,(R (R Z4306 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4918,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5753,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u113 Z2531 113),(R (R Z6916 u82 82) u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3392⟩,⟨⟨(R u79 Z328 79),(R (R Z5086 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1454,(R (R Z6028 u68 68) u122 122),Z1454,Z1454⟩,⟨Z2761,(R (R Z7167 u74 74) u110 110),Z2761,Z2761⟩,Z3665⟩,⟨⟨(R u15 Z620 15),(R (R (R Z5352 u22 22) u86 86) u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1808,(R Z6478 u110 110),Z1808,Z1808⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z7472 u40 40) u104 104),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,Z3863⟩,⟨⟨(R u15 Z767 15),(R (R Z5533 u26 26) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z6746 u68 68) u74 74),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R (R Z3226 u110 110) u122 122),(R (R (R (R Z7819 u40 40) u104 104) u105 105) u110 110),(R (R Z3226 u110 110) u122 122),(R (R Z3226 u110 110) u122 122)⟩,Z4570⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4962,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1286,Z5810,Z1286,Z1286⟩,⟨(R u49 Z2595 49),(R Z7015 u122 122),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3463⟩,⟨⟨(R u88 Z382 88),(R Z5146 u96 96),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1497,(R Z6134 u74 74),Z1497,Z1497⟩,⟨(R Z2801 u86 86),(R (R Z7237 u82 82) u122 122),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3716⟩,⟨⟨Z676,(R (R Z5373 u22 22) u86 86),Z676,Z676⟩,⟨Z1885,(R (R Z6604 u40 40) u104 104),Z1885,Z1885⟩,⟨(R u127 Z3057 127),(R Z7639 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z3986 u22 22) u86 86)⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5563 u26 26),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2295,(R (R Z6787 u68 68) u105 105),Z2295,Z2295⟩,⟨(R u127 Z3253 127),(R (R Z7850 u110 110) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R (R Z4752 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5008 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1369,Z5871,Z1369,Z1369⟩,⟨Z2647,(R (R (R (R Z7046 u40 40) u74 74) u82 82) u104 104),Z2647,Z2647⟩,Z3524⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z5185,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1553,(R Z6198 u82 82),Z1553,Z1553⟩,⟨(R u127 Z2846 127),(R (R (R Z7279 u82 82) u105 105) u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3764⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R (R Z5395 u22 22) u86 86),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨Z1933,(R (R Z6648 u40 40) u104 104),Z1933,Z1933⟩,⟨(R u108 Z3116 108),(R (R Z7698 u40 40) u104 104),(R u108 Z3116 108),(R u108 Z3116 108)⟩,Z4174⟩,⟨⟨Z960,Z5620,Z960,Z960⟩,⟨Z2364,(R Z6848 u68 68),Z2364,Z2364⟩,(R u63 Z3271 63),(R (R Z4796 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22789 ok22789)
