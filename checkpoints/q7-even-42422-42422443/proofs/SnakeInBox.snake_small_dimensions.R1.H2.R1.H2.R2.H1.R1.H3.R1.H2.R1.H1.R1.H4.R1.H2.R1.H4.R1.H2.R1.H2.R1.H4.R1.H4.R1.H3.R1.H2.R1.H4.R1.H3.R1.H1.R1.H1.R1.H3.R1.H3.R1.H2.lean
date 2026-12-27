import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s25067 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1134996725959720976) (lf 57349) (lf 57349)) (node (lf 32438747488267) (lf 1116994970222805032) (lf 32438747488267) (lf 32438747488267)) (node (lf 14698569875) (lf 1044909887320129544) (lf 14698569875) (lf 14698569875)) (node (lf 66528305946681) (lf 108863999754296) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1138699) (lf 963877535123947578) (lf 1138699) (lf 1138699)) (node (lf 303125) (lf 7379562422871689527354) (lf 303125) (lf 303125)) (node (lf 139103322218701) (lf 7453376395475658784780) (lf 139103322218701) (lf 139103322218701)) (lf 2023663)) (node (node (lf 10805715081) (lf 963856091828633616) (lf 10805715081) (lf 10805715081)) (node (lf 17248559289) (lf 8855446071655795523656) (lf 17248559289) (lf 17248559289)) (node (lf 1892455) (lf 720916) (lf 1892455) (lf 1892455)) (lf 3326245)) (node (node (lf 1564833) (lf 1008901984512376878) (lf 1564833) (lf 1564833)) (node (lf 1663051) (lf 105014367191076) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 8560280132286187012132) (lf 16175194347) (lf 16175194347)) (lf 3178845))) (node (node (node (lf 1597575) (lf 123156242333792) (lf 1597575) (lf 1597575)) (node (lf 1351821) (lf 1117002666804314152) (lf 1351821) (lf 1351821)) (node (lf 103367511432038389123694614) (lf 882780301003620360) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9445854497302812360888) (lf 8117477227315245695044) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 42332338626571) (lf 1008913531800387648) (lf 42332338626571) (lf 42332338626571)) (node (lf 9076653869361651925158) (lf 9298167921729048674362) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827023) (lf 1044912086343942156) (lf 1827023) (lf 1827023)) (lf 8657838145)) (node (node (lf 3691175943) (lf 9150368766067990708240) (lf 3691175943) (lf 3691175943)) (node (lf 11953940561512599404548) (lf 9150593979034708475980) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 62129454227497) (lf 91270471270436) (lf 62129454227497) (lf 62129454227497)) (lf 3506479)) (node (node (lf 12953329821) (lf 963875883843240000) (lf 12953329821) (lf 12953329821)) (node (lf 8043708269824413548682) (lf 14966734898) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17248952553) (lf 8560172046994641551398) (lf 17248952553) (lf 17248952553)) (lf 3211625))) (node (node (node (lf 4630814725) (lf 123156241842216) (lf 4630814725) (lf 4630814725)) (node (lf 1974447) (lf 1135026961187029032) (lf 1974447) (lf 1974447)) (node (lf 104576584825608357357961242) (lf 6125057699778824273932) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 13288276038) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537246853) (lf 963882483530252364) (lf 10537246853) (lf 10537246853)) (node (lf 136902151184567) (lf 9298077853035035983936) (lf 136902151184567) (lf 136902151184567)) (node (lf 876647) (lf 11140382740) (lf 876647) (lf 876647)) (lf 3285391)) (node (node (lf 12349259912) (lf 8265042144118633463824) (lf 12349259912) (lf 12349259912)) (node (lf 127008023060679) (lf 738665112055087112) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835899593) (lf 828752497295687716) (lf 136904835899593) (lf 136904835899593)) (lf 3227973)) (node (node (lf 1466531) (lf 1008918477186793548) (lf 1466531) (lf 1466531)) (node (lf 12249124504285601153036) (lf 14966898758) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8389599349) (lf 134151828045866) (lf 8389599349) (lf 8389599349)) (lf 3252619))) (node (node (node (lf 13355835527) (lf 864791194952532022) (lf 13355835527) (lf 13355835527)) (node (lf 1089973376418857106) (lf 9298059828740921819182) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332555817037) (lf 97865930522636) (lf 53332555817037) (lf 53332555817037)) (node (lf 140754468896988) (lf 134154512400466) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 13892706443) (lf 1080987068958376032) (lf 13892706443) (lf 13892706443)) (node (lf 9224227823600260169882) (lf 9298239982621621616704) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8929278100447367282850) (lf 13153894420) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326221)) (node (node (lf 121506840682637) (lf 102265050841128) (lf 121506840682637) (lf 121506840682637)) (node (lf 48933166948361) (lf 122607492284436) (lf 48933166948361) (lf 48933166948361)) (node (lf 16846250155) (lf 9002902910864219226148) (lf 16846250155) (lf 16846250155)) (lf 3408207)) (node (node (lf 1035927981531652258) (lf 1135039057962696816) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1071978770998051014) (lf 1564780) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986667575) (lf 909824988512075826) (lf 7986667575) (lf 7986667575)) (lf 3539327)))) (node (node (node (node (lf 90119) (lf 95668451639342) (lf 90119) (lf 90119)) (node (lf 90068884532267569981440010) (lf 963875879145439272) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16443482323) (lf 90169080578056) (lf 16443482323) (lf 16443482323)) (node (lf 113643749955258445950812216) (lf 12348751928) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5033517067) (lf 1116994973108994106) (lf 5033517067) (lf 5033517067)) (node (lf 1499191) (lf 8265006138411358617658) (lf 1499191) (lf 1499191)) (node (lf 14832738461) (lf 111060070252556) (lf 14832738461) (lf 14832738461)) (lf 1958079)) (node (node (lf 5570207763) (lf 1134992877669023760) (lf 5570207763) (lf 5570207763)) (node (lf 581699) (lf 9298239987019668127816) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 16375513108) (lf 6912794663) (lf 6912794663)) (lf 3309863)) (node (node (lf 1564827) (lf 918834390011314230) (lf 1564827) (lf 1564827)) (node (lf 50033081278475) (lf 801731999512805414) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943823) (lf 6567806593440074252326) (lf 16040943823) (lf 16040943823)) (lf 3375457))) (node (node (node (lf 1597587) (lf 136352529350776) (lf 1597587) (lf 1597587)) (node (lf 11142328850567594852366) (lf 981896874993221672) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1108007568553853078) (lf 909801897425715208) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410180968632) (lf 127556503011396) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1207006482650996746) (lf 1116999922857476160) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 1515577) (lf 7896107289032050409536) (lf 1515577) (lf 1515577)) (node (lf 106390194929471084095537184) (lf 990868891083964428) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 17249050817)) (node (node (lf 1499287) (lf 9297978747454954586128) (lf 1499287) (lf 1499287)) (node (lf 15369609413) (lf 8265123247394833252438) (lf 15369609413) (lf 15369609413)) (node (lf 62129453998121) (lf 93469494558756) (lf 62129453998121) (lf 62129453998121)) (lf 3473719)) (node (node (lf 1843361) (lf 1116998271174115392) (lf 1843361) (lf 1843361)) (node (lf 1679437) (lf 1099000916571226162) (lf 1679437) (lf 1679437)) (node (lf 7718199347) (lf 11140792358) (lf 7718199347) (lf 7718199347)) (lf 3195245))) (node (node (node (lf 11074117765) (lf 136350381572136) (lf 11074117765) (lf 11074117765)) (node (lf 1974417) (lf 1117024657037197352) (lf 1974417) (lf 1974417)) (node (lf 121510733439131) (lf 7453223273088327909388) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732019293) (lf 108858899628102) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 7526974222789667537028) (lf 1117004870861127756) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1531963) (lf 8855365002464456196160) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 882803388063301652) (lf 1990885) (lf 1990885)) (lf 3350935)) (node (node (lf 6107389979) (lf 7896125277042280857616) (lf 6107389979) (lf 6107389979)) (node (lf 7896134315035445444742) (lf 1004411577682149384) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1080992019110461640) (lf 9002839860469435924516) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3162439)) (node (node (lf 10773348921001831055364) (lf 1080977170736480334) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 121509793849485) (lf 13556768842) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980549875) (lf 1098971775352274986) (lf 16980549875) (lf 16980549875)) (lf 3473785))) (node (node (node (lf 1122313) (lf 918841538581725238) (lf 1122313) (lf 1122313)) (node (lf 417829) (lf 7527136373262611120182) (lf 417829) (lf 417829)) (node (lf 1567305453124927564) (lf 101164465455116) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 1007727) (lf 16375513176) (lf 1007727) (lf 1007727))) (node (node (lf 7600842263877932630150) (lf 1135030264486920288) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1024065) (lf 8265060189303468556360) (lf 1024065) (lf 1024065)) (node (lf 7047258149) (lf 107759387836436) (lf 7047258149) (lf 7047258149)) (lf 3490065)) (node (node (lf 990879889489084556) (lf 117658213859368) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12101532535098123534344) (lf 1826836) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 68727060930637) (lf 8117477209723059650596) (lf 68727060930637) (lf 68727060930637)) (lf 3539279)) (node (node (lf 22542605918217) (lf 900815587817930792) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092016033906830) (lf 16375513183) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130743) (lf 11946262578) (lf 16712130743) (lf 16712130743)) (lf 89619861667856)))) (node (node (node (node (lf 1106053) (lf 105564056289344) (lf 1106053) (lf 1106053)) (node (lf 12550758539) (lf 1116998268757737512) (lf 12550758539) (lf 12550758539)) (node (lf 14765670596) (lf 93467615510536) (lf 14765670596) (lf 14765670596)) (node (lf 136905775554793) (lf 134152767569976) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 13624254603) (lf 918839888039215168) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407757334) (lf 7527172404258653405242) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826911) (lf 115458116829196) (lf 1826911) (lf 1826911)) (lf 8658067569)) (node (node (lf 12013723795) (lf 900799095143464976) (lf 12013723795) (lf 12013723795)) (node (lf 1630403) (lf 9150512914241415659596) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 127550328864788) (lf 15638257831) (lf 15638257831)) (lf 3162411)) (node (node (lf 1826967) (lf 963872585308356666) (lf 1826967) (lf 1826967)) (node (lf 99740291233317385788735498) (lf 12819152934) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040714415) (lf 801731999043043366) (lf 16040714415) (lf 16040714415)) (lf 3490145))) (node (node (node (lf 1409359877) (lf 100059182333987) (lf 1409359877) (lf 1409359877)) (node (lf 16040452267) (lf 1135019264605519912) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882121) (lf 127552476479496) (lf 66526426882121) (lf 66526426882121)) (node (lf 8255135803) (lf 990899676335767620) (lf 8255135803) (lf 8255135803))) (node (node (lf 112709673787531) (lf 963880282359513160) (lf 112709673787531) (lf 112709673787531)) (node (lf 35737953558569) (lf 9150485886046581620800) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709958095008) (lf 747687700647411732) (lf 123709958095008) (lf 123709958095008)) (lf 17248952545)) (node (node (lf 12282159239) (lf 7600923328666862616592) (lf 12282159239) (lf 12282159239)) (node (lf 47834058006599) (lf 9298276023513268551766) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807751456828358694338600) (lf 7305712384087305895972) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3375425)) (node (node (lf 1335331) (lf 981894680399265864) (lf 1335331) (lf 1335331)) (node (lf 59929625469003) (lf 1004411581708681284) (lf 59929625469003) (lf 59929625469003)) (node (lf 16443662515) (lf 1044926379995103270) (lf 16443662515) (lf 16443662515)) (lf 3285391))) (node (node (node (lf 2617319431) (lf 837765199141748782) (lf 2617319431) (lf 2617319431)) (node (lf 3959873587) (lf 8043645202929371578414) (lf 3959873587) (lf 3959873587)) (node (lf 120410684874907) (lf 6789149493632830849036) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419804) (lf 127556905664586) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3154255887) (lf 1008923977362178134) (lf 3154255887) (lf 3154255887)) (node (lf 102816351084699) (lf 8265123235300205346880) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 97862440861716) (lf 1990887) (lf 1990887)) (lf 3227913)) (node (node (lf 14698127515) (lf 9298086833846011674640) (lf 14698127515) (lf 14698127515)) (node (lf 1646665) (lf 1099000913752653832) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 8117450188125295378468) (lf 1925227) (lf 1925227)) (lf 3342663)) (node (node (lf 30239321546759) (lf 1117010365802020950) (lf 30239321546759) (lf 30239321546759)) (node (lf 112713499443340) (lf 14093639762) (lf 112713499443340) (lf 112713499443340)) (node (lf 16980549861) (lf 8560118010396182773810) (lf 16980549861) (lf 16980549861)) (lf 3219847))) (node (node (node (lf 9740205138888510980100) (lf 1008913531129298998) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7852154917) (lf 8855301946572114755638) (lf 7852154917) (lf 7852154917)) (node (lf 16980353243) (lf 7453367388276404027404) (lf 16980353243) (lf 16980353243)) (node (lf 2105591) (lf 15570141288) (lf 2105591) (lf 2105591))) (node (node (lf 1224988445433233416) (lf 1135043458626453624) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 516143) (lf 8855365006862502707272) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 1098987168514752532) (lf 7852564549) (lf 7852564549)) (lf 3277077)) (node (node (lf 270359) (lf 136349911810088) (lf 270359) (lf 270359)) (node (lf 128106595147913) (lf 1004400584444756004) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429788191944845590604) (lf 120957285662756) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3277139)) (node (node (lf 57727112241161) (lf 864791188308672552) (lf 57727112241161) (lf 57727112241161)) (node (lf 63228026183699) (lf 7453115184498247565320) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577781943) (lf 1044932977064869938) (lf 16577781943) (lf 16577781943)) (lf 837759150552727568)))) (node (node (node (node (lf 1597573) (lf 112160655638595) (lf 1597573) (lf 1597573)) (node (lf 129205167022219) (lf 963880277192015912) (lf 129205167022219) (lf 129205167022219)) (node (lf 1761367) (lf 7305793433487435923464) (lf 1761367) (lf 1761367)) (node (lf 141303956283577) (lf 108864805060676) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13624369291) (lf 963877535526600768) (lf 13624369291) (lf 13624369291)) (node (lf 101717107859607) (lf 8265060181606887161914) (lf 101717107859607) (lf 101717107859607)) (node (lf 778319) (lf 9396125708) (lf 778319) (lf 778319)) (lf 8658034785)) (node (node (lf 14161436819) (lf 1134986279256391696) (lf 14161436819) (lf 14161436819)) (node (lf 11953940561512800755778) (lf 8265123241897275113548) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16577781927) (lf 1099005860212703252) (lf 16577781927) (lf 16577781927)) (lf 3326251)) (node (node (lf 4362346513) (lf 1135009371148746810) (lf 4362346513) (lf 4362346513)) (node (lf 129207314784459) (lf 14966669354) (lf 129207314784459) (lf 129207314784459)) (node (lf 1657395039200723052) (lf 101166210285606) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3228003))) (node (node (node (lf 2483134469) (lf 109964249595944) (lf 2483134469) (lf 2483134469)) (node (lf 131403384971431) (lf 1117010363385823272) (lf 131403384971431) (lf 131403384971431)) (node (lf 1794139) (lf 1044909887320686600) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 990899677409542212) (lf 16980598971) (lf 16980598971))) (node (node (lf 9731940485) (lf 1008916280780783688) (lf 9731940485) (lf 9731940485)) (node (lf 8120705081) (lf 8043699256020504772672) (lf 8120705081) (lf 8120705081)) (node (lf 843877) (lf 90165859352596) (lf 843877) (lf 843877)) (lf 3187075)) (node (node (lf 12416458889) (lf 8855301925681393827856) (lf 12416458889) (lf 12416458889)) (node (lf 98531217821732469624815622) (lf 9298240000213807661152) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404873) (lf 8560090981101837107236) (lf 132506789404873) (lf 132506789404873)) (lf 3522881)) (node (node (lf 417827) (lf 1135017067730141256) (lf 417827) (lf 417827)) (node (lf 51132458639373) (lf 1099000917779185732) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846315699) (lf 9002893906963499352106) (lf 16846315699) (lf 16846315699)) (lf 3457393))) (node (node (node (lf 10134560903) (lf 1080959579020197934) (lf 10134560903) (lf 10134560903)) (node (lf 133603213598867) (lf 7896107279136445759534) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675162) (lf 8560036924712169029644) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140754468946164) (lf 990902975944425546) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 9731956871) (lf 1008926176385433690) (lf 9731956871) (lf 9731956871)) (node (lf 855786745484361882) (lf 8855446067257749012544) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925283) (lf 990893079265738772) (lf 1925283) (lf 1925283)) (lf 3195149)) (node (node (lf 14698111115) (lf 9150666003643397701648) (lf 14698111115) (lf 14698111115)) (node (lf 57730333745223) (lf 14966423564) (lf 57730333745223) (lf 57730333745223)) (node (lf 7181262891) (lf 108862657576996) (lf 7181262891) (lf 7181262891)) (lf 3244363)) (node (node (lf 88859811120685952352403462) (lf 1135026963334791258) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 14764728412) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 882803389405626418) (lf 8121147479) (lf 8121147479)) (lf 3506557))) (node (node (node (lf 9731907717) (lf 900827140340645946) (lf 9731907717) (lf 9731907717)) (node (lf 958521) (lf 8265060179407863906358) (lf 958521) (lf 958521)) (node (lf 139103053766813) (lf 8117450174931155845132) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056439) (lf 127550597431384) (lf 2056439) (lf 2056439))) (node (node (lf 9731956877) (lf 837755302262030352) (lf 9731956877) (lf 9731956877)) (node (lf 1564847) (lf 9298122893429356281928) (lf 1564847) (lf 1564847)) (node (lf 15638241445) (lf 990902974870536212) (lf 15638241445) (lf 15638241445)) (lf 3178789)) (node (node (lf 86441664369572614215221262) (lf 900815593455288366) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1044945627757707400) (lf 11006631972) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584211047) (lf 945846087607533604) (lf 7584211047) (lf 7584211047)) (lf 3277145)) (node (node (lf 57728185999369) (lf 1135007169977434152) (lf 57728185999369) (lf 57728185999369)) (node (lf 14698602707) (lf 747672307484491784) (lf 14698602707) (lf 14698602707)) (node (lf 66528440295513) (lf 7453367412465659838520) (lf 66528440295513) (lf 66528440295513)) (lf 878307490117713936))))) (node (node (node (node (node (lf 90117) (lf 10469310499) (lf 90117) (lf 90117)) (node (lf 58827831894059) (lf 900825483422728232) (lf 58827831894059) (lf 58827831894059)) (node (lf 16309182611) (lf 6567779555349635563528) (lf 16309182611) (lf 16309182611)) (node (lf 66527500640313) (lf 111063023042616) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1812045835) (lf 1008908582051905594) (lf 1812045835) (lf 1812045835)) (node (lf 958501) (lf 7527136375461634375738) (lf 958501) (lf 958501)) (node (lf 123709890863261) (lf 891789697939456012) (lf 123709890863261) (lf 123709890863261)) (lf 2023647)) (node (node (lf 720655664502898824) (lf 1008892088102420496) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1153027620231119008) (lf 9150593976835685220424) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274567) (lf 14764703764) (lf 7047274567) (lf 7047274567)) (lf 3162407)) (node (node (lf 1826977) (lf 1080959578550435886) (lf 1826977) (lf 1826977)) (node (lf 50033081294923) (lf 90167202013220) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194343) (lf 990882085223497764) (lf 16175194343) (lf 16175194343)) (lf 3244381))) (node (node (node (lf 1204363) (lf 123158389817440) (lf 1204363) (lf 1204363)) (node (lf 11409850508) (lf 1135017065582231592) (lf 11409850508) (lf 11409850508)) (node (lf 1108007568553951430) (lf 108860778528776) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315284664) (lf 909834884116725828) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 42332338626565) (lf 1080969471201902627) (lf 42332338626565) (lf 42332338626565)) (node (lf 9076653869361651925142) (lf 9298276008120105762874) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 76973062422540) (lf 1843297) (lf 1843297)) (lf 17249050873)) (node (node (lf 5838921751) (lf 7084369458605781860368) (lf 5838921751) (lf 5838921751)) (node (lf 13758963909) (lf 9150666036628746534988) (lf 13758963909) (lf 13758963909)) (node (lf 57731139051561) (lf 747687704002871332) (lf 57731139051561) (lf 57731139051561)) (lf 3522863)) (node (node (lf 15100813469) (lf 981890282352754752) (lf 15100813469) (lf 15100813469)) (node (lf 8634004080183119200394) (lf 1004418177570586674) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140753663541480) (lf 882796793678037030) (lf 140753663541480) (lf 140753663541480)) (lf 3228009))) (node (node (node (lf 9463472261) (lf 123158389325864) (lf 9463472261) (lf 9463472261)) (node (lf 16174817455) (lf 1080987063388209192) (lf 16174817455) (lf 16174817455)) (node (lf 104576584825608357357895706) (lf 6789140486433576091660) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 127556637229126) (lf 16846119099) (lf 16846119099))) (node (node (lf 112710479093893) (lf 981896882039767116) (lf 112710479093893) (lf 112710479093893)) (node (lf 16711622839) (lf 7896134310629814681664) (lf 16711622839) (lf 16711622839)) (node (lf 106994141370981130044981282) (lf 91265370996756) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293443)) (node (node (lf 101165808402568) (lf 8855337954478412857360) (lf 101165808402568) (lf 101165808402568)) (node (lf 118210990497927) (lf 1004393985495842824) (lf 118210990497927) (lf 118210990497927)) (node (lf 136905372803273) (lf 8117396144929766834212) (lf 136905372803273) (lf 136905372803273)) (lf 3260741)) (node (node (lf 1351717) (lf 1080976071224852556) (lf 1351717) (lf 1351717)) (node (lf 12249124504285601103884) (lf 1004418178912763974) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8121131109) (lf 93465736839210) (lf 8121131109) (lf 8121131109)) (lf 3375481))) (node (node (node (lf 11208417415) (lf 878307492667850806) (lf 11208417415) (lf 11208417415)) (node (lf 8929061901273685835922) (lf 8265060175009817395246) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057755) (lf 801717706734059532) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056891) (lf 14764703832) (lf 1056891) (lf 1056891))) (node (node (lf 11745222791) (lf 1117015863829921888) (lf 11745222791) (lf 11745222791)) (node (lf 532539) (lf 9298276011418640646208) (lf 532539) (lf 532539)) (node (lf 1876069) (lf 107758045659156) (lf 1876069) (lf 1876069)) (lf 3375377)) (node (node (lf 87971467575436) (lf 105563585773608) (lf 87971467575436) (lf 87971467575436)) (node (lf 57729259970569) (lf 122608700391444) (lf 57729259970569) (lf 57729259970569)) (node (lf 15772246187) (lf 111061680865316) (lf 15772246187) (lf 15772246187)) (lf 3440975)) (node (node (lf 1035923583015338118) (lf 1135043456009207928) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 999912930287337614) (lf 884831) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712130803) (lf 11946098738) (lf 16712130803) (lf 16712130803)) (lf 109964249595939)))) (node (node (node (node (lf 155655) (lf 100066498150454) (lf 155655) (lf 155655)) (node (lf 12550791339) (lf 981890277923356712) (lf 12550791339) (lf 12550791339)) (node (lf 16443400389) (lf 738665111585325064) (lf 16443400389) (lf 16443400389)) (node (lf 113643491687329514818043960) (lf 120958627840056) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 9597722763) (lf 900825483422728227) (lf 9597722763) (lf 9597722763)) (node (lf 93694038668630720082395158) (lf 8855301948771138011194) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16980353181) (lf 7748542315054057996300) (lf 16980353181) (lf 16980353181)) (lf 9445859000902036996286)) (node (node (lf 5570224147) (lf 819734300642836496) (lf 5570224147) (lf 5570224147)) (node (lf 614467) (lf 9298276015816687157320) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 115454627168276) (lf 16040927463) (lf 16040927463)) (lf 3326247)) (node (node (lf 1826971) (lf 864793393506025530) (lf 1826971) (lf 1826971)) (node (lf 99740291233317385855918146) (lf 1004400584578973734) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943791) (lf 93469628776486) (lf 16040943791) (lf 16040943791)) (lf 3408225))) (node (node (node (lf 7158066364012550996100) (lf 138549405122684) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328850567594819598) (lf 1008918473160097832) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798001593970114710) (lf 909801898767892488) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 13154222148) (lf 2056315) (lf 2056315))) (node (node (lf 1207006482449645572) (lf 1135012670153392192) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 4362543159) (lf 8043681241621995257920) (lf 4362543159) (lf 4362543159)) (node (lf 12987084341976450695200) (lf 1044912086612508684) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 17249018097)) (node (node (lf 1761431) (lf 7084387473004291375120) (lf 1761431) (lf 1761431)) (node (lf 13758931077) (lf 9150566962934502342742) (lf 13758931077) (lf 13758931077)) (node (lf 66527500509225) (lf 765702103854563364) (lf 66527500509225) (lf 66527500509225)) (lf 3506487)) (node (node (lf 12953329809) (lf 1135012669683630144) (lf 12953329809) (lf 12953329809)) (node (lf 51132458688581) (lf 1004411580903374904) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577896691) (lf 127554489745446) (lf 16577896691) (lf 16577896691)) (lf 3244397))) (node (node (node (lf 13221601413) (lf 136347495456808) (lf 13221601413) (lf 13221601413)) (node (lf 16174817425) (lf 1135039055815114792) (lf 16174817425) (lf 16174817425)) (node (lf 138003542139083) (lf 90169349013516) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 1044943972449714246) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1171471) (lf 1135019267223158860) (lf 1171471) (lf 1171471)) (node (lf 3959840811) (lf 9298086860234290741312) (lf 3959840811) (lf 3959840811)) (node (lf 1876163) (lf 891810587452260372) (lf 1876163) (lf 1876163)) (lf 3482023)) (node (node (lf 10537361555) (lf 8265060158517142978576) (lf 10537361555) (lf 10537361555)) (node (lf 8486430125394151096454) (lf 1004413776705437704) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129425608) (lf 7453367401470543560740) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3211591)) (node (node (lf 125355399856260) (lf 1135020366265024590) (lf 125355399856260) (lf 125355399856260)) (node (lf 121509793800333) (lf 14966931530) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104933028069) (lf 7231952437086679138354) (lf 139104933028069) (lf 139104933028069)) (lf 3506553))) (node (node (node (lf 22541129293831) (lf 963877534855512118) (lf 22541129293831) (lf 22541129293831)) (node (lf 417813) (lf 7600923349557583544374) (lf 417813) (lf 417813)) (node (lf 15101305051) (lf 8560117989505461846028) (lf 15101305051) (lf 15101305051)) (node (lf 974959) (lf 127558113624156) (lf 974959) (lf 974959))) (node (node (lf 1187857) (lf 1117024662070427760) (lf 1187857) (lf 1187857)) (node (lf 532543) (lf 8855355999663247949896) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 1098986069003108372) (lf 7852630117) (lf 7852630117)) (lf 3522833)) (node (node (lf 120956816408716) (lf 119857237147688) (lf 120956816408716) (lf 120956816408716)) (node (lf 12101532535098123517960) (lf 134155384815636) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 13429788193594314408036) (lf 909817291930681380) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162451)) (node (node (lf 57727112241189) (lf 1008901980485435432) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 1099000918718709842) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 134152364916786) (lf 16577880279) (lf 16577880279)) (lf 107212047712272)))) (node (node (node (node (lf 1138821) (lf 107215269888064) (lf 1138821) (lf 1138821)) (node (lf 15772115115) (lf 1135012667535654952) (lf 15772115115) (lf 15772115115)) (node (lf 16376365266) (lf 801715506368626696) (lf 16376365266) (lf 16376365266)) (node (lf 136905775554745) (lf 1044936275599753272) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11476787339) (lf 918841539252813888) (lf 11476787339) (lf 11476787339)) (node (lf 101717107957927) (lf 8855337977568157040698) (lf 101717107957927) (lf 101717107957927)) (node (lf 794719) (lf 9395961868) (lf 794719) (lf 794719)) (lf 8658067553)) (node (node (lf 14161207443) (lf 918813493921382416) (lf 14161207443) (lf 14161207443)) (node (lf 1663171) (lf 8265105227498765598796) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 7248478228) (lf 16040911047) (lf 16040911047)) (lf 3195179)) (node (node (lf 1564815) (lf 1008908581582143546) (lf 1564815) (lf 1564815)) (node (lf 120410416455883) (lf 14966636582) (lf 120410416455883) (lf 120410416455883)) (node (lf 8855513644349823500462) (lf 8560090982201348735014) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3514795))) (node (node (node (lf 2483101701) (lf 102265520603176) (lf 2483101701) (lf 2483101701)) (node (lf 11745419407) (lf 963883575726948392) (lf 11745419407) (lf 11745419407)) (node (lf 66526963769417) (lf 9127690248) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980599027) (lf 1044942872669519940) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537246859) (lf 963880284506996808) (lf 10537246859) (lf 10537246859)) (node (lf 66524816023607) (lf 9298059838636526469184) (lf 66524816023607) (lf 66524816023607)) (node (lf 1153045214564941984) (lf 882795691481792532) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 17248952513)) (node (node (lf 14429642887) (lf 7896071233846752313360) (lf 14429642887) (lf 14429642887)) (node (lf 98531217821735768226848834) (lf 9150593986731289870426) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108807751488355205487591464) (lf 97867541135396) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3440961)) (node (node (lf 303139) (lf 1008916278163537992) (lf 303139) (lf 303139)) (node (lf 51132458688525) (lf 13154115652) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577880275) (lf 1044926380263669798) (lf 16577880275) (lf 16577880275)) (lf 3375473))) (node (node (node (lf 4764803079) (lf 864786796906020910) (lf 4764803079) (lf 4764803079)) (node (lf 3691405331) (lf 8265006131814288850990) (lf 3691405331) (lf 3691405331)) (node (lf 138003407855771) (lf 7231871351402665394188) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067245789) (lf 13556875338) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5301739535) (lf 1117010366271782998) (lf 5301739535) (lf 5301739535)) (node (lf 138001260109995) (lf 8855419045659984740416) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892547) (lf 1044932977064558612) (lf 1892547) (lf 1892547)) (lf 3260681)) (node (node (lf 12550627475) (lf 9298122862643030704144) (lf 12550627475) (lf 12550627475)) (node (lf 48933166964805) (lf 860277698176778252) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449976939) (lf 8560172045895129923620) (lf 7449976939) (lf 7449976939)) (lf 3424585)) (node (node (lf 56628540153895) (lf 1008926173768187994) (lf 56628540153895) (lf 56628540153895)) (node (lf 120960038027404) (lf 14966997074) (lf 120960038027404) (lf 120960038027404)) (node (lf 1135043461982863588) (lf 828760195219259442) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3375485))) (node (node (node (lf 9740205152082650513412) (lf 1080963977066709046) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7852154901) (lf 9150449851752004452406) (lf 7852154901) (lf 7852154901)) (node (lf 14832853149) (lf 107761535320076) (lf 14832853149) (lf 14832853149)) (node (lf 2105583) (lf 134155988795496) (lf 2105583) (lf 2105583))) (node (node (lf 1224996691971784716) (lf 85771570970640) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1581247) (lf 9298086864632337252424) (lf 1581247) (lf 1581247)) (node (lf 6778560549) (lf 13556596756) (lf 6778560549) (lf 6778560549)) (lf 3326229)) (node (node (lf 270351) (lf 138548935098408) (lf 270351) (lf 270351)) (node (lf 128106595131529) (lf 1004410480049553444) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429788193594314358860) (lf 127554355527716) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3424599)) (node (node (lf 31338833158153) (lf 1008906378532012072) (lf 31338833158153) (lf 31338833158153)) (node (lf 12470512453668972421186) (lf 76974940848136) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577650871) (lf 8560280139982768406578) (lf 16577650871) (lf 16577650871)) (lf 864770297587589136)))) (node (node (node (node (lf 1138823) (lf 112163273539660) (lf 1138823) (lf 1138823)) (node (lf 8633913991695749628042) (lf 981894675969933352) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48934106587207) (lf 7453367386077380771848) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641238713) (lf 891820485607211076) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13624500363) (lf 981890282822516800) (lf 13624500363) (lf 13624500363)) (node (lf 135802102669479) (lf 9298077849736501100602) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843423) (lf 134149814779916) (lf 1843423) (lf 1843423)) (lf 8658034753)) (node (node (lf 945853788618670227) (lf 7084333429808762830864) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11953832472922519257092) (lf 9150566957436944203852) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15503777959) (lf 6567788577942053109796) (lf 15503777959) (lf 15503777959)) (lf 3359023)) (node (node (lf 6509830161) (lf 900825489059938368) (lf 6509830161) (lf 6509830161)) (node (lf 120410282221707) (lf 1099000916034355242) (lf 120410282221707) (lf 120410282221707)) (node (lf 1657395039200723048) (lf 828753598149492774) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3309923))) (node (node (node (lf 4630618117) (lf 112161125400616) (lf 4630618117) (lf 4630618117)) (node (lf 8781505959233624260750) (lf 1135024762163740712) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133398278219) (lf 74774039166984) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 1044942872938086468) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537279629) (lf 1117002669690388552) (lf 10537279629) (lf 10537279629)) (node (lf 8120639529) (lf 8265060184905422045248) (lf 8120639529) (lf 8120639529)) (node (lf 876645) (lf 1044925280483049492) (lf 876645) (lf 876645)) (lf 3219847)) (node (node (lf 101165808402568) (lf 9150449830861283524624) (lf 101165808402568) (lf 101165808402568)) (node (lf 98531217821735768159698950) (lf 9298276029010826690656) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835915977) (lf 9002812838871671652388) (lf 136904835915977) (lf 136904835915977)) (lf 3547567)) (node (node (lf 1351843) (lf 927853683893977164) (lf 1351843) (lf 1351843)) (node (lf 59928551661581) (lf 1004413780866187334) (lf 59928551661581) (lf 59928551661581)) (node (lf 16309182643) (lf 11409227818) (lf 16309182643) (lf 16309182643)) (lf 3482023))) (node (node (node (lf 11208302727) (lf 1116988376039227438) (lf 11208302727) (lf 11208302727)) (node (lf 837769598262853778) (lf 8265042160611307880494) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029609626) (lf 747674511205515276) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606975708) (lf 1044946171472969802) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 11745239183) (lf 1080983768276009050) (lf 11745239183) (lf 11745239183)) (node (lf 1126004372998078634) (lf 9150593972437638709312) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990851) (lf 1044936275599491092) (lf 1990851) (lf 1990851)) (lf 3244301)) (node (node (lf 14698373275) (lf 9298239956233342550032) (lf 14698373275) (lf 14698373275)) (node (lf 48933166964745) (lf 1099000914021089292) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943819) (lf 7748524313849688014884) (lf 16040943819) (lf 16040943819)) (lf 3293515)) (node (node (lf 100617059360903) (lf 1117015863360159840) (lf 100617059360903) (lf 100617059360903)) (node (lf 12322920488879339945998) (lf 14967079004) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8121147447) (lf 882803390747803698) (lf 8121147447) (lf 8121147447)) (lf 3359103))) (node (node (node (lf 13490004101) (lf 918836589504331834) (lf 13490004101) (lf 13490004101)) (node (lf 3825508373) (lf 8855355989767643299894) (lf 3825508373) (lf 3825508373)) (node (lf 15101305037) (lf 8560172032700990390284) (lf 15101305037) (lf 15101305037)) (node (lf 2056431) (lf 1044956067077619804) (lf 2056431) (lf 2056431))) (node (node (lf 9731956873) (lf 864776900026302480) (lf 9731956873) (lf 9731956873)) (node (lf 1581121) (lf 8265123239698251857992) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 111057922768916) (lf 16443547845) (lf 16443547845)) (lf 3195173)) (node (node (lf 1319067) (lf 918829991964803118) (lf 1319067) (lf 1319067)) (node (lf 1044945627757707400) (lf 14966620196) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584211023) (lf 9002956954059747770404) (lf 7584211023) (lf 7584211023)) (lf 3359067)) (node (node (lf 10920940896786378440712) (lf 864793387331960872) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16309215443) (lf 882780298318872584) (lf 16309215443) (lf 16309215443)) (node (lf 66528440164409) (lf 107764488110136) (lf 66528440164409) (lf 66528440164409)) (lf 1008913528579162128))))) (node (node (node (node (node (lf 155653) (lf 10940022824) (lf 155653) (lf 155653)) (node (lf 10994736874783047434250) (lf 918839882200645672) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8929206034056095482002) (lf 7231862342004387381256) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950943320) (lf 909828287046959160) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 2885787659) (lf 1008913531397734458) (lf 2885787659) (lf 2885787659)) (node (lf 958485) (lf 7600923351756606799930) (lf 958485) (lf 958485)) (node (lf 139103322218653) (lf 8560181039900245147660) (lf 139103322218653) (lf 139103322218653)) (lf 2023615)) (node (node (lf 1204243) (lf 1080949682140479504) (lf 1204243) (lf 1204243)) (node (lf 1597507) (lf 9298167929425630068808) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 15570108436) (lf 7047274535) (lf 7047274535)) (lf 3211559)) (node (node (lf 1269911) (lf 1116988375569465390) (lf 1269911) (lf 1269911)) (node (lf 50032947060747) (lf 1098983323445657636) (lf 50032947060747) (lf 50032947060747)) (node (lf 16175194319) (lf 1044925280752042020) (lf 16175194319) (lf 16175194319)) (lf 3277149))) (node (node (node (lf 1335435) (lf 131952335356016) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 927853678659469352) (lf 1433647) (lf 1433647)) (node (lf 999917328870719638) (lf 891787498916200456) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1121531563521933496) (lf 13154058308) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1206973497100812292) (lf 1080969474624847936) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 9076653869361651826838) (lf 7527172407557188288576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450695256) (lf 1098955282677694476) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 17249050865)) (node (node (lf 1237139) (lf 7527091316375616405520) (lf 1237139) (lf 1237139)) (node (lf 15369576645) (lf 9150593980134220103758) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642313) (lf 8117315080136474017828) (lf 66528037642313) (lf 66528037642313)) (lf 3359031)) (node (node (lf 1319057) (lf 1008911880117026880) (lf 1319057) (lf 1319057)) (node (lf 8634058123378647646346) (lf 122607492595762) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1990771) (lf 108862791794726) (lf 1990771) (lf 1990771)) (lf 3309929))) (node (node (node (lf 11074084997) (lf 131952334995496) (lf 11074084997) (lf 11074084997)) (node (lf 1581201) (lf 1117015860944044072) (lf 1581201) (lf 1581201)) (node (lf 121510733439179) (lf 7231862344203410636812) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 13288439878) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13758472325) (lf 1008918479804039244) (lf 13758472325) (lf 13758472325)) (node (lf 16711688377) (lf 8043708263219759530048) (lf 16711688377) (lf 16711688377)) (node (lf 1892581) (lf 1044926379994693652) (lf 1892581) (lf 1892581)) (lf 3318163)) (node (node (lf 12349341832) (lf 9150485859658302554128) (lf 12349341832) (lf 12349341832)) (node (lf 127008023109831) (lf 1004400582565707784) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150666052579048063176) (lf 8560118002699601379364) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3293509)) (node (node (lf 2751766533) (lf 1117004868243882060) (lf 2751766533) (lf 2751766533)) (node (lf 121509793849541) (lf 1099000917913403462) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104933028083) (lf 1098971775352111146) (lf 139104933028083) (lf 139104933028083)) (lf 3424633))) (node (node (node (lf 13355901063) (lf 900827140072210486) (lf 13355901063) (lf 13355901063)) (node (lf 466995) (lf 9150666020136072118318) (lf 466995) (lf 466995)) (node (lf 68725718605901) (lf 7231952416195958210572) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056887) (lf 15570108504) (lf 1056887) (lf 1056887))) (node (node (lf 13892706439) (lf 1117015865977405536) (lf 13892706439) (lf 13892706439)) (node (lf 8389140539) (lf 7600977402648716738632) (lf 8389140539) (lf 8389140539)) (node (lf 7315726437) (lf 990899676335603732) (lf 7315726437) (lf 7315726437)) (lf 3440913)) (node (node (lf 990879889489084556) (lf 109961632350248) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 57730333745161) (lf 1564692) (lf 57730333745161) (lf 57730333745161)) (node (lf 1126030764498567338) (lf 7748542328248197529636) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3457359)) (node (node (lf 1035927981061849222) (lf 819750793317302312) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1071978770998050958) (lf 1826924) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712130791) (lf 120958225186866) (lf 16712130791) (lf 16712130791)) (lf 89620667826192)))) (node (node (node (node (lf 155659) (lf 102265521406010) (lf 155659) (lf 155659)) (node (lf 11745452171) (lf 1008911876090232872) (lf 11745452171) (lf 11745452171)) (node (lf 16443482309) (lf 91268592222216) (lf 16443482309) (lf 16443482309)) (node (lf 113643749955258445145505848) (lf 127555697705016) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10403029131) (lf 900825483422752832) (lf 10403029131) (lf 10403029131)) (node (lf 93696104730989123407855654) (lf 9150449853951027707962) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103053652125) (lf 8117477196528920117260) (lf 139103053652125) (lf 139103053652125)) (lf 2105473)) (node (node (lf 5570256915) (lf 837748699420753936) (lf 5570256915) (lf 5570256915)) (node (lf 680003) (lf 7896134317226884448332) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 1098993765584617492) (lf 16577798375) (lf 16577798375)) (lf 3375401)) (node (node (lf 1237135) (lf 900822190525055034) (lf 1237135) (lf 1237135)) (node (lf 99740291179273090748661770) (lf 1004403883113906214) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911055) (lf 7453286337776762372134) (lf 16040911055) (lf 16040911055)) (lf 3440993))) (node (node (node (lf 1089541) (lf 138551552606332) (lf 1089541) (lf 1089541)) (node (lf 11745452199) (lf 1080976068271767592) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348809) (lf 9127526408) (lf 53332287348809) (lf 53332287348809)) (node (lf 8389615707) (lf 134153572876356) (lf 8389615707) (lf 8389615707))) (node (node (lf 1207006482650996740) (lf 1135014321366990912) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 3825655849) (lf 8265042170506912530496) (lf 3825655849) (lf 3825655849)) (node (lf 12987084341976450662432) (lf 9003056020057410568204) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 17249018081)) (node (node (lf 12282159251) (lf 7379562399781945344016) (lf 12282159251) (lf 12282159251)) (node (lf 8412634141899923931268) (lf 8855446079352376918102) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751488355205487820872) (lf 6789203550022498926628) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3522871)) (node (node (lf 15100813457) (lf 918844285615964232) (lf 15100813457) (lf 15100813457)) (node (lf 59928551710789) (lf 12819300408) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846332147) (lf 11140956198) (lf 16846332147) (lf 16846332147)) (lf 3309933))) (node (node (node (lf 13221798021) (lf 138549404860456) (lf 13221798021) (lf 13221798021)) (node (lf 131954281660560) (lf 1135043453861691432) (lf 131954281660560) (lf 131954281660560)) (node (lf 121510733373595) (lf 8560027917512914272268) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389566573) (lf 13556711498) (lf 8389566573) (lf 8389566573))) (node (node (lf 1140973579) (lf 1008919579315667022) (lf 1140973579) (lf 1140973579)) (node (lf 3959775259) (lf 8043744292016778559552) (lf 3959775259) (lf 3959775259)) (node (lf 1876131) (lf 11945787412) (lf 1876131) (lf 1876131)) (lf 3383707)) (node (node (lf 10537361547) (lf 9150503874056812068880) (lf 10537361547) (lf 10537361547)) (node (lf 8486466154191170060422) (lf 9127583752) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117024664621465800) (lf 107763145932836) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3260743)) (node (node (lf 1368103) (lf 981902376980660310) (lf 1368103) (lf 1368103)) (node (lf 120960038027460) (lf 1099000918181838922) (lf 120960038027460) (lf 120960038027460)) (node (lf 16980582645) (lf 101167015591986) (lf 16980582645) (lf 16980582645)) (lf 3539321))) (node (node (node (lf 22541129293829) (lf 981884785264377910) (lf 22541129293829) (lf 22541129293829)) (node (lf 958515) (lf 8043645207327418089526) (lf 958515) (lf 958515)) (node (lf 123709890977949) (lf 828739304498331660) (lf 123709890977949) (lf 123709890977949)) (node (lf 115457138689183988937637950) (lf 14764834908) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10035172900632860393480) (lf 1135039058432458864) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 516155) (lf 9150503904843137646664) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 13288128532) (lf 7315693637) (lf 7315693637)) (lf 3178773)) (node (node (lf 120957017759884) (lf 123155772080168) (lf 120957017759884) (lf 120957017759884)) (node (lf 128106595147973) (lf 1004393987374891044) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429734148749317144652) (lf 115459727441956) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3195219)) (node (node (lf 31338833174537) (lf 1116988373152940072) (lf 31338833174537) (lf 31338833174537)) (node (lf 63228026216531) (lf 134155384815724) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880247) (lf 945853785531105330) (lf 16577880247) (lf 16577880247)) (lf 819744752043212816)))) (node (node (node (node (lf 1204357) (lf 109964250284104) (lf 1204357) (lf 1204357)) (node (lf 15771984011) (lf 918844280247222312) (lf 15771984011) (lf 15771984011)) (node (lf 16376283332) (lf 101164197019656) (lf 16376283332) (lf 16376283332)) (node (lf 136905775456441) (lf 1044936275868319800) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13624270987) (lf 927847081589604387) (lf 13624270987) (lf 13624270987)) (node (lf 101717107957911) (lf 9298059835337991585850) (lf 101717107957911) (lf 101717107957911)) (node (lf 778331) (lf 120955675049996) (lf 778331) (lf 778331)) (lf 8658067521)) (node (node (lf 12013756563) (lf 1080943082922639376) (lf 12013756563) (lf 12013756563)) (node (lf 1728707) (lf 8855401037858544992332) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 1044956066809085972) (lf 16040911015) (lf 16040911015)) (lf 3244331)) (node (node (lf 8191210140627507527822) (lf 1080966175620202554) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129206509478091) (lf 1099000915765919782) (lf 129206509478091) (lf 129206509478091)) (node (lf 1974385) (lf 9002812839971183280166) (lf 1974385) (lf 1974385)) (lf 3539297))) (node (node (node (lf 4630585349) (lf 105564055535656) (lf 4630585349) (lf 4630585349)) (node (lf 16040452263) (lf 1117005965339246632) (lf 16040452263) (lf 16040452263)) (node (lf 1549291054346977352) (lf 134149546344456) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16980599019) (lf 107759388000324) (lf 16980599019) (lf 16980599019))) (node (node (lf 112710479093899) (lf 981894683016511560) (lf 112710479093899) (lf 112710479093899)) (node (lf 66524279136297) (lf 7600977398250670227520) (lf 66524279136297) (lf 66524279136297)) (node (lf 1153045214564941984) (lf 891802890870751252) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 17248821441)) (node (node (lf 14429905047) (lf 8043645186436697161744) (lf 14429905047) (lf 14429905047)) (node (lf 98530627489893313900199942) (lf 9150666044325327929434) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205353373736) (lf 7748434241857140441124) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3473729)) (node (node (lf 319523) (lf 1080973872201597000) (lf 319523) (lf 319523)) (node (lf 59928551710733) (lf 14966882372) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880243) (lf 101166478721066) (lf 16577880243) (lf 16577880243)) (lf 3408241))) (node (node (node (lf 4765048839) (lf 878307492130979886) (lf 4765048839) (lf 4765048839)) (node (lf 7717969971) (lf 8855301942174068244526) (lf 7717969971) (lf 7717969971)) (node (lf 9224371956933029675210) (lf 7453232280287582666764) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719069) (lf 134153975529546) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5301985295) (lf 1117010368419266646) (lf 5301985295) (lf 5301985295)) (node (lf 138001260109979) (lf 9150566950839874437184) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892515) (lf 12348489748) (lf 1892515) (lf 1892515)) (lf 3293449)) (node (node (lf 14698111123) (lf 8855446040869469945872) (lf 14698111123) (lf 14698111123)) (node (lf 57729259987013) (lf 1004400582834143244) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742795) (lf 882795694166409252) (lf 7315742795) (lf 7315742795)) (lf 3457353)) (node (node (lf 88859811084653856798556166) (lf 1080983767806247002) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 990904631520952460) (lf 778328) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023543) (lf 9002839868166017318962) (lf 2023543) (lf 2023543)) (lf 3391869))) (node (node (node (lf 9731907719) (lf 864793393975787578) (lf 9731907719) (lf 9731907719)) (node (lf 466981) (lf 9298059833138968330294) (lf 466981) (lf 466981)) (node (lf 139103053766861) (lf 7748515293456293724172) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105567) (lf 16375513196) (lf 2105567) (lf 2105567))) (node (node (lf 1224996691971784712) (lf 783712106733486096) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1564859) (lf 8043744296414825070664) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 945866977925742612) (lf 16443580645) (lf 16443580645)) (lf 3359007)) (node (node (lf 221199) (lf 819750800162471982) (lf 221199) (lf 221199)) (node (lf 127556839325892) (lf 1004411579561197604) (lf 127556839325892) (lf 127556839325892)) (node (lf 1957999) (lf 11006738468) (lf 1957999) (lf 1957999)) (lf 3178841)) (node (node (lf 57728185999397) (lf 1080963973643681832) (lf 57728185999397) (lf 57728185999397)) (node (lf 12470404365078690807826) (lf 630578721870413832) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9150697582724241866934) (lf 990889781804892210) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 864780748316999696)))) (node (node (node (node (lf 1204359) (lf 113260637683790) (lf 1204359) (lf 1204359)) (node (lf 1400997) (lf 1008916274136809512) (lf 1400997) (lf 1400997)) (node (lf 65426915254355) (lf 107761266884616) (lf 65426915254355) (lf 65426915254355)) (node (lf 141303956185273) (lf 111063828348996) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7453250302387237781643) (lf 981891934036115520) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135801968418983) (lf 9298140900131284402234) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827035) (lf 945832894810177548) (lf 1827035) (lf 1827035)) (lf 8657969249)) (node (node (lf 151734014066692) (lf 7379481334988652527632) (lf 151734014066692) (lf 151734014066692)) (node (lf 97926681079912863791333380) (lf 9298140910026889052236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266164902) (lf 7231871364596804927524) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440943)) (node (node (lf 6510092321) (lf 918839887569453120) (lf 6510092321) (lf 6510092321)) (node (lf 129207314800843) (lf 1004410480989077554) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200706664) (lf 7453367402570055188518) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3342691))) (node (node (node (lf 2483200005) (lf 113260637044776) (lf 2483200005) (lf 2483200005)) (node (lf 1581231) (lf 1008926169741606952) (lf 1581231) (lf 1581231)) (node (lf 104576584825608357357961290) (lf 9395404812) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846315707) (lf 9003056050843736145988) (lf 16846315707) (lf 16846315707))) (node (node (lf 112710479126669) (lf 1117002671837872200) (lf 112710479126669) (lf 112710479126669)) (node (lf 66524816023593) (lf 8855355995265201438784) (lf 66524816023593) (lf 66524816023593)) (node (lf 942181) (lf 801731996492808212) (lf 942181) (lf 942181)) (lf 3227907)) (node (node (lf 10738647176) (lf 9298023783451228373008) (lf 10738647176) (lf 10738647176)) (node (lf 118211393167559) (lf 9298276037806919712880) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803301) (lf 7231952429390097743908) (lf 136905372803301) (lf 136905372803301)) (lf 3178821)) (node (node (lf 1368227) (lf 963882480913006668) (lf 1368227) (lf 1368227)) (node (lf 59929625468941) (lf 13289119814) (lf 59929625468941) (lf 59929625468941)) (node (lf 2007157) (lf 127554758180906) (lf 2007157) (lf 2007157)) (lf 3506545))) (node (node (node (lf 13355786375) (lf 1135002774548742190) (lf 13355786375) (lf 13355786375)) (node (lf 1089973376620322978) (lf 8855337970971087274030) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956382669815962) (lf 93467883945996) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140754468946140) (lf 14093582418) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 13892722831) (lf 1135026963804553306) (lf 13892722831) (lf 13892722831)) (node (lf 1126004372998078618) (lf 9298167925027583557696) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990819) (lf 101162317971476) (lf 1990819) (lf 1990819)) (lf 3260685)) (node (node (lf 8043618171440365453450) (lf 95667980976168) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729259986953) (lf 105014366601236) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 891802892078989348) (lf 16040943787) (lf 16040943787)) (lf 3391821)) (node (node (lf 127005875364007) (lf 1135030261869674592) (lf 127005875364007) (lf 127005875364007)) (node (lf 12322920488879339913230) (lf 15570108511) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986896951) (lf 9002893911361545863218) (lf 7986896951) (lf 7986896951)) (lf 3383707))) (node (node (node (lf 13490069641) (lf 918841538850160698) (lf 13490069641) (lf 13490069641)) (node (lf 7852204069) (lf 9150593966940080570422) (lf 7852204069) (lf 7852204069)) (node (lf 16980386013) (lf 882782500026875916) (lf 16980386013) (lf 16980386013)) (lf 2056415)) (node (node (lf 9731940489) (lf 900805697045331984) (lf 9731940489) (lf 9731940489)) (node (lf 11806492703664705568800) (lf 8855419050058031251528) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443547813) (lf 1098989367538040852) (lf 16443547813) (lf 16443547813)) (lf 3227941)) (node (node (lf 1319063) (lf 927837191219560494) (lf 1319063) (lf 1319063)) (node (lf 127556839325832) (lf 122606553071652) (lf 127556839325832) (lf 127556839325832)) (node (lf 7584210991) (lf 990882084149723172) (lf 7584210991) (lf 7584210991)) (lf 3391835)) (node (node (lf 10920940896786378424328) (lf 900822184887795752) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 14430134419) (lf 9126969352) (lf 14430134419) (lf 14430134419)) (node (lf 66528306077785) (lf 8560172056890246201400) (lf 66528306077785) (lf 66528306077785)) (lf 1116982327450206224))))) (node (node (node (node (node (lf 286725) (lf 10469531688) (lf 286725) (lf 286725)) (node (lf 10994736881380117200906) (lf 927847081589604392) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14832787653) (lf 7305649318299359805448) (lf 14832787653) (lf 14832787653)) (node (lf 113643749955258445950943288) (lf 115461069619256) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5033271307) (lf 1080966176089964602) (lf 5033271307) (lf 5033271307)) (node (lf 7852040213) (lf 8043645209526441345082) (lf 7852040213) (lf 7852040213)) (node (lf 16980353229) (lf 891789699281633292) (lf 16980353229) (lf 16980353229)) (lf 1958111)) (node (node (lf 3422724115) (lf 1116978479159509008) (lf 3422724115) (lf 3422724115)) (node (lf 565315) (lf 9150666034429723279432) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 884756) (lf 7449927751) (lf 7449927751)) (lf 3227943)) (node (node (lf 1269903) (lf 1135002774078980142) (lf 1269903) (lf 1269903)) (node (lf 58829979639883) (lf 1099000915631702052) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194287) (lf 9003056033251550101540) (lf 16175194287) (lf 16175194287)) (lf 3318163))) (node (node (node (lf 1597579) (lf 131954482839664) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594852390) (lf 963882476215304232) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1108007568553951382) (lf 891787500258377736) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315186360) (lf 120959433146436) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 9887797105876965343236) (lf 1080971125838446656) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9076653868811560468630) (lf 7600959383852160712768) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12986944728738600517664) (lf 8560280119092047478796) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 17249050849)) (node (node (lf 1237127) (lf 9150404794865009737744) (lf 1237127) (lf 1237127)) (node (lf 13490495621) (lf 9298276019115222040654) (lf 13490495621) (lf 13490495621)) (node (lf 66528037642281) (lf 747687705345048612) (lf 66528037642281) (lf 66528037642281)) (lf 3424567)) (node (node (lf 1581217) (lf 1080969474155085888) (lf 1581217) (lf 1581217)) (node (lf 8634058124478159274122) (lf 122607492759602) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679251) (lf 909818391442309158) (lf 7852679251) (lf 7852679251)) (lf 3178861))) (node (node (node (lf 13221568645) (lf 136347495235619) (lf 13221568645) (lf 13221568645)) (node (lf 1974465) (lf 1135030259721961512) (lf 1974465) (lf 1974465)) (node (lf 138003542139091) (lf 7305649320498383061004) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 134153707094086) (lf 2072701) (lf 2072701))) (node (node (lf 13758603405) (lf 1080976071694614604) (lf 13758603405) (lf 13758603405)) (node (lf 136352328261814) (lf 8265069192104676802624) (lf 136352328261814) (lf 136352328261814)) (node (lf 1925349) (lf 11408850964) (lf 1925349) (lf 1925349)) (lf 3326211)) (node (node (lf 1269787) (lf 9298059812248247402512) (lf 1269787) (lf 1269787)) (node (lf 8486466157489772093634) (lf 1004410478170505224) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117024664621465828) (lf 828752498637864996) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3342661)) (node (node (lf 6778331173) (lf 1135019266753396812) (lf 6778331173) (lf 6778331173)) (node (lf 112713566560397) (lf 13557555274) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712114419) (lf 9003056036550084984874) (lf 16712114419) (lf 16712114419)) (lf 3449251))) (node (node (node (lf 13356032135) (lf 918834390481076278) (lf 13356032135) (lf 13356032135)) (node (lf 3825623077) (lf 9298276001523035996206) (lf 3825623077) (lf 3825623077)) (node (lf 68725987057741) (lf 7453313345080875483148) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056879) (lf 884824) (lf 1056879) (lf 1056879))) (node (node (lf 13892968591) (lf 1135030262339436640) (lf 13892968591) (lf 13892968591)) (node (lf 1024059) (lf 7896125307828606435400) (lf 1024059) (lf 1024059)) (node (lf 7047258181) (lf 1044942872669356052) (lf 7047258181) (lf 7047258181)) (lf 3457297)) (node (node (lf 120957017759898) (lf 112160655638568) (lf 120957017759898) (lf 120957017759898)) (node (lf 12101460469257547055112) (lf 778260) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 68727060930661) (lf 909817290588504100) (lf 68727060930661) (lf 68727060930661)) (lf 3490127)) (node (node (lf 31338833174565) (lf 864786790262095912) (lf 31338833174565) (lf 31338833174565)) (node (lf 1071978770998018190) (lf 16376127604) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130775) (lf 127555295051826) (lf 16712130775) (lf 16712130775)) (lf 107212853870608)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105563585773603) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772016811) (lf 1080969471201902632) (lf 15772016811) (lf 15772016811)) (node (lf 134155184259268) (lf 747672310840082440) (lf 134155184259268) (lf 134155184259268)) (node (lf 113643749955257345633878072) (lf 12348915768) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 11476770955) (lf 900827140743299136) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407855638) (lf 9298023806540972556346) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9298167940976811278492) (lf 909804097791148044) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 8658067577)) (node (node (lf 5570453523) (lf 864770297587630096) (lf 5570453523) (lf 5570453523)) (node (lf 1614019) (lf 8265069198701746569292) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 120952453791764) (lf 15638257863) (lf 15638257863)) (lf 3424553)) (node (node (lf 1564823) (lf 918836589034569786) (lf 1564823) (lf 1564823)) (node (lf 99740291233316286277107722) (lf 1004411579695415334) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911023) (lf 97867675353126) (lf 16040911023) (lf 16040911023)) (lf 3473761))) (node (node (node (lf 872488965) (lf 95668450738216) (lf 872488965) (lf 872488965)) (node (lf 11745452175) (lf 1117004865827602472) (lf 11745452175) (lf 11745452175)) (node (lf 66526963769431) (lf 120955406614536) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615675) (lf 945863681135755332) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731940491) (lf 918844288233209928) (lf 9731940491) (lf 9731940491)) (node (lf 8120639543) (lf 8855337980866691924032) (lf 8120639543) (lf 8120639543)) (node (lf 140752589668572) (lf 1098955282677858316) (lf 140752589668572) (lf 140752589668572)) (lf 17249018049)) (node (node (lf 14429642899) (lf 7527136352371890192400) (lf 14429642899) (lf 14429642899)) (node (lf 1630279) (lf 9150666042126304673878) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 7231925407792333471780) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3350935)) (node (node (lf 15101075617) (lf 963880281889751112) (lf 15101075617) (lf 15101075617)) (node (lf 42336231399437) (lf 14966784056) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443662547) (lf 134151559610406) (lf 16443662547) (lf 16443662547)) (lf 3342701))) (node (node (node (lf 1105927) (lf 819750800632234030) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 7527136368864564609070) (lf 1466419) (lf 1466419)) (node (lf 138003542139035) (lf 738667311950757900) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389501021) (lf 120959835799626) (lf 8389501021) (lf 8389501021))) (node (node (lf 1140973575) (lf 1008923975214694486) (lf 1140973575) (lf 1140973575)) (node (lf 8254873643) (lf 8855401031261475225664) (lf 8254873643) (lf 8254873643)) (node (lf 1925351) (lf 945853783786012692) (lf 1925351) (lf 1925351)) (lf 3211529)) (node (node (lf 12550643867) (lf 8265069165716397735952) (lf 12550643867) (lf 12550643867)) (node (lf 8486466157489704943750) (lf 14966390792) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621449416) (lf 882795692824231972) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3293511)) (node (node (lf 30239724216359) (lf 1008923974744932438) (lf 30239724216359) (lf 30239724216359)) (node (lf 990904631520952460) (lf 14094426194) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712114405) (lf 8117396152626348228658) (lf 16712114405) (lf 16712114405)) (lf 3187075))) (node (node (node (lf 40134926016521) (lf 1008906383028650038) (lf 40134926016521) (lf 40134926016521)) (node (lf 3422855189) (lf 8265006136212335362102) (lf 3422855189) (lf 3422855189)) (node (lf 14832853197) (lf 7305793435686459179020) (lf 14832853197) (lf 14832853197)) (node (lf 2105595) (lf 134155183489116) (lf 2105595) (lf 2105595))) (node (node (lf 10035172900632860393480) (lf 1135039060579942512) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 516151) (lf 9298077857433082495048) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 108857557303316) (lf 7315693605) (lf 7315693605)) (lf 3227925)) (node (node (lf 270363) (lf 131951865233448) (lf 270363) (lf 270363)) (node (lf 110514274869385) (lf 860280998322323492) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788193594314408012) (lf 11006574628) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3227987)) (node (node (lf 57728185999399) (lf 1135002771930857512) (lf 57728185999399) (lf 57728185999399)) (node (lf 50033618214931) (lf 7231754255613330292744) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781975) (lf 990889780731117618) (lf 16577781975) (lf 16577781975)) (lf 878301992559493136)))) (node (node (node (node (lf 1335429) (lf 112161126056012) (lf 1335429) (lf 1335429)) (node (lf 102816082649227) (lf 927851479636181032) (lf 102816082649227) (lf 102816082649227)) (node (lf 16376365252) (lf 828737104132898824) (lf 16376365252) (lf 16376365252)) (node (lf 141303956283625) (lf 7453376426261984362564) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 11476885643) (lf 927848738507571264) (lf 11476885643) (lf 11476885643)) (node (lf 135802102669491) (lf 7896125300132025040954) (lf 135802102669491) (lf 135802102669491)) (node (lf 778327) (lf 127552744914956) (lf 778327) (lf 778327)) (lf 8658034801)) (node (node (lf 14161240211) (lf 1116971880478474256) (lf 14161240211) (lf 14161240211)) (node (lf 1613893) (lf 9150548943038434689100) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 120953527566356) (lf 16577781959) (lf 16577781959)) (lf 3309867)) (node (node (lf 1318945) (lf 1116994972639232058) (lf 1318945) (lf 1318945)) (node (lf 113813212455051) (lf 1004400584847409194) (lf 113813212455051) (lf 113813212455051)) (node (lf 1657386792662171752) (lf 7231952430489609371686) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3162467))) (node (node (node (lf 1409392645) (lf 107215269134376) (lf 1409392645) (lf 1409392645)) (node (lf 16040452239) (lf 1008923970718318632) (lf 16040452239) (lf 16040452239)) (node (lf 1549304248486510664) (lf 945830694444744712) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16980599003) (lf 8560280149878373056580) (lf 16980599003) (lf 16980599003))) (node (node (lf 13758472331) (lf 1008916278633300040) (lf 13758472331) (lf 13758472331)) (node (lf 4362543145) (lf 7896125303430559924288) (lf 4362543145) (lf 4362543145)) (node (lf 140752589668512) (lf 11006148628) (lf 140752589668512) (lf 140752589668512)) (lf 3162371)) (node (node (lf 12416376969) (lf 8265006115321614434320) (lf 12416376969) (lf 12416376969)) (node (lf 98531217785703672605851654) (lf 9150666047623862812768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803303) (lf 801730899531415588) (lf 136905372803303) (lf 136905372803303)) (lf 3506497)) (node (node (lf 352291) (lf 1117002669220626504) (lf 352291) (lf 352291)) (node (lf 59929625468997) (lf 122608700555332) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846315731) (lf 107763548586026) (lf 16846315731) (lf 16846315731)) (lf 3441009))) (node (node (node (lf 9597689991) (lf 1008913530592428078) (lf 9597689991) (lf 9597689991)) (node (lf 102816619585683) (lf 9298023799943902789678) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191345281055680184474) (lf 91268860657676) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606975708) (lf 945866979670638666) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 9731956875) (lf 1135024766928781398) (lf 9731956875) (lf 9731956875)) (node (lf 138001260044443) (lf 9298140903429819285568) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990891) (lf 101160975794196) (lf 1990891) (lf 1990891)) (lf 3178765)) (node (node (lf 12550627467) (lf 9150593946049359642640) (lf 12550627467) (lf 12550627467)) (node (lf 40136939708425) (lf 9396019212) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742763) (lf 9002893903664964468772) (lf 7315742763) (lf 7315742763)) (lf 3162443)) (node (node (lf 88859811120682653817520134) (lf 1117012564825276506) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120960037978252) (lf 1826904) (lf 120960037978252) (lf 120960037978252)) (node (lf 8121147495) (lf 107764085456946) (lf 8121147495) (lf 8121147495)) (lf 3416479))) (node (node (node (lf 13490004103) (lf 878307492936286266) (lf 13490004103) (lf 13490004103)) (node (lf 466965) (lf 7600977392753112088630) (lf 466965) (lf 466965)) (node (lf 121510733389981) (lf 882782498684698636) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105535) (lf 120953527566424) (lf 2105535) (lf 2105535))) (node (node (lf 1224996691971768328) (lf 819740903752515600) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1564855) (lf 8855401035659521736776) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 111056580591636) (lf 15638241477) (lf 15638241477)) (lf 3490079)) (node (node (lf 188431) (lf 864786796436258862) (lf 188431) (lf 188431)) (node (lf 110514207752328) (lf 12819136548) (lf 110514207752328) (lf 110514207752328)) (node (lf 7584211051) (lf 134151425392676) (lf 7584211051) (lf 7584211051)) (lf 3211609)) (node (node (lf 57727112224777) (lf 1116992771199516712) (lf 57727112224777) (lf 57727112224777)) (node (lf 12470512451469747699730) (lf 738665108095533064) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2039929) (lf 9003056040948131495986) (lf 2039929) (lf 2039929)) (lf 864770297789153296)))) (node (node (node (node (lf 1335431) (lf 117660831678550) (lf 1335431) (lf 1335431)) (node (lf 1400973) (lf 1080973869248479272) (lf 1400973) (lf 1400973)) (node (lf 103367511432038939215052822) (lf 882780299661443080) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410315284712) (lf 7748542345840383574084) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1155085) (lf 1008911880586788928) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 9150593969139103825978) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827031) (lf 990868890010189836) (lf 1827031) (lf 1827031)) (lf 8657969217)) (node (node (lf 3691175955) (lf 7895990169053459496976) (lf 3691175955) (lf 3691175955)) (node (lf 11953940559313576148996) (lf 8855446073854818779212) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 7305658340891777351716) (lf 1908841) (lf 1908841)) (lf 3457327)) (node (node (lf 1319069) (lf 927847086824210496) (lf 1319069) (lf 1319069)) (node (lf 8634058124478226456770) (lf 1004411580500721714) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194345) (lf 107763280150566) (lf 16175194345) (lf 16175194345)) (lf 3178857))) (node (node (node (lf 4630683653) (lf 119857706909736) (lf 4630683653) (lf 4630683653)) (node (lf 1433745) (lf 1117012562409111592) (lf 1433745) (lf 1433745)) (node (lf 104575551798932480008470554) (lf 1098955282677137420) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250203) (lf 909835983628353606) (lf 16846250203) (lf 16846250203))) (node (node (lf 13758505101) (lf 1135017070347386952) (lf 13758505101) (lf 13758505101)) (node (lf 12953526455) (lf 9150503900445091135552) (lf 12953526455) (lf 12953526455)) (node (lf 827427) (lf 882796790993436692) (lf 827427) (lf 827427)) (lf 3260675)) (node (node (lf 12349341846) (lf 7896107262643771342864) (lf 12349341846) (lf 12349341846)) (node (lf 127007486189767) (lf 122604673466376) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789388489) (lf 101166076067876) (lf 132506789388489) (lf 132506789388489)) (lf 3195205)) (node (node (lf 1400995) (lf 981896879422521420) (lf 1400995) (lf 1400995)) (node (lf 12249124504285601153092) (lf 13288333382) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8121131123) (lf 11409391658) (lf 8121131123) (lf 8121131123)) (lf 3539313))) (node (node (node (lf 11208351879) (lf 837769597188259894) (lf 11208351879) (lf 11208351879)) (node (lf 1089971177395601554) (lf 9150485876150976970798) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1810525) (lf 7231925394598193938444) (lf 1810525) (lf 1810525)) (node (lf 139105000128732) (lf 14093746258) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 11745222795) (lf 1080987066810892384) (lf 11745222795) (lf 11745222795)) (node (lf 1126004372998013082) (lf 9150666030031676768320) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1597603) (lf 909834881834975252) (lf 1597603) (lf 1597603)) (lf 3293453)) (node (node (lf 121506572230797) (lf 100066027552808) (lf 121506572230797) (lf 121506572230797)) (node (lf 57730333745221) (lf 122606552645652) (lf 57730333745221) (lf 57730333745221)) (node (lf 16846250187) (lf 891802893421166628) (lf 16846250187) (lf 16846250187)) (lf 3359055)) (node (node (lf 819750800901554310) (lf 1117024659453182064) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 131405532684431) (lf 15571083368) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986798647) (lf 9002902918560800620594) (lf 7986798647) (lf 7986798647)) (lf 3473791))) (node (node (node (lf 900799099506311300) (lf 927843788759089210) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7852204053) (lf 9298276005921082507318) (lf 7852204053) (lf 7852204053)) (node (lf 15101304989) (lf 9002893890470824935436) (lf 15101304989) (lf 15101304989)) (lf 2056383)) (node (node (lf 10805715085) (lf 918820095554846736) (lf 10805715085) (lf 10805715085)) (node (lf 12953526433) (lf 9150566955237920948296) (lf 12953526433) (lf 12953526433)) (node (lf 15369543845) (lf 14093533204) (lf 15369543845) (lf 15369543845)) (lf 3309861)) (node (node (lf 1319055) (lf 963865988238589998) (lf 1319055) (lf 1319055)) (node (lf 127556839309448) (lf 990896932388569124) (lf 127556839309448) (lf 127556839309448)) (node (lf 7449731119) (lf 1044925280483475492) (lf 7449731119) (lf 7449731119)) (lf 3490139)) (node (node (lf 1400875) (lf 918836583665713192) (lf 1400875) (lf 1400875)) (node (lf 16309248211) (lf 74772696432648) (lf 16309248211) (lf 16309248211)) (node (lf 66528306077753) (lf 882806689282687032) (lf 66528306077753) (lf 66528306077753)) (lf 1116999919636250640))))))
set_option maxRecDepth 524288 in
private def p25067 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x77e0de81de869b0c441a6442b893e10aa214c49f0851109e24f8426853f0bdc14f42a385ee0a8a131c1c104c509760e0825c84c30704130421b837e086a1a7c311069d0d2e188834a868f0c441a3434986220d221d1c31307450e9618983a48847127c2114425893e109222ec49d08b9116624e845888af127422b445b893a116a6ffc3131bfd12c624d84b0895f126c25744b5893612d27adc3111ebd3cde1618f5a89bf137c79b4f1183763c4274dc49f1d3505b60e0816c9edf13d42e94f6d825204f20f1c4c509f23d840f14f6b89ea151c7b4c4d10ba51c3e3e3870e8e4f1f1c3934f6784160b627b2c14f02c53d8e0ef81e1002213140e54f6180b6019c1bd4f5f80ce146c1a740e381c6037c015431f860e0c7a7aec4d300423b8a7adc2f70bd204a41514f5989261a8425444b388fa12ca69dc1571a753cfe0958f3e9eaf056406b81949eab18e416d44ad892612b27a9c5110a953d462c1858109c13d3e17b8129053d3d363c687c58f8e1f127a5c0bb02d53d2628885469e8f19c433c86569e8b0c5418784149e87053405981629e831a9432c4f3f893e17bc1a084289e7b127c3668f310bde10a279dc6a51d763cbc2704f398626158c2704f3789a600840f242dd85ea0b7238cc72f0e313cd609d8f33833e06140b34f3180b60792797c5190a2a1a2a796c20b05b504ee0cf813a9e5718e416e4ebb8d4a3aea181c6a906053ca60398f278f4a1b563c386d49e4b04a41524f23837a14440f04e8b85e6069c181471b9d161c6a790c0d104550b7e17a82de9e3f0bd431c82de9953139c2984c8d8b1e162c2704c7d883610da63cc1b7010a081a25bc6b1096d31c66388c7d18f20eb46544c7d98e232341d58c7c991f0d8c273831e991b0ec4638cc8f191a0edc6384f1d8cf219bc3134e398256109a1d9c3b3075e38e278dc03b06413c660bd818502793c5e0db8089040d3c562d78410864313b419047458f0e1d12789c17b030a050a788c4ff009a072a787c4fd0ba53c362d0859f0d153c2e3a386f38e5e1bca3ccc4cf09a21912366c51b0d990f9624d80dd07c91c5617986b5035e0c0a383c6a90cb91b9e0cd869d092615f417880d105921e243c787dd0f761bd438d87db0dce1ee4784822b01e603d42cc859b03fe14140288085005e155c27282070e2e1c543c387c10d861e64383800f0986075c08f85dd02f219b40a3862b05bd3c262be82f101a208a2783c4930d3a12aa756c4eb1d593c1677286a30d153c0e18884a1093e0d3a77dc6b51df53c0630a861d0d153bfe11d809501ce0e8a77ec08904093bee24d81af096d05160a28e2b09e239d20a2c4eb09da38b20a0c14102fa051277cc11908090a3e177828e9d870bac7614ef785261b3277ace25076e398a779ce250776324a778c09107413bbe0a8814d07413bb63ee871a9dd7176c7604ee98d3a124c2bd83dd0b363b9e745875e9dcb18d431984e09dc706f40f14ee181220e8a366c1bd0d993b5676f8e2b1daa387276fcedf075e0eb464c4edf9ca60eec6444edd83d235d276dc2f306053b6627a861b0a8d3b5e31b84790cb93b561da83ad18e53b4e2be859a9da315f40e7822a9c7b12840738e3c9d9f02441d243ff8c760ffc22c4ecd983a30cc1dd8bf29d973b2c71583b919313b2e1db83bd18e5325664a8e6d0776389a764c493033a3b0c2558ec78e6e1e463c987909d8b0bbc1588ec3833a0bf2760c2ef039e15f4115817705213afe09481a7057e050a75ec2f50c823aee2c0868a9d73126c23f84b29d6f127417a86430d15196e2e6865a82db16ec08c825e82d705ac0bd816c9d57130c75585708673142402a83389d6b025c26a84d3099e086c0a9802a8d9f1f443674eb38e7a0c7a314c6390d15189631486710c493ac63d586fc9d5f07dc0e44319860e0c62756c64d0ae13aae3d387cf0f2d3aa62aa856c9d4f0c1c1904ea58aae15b2751c19f027d3a8618e85711d3b1d043d5c7c10f551c4674e87109d3f1e9c2b647578eae3a763e7873c9d3717cc09a84268de31ec43784e998eae1f3c36b4e978c22185c3454e9580960cb2749c63708b13a4624d84b68ae70c4c748456f8ae612ec2b74e918ac6026c1d14e8f8c820b6a71ec59107c91986250859107d1197e32f866f0cc11d3e25083e48e1713e427e8e3c8d931b2438547098e121e1c3a747138e261c42746c66d0b361f6c745c7dd0f651d263e787568d731ae43a44e898f9e1c42003c0070006155c102477182560652360c6c10ee11e8628183368d771aec3d0474b8d761d2a743c7590f821dba362c6c50e2d1d6e2b887570e271f3c3d346c58d8a1d6a382c7050fa21c4a381c7cf0e053a1607b8e838f1e3a063dd86e6826704bc099802a9cff04c4096802a9c0b049c092802a94e7034407a46cd80ce0792365c57d0d3a1254068819b09561e243c786cd0d961dec37387b9088603cc1da859893ef29cc15c82ab056e27da539ce0514e60ab45084e05855e0aec4f84dff829a05441d24df99bfe38141dd8df89bff0ed41d78dfe84cb09946e6826d1c21099613c82651bd537560bf818702d107260d981c89a9339f413282751a6534ee33b866f04220b7a696cd2d04f2099413a8d3a9a5b352413682831a5935266a482691ba939f66e682691a7d0c6e183831a993f327c65183b91ced327e1dd83b7193d) (q (ReplayFast.packedGroup 6 0x53c804504384160b7a81fd03f02aa096a0ebc05103ad41062008410a07f05b412e85b908b104b6096829ea07b0f6c3b2c7650f1d40ee0638162a06b048c81a5039826a10a281bc12b085140d624b82ed0bc2094414790338e5a1e6a7e8c3150626115a775c489030a049c0928fa51fa23baa3b1c5e1051d107e20f8762a06305540ca4f779eee03d2817c12b1d9140b61fc8e9aa05707340fd50298dc21d1a813c6bb0e7d3f9e33f865c9fb3068c7ec44b785ea3f9a0d6c1ad096d3e86366837c8d6b06bc35a8fa0a04b04a409f4f858d4e3e12805c2112015408e6188c0903d63032810c4870e0d407e2558e831fb940760a8901b833e059a80cc1511f491df63be878a9d73068c3588eb8a02f067c0b144af88fa12ba80ac0d301e5404e24383d6a0231ac4257500f9f9e0c7a242c6a7090940361c08e3ca017095c015500984163c7a803c14b029a00aa802c15102d1400e3be8760a0031ad425a4fff8a5201bc7b94ffd829e3c7a7fdc19f1e32058a7fcc14b02cd1d5e3ab831e9fef0cbc1ee46cb829218c43654ff58ce219e432e4ff38ae21b843d74ff1818e05aa7f7c21b04453fb62f5868a9fd70e0c7f4c57f07b53f9e31e82dd0b6b16d434542298afe08a27f2c7370f2212b27f1c03b01553f862b0821a9fbf190416f442787f2116433c842689671a9c2594fdd81a203ca7edc78f0f623a043c48eed01a215f476987bb03e203d27ecc6b109691dc624f87709faf1d543c74fd586460dfa20fc773083d1b6605585310d761b6237bc6e10ded3e0e7c185989fa70fe471c4fd1818605927e7c7010e8d3f3674184ac9f9718c41c184429f93083c2b24fc781aa0f727e2c64308b93f0e05c80af00553f061fc845c9f7f1784091841e9f7b04a41514f918af63e427ddc5c90cad3ee60a484429f273e4c09e4fb782fe063409e4fb580b63b8a7d9c5111dc5120624084ae890b068c24284b49f63054422d4faf80de03d27d6c51b0699120e24181a309613eae23d81ad09613ea631684429f4f068c23f84b09f4b067c0b24fa3872638f27d0c47b09693e7e0ad864308b5167623d84ae8b2f167433385969f3b06b47484f9b86460f5a7ccc6e90e6d3e5e02281ca9f2b05047c9c129058d3e4606983da9f1f13d42a54f8d8f62166a7c5c57b06620f723dfc7390f7d3e2635b873c9f0f011479d4f85835a12ca7c1cf7909593e060d184b49eff3cb403f4f7d8af6166a7bdc4ab1ef31e443de4f778ebe1b8a7bac5291da53cc62888f309ee703d4790859a9ee318b42204f679ebe3d5e74180f49e7b06a47484f3b89f2072a796c05700b20652792c6c30de93a167428f5e9e431bac3df4f1b8b0a0f9a77fc45f082d3bf60cf813c9dd702d40154ecb8b0a168a764c33d08513b1606980f49d7704d42f98e9b07f60a9c08c82609d6704642dd82608dcf0bd43734ea1837a3cea64ac4f11d65323e1838ea08d97118436541e3837a078a539c2f71e491f861898efe8fbf0ad477547dd837a3cf23edc2eb1d911f5e7658c948fab0bd47b344b3893612ca3e8c49d1ead0ece1da83b28f9f0eec78d47c7806a323a3e0c6351d751eee1788f208f730be47964321860e0c823d0c5591df91e4e18487a08f0f1a84762465b8d46196a17ec2eb05f908a61788228840f06dc1034209836e0822102c1b704090e4618583908eff066453944ab892612aa199c30906650a46177829083af06d40eb41d5836a07520ecc1b503b108ae178822a871b0c2c1c6428d85de0a32145c2ef0515089e1788226863b0c1c18e473b807e0c6a1fbc30d07ed0cd61848334866f0c2419b433b86120cea1f9c30d07e50fd618683f4887f125421f4443892a110a1edc49907b510f624a843c8e731cec39c472d8e761cb2391c73b0e451bae39d86ea82f31e4c0bc47678f261d9a397c7930efd1ba63c986e8801f1cbc00747018e5e1c02370c72f0dc11b0e3c386c28dbf1e1c36f47b18f761ee23b2c7bb0ec91d563dd87548e3f1eec38f47738f8e1dca3a9c7c70ea51e763eb87d48efb1f5c3be475d8fae1d723cbc7dd0f2d1b1e3ee86c68ef71f743bd475f8fba1d7a392c7dd0e491e163d887848ef31ec43bc47838f821e0a3acc7c10eb11b6e3e086da8eef1f443bb44c38f9e130a35bc7cf0d6d1dae3e7876a8cdb1f7c336479b8fc219b23cbc7db0cd9130e3cb84c28def1e7426146f58f36130a0bcc6f702f11b1e37a8178801f1b1c00746c38d86003a35fc6bf001d1af635e800e8d6f1adc0074441892a1102210c4970841107e24b841e87bb12641ee438f86160e3a1c5c30b071512a624984a8894b124c25244a78926129a7acc19d1eb13d5617a8f549d27127474944b7893612da181c2f306053cc60de8f309c73127c71c4f39837e3ce2795c2f51e553bde28d8ef69ebf066c7834ec38d423b0a78bc5591e2d3bbe1898eee9de30c4c7784ef98b763be2767c3131d9d3b861898ee086730c2419c4e95861e3a521ffc49d07fd3a3e17a8e8e8e1713fc385423b85f208ea0e5c1bb03950fa625083e8865b0c3c1964455893a11521d3c313074d0e8618983a0873f0c4c1cf43e389420f8a1f0c4a107c10f9e25083e685430bdc15042a585ee0a92153c2f7054d0b8617a82e085b70bd416d42d985ea0b620f2c1bd03c907860de81e084b7070412d425f8382097a202c3150809) (ReplayFast.packedGroup 6 0x1e828acc0410639369628185051b49455e408882b05ca20328aac0850aae08128a9c445074940e62f99038a2a3142c286868aa1c71444871509589ee42528a7c4f71d2945362ed828ea297082c876514989561d941ee514582a211628a1c4d30996151269bc061032932e669b8cd104d232e269bc28104d634da60ccc19228645141ae8e28a287450c60e4c19a292450c60c5149a28a38628a3c3551ab137de6ef826f050e37aa6efcd0904e23332678cddf04e209bc6784ddf99960a1c6ef4d199a3237dc1438cd29a3309c41378d18a28b0d8c1ab8e42a28730c41aa8c22a283062c0c4913f8b6a0982304c42f0c1144f66058c1384d2304a737cd031ae20a1c737513b8b12138289cc0d1208e3d7a3edc6a10fb544de069857b07b944d604c844d074944ce339867b0cad44c6351861e8fa306943e8906920631274818512f83423b6a896c57b21e544ae0cd90648c131a643044b71850e09cc5b849cd8936127c24e89bd139a11844e74bab97562da2087c41b021d2eae87c912b172606440c18baaa25743e4895908516f544ae1378ba097572eac09f51298212041c5d15125857e04fa891c5af0809444e2d885d29e0701240e54bbb84d60a045b8400180020c7a5d5c67d0316016c14990d303be134412e822d05bd2e3e0198bba971b0a4c1634b6d9782127c2508f5b17252d2602180fd00fd2d0e28085050a0644945a18f0316d214142819125168614045c78bab16da3e5c84284c9222609fc1398b8d22462d225d5c26f04f62d245d58b8ca24f101420a512580d243e2891cb8f22430a4c12f801d21a52d2624f84a116912eae02d90d2971706440c1813e96932e7c7ad8b8a9687127c2508b491eb62d0a5c6c49f09422eac7ad8b8c8d9f01443674b6d893e12845b6511f893e12848774b2b88362caa88ec35906aa2eda742c19b1d0942860db84e52141446e12f82e0a233409c18e51178526077a888c1c32053027c1114f59a04e0c7a757d1111d4d2eee2748eae96eb13a40e44b6d8a0a140c5b68f5b16e92cce0ce86a105fa3b1c7ac4b1ba0520c721f8c6b707e2130a57fc49b093e12745998b2b163610b41918afe96972d2c1a48bbaa22b034c0cd8fcd9f9a03d2889c49f09422e547ad8bc4a2231d1c37080aa8643423c8148320a21f01542848336a21b3d343064f0380ba3c0a885c6f302390e2e2aa83b108760e2a1a4c49f094201741b78348a213135c20246dd8dba1bc408e5107893a1284882c09b0ac60e9a881c5b104c1440624f849d1df13f3e0208fcf1d4d43fe1dc8ea68453035411450fda1e212aa785cf0b023943ee21a87778eee1cfa87cc191030604f287bc6db0da143d634f857b03323e367c682fca1e71a747af90f19ef2166a7c6cf8d0e6928de2188433146d3be618a8ef8a1df01741a450ed8c86056c16f50bb89da42ea7d6c0671f5943ae35586268c531a9431450e9a04e14ba873c35f09ce180c0f7853083ab01540ea50e58a22434a871c22d1dc54386287834aa1bf1aac30f90dd8d02168a86dc63708a9436626881e4a1af158c1d250d5810e0ed4053410d861a043404186b688bb054422e438d810e15541c650d385260792868c6390cb1433e28281d6871b0ed41c650cd8526097a865c3bb0639432604c809b05bd10ae2f9842a8eb7021c2aa83b50eb60e32863c21102ae0b620e9cb6516ed07460da81d103a63c92862c7390f99430e3e6873905f9430634d82fc8d931b243a34b6585022d9285fc4d10992152a85ec0150046032285dcea71d3a15b285cc2490a913ac6758856ca16f0be4179824ca16b021c1c650b38a0614ba858c793215f1ae4840c73d063d2e465c89081211142b626b85d2a1570bd417b82f903be007413184d103c142a602980729dc3133c2808ee107b20cda807c041201e0722853c2f505f242962b1809b0435428e36a8072a143155c26146cf80e61b3c37d81c8a13f0bdc17c8f22a13b006c064509b8a060cca2acc05d069902260448559071d426604380aaa12f10bc57f509586e6424e023832ca12316c412e508f810a02aa63cc55718f142361b0831e99530d542818ca8a0b3010482c45a98a1e0d32087c5a9021e0fda845c0150395421e84382c6a113063c0c0813ca10f19dc342861ea10b0114841c4fd0395420617b82f920ff016c0ef507d8afa166283dc2ed0c5e1e5a81dc17f030e40ea83cc2e705d22a0283bc04106323f3e7e781c88b6b16e42da507599aa38441438d3ea0e713ec74a50718b92174464644b5835204ac25a8671085141be3588f3c9fd303547f4506d825604f281ec19b01a640f4256506b82b6190c22c40d98d46173431140d781ae0364015506980f201d401550019f320bf20d7c1af2001419e2f882a6a0cb1a4c23184aaa0c711841c18e4ea0c31ab4748505f8d42417280ac19b202941760cd84aca0b717840918290a0b313cc18f50578a4a290a82ac52514993df62938f7ca0a7414c4d7842f15fe118c5855053886610b45958463166110ae09a842a8c1317643044e598296058a710cc71076638841dd8e58a0a3045c08981949c6314a41b449d988ce11844ec4c9f993e38c2827c2f5029e0652826c14f05bd412e0cf8eeb027941262c880e707cd1d8e09187629f7318c47dc454f829e3caa1c9c393079915362a684c50a9d411e74180f2a08b))) (q (ReplayFast.packedGroup 6 0x8e611c9236a4a31a743498ae0a49f14a42cb524d9c0a1f42846c031211948862799220a3931a5c8e44fc78afe3f1a356c6ad1f39465631b919487f717ac1fd517f8be645fa8b6c51b22d90fc618683f0a49712347f8520fa41e461251cca3714714926293852b1369491e92381f503de348a923cd7f03ce36c2922ce0d1b3207ac69f52439c1e31a41dd8dfa9a4b07bc0fa8d24a483142c27b8548a47f07ec38787329c87390c70c83591c5148f66b78da903d6399291dc1370329390e1a9835f1c8538966498e4d075e389291cc33d207148de02d921c8f071e0c3a05235813211440ae5233807e010465b41d980aa0762914cd4d1b3e07ac7144a7da4520ac415e8a7ca4630694900813c8a2b14540f04f7b8d3a3dec2cc522f8a1613e42a4522d94061f6c50e522b89f246a276ecdad1dba30ca914cadb056a29ba913ca0d13e60acc522522580aa3c92911c659081a1972910c4ed09ce361290fc4e909de13cc71d521d8a2a3b8a90dcd75075a358a90cc515046a3b8a87ec69d21f930366168d6f03d236a251cca21143a10bc50c4a37946e28e20f6d21903da303460441ed83da07cc69052199b3234fc0f48c14a42f38346cc81f11829408e9099022981b079c60652158a5614a45915213a42607c40fb8d20a42735cc0f48daaa31f463c60852119c0a050a7f9c03d17f5029e01b8557010a3fcc053520f8d3a43c2906d1850a4a43c2905c5250b35482634f82fca0ef13cc83b52078bb60a32902c69f0b31460e8c18f799ef2165a901cfe51d853e0e34e8f82a40305f40c68102a3ff0c441878376a3fb27741728992a3f702fc1e851f9823210528fbc20b209947d63ae878a95470b8c55151f393c60b944cb516185be458416d51a787f6469a711c4670955388634c842f22ce1822638c4710cad0ece6388e2107660ef41dc8e22a3e30b9c54151ef8cf619cc246865ca3d347a447d51ed85ce26aa47cc2e311f12a3617482e715191ca638f8728a3d7010c06451e985ca23e28f3c2811a11384670685fd1c21479670491e39cd217fc73251e188c6268a8efc79d0ca103be07784aa9aa31a642ec842f1aa145f68be8e90a3bb066c6c151db8cf619cc32c512788de449a8ecceb30821427600b802501913eee008909c9be719ec3398fba8ccb00e43324d159a2a36041378df2a3af440c8eaceb308293f5e7eb8368a3a7094453c51d185ca26328e7c513069d47362d8825ea39703741f151b7a36e269a8e4c6990d362b628e3cc2d1c820d7473251c58ad22afa8bbd1771afd470e2ae821a86af30b471283571c8147066168e2506c639928dfccf31a0e0eb46704133a34a04ca4ccc2e305d226628d1c5b1234522f645e88d191a246fc21788b2917b22f447251bf8866234252cc433085e296246ac42d13a122f646a842d117923464688431117146f6219842f155144ce2e89132a3770ba44f151b985c6265a8dbc2e3132946d62ad83a2a36702340458194a36309443b14a39948a10b451c5169a2c645a2597cf7923052bde57b8b2f085a2c1a57bc433085e2bda8d7c315061e103a8d1d1a3082946b60e7905a9d43142c2a4459389a2135c2c942e18d1219ec34386811ea23a840df81c1054e061417051ab891205aa8d4c50b0a8d44ee28585448b1b163489d51a789c2469618a83110845468e0e083150b7613828d0c31707a1467e31881490881199627781c88c1f16ec20a4133826610a21fdc3fb1c71182e30786650c15466e349919aa33b03a40ca519b88ce12928ccc3bd18ed400e7328e2506aa39027e5cfcb20063faa198c0d502460cc21eec48907ad0cc619885e107b9465e7068e0106aa37ea8cac4791f61464e34c84aca323008c00e80e8a31f36f41b18db6a31b04d41534d198ce61a0430f4cf18d32292220fcd1919e2107c6c3518b9bee35dc65b918984e634ca8c3cbf3192e0d8c639441f84e60a1c69c43dd883e0f728c2c69d0959460e34e84a499e3346465d4cb599e232d28c0c727052137e66048d4d06c635ca636c0411d4d319e1ac8e1a8eab1d541b54c659bf231b463283ad18cd45fe09a82a481df3a0c07741d58a1207528bec17d085145ee1ad8e42a2f31c941484e5b9cb632ac1d78e3aa2ef34441378df0a2eb39e465083bb1c6539262e7861e987712247d24c279c9230ec6138353184139267248e1b06b638d2724c35706c239228b9c03d039145c603181e4a2df0b142a64cb59ac232d41398d309ad73acc1534c4f9aaa313c1d78d6a9b071a646b4447588ea195a58acb23085e2c52056c0ad1ad635541d58d82a2db019c771516b86a635628b4c13708513f5e7eb84ac980b00c460247558eaa1f22886d051080935a62198d51a21a12b26a5c5db0c1902b60568d510762352a056c3ad076e35a2054c0ad000602a2870c37100ba43828b3cf4d095931263e287b6988b31246a583b5188931261dd83ad18914596088825ea2c701741a55161822a097a874d0e90639457e26484c50526434c00e8262992b0c1c64a4c8f89da323a775c17d1dd5078e27f81e28fc30be43f05141822a450289cc19b2271457601c81c88c530bd431450e78a0a439a87fc03b21fd3fae06a8fea9f9705247e54fdd83323f727b1c1bb1ec53b461788ed0a2b313cc8ac50cf83e2433a8adc47b09611f3e18387ce8f8f0c1c3e347a1836e) (q (ReplayFast.packedGroup 6 0x20da8d2c5e7234944ae90c8897114e1fe499491af115a4cbc89588a12666120c4095333914e22b4348830f0626224c2b48c2118564a541d787bd0dd203c2997d329265e1fe2996d32d11394cbe03791ff111d46be99488a70ff2486444b830f06224cbc037888f095e22841bd851f25c244b422f91aea65f229c90c88970af6034c9975329914e1fe490c88970af6034c010801900d201fc99488ad265f4cbc998c8a1090a204a997c19b0d3a03d474086e90f1e1ef47af859b08be149c45491af8b9a46ba996c313232a204a994c8a726524cae187831125c20dd2994d2192652225a90cc59124314ca6034912b24b22282993c8770c5a18fc44e512b81a6066c07a8e810f1e3d7c895845f113a3a4c409521986220c4c07383e89fa316141f04e9382a23f42330c0e70cc10a8e8818eb3022a3a4a098c2c10bd20bdc15182a1032204c490c868aa64b0b0c812504f8ad23dea627c19f209d31166228c4ea6470afc7a747c38bb61f0a8bfc2bf22fd3f5e34e852508663f5a926c4330a563f5a6abc0792499320e6418d56a33b46cc8ce500f89e6403a990c5e901b14c7e3518626a5bb38f496e5253a4a62652856c4c72159487e34086730c4d355690f92211aaa13946a952f78d5e4bda98ec3fd0829434635490d0a6371aec6b45319a5da325a98bc48f088a105298accbb04d634e2989cabb085e2ada988c4e70a0a43a2987c4ed0631242e48782b31215473e2c291cea61b082c11d4f8b81a610b47c58765218538c68c2878d0ea638c28c9c19b2325463609491709bbb17cc8c64d579bba355a96ed2dd1eb54c2e10e823a9bcb0eec6f28dd6a613006c009807ea54f157c22583a48e9b4a9c3a6530789a213242a2510ba2161d426f2c3bd1bca4c1c7888d32a60f10346fb52c58bd24a3a7cccf9901e149d62ec843124e91c4e2b887131e2d47b635792c49e2b3c542e94999881a059a4c5c99923da262a7f6c49f1fd94c162da826281ef105c8a9841481e303c40b980f6a4ff1a5c39987350f8a1ec493f860ca60711841c18442a60306647bbc0d31eee44da221c4ab0efa110a813d0270f8d4bf631c8706844f15f40e792fd044d4bfe7bc8f5ea5931abc96452fd8e520a3297dc2bd1d854be633d86870ce6454476c52f7858217a431352f58afa43c634e90f121854bbe9778c9aa5e7224c448802aa5e3149c0fd52ef9c5a0eec73a52ed9c520eec73852eb8d0248dc15252e9837e06ec1114ddd8386320c6ee826f19d54b9e1dd8d74a5cb399c72683b519254b8e26784c70a8d4b8626984cb0a8d4b7e26a84cd0a8d49e60df9278a5bb3a6c366436d89ee143c1b6854aa5b7401c0b1404d809a13fc1965179806e02aa8a0c4ef1d6219926b4c5050a5d352e09482f70d160a9c16a9140866315fc19847c388661a6429582b5039e352c6b487c302e245e296cc1b7010a1ada912c1b524494b5e24f84a106da0d1a96ac3c700960322227c453089e1042763d0c31d8e4822969c5cf0b8e1382968c2f90b1e1a2a1a3c50f068d05560ac8154a55f010c95752cf82563bf23c1c78308d14b3635c8332a59711ec25852c9858244ba963c63b09c20e7422d415b82b6190c16e52c5858a3a2a961c50f0ab13b262f38ec8a58343143034ecf87923b3a945c6730ce24a2a95fc2c5049905560aa802aa4fb16147504fc5a4fa1382257c6a7095d18fe0ad8fc48c7718ec31f84e081bb03741f352bd8a1a17ac27052bb845a45b295cc00d01494ade35585a2a56b11ac25852b3808e0dbc9374e9f8aaa3a7a958c6f903914abe048802aa55b125c2498435254a1dac3ba52ab8ef21d32954c08b01221d3a84dc499092e426a953c77908693a1e74392a5892a125c08483f4a547179c71c4fe980a60cd21c7c555071d035606a8fe88b97011402d807e8b8b17142e5858ca1af0bdc2f4868a9a5f026c86b434b80ce0d2a258c1a90961328629e853709c1320e697828704e2332263bcc7719060d54650434b8a360d2a950c5ef085134be65982731a5d345e26784c70a9533ee2da825c99d3345c67483ab19f516ce2db85b30d1516ae2d685ab0d154a7e2a185a29f5f06647d7529d8afe073c3dd52038d42480a94dc69f2407067490152998bca178c2705297865e412294ac57b0b314a1e0cc9286a527312490552918332034c34f857b1ee54a3e1618a72a51b179c30f528b867a3b240c683e6a513150c8755287a00203d2129c253051d4a1629d9284a1871a7482e46098d320ae48618608a50b15047725283867a412238dc5270d2e0344769871b1da14a0634b905d0f1a1e3c3e287b10c0a49fe335859aa4fb00941d2527b8bce10a281ac2ab20690c861dd8320a0f315f40688ffe8a2f145c3454a95a0f22a520b2cf1902c949e60de823aa247105c8918410a4ef15f49054a9595660b8c54a525b8afa08ac38d920b8d2e482a7f4c57f1fd2496c11552758a4a183287ac52721e949ce2d88262a4e301fc02b805d07cd01861a3834d00c21d3a937c05d00fd49b633786790c4549ae2e692698916197a933c5390a7e3b92906c697241935ae09a90391d3645b46b55265834e0c0a931c67924c317348984fe58d36067476184331fc9497e29e85371dc9497609482a6845308a47f4925b8ece1c8292cc1a920c1495e0ba83daa4ab0b944b0525385ca27828fed1fd1349) (ReplayFast.packedGroup 6 0x1f4c4574029903e00a40ff91ed099500a601484cb103d00a626d8029106e215412f82e31102153c40f485585864c8241cc161264920de17488d68997122c265481b833e058c2bfc185027d134e2bf84d28ff30aac43247778eee0c6a3f1c5271d191d8634a928689a71fe43f184d285d70bac178883710ad137e2bd857d119a486442b44d389be20e43fc84d3061e0c54462842f11921d841278f3710d2206c247819f04a23d9443e481b88e6206a41cc7f909be1f8c23f881a8fc70c3c188831510aa20e43f183b510f231d242ac311062a21ac42a83af193a106c6434879883631ba3f1c30f06220c4c18a87e290730eec1d6883890d70c3c18883151c5e106c70d4863861e0c441af8c6690730c4418983151902106c64547f9a35e1fe2416c47f10291fe640f84d30916235c26582e903fe4b24435825111021bd60a781a102c5132e26d84cb0de9134e26d84cb235e134c40f848b0dea122c41c88d689a7218c26d84cb0dea1fe441684db0052134c12f819f264921de472883911d1218e3fc848b105b0c3c18a8823085e20a441c8761105921561888313062a21523fcc47b08fe1fe242ace57083638fa3fcc7f9103520e68f6881385d207fa3fcc30f06263b5226fc30f06260f42269c4d30502137a3f1ce1f0836385a3e9c07d23fd1ed68f681fe8ec3173420a46f5861e0c542e984148c7f17a431144df86220c5469a841b1a61134e1888315199e106c665438983161a2a150c5e9054100862bf8020860b053c16c4021860a0c3c1889003060a0d441c480210996134c00c90b900fd10ae2798fce860b0c146b7830f06260a046718cf7075a344a182cd6f060a0f3c140842b20ee137c243881a89bf0a0413a80210996134c65c8f4519ae444c869861b198607ac688442b861e338a1e7c30f062a10421c3cfdb0dcd0c166b78313070e0c141408cf6870f0c541408d0a860b35bc1e781b309b600a4182830f06220c4c18a8275050212246718cb919ae33bc279915904c2097c39e87450c7e10ac14986b91186230466183ed0a12443c1c386f4879f0c3c1898e9309be10ec1e788c289bf0a0468743ef806613bc75881c887130c3c188835723fe0c3c2bf8389183e353c1f78839061e07dc3b08e3287df0c3c26d802904be37641378ce2871315fc26d80290712097c65c4389a3fe15fc1f7838909be1ed415b88388f6b3afc0ff44df8afe350418a8d790626359c41c87b505c6137c21d88788f6b132c269883703fe3d741608d230a9607c46bf44df85d22ccc40a88bf090a22e21f7d1ff0afe0e241f7826909bd0fbe8ff857f07120fbc80781f703e607a43b08e13052636c23b0c4cb09a615242a58241251d137e26584d3201e07dc0f48df11b2215241208f5c87df136c014825f04d220e40f484df1b210e2626d802918160e2412f8c128713302c3da8c1709e61d8489e91ff06220c5421588b3062630a461b8c250fc6136c01483050526098460782c900aa21e41f7831f0e7a1ae435b8389221d1ed613d8bfe8ec300d40208c0a8aff132c00c81ca890713cc0e4440f8cf219621d9c4611f9507fe20783b3115a00a40108027061e0064189857f03fe120c979457f86220c4c8e541ff876622b4996857f112e22841d988ad106e215423083831f9621dc4098ffd03fe08a22bfc40f07663e14456440f906e09341d988ad004200640148027081e4bcc18783130907121c1e6440f881e1fe42bf88a10336120c22f83b3115a1a9441b88550ec222747f58fcb0ebe21dc3c486390956196434c85cd11511d861d993348aff120c1d9847d1159120e1d988ad21b622743da933088db034420ec19b01e50ece1d9846d1142204c22f84632665103e99b88968767204c187831307661224449840f0ff202ec76a440f881e204c1d98489112615a44538473113a11b44508693106e21541888313033612ac3c4875f1fd63f4444b43b388da2284349883710aa0ecc04f841d26761fe220ec0bb1025103e23688a10d26204c993883710aa0bc42bf84831d262274231876110c622a48d28899081e19443ec87910e5e12ac252816f083a1102207c483061e0c5420747618d26124c18783150f2e1f4c328840f8b7a103a241d32f08da22844498483114e204c3b08e93113a1ed6189933720c6225a3b0c46d1142224c2338483114e20dc42a87b5111e027c99b88971fd60e0c3b0875d0781223e23688a10906229c1878311062638949949339111e22a499ec54306e94cee068904783363f6682384aa8f6b204c239889c890711b4450848308be20dc42a857d0d264c9c2cc87b50f3a19442de8f44890711b445088131d2622742318e6c879f031c1e7446d9026120c23f881308da227444984651fb2229c2b48e6ca64f0c4c18a862f264d15fe41b885506220c4c2ba857f07c2225a99cc42f235e2262947c5e91eba4a3a99bc31106263f4241bc23f106d0ece187831307aa0ecc4494f738d2e034c2bd85271ee53dee14d81e4916b066c7bd487986260c5443c863f11690c0e0d083029bab375411d4e4f875a393a41bc23d106d436e189831521b53e0e2bd8f8290c70c4418a85db0bb2218c2158898a66b11c44564837848220da999ce9311394cbe2448812a6530c54219842d11524a8c44c446d88da3a4a906c433241946be1888315225704ac2124837a256)))) (q (q (ReplayFast.packedGroup 6 0xb3c113883e8903176c34b801701a215f417881c10f361e5c39687230dd61ecc3ef883b20fa379407942cb890211fc7c282ca890311fc16586a7037606fc11184812139201600b822504991f9615887da859707040df847f1eaa20243f2880d0596005c0e081bd100a073c6c748099012202c4084809837e11fc0e08f5505c620323f2c7e5048e202440248218c6e1c1a404c7e5037613340de84d5037e34a46c581eb101236f23f2c811037e06ec4108805033a1a8442d82490fca088c04f801701a206ec0de81bf01e634a46c58e8103ce1cd417e485b900a005c11281bb037a06fc126822301fa362c60881e91a51216639b86e9109b005c0dd81bf20523f72415c4891e9520060a884731f4911fe415880108fe455c42b8017044a3ae412648019056213442c884d1002117c23f91571046216c2308467203a237242dc8cb05ca21ea400c84d037606fc42d824904461a840ce8017013e2004172901f0fe1200600b901f1001216e23f8017044a093423f915710af06ec0df80bb0445213623f9157037606fc455889f0d26213441e8222909b119c4118890907b005c04f80bb26761fd2415c1c1037e0b640a7882b038206fc16c814f08fe0ba44084839875e00ec847482f87021d3a416c0c71059202e414880a905b0684802447fa3da133426e85d308fd20a60e081bd264520268f68546891b149c2cd43db825649ea0d1c32307a9005e00b8809034608fc3f441a38346005c404823d1069068e4048017105e034c4168809002e068c41c82e50af62134402883d07b61da43af86eb0f121ecc24690151ebe20a41de883a891b06f40df848d23de031c6ea483d8702465441f83831076123406383d290730904422482d9012005c416482f907220f2416c82f1065068e00b81a31081005e4048241002d2096355929e804b0ec41de8c88802f202411f81c103763524012801705864b7a00bc01f101220e426a81c1037a00946ee834f09ba06ec2668017204601fc09b92c5054e0dd48c585d3081a3fd2012c2a9004a20244178839037606f411e882d2426215c412887504a2218242bc1c1037606f46c78d3303d6379a412c69f104a214c17187f090a7034c943482d89aa3b6423f482585c621fa23fc1c10376462a012c809047a068c46f847f118e202441784d9107200941d18857114a1f6c2308825232a236a23fc809047a11fa40ec32306e911fe41188530346202441c92e9013e1f944108811038206f440e90151d021cd4761882d08fd216644182e511cd215e452888705ca23b2429c23f101121466cd8e1503d6351a2cec1992411068e2ce81bf037a2024339823b02fe456c0d1484f857a149c23e459d8b3a068a417c1c1037e0b6416d81870cf649e20d1c1a3101111fe158880a834708fc974909d08fe068c0b38187105d210e0378c309073039c2c89278905f49e43398f80905315ec90248278c6e1972411c0c725d120264118853104e2174172880910522142416c2a91e9d20a60e081bf0609209e4118853038206fc7aa82e310a1208e4118851038206ec413824710b220bc8f682bf10b64b7c427852704a234e41408cd2904f208c42882e710120c0c42e4823838206fc1828808903f162c11d48158d364a1a409c12b1026186409f819f137d204e2f39261163a189c16282e915711fbe29387ee8fff006492f8f0c862b0c5482f47fb8b2246d23fcc0190b9a19e494291308fdf06743f5c57b08f9137e01f84de8fcf00fc08484df9e160c7a26dc04700fd0d5e1ab84df09b60d4c61147d38d424a1a3dac0c9008641b2397c2e9138d1ab600c863d0c82328234ac4870cbd1826284922489bf307426dc35b06c23862269cf870279132e1fc92a288fb1a7c7c6445d8a12042491243cf8d5e44ba18ace830efd0c4e34c84a4862318e47a0430f843e4132175c52b056a47720ffc19d0c1106b60cd8f5680531d9c397838324ae3ea2010d1df0f15006600c8020804f0ab48d64019879e46bc0d6801911a2009c014848b10ed00a60d68823004f06b48d78019117a00a4269842d0f6a117c3ed881510721fe200cc1ad235e00a4269847d0032238499588430fa61fec41184df05d6125c189831502be20e48f6887103fe178434f819905620bf439987310e4e1e5c3b1862b049e117416e88d90c62221200cc47d235e00a4269842f061e23ac3e9802700320c44064848b23da204c47743118912209a187c4d3013e117c187831109960ddc034807d1d0a12243f344cb89a6027c22f830f06221a5426d837b00d201f474284ca8d2b1f4c04f845f004e0064064883923da07fc0ce87db1e0e0aa43ca81410e7201a474287eb0f0e1fba26dd2e108fb0c3c188933d08fa06b426d88c50912208a26dd1af005210bc46484891051132e0d691af09b600a223ec7d3035a134c013830f00320c441d480c9048e122c0ff91ff00d2132c1ba8543035a46bc01484d3013e117c23e84db8ff610bc3ff44cb8d421a54474447d833203c4740878f0e6a12ac17e8843057a23920d6c4d308fa06b4013801908f61ab223ed1af00520c4426584db103e450c23e882d086223ac478856910d6218c41bc3531c9520b6416881f89b64caa356c47f0191132e26584db88fe11ec269802700321ab406444cb88fe132c23d88c8899746bc01484d3086211ec01380190192) (q (ReplayFast.packedGroup 6 0xc661a4813c82d32da40b4845f093e12744428411224644040828889007a13a406a83a91e160c62442cb69113605a422f8411113a44041af8884913b447424f84a1176e2ec41b290ef168d226e0b48b6901aa0c8c22f841122022eea44cc28116d1225e4b9896d1127118c4b5488996e609bc5ce48838476093243ec41b067121de219842f15f112460b484910fc74404441467582d22dea248c45f08250bb6292852912e1094643b89b882d3117c24f849d1e22105c89184fd211504c65d1841b173d035622f81310cfa060c0c5865b02ce2f5c06a887d139a10bc4e2413181aa21f422f8183031612740b3888681ab21f422f867d0936060c0c580d5153204c4444830f02d104c633e86750cb9035624d887d09422c3c128894b02622c8406a8a63047a09045158abb163e0aec87a4251893609141718aba8263126c24e887d163218c42508b0f093e2c4c06a8a63047a09045158abb163e0adc34f857b175e40d41618a7881ab0b24098849b10fa127458c84a1161e06443418bd308762f2c06a839f0742073426b802304c2224c5d04131893621f424e8b19093e2c4c33e84912202225c54c863111320bb455d823d048e298c58f8a2b0afa1f8c5d08b2104a204c453c47e38bb21a5c3f14899893621f4880889705c62a6244bc67d03160b72449c2a723a5224655c84631581223e51884631451222643e849b093a2704443c9c708c626fa442cba504de2df2441c88316d62d7c1388b6091072dc45d4826f170d21fe24f849d08762caa43ec87d10fd2206028805316d921fe5f283b1179521f624e84a11de22f941de8b5890f7119c3ed487988c23c1a43bd1d1133521d604b8139247521ce8b690388bd717ac097842490e313d430d91128bf31cd43d886910afa41f42fc859a88eb18dc23a486f8d2215a483e486d8bce188a435c0c718751e5e0cf857f1f491c8e34e859a8dd701a40a046d981a2215a2b8c17f1d2103ce0cd80d10d3a15f43b4875f0e461bac3c487b31e1208ac07a80f3218612ac83e859b00a200bc1de855709ca0d940f8857121461eb2324c3f9084917e62b3857d033614d4068869d09260bc439b87310f221ba477690c3095603d40798f0904561924017836503e2021428287970bf21b62434c1a90279219e1a98c8490cb1c8409e406580ca34da431c5410a761382430cf951df9217e1d2855f0cb921760cf8f1302c5216e1308d2c87e30fc484040e581ca00aa42cc4732039215e0cd8f668bd7108c81c85eb04bd213612090a4805311942bd8028908b457c0e5484181ea03cc029802f010e01cc87b80aa8a6b119c82745338a6a12e42994517806201ca289c5130a2d100e20185b10235006600c8d56907f0064969483d80324aba41dc019258d18ee00c863a906b006495e415580320552419c01925b520a600c9006904b006494248238032497a408c0192531171600c85c4901b0064933480b80323282404c0192421201600c900a8b1b00642c642e180320b823e8c0190fa11ff600c90708feb006483440d78032035a3f8c01920951fbe00c8c8c8fdb006477547e980323f0a3ecc0191ea11eee00c8f048f370064772472d803239fa390c0191c0900ae00c802a89c30064270471d88ca15ec2b486910c5a00a43ec86508b6f16dc22384048d4f006474b856125a5177e1da83bb1b391776124807e89b3161441244cd83d639c2240c481117622dc21788b08907149c93f4481890210cc21688d28903238c21888ce88ff01f4849438989123e6a198cc5103d631aa181c189071105e6264817885d70af43f742cf8bb60baa098c6af02610b3634492f885971a5c93a42a18c6e31c2129c19d1d8d047e08f8252851b034c7d7428b885a0cc2113c0410905080e04892d4838f1a8492840e38032089400b80e28363449c20b40ef833603ba0bcc4d1234505c66ed8de518bd0486165885702e20b8c09081b1106904860bc81b108fe048435282cb002e06ec0df81c7040621840e7882304463b5c448889b044e121444f4227813e005c068819b08c203cc41e86e30cce3bb43dd4203859611fc0e081bd02520a9c100c48b1fe9071e171817082f306c40b882e30fe905c60908247038206fc23f8f5502f222243f8887508fe0b2c0e081bf1eaa213474087351066071c7618170838f07040de82a905620a8442f4179838206fc23f8f550fe206c443a819902f220cc15e885905f906c6123812082f311fc0e081bf1eaa1a64257888282e312144414121900a048400b81c1037e11fc7aa87f1110e20cc414885f0e3647b44444121900a04844228171105221ca0b8c017038206ec0de8251039e346c1408cbc8243201423f82cb0606005c0e081bb037a135409087e910521fb412881cf1a360a0c6ca8ed91b26149c8f687fc8243005c165847f100a1aa476b924b024220a443688670d96121443741218032005c06884dd09aa133426c8fc508fe0b2c18182a904a2089c0b88121107e20ec365848510810486128801705e207040dd81b1037a06fc0e78ed11712362468d8d8d0e3a1c841018201059a071c0e2830b0e4e05e41468121023e177c2ee8f2482e3005c068847f05960c0c1548171059e073c768872905150b3e8f68848844f005c2be82f10d2e176c11382cf09021e6c0b8872d22990b3e00b84950e3620fa113c0170c62) (ReplayFast.packedGroup 6 0x158c2cf86790c22178c408841309aa10141cc85648ac7167c2d087bb01d6188c2d6850b84c63e1c6a444eba47e0bf226ac563043e0f4a229c3730032016c02c8057003a438427b80470a9a152492083db0a1a114c06c8491049a08ec105821f0f2e262a229c50d09a2153430d82c502721874209824d110a101417c8453107112460d3813e85af0b5c10d445b8aaa0c2c27585a70921092e31b815c822703ac109881081d70bd435685b28033230c286804706e64384285903708b6044c84a84db09aa1e647c384d10031029e0b6918a803303f407583a907a600645c28b5316fe2e048538b6f16ba192c27580a6803303ec0d287110032092a285c45b0f32104a22dc113212a0dcc26d88c30f323e1c288850101d6438420383cb078a32dc22d8d6288bb042418585551aee312c6908087006e169c275860888b70e6c1858d61188e357c6ad8d1f0b4e13ac01b90d50aaa06d437b439b861635dc6258d751ada34842d384eb010e00dc2aa845c8497035c0158405016205541cd809c8227011c1b984db11861e64286851109a2069408988bd049629cc09f812504be37da125c50b0a9a092c2a6813708b60b1a285c1370a1a144428584d1258a187433f85b305ea09746fb467f89a2069433f8df704be045423ac0fb0329044e08987991186143428890e1206e104c23a92c502da37da23ac373026e142c26d81a50a9a233417b84751191233612582c69193011c22dc2f71191044e3cc88c309aa13441b984db008e438484a88cd034a0f6c9368413027e044c20281850e420e6c22d47999186144428584d509a20dcc26d8047034a4254205840d04921534962861b0b9a04fc0c2818f024a1c8433a825f08ae431c3cc4267919e09ec1338ccc919f33541378dcc88af0e6c22b48cd84921532465c4631361232628684d5034a03ec3dd81950fa21e64463c157118b054c0154475a12a1a9445e8475082603ec25048c386e6136c27b90b8918305b420940dd89ee0dcc93e804701b922fe950927b115922f62439094917702641d248b99c86400a45bc2f702520652459c699033601bc92640db834a036c0ca40dd81ba49c200cc0fb0136006488248b19e720f42457c3f908de41aa456c4f706e6152a455c1a9115304ac09f48a789e631b2452c0e304752286031805f032916260c38eef1bfe16241f345bb823216ec866489f81a615ec7ff489d87460e842af845880cb179c313400f801e0192289c00f0a2521d600788748d4f003c35347ff801e1ffa44dc00f19f52266007919c9113003c6274887801e4c12442c00f25a122060078d4a90ff003c89f4845801e46ca2d5c00f0b5520e60078f7e8fc7003c86b47c1801e45423ddc00f1e1918a600786288b6b003c2da4711801e414225bc00f096d1b3e0078f2c8d17003c3e04687801e3cba341c00f1e0119f600787ba8ceb003c74b45dd801e3af22d9c00f0d15065600781948943003c2d9910c8767285c50a89e9143a27f41d98a1a893f2764443449d89ce0c7a24dc05b1f6512462618e9e869f1344264854886931bec35d90b2868f0ddc2878546863308b411143098992151a0c5c3cb229d05a615e91f282633ecc1208f48810300cc0f486ce801f22645bd8319001e2f6c1a38081081244045d44081868e0c640408ba9210a13f45a2831916c200c478881cb173a01245aa8131043a2e5a098c321174d02061a3867d03161274250821d05be05a47c384f91e22072c098801100260054024808104c2440c5e284d716d62fac5ad8b9b16a22ee41848053074e042496c8bcd0dae20e20b4c67d0316087416f834702d23c445b4803706922f7c1948beb17362d445dc830d021206dc04288811f121f1a1a4d0851e222e6c5dc832117d905a61a38349210a05a21a4c67d0316087416f83471e222f7c5a18b8b06522fac5ad8b9b16a22ee418680490f8e21145f6873d172a1c0c85081f103ae1694144825c865313f41944347850a2da219cc711063d0ca68459102863309ac5b4419190fa4aac63e41839ec207920b4c22116b504c6098803f006a2cfa098cb6300622d1a040c49f0942143c1a7400f971602040e1800f039a117c5d587e30825035628885488103003c0e68bab1dfe3c445bd4055a2120e9a007c67517ae015444d813117be0204248861b0936127c24e90f90306345c2a6840b001e05a45e1843b15f6425c57a400f97a6165406a83a9093e127420d8af50876003a0c1c0d508be127c24e84a11a2e448c01183a70799015644d813117be020402a8bd7176a0d4c5e04081893e12841a3405597ae04c45ef92d70922102c30d889b01aa0ea40c8849b093e060c24e813d1a2e153402a8319178610ec57f843101010c665e9849b093e127420d843b10fe02062198b2880ab165406a83a902d2003e5b4803d061206cc24e84a117a62f2c5c98109220e0e9c02a8b9917ca020400784ef0aae1ebc2b6416980d20354195849d09422d2c1d3801b0bb904c644d813117ae0d641b28b4f223e2f02098c491113605a45d581eb0322060c194831902610ca624e8a1a826312440b4840b17a60c34248889b16d205a409885b101aa0ca40e086870a3e1a0c28e84e10aa200f42748bab03d62d0c0d9833907da130c9584339893e2862098c40b007a2eac894826f174a0d240988b9f22160ce21a4c1910306))) (q (q (ReplayFast.packedGroup 6 0x6fc10c4833824220ca22bc47320810c8601d832082f3135c0bc40dd8d2e239a00cc0dd003105660ac8456953316e454c4b8586e24b0a343c1cd0d0d2e0634b8f7c96ff17cc6b54165833e0592402c1c110092df671e916c8ae70ea42b94b7b9de6399a37bc1530ded2dce0cf8f4308b92dc68768ef896df4c4c55f4875812621d25b6c415082e11cc2024b6b84e241d24fec9fd07a10e9e1e883a716d311bc1eb49e193c235ba5b1c9dd05d226921dfc3bf23ea12aa475c8eb0a952d865b082b9056e28ba5b0ca0505762afa5afc48f089210522b5ce9d0ad51bde09086f705bd2d7608a819496b7008c0ab911a93272694171899295232a441738aee96b325cc92a896296ab1a3c2e086068def084c37b82dc96a746ec4d44b5189ae158413e85b2969f0484411861b1e812d2e5a58bf1075a2fd25a5c3bb075e30aa5a3c09704352d162088711224516de2db8416888f111c20a4b4388ce26aa010c693004212aa59fc3db025643840a14b3b8bce4c7a20fc41f0b652ce6411868281b746340d288a101b63b8a599c09907412cc629f84e09657055c3b84b298c6e16ca593c67b0cb9238633c88e0963b054c3fa45818b4616042c1883e963322dc04c87f495ff44cc57f468797221a1a57fcdf30fb121ce4398ddc95f719bc33d85a2919726cc46589b895f311844b54ae788ce25b254cc2d5022a098a478c2df02a60c2c16d472d85ee1cb40158195022a0a9a45dc155117514b627391190a5917be5738a9915d904be09788f0868317bc1a04af59b2e34f40f58dfc957307bc0fa8d1c86630cc46214a99885e2ba253fc81101d5299e17a819494c71a942d1867b24451a2633b86890b45286e33890dc942f1c4420a49fd874e11341eb49e98e4204fa4f0d16b1a992766090802a93ab00641b680dc93a3280c9018a1c939b13ec196434b9bba0d2c81c479995da170457745b78b6e105213ec50d0be909c63cc827104fa34224dfc18d02fe04fa4d8c5ed054d23c61fe84248c7b190431e886291df0c8c20a48ed8f823b62475cf5320cd23a628888a1117d183634b860c91cf1a643478b3891cb278423189d491c71a04339862291c3159441a48df8cf215942f643978a3a1382032c6af00c90d361cb874e801f003c1a648dd9142077a468cd4711a2337246dc68703c917ae0b685ea91b3046c015441f9fda17bc270401f883e320c1af801e90cf219c637835918f5219e1af886686830d0428e43d5890e0f522f6c5f10bda138246bc225002e163c2c5883f1a31234e2af85b291a309bc6e946138c2618642d948cf807619fa2b9c5731da9233609086a5101a1962464c5191ef5230e3518658917f0794414872d032922f60c3817f02cd188633c866f0c4122b60b0815f03292216082811c8f3309c465b4713833e1dc237bc25909c11afe408867c8d5b13a481390b28cff139c8744657827204dc4224643827204dc0ca4609905206522d2c187031a046a285c79b0cad11763908ea2873720a40b3421984ae0864015428b84261592138c27b04fe35da087c41b08761d243b5838f001a0fd2080c5552281007e6b78e6904e2378a00cc01900b6007400d90950516103420383cb08de12241e2801f02ba3c4487083f7073632d4080810e87ef0b44111439b9ac60a0c1408cfc821f0fdc087839b050632da1fbcd0d050235ea1cdc2870735043e67a82871ac9040608091e7021d0406141810e803f142c8708019051642541e28407081a0dcc02d8057003a1b3c08081a7003e0fda22dce691a020a1c6b743f7875213dc7348e5d1c8239347338da90a12116a00fc0190a161b3c09c828b212a0f14206801f1caa380c13f8cf2803f0064285801f0d9d0c2e2da825e821f35d465b845d1ab1007e18584f706e6006402d81390226425414583cb080e103400e804f21c2182400f8e471cc2342464d841b0212021c01b86bf0d82043c1fb8deb0b4a097a00fc28b0272101c00f8cff04fe381a089ca73258a14342a5401f86e6040409c81a70a16425414583c5081a13dc229801900b6015c00e801f0752190c22d8501115a1524962926d0b421eec4088565043a044c443918a8c87341c13f8e0e88b71824229845b0b2a15342a4824d258a134411d820b04c608748c54609836606d40db8d21043a362a285d0e100320a2c84a83c5080e10341d482f305f22e440da8075049a16545f38bbd17c22f3c5e3850908b50a2e00c80750515114e2cf8ea08733157c1d3428b86e6114c2d084f70032015c02d859f051604e428583991182169e7c3918a8a174b1445b854b0a1a22021ccc01906e60a2c09c84530b3e168402d805709ee186c2a5850d0732220445b43998c360e6226ac64f0add0e6612382c6851713541b9801900b613dc1cc854b0a1a29cc68b84530b3e1684258805900ae006c8709095075209042d387c10a160b2444486430c520e9c1e98221043e22fc145860910ee2772304ce671ade36ec72684ef0bc7155c389428b96162cc45938a7f16760a2c533450b80320dcc1cc90bf00b613dc2a5850d14e6007428545a7848e0dcc00c805b09ee152c2868a7313ee2eb226ac453048e0dcc27b83990a96006402d850d14e627dc26a4563885a10cc4e844d59c16193c70744139aea193c6b8439988a6006402d8059003a007c870909509ee0f6c962813f0302) (ReplayFast.packedGroup 6 0x180630091e29ac33eec6b04b298d3a3dd206ec4a301b923a61798b28870f1a741c341bd837a23a245fc1bd117d238634088e096a315745a84a7f8d5629fa58cc1a5163122c626788b08d5b07dc356485f8122217a53eca7d244d0e6e03b839a898715dc2bc84c293c7276c4f1846313ad2fc612f8bf104b936760b3814b02a210125dacbb5186d045612f825d022a3c7a6cdcb3724062b7a6cbc07b1b2b01dc01546858ce21a126c9d1e50c023842614c20b18523c7a300c6010c0639ca1a3c34706fd36460cd88fa92470af415a89229b1f044412d4d8da3d224226c4cd01050235ba6bccd79135522ee45e80c889b7016c26d44018046046c20083a487c7061c45d83e29aff25b44b8842f12d135f62c6874e9af734ec0154d7988ca268a6b5cd6b006e00f46254d6b996e00e461e460fa3f2183a2f6c5ed058d359e17b90869acb0054576d0cd09a2434a574c0e107cd2b9617a825a869b06fc882802b01c20d32175cae915d62bb45528a1505d62b926b0c121217a20f26afcce11a0a35761b18bfc906b20d481b45b984b616e416f4b1f8c7a0b7258acb15163d333614082691999356e4f182e7132d33461368cd09aaf004c0e54d4f806a00fc5fb4d4b8166351e060802a9a8302cc060819f10c934f65a1899c9a730b8c4b045ed8bda33fa69bcd35199a0a146f54d3584d609b46844d31891605aa364c6c9219d34b60c3817f02c5348e0b68414952f264c4e28b6f085e0b8c54b4d1fa1da431c1d24d1d8a4a165c624860c9a37470468d835f06ca307268dce2906c230c216ac295052e0b5418181949a270bcc17a898a97f307ac5fc4d1184d632da687c16d082134360ef8f231ec12cf62448ff081cb33848078cb681bb0374349869d1679038607080e4931b0b8c4c64b7196e23aca685caf912d933fe92e82c6980734e468d81f1180533ae140828319d533f66a68d9f03d2307267dc5b920990b560ca82d517d90d0633d834099ef30dc1264cf5914a0932679d055149532d665a824c953b0b8c54e4aa1978e0ba41718aa08f7f1efc9044cefa5463a6c163441f8ce2107a54cd0ab1531338e31c889a883f19e4340841e99bb097c092813c99b7066c7ed4a9983c2237454c868699af045c91a4ccf85fe0c047484ccba4b20b1a3dfc7bf0b2d2f2e5e58d4c814f029c20a46858cf21a04342841e94cf299c12f4cc3a0921b3461b4cb5986e1b343304ca1978a32766bb8285196d31be79886cd06e931ae637856c849707843438639039a2e440f081df11ba1a1c00d801d04952c4e028850518d50e761ce85ec94432c842188b1290bb1a648b385f58d32181225bc4b7144217d209dc13b10b932362f68a7299173efc504413b818202cc390813a8beb12dc2fa4c87818602d4390458182421602642ca132406291a640c6ab024203ac43f402188ce008263ac557217531c604a83a498df3a7418e4c6d93f60b9c5094389818e0e224f2c24122d90ace15989e498d73ca429745c98b9217442704c67908a03222b2c5650191288610984e08acb024410a85648093012479d456b89da15ac18f443b8876280c15c8a2087df155c1f74c5f8816462a628ce6719260ef47314c4f877a31a20d7c40d035d0abe4f982af1489311e0d386b31db51a9e0df86a69217242c48b400f8a1e003a21dc2b705762ac2044c43b0111310e3e084e0986f164461b4c0b98160d746ae4c3781ce08ea2facfdf09c1144e2d985130be91dde3bb8436985713d42a3486390c615742b0867497372e6c1be4c29830e08ea612c11104c52df65be8f5a983f4a547739136982f383460a81f71a7d304e231906510ae1e240ba877b1ee122864508fb2981f041426f4bff9d361b3421184250a3245c25fac50f0a912fc608a82de97db044413041ab83561abc76d4beb8b1a0f82222c415088a105a5f3d20905fa472459b4be5a3e22b0254dc2e305d22a6a5f0c63d05b52f4e5e9899a97bf37bc687826f1af9191630c85ab0c8903de0d880f688970f5c1e8844b07312f6e5588527155d2f5e82b8a4497a70ba44dc4bcf95c2118c5694bcd95662ab42318aaa97970d7c6b94bc795120b9c56e4bab97561cb2266c4cd1b592f1614191e6872f1fbc11d820f0bda0e5a5e1ca1703612f066608d0503d632da5ded1cf0b45191632286129757008c5d5819497771cbc4ce4bb9830e0b7a5dbd1f313512ed66978e3c97630cfc1ca84e0975f21341114ba5882e2e9420a4b9ba5ba45b246fc68111bd2d762628f68822304445ae434186821e6a5c4cb8917352eb666d8d4504de37425d5c2a702ae440a5d4c8d3073d03de20a841701ee11148844ba7a39a16c4533c1150222299c12e4b8b971648545168525145d2e9622484049747234c1d2455b8ab6157c34192e2974335349738c4a84cf2dac2d8826689fb011479d8f9709fa1892594c6a91651234e2ad88d2973f1fbc97548db8fc6236a5cec46b02b92e262958b8915bd2e6e5c48a0e946345b41ba49ff93fe28141728a308be317c47da4b99899e131c2a4460f8c1e06c25cbc14f168d187e33c866f0c3d2e56697815b21490c26268830885db0bb44ef852b12dd2e4e2c683e697172854576852715d52e26294852514212e1e4e185271389239e20b841508d610123d0c527132d1b16140826919a502263d086c5011103ae35580ea8433)) (q (ReplayFast.packedGroup 6 0x5400e807e88ff015c0744345868a1a1214dc29b03c10f9664589f0873b0ebc6d1438f8cd6360a181c4f706590b5e35191db19c6230a168cd051ce60a1c6b9429f8526299a128c5691a39075e38281d682b30e7446f40af82b202bc4e8423f824a04fa0d2c29f0be23ef20c4c98d1335055e90d8d4c82872d2c4e941159e9a183204bc0970606158416b40fb810e0e3a057cb8902b2055a03ec2ed12ca26dc29389b480f316c408a407580fa1fa403a81a500f202ec419407d80fa03f405740bd85a2363a05cc6771fcd02c61d685e2815f01f4057812101720694432409b9a3616a41ab40998b9a1a5203ec0bd034a409412280bd034a22a405e81a5016203ec03e809909fa42144fb8f97099238247c384c50ab2465c09f8415024a10140d888e7088a31942f74099844603ec03e8079024202f405881a5049204fc09287210422026c12d91fb1daa050c04c898a828715344fb8b8b1759040e090872081f702f40d2814281af079c6d040bda46204dc05e80fb210a06947c3824501ad02f691880b101f6421420a81bb00f201d40c48155022e02f408141d39ce609b46f340bd8162421420a81bb1f2e13242028245017a332a081d23101f606ec0589085082a045c0818cd700ea01e40aa8189030e105c0d28f971f0e13242028245017a47ec163848f0d4611fa07dd23100fa01e403a8137016206941248121044603ec122823f03a63eac2598f9d24b212c433986770a9a11ac0ca8d2f02063ad41f29163117209420e9d23101f604dc0d281d3032a02c411f8245246203ec1118121034a062404b8103168e1fd48e190a5098e1ab42b08a170e22184c76a8cef152e3622240c6c5262911fe20a8d671a324a34250444d889a2cca23ac7f911851146222840486970d2c63d8cab076e329a1a5c34b1c760ee473d434b877a0eec71b40998b9a16dc4614055822e02642288054828748040a1432b96422e0458742af9a16259a0acc159240606aa0ffc52524fd06ae5c48bda82b305641958d9a82b314ac2938b0082af480c5eb41538b72337206dcc0b06ca0d6460340b19e2202c465040d79ace11d205ec07d00f206941fe80d70fea1dc458c81571d662dfc71e834a816313ec20680b1028211fc06d80bd0f2d036e12484fb0162050403e81ff08fe10342058317035605040d2813f1f5604a4095812500fa092484291cd01b649944fb8bad197223540a940db834a04fc0928129239a05048428fab0256063c0c2807d00f201a42de824916ba174c06d83ff09020564465860b248e0abc4498cf322ed12063e885451a4a34520acc12b09021d540ac87208fa328e45ef45459a86373c1378cd88357092427d80b1028201f40ff81a5027e04a409281850b9a3c748e681ab09bb0b744c541ff97ea0062058c40d165602c40ff80b1165613ec4159092835f33346888d32817f340c1408d70816302c40d782c5017e048409b81a501f6344c4c581950207055c58e40b182422cac0d28fb70162040a0d7c0bf09f6174c1fd8b2b081a069426e8fab035e424c7c944dd9e22092427d8b5d0a8a174c26e90ad22260aa42de8317034a091416385ed05ee04a406d813d030e01a43e8860b14721d5468a815315ee14a429389b68eab232c4f190530862273a305cbdf1196278c30591772492415a305c60b11c902fe2068f4b017d07fe0b280bd20e502c60d29073009602c4432415394722454293832a817f3c442e68b2b03fe0694259840d081613ec12282c719de04a409e909300ea01e43aa82c7090204a417b81a5017e03ec0ca83d31632054c4c94755858e1d5465c491596022cb42188b36865714a458141ff8b9a2cac2058915065609140ff48d598362ef20ffc4fb034a092448c81371f2e01d44ea8cef03fe0b1c3aac1c105260a5c07d82f71755182e29287550c1507fe2de8be50552235460d9177177207fc92485251431306e219842f135d23564d489b711aa4a6a5f2c9b513be10cc1769176977b23544db4bb9a37a15348bb85251335245627d81a521263edc78c8914965701f43f4cfb7034a04f4092812702421fa40814915916e245248ccfb7034a3c6445b82c6922b09141634873894635ec4ce45a7948628ac2b48a468687244c48a856912310a9e0c6811b01c1056e153815b0d4a04845f28658854f150c86f415b82b6091c163931d024209045bf887320720d0c79f82f70b4e01ec1b882a7100a2bec5dc45a786fe3c6429f85a10b3e12da153c07b02722cac015415b848e0b1c20a8121054e16842cf815b0b4e105416382a70b42167c29f853902523c6477e84b713150a9e120812914360dfc1ba8bbd00ee01ec8b682a714fe3aca0adcef902b63aca5f2c80d15f5056e75b829702b52a6e54d8be4982f16844694bbd86fe0dd402e8bbc97df24d449b846312792b9e8f089aa95cb0edc1d68cf893a7308460d83b517dd17ae81c85ea9123224423389d286172b9418549dd9352269421789a0929701dc4324949929610bc4a448d9905223624e9c89108c22b5a462cae712e5127e24f89c113ba11944e940ed8332400407642d985b2431c46243bf83360efa0fcc1ef1ae507ce60b81f3186207d460441f383f207cc6b945a5847616944524da9812a2e4a6bdc9a508c2268a53fc2571af522c629e8a7e8d5b135c458435586aa1ab2342c685234d) (ReplayFast.packedGroup 6 0x140c1ac853081c31e6c32e4095812a03841d149f99ca20eb47148a3b081a39cc4fc82871a0928ee72883b11cd527e64fc8e51076236041d883b50442329a4fcce51076a0eb44fc8d53044231ea4fccd05081a0a1473947b5825621143da499986c21f9a4adc121163118fe340863e904b0dc44124953833a01d46c8438783360e1a4a8cec317cd0e5e0908396869b0d3469748f189da31aa25bc121096d0bd617a88f08f6b01d43da492982422c7a416ce8f1a3d1df60908be084cf070c133468f833641943be843d8c5a118c21e466d88ee20b209dc069027503be04f80ee85df0bbc34785db0cd9238e1d28da9073d036e06d8d72911327444b9488381ea3c84391483b8b9e150431247a7806600f45fe40d781ae354a3b1c037001b45e4006811c8e3b13e406a43ff87fe20ea315cc170ab5187e02d807e840f011c03f401980ea0062031c1cd17223eec02f80631159000e3d387ad1d121d1410380031d4d162e2c588828c33237c7de42f986a2403a179c2f905e6164e03a824c879f00ec757430f82423502153c075257d064e049819f264a42440c9835102423d0c046814b081a0304432908300ee35540158105199a353426f8cb68297067c09090171cb2365c78c408d833e04840b3816b1e3202340a580431b29093e090819f027e050403d8f430e41064e0c9861b103604840cf81930c3604fc0a0807b01661c820c9c121032635047fd81938326067c9928f31049e04840cf807b13d2238c1e78075049a083411d424f80ea048403d80771052067c09b90b70329064e03a89bf058a064c073824c8327067c0c381931f6e1b3c03a807b01264c944df82c50c36093c30e8f3b01d208dc44d918a849f037c1264093833e01d409082f5029e4c94049824f027a222409f86cf0c2a0a9c18785410c7a14ec03d86830dee038c01580e110ea164c5ad430f80ea067c0a782f51072010c7b242a78242150c07585850b0e4c24074425980f61522049c19f012604fc127c19f02423d947a180c10e41024e0498075033e2c7409b8889029e04847b28f430faa03040b382dd08fe187c20482a68127067c58e814f05ea1b3c090809304b23d947a18d468127067c0a781630126187c1874093833e053c4cc8b1d210a01d4992825f09420b140b68cef1aaa18642de8163013e059c1a88023020a093c09b88890126032c17a86cf00d20aa481d8a4717e243b431592a7164e226412082330e3a24a407886e50e4e2544914876189be2f0238ec76105d224e449789350e3a24c23b0c0f10dca1c9c3b089530ec62b3c55b8ac30e3a2b324a9ca6914d629b438e8a7092a327e43b18a3a9253256c494893d12a6254434f82ef0bc2125c3b1857b20652c9e7658cb4948f0bd4169820b0c2611fc1efc3df06e9024e17a81210d4618e47fe80930cb2411430985c508fd223e4478a4708ca28aa447c461111d2c760cf81211a823d9255ccab915e916d604f80f085ab16d416a4b1ba2062daa58cc8c71e3d2c3e57389a483cb07942688c24840b00240278205044a3b8a581cf8702810a6e33c86710d0e0a6a31fc671052e0c2a1c1c3831f223b9c5c042c18d5e0b0431f4af780ea23fa572c99d05c6263a54bc241149d299e0688a198d3210cc0378fcc928b3c7490f88da928322e48b18d1a883f107c211493f928a24fc2178940842f008c00982171149285e03a837124dd0d7602d8b48869313a40fb8b8f06ba0d224f1c4e9069245ca03fc07500fd27568598f2721510066959801893a70f1c74a40ab810a1b6c05549d185d2258a4e7c03f007630fa4c6cf990b39220e31a8fc88737048493484fb1a62031c060840d1d2a3ccc0cf839b1df90ece10f8ffc8343090410d413397fa0a1461a40bb89da182a05ccd31018249a405981210172186c22e40b981720ecc69880bb24d242dc27a812125c60c248d485471e921214286850f0182048405981330342367420841a1817605fc0d08881843e220a33bc1210ced06f611981bc901b087467a43b38766122c69880c7212a3cd2242c6550ca616ac62143b38766186c93443b393aa122c100cf331df902e692580b882cb1a6c30340b982ca09042458d31009202e20b2c48b0b0a1a9476b81210cbe19740b584f50f36217c28788bd07d102e67f881210d4a1974406865f09ea059409086a50cba20342428ed71fea02e45d4865f09ea1e6c28788231ea616e43148201206e0d5c1d98c0d1dba33f42f185ee8403126c12386a5049226345a782c7139e0bdc0cf81291e8611fc0ca8201110126364c689cf891616e24c6c48b12321a9412382490242197c05c8ff50cba13d4314868b104620347a981410942323488189f71cf9246635285a2922b13dc06a48e599d22b9467283b119bd2356405861e91270afc0d38a6685ab0b54533482b89921314890482580ea1fe6022926e8e0b05b4835903e8ae31c142b841659d2a424c0b247f58ad2165a3f4c1ff0b391f461c18f908eab149c94046918d2215a494a4571867a4a2c2b883e68e0b0cf4339868122f91ab6356869d19e11ab652186971489103e338840e8cef209446142078aae081a305c03b16363f8a259c4b3193d17c67158e1d0762389a2f1c3b71c9d16e63398b26896712cc8cc8e348b533bd4733455992da25a44b983f91125151674180f089670ee41db8ca28943))))) (q (q (q (ReplayFast.packedGroup 6 0x1eea1c5c48b071605aa0e0c1c114fd0ece74190c287170ecc1c543b99abe0a046fc438b917a16c40e0826104ba005400e831a86b704843ec42ef844a005c3f7400180020bba19ac00120f50c7e00086c6815b02b414088e4863704a4304430588e63ec2005ca95060a2f4a002c4f50b561382000cbd5000a2d9c01f800106c2125c24984350ef21d0c18f84ed00160c6c1108b828003002c0008ac30635002e0008b4d000a0d84005400180022f745b38005007e125c249835f21f61272000c0010636010c50b400180022efa002c00517650cce0d3906c800b2d9c57a800506a22c72002caf5063610345ec84fb0932274c0028be317923a1c1c5400b892e124c87d9058800300045d98bd517c613b43ba40058eb62bd2000caf50eb62f540008bb315ea13ec002876d0e961dbc3ac831b06b62d3400583c713a642541a8909b17b9002e57a840d17b212645e4838b17c500169528b668003126424a849717aa0d4c00083f507e6001400540018932125c3b686c10e961d0c199833509720002005c00b097a42bc19a431b96ce2bd43c08bd108121e0c5ee8b570ed600ec18b849509260ee45ec84690f0a1d0c18d88a716f220945ea47838f022f443b5831716ae125424984e70f9e0ee45ec878321fd1f3e2048af48f032d5c3b592a50d821d0c3e78be28ed72ecc5ab8af5081a2d9c5ec8be3077a1254249846915ea1dac3c04b278de2152a58fce9921311dae3b592a50eb52c76956875b88162f423a6c4e50eb512761af849c86b7125c249835b0e9a126424b8fe8958708845a047758932125c2498353086a1dd43bc86b90e862b0a58cc0fd1ac12bd65f4828516cd20961b08353169a20945df4ac380020cd21dccb5717b20ee45d94ab987720f3a538c03b09da432a535c23d1ec5287640d894b818213c22e2c07b08b9154e09082a910360304059845c851f27e47384163843e2e5c0b142558022006c4a5414da02e05340a541ef8086057c39d41d19e32067c187816281af07bc06b41c58b8a16ca08fc7350f621ccc393870f00de14a434f8597250e166c0fe81fb09de05dc066866b0aa60714147811f04aa074250ac043028125162de8f46925f3c4430d84f710a204842cf8d170a9612141e9850d0c522eba428c61b0a991ed631a8fee8a3b3fd428e80e0866307e492240d795ea2ae406b41f983f2079c0fa8daa83f307e469041ef86621ed442883bb1b0a07bc6934851989a07bc620433190a20eec19847b583ce07d462c83bb1b6506060c087b485c30604170479b83021e6a0ddc1810375190e0c0864283cb06040f248ed83022f0a32bc1810cad12160c08484883f060420f48db830225120dec18103790b5e0c082d685ab060416a40bd830202f2469c1811b1d23260c08c66917f060447648ad830222b2289c1810a2519160c08644914306045f6400f8302003a353c1810d4d226e0c08ba282230604088455b8302156a44cc18111a5221e0c088da90ff060459c487583022d12431c18116a1184e0c086128e27060438946bf83021afa422c181117d20e60c088748fff06043ff48338302226a3e0c18111311eee0c088868f4f060443f4771830221122d5c1810b551cee0c088388e23060481846ff83021dc2378c1810f811bb60c087ba8dbb060438846cf83021b3a345c1810d151a0e0c086828cfb060433e4675830219d22d9c1810b6506560c081948db70d948bd46d383021a9431b87c08d6f01745a441bf830206fc43146899a362fd41ab4687a45a288c50a8467143906ae0d58b89140519560c0865723d5194e0c0859f19010e3e9068525071d18fe03a892e8c1306040cf86088c572dac8488d488bd734f455d45e3808e1e9a279cbb11af913c60908b7289a7067c41944bf9056072a1d5c5e31ca60eac73644bb846a3eca259c04b019301d406443079e22088a166c0750b0a164412640c58242087c06282d88303060416642f380ea2202166c68905e5063e873835f1eb106065b28b77031e0604269427389e601040e486ff0e8a1f3a102c0c707b9041e84f88a080e3194c32a8686801b17ac5b8400980123c44715400980123e1c61940098012341c1358de8801300247c390890092003473a4049850a341a006cf3b002a18fc27c821d05c2440c43880750b724bf478f8629030e2652004cd071e76004402484f921ca00246318273195e186c09840099e7600447d98f872112341c016801300923c4427c800d0752041c00484b31c4a4a9c3fd8683026100261b0820500e2002400586dd0149081636986d10de21b6c95c811c820f3e1c27c8f111e7600440168d07001a0ee41d783a9119243942889089060e004c05082cd020e137c08e84bb097e13c437686b71d12081479d801109f20874098861b1b91041e08381091bea37846f6862b22a50036166873b0e8e1bcc370800c859b309c4f28a6a837713e40dd861b059929b612385ec859b3dac16692e309090b8631f85b110e2473488186550ca616cc17088ec94d70d442a4850f184d02c627680b0948f476c48c4a3b86c607c49884995a616093246ec4ed079d1f7e09c8e908f4325843d089948f4f01741b7807e8f370a6446e44758b9a11d21bcd16d1f660de2018c7a7196e00c460447259dda1c943ef422b8afa08aa246c69709190bde17b85f30d15187e023861e8a63) (q (ReplayFast.packedGroup 6 0x4e40ef82330c86179c0f245cb80ea172a176c1a7188e1c548f681210d46285417686c904421b1a176c1210d460bb43648a1500361172364c14116921a8e0d38c470e2a47b4351872f0d9205040d380750e491cbe0d3872300ea0504392c57f0e751c8e02281408d93206c1768141137e15fc2a680470dfe28e445c8fad06611a8e40d86a28d8f006c404854d00b622a41988a3885db47b4623854d0d460bb473246a3a3da26dc0d38c470e2a47b4932807511521a8a360c2b51aa11a8e35185c1136623f44d7807d136a10bc94046a394462c1415d88771c111a860a081211036010c22e4689989e383a342c82b1e91199e36487c68c4704a48b2460d834e14244df8ba68bf308f47f745e780ee01ec46342178046085c13045dd92a626922cecbb5045a330a28dc387218511a609087ef08d1142e09089e9034e093201fc0411a9d00f601f803d180913860d4906c884f04ac21344d98d460a8222ac455228a080a1ffc88f14521384520431584b633ec12f40f981f2022c45d40dd81ba12b2121c90b1246090a158c19b1105094e107824c8487245c49d82b1124d077661e8ce10776341a0e2c3d11daa009a05dd24318d236d47078dfb010a02ea0aac235246d047e27c8f110d11019e28d80671089019627b8356804f009c032899d038a27040aa920280cb091c08f4027823e01944de8027085e1b0208fc065137a009c08f842f1382071625789c71df6199a08fc0270bee259c5c389c302aa01944de85d90c1a1f2c3e687910e7207144ce811f11fe1c3477d89c0823f270c0aa802700ca26f42ec85f712ce2e1c30687cd0e72047c0e2c1550b3a2bda0aac1c502aa26220e2c027056a259a0aac1550a1226720aac735004d01960aa899d0bba009c03289ad038a27040aa8fe51339071601381550e4626720aac62300ca009c2f38065135a009c77d89c103360e3c12189c280cb142c0958065034e04f208fc2451339009e0aa82a9062a270c3ac84a3138a01d416182c512ce26244ce8787023e1ccc4de8727004e46c4350897b0d0a263a0aac759062a270c25189c512ce13644ce811f137a1b1c0aa89890bc20ac43c387330e621c9c776905b1d8207344bd8c3704162b920aac4d9133a259c15b89c5258a1b1c18a89c30eb2128c26c899d00ea23fc40b8ec304a61f6c0e2845f135a20ec99089c7093e17e44bd81dd03b60ffc789807b02a91b1e4e2831513861d6425184d9133a047c4de896700ea1a844c4885517751a8618a89c3137615ec3ac88ff0336048c2f082b10f0e11f4392873303e2460226cd1ed13890c5612384d9135a1b1c4ce824911fe1d64120896712f601bc18a44d98d4226ec26c89c48d8f1a844dd899d138a1b1c0e284d9135907163ac89c5085a07144de46c78d4226ec2c2899d0eb2271415484d9135a10b436389bc8d43092447f8759133a27144b386a1135a1d6c03487671d861cc477681410586262494e872e8ecf0aa415892890bd226223adc0d30eb20adc3e946a181a61a8403791150fa610b42ee89bc8eb3271492c89c08e4b23fc4e1869f10a626ea386c42f2185199e3238bba8c47091447f45e7935a0aa438a85e7138117ce0cd838e8bcf01d447f82430bce270a121c19b0486259c533897a8bcf1a6403a88ff086641743c787b10a4a3b4c11e897a8bbb0aa40e282b91389071617d81210bce4a8c0e286ab0c4643ac2d7880b0bba2b92285c99d00ea23fc28580690e1a259c4c490390be648e419783711376199c98082a9057a270c87589c48a17267439289c50a160712392c99d0e4a1cd615e89668e4b1a6c2fb807511fe066417e87370ece1c94197833d0e6a26ec89b89c28e4b1a6c03a88ff03320bf439b87910e661f1439189c1025640dc324850b13863d7c22f849f0e4a1d2e28f837c8e4b17544a286068e1b01d447f812100d201ec4b382b10cce26ec817833d0d0204bc5744065848e04ac03285090fb901964e18065138a259c034917f131208f415a897b0e4a073c38692f080cb069c09582c51d922cfc032450ba0de27040958141027a3c6415481a7133a1f6c8378f3f0256205c22f8427093e142c2e685c905ee0b1a39ac9c50d3601d447f819905fa1cdc3b3832f067a26ec7e3872f848225ea285c6a502b60c942854723a0de22ac4e1869b00ea23fc154859d0e661cd43e287b10e4615c44d6920b0a4a19ac2cb8607095e19344e3472380ea23fc15481a9025626ec3338069027907164e19259023f0f6c197807511fe04ac40c89c10e4626ec76489ad038a0aa4161859d12ce047c4c441c5938201d447f83db065e1c8c4dd88170bce0bec572872f0d4618e40e2886c8e47066434f80d30af644dc60f8ee922921da428f87390b3a0aa43278b3b138d1b1e2f3881720de1aac4e085b30fb63f4c24f882324c5199e0cc80d310a63b1440a86670dc627143af8ff707b51b0683789c08d0b082c1448c37039a1b3482d83db137915fe0bd857e8be30484342850f106917be11981108a13069c094912483b314240ec4549965e1c8a2a2c545232513862338a3c897b2a6c550889108c2119c54e44038806174a25cc5ef144210b42198b16893316cc31d889a892f0edc6b8403380663fca1d5c3ab0be112566bb8f111c59124e69c896288d3163423f44358046095c10d43f589ea1bc42a443f3803a) (ReplayFast.packedGroup 6 0xaae155896f0a7f122c04642ab897e042c5218a1f12de137c50782ab1fc913ce28f837e897f3e9c4b742ab85520ae4155810b264227d224cc093152911662bd869d207911361ae833086431f5c2268ed484cb3cc446d41a5834a41fa01bc23d006e142483f4037843a088413282bf1cea3e5c0228f3b08b213247888037093232941908dc4806f34246dc8c7f006e12fc37792ef015512fe6848037023a34d4082825f1bd512666848e75139e12743a386f30dc2326c1dd876288b31c2c65683211b8d09960d38edb0ce229cc337821d008a072c2648bf104c90ffe2438ff487c30c641264393897e00446b241db89e62e4a0c2c2bd0a4e213c17e866b258102b60c284df030a0e0c1d4845f10b20e6c32f8ff524d6048403a838b072633fc163819f1a6208847fc8d4b015a076c42f86a504990e4e22f865f24d60e2c7fa839b1f7a34c411089f719aa234413583b71b950e0e0c28fa7030a0ea442c83fe830b06141c188c4830b0614257896c830b117c2518af9072606141fc8d7f0cbe102c2d441858cbe18dc22c817b030a04fc1548393021601d4479819b0b7a38844b48ff51c710e4e31b865a8707117c25841cf88de0e4a0acc20d0ee2088a033cfa7141a3e9c033824114a61af411080c71576030404f8075126e0564556806f01e21b8c3af885915a23fac563858524e22ff41408c0882cf02e448c41598d7a067c03a812101820e0c03b882902ce117c03380b30e421824015854f04821f040348fa7043e031c04f893701e2056457d8919209a2f1a0acc6e30ef61b9438780690482294c28f85a10a7e14e41b884b707c2154c5448381093207ec7dc81cf15a205645374383861e1af2033cfa700ea24dc35e86c9018e03040598abb15b62b64126821f02421c840cf86cb0466019c0ca904902a22b1c1c18ad08d9701d47d3893715b21b2456d8c37158e0e0c42c8ad08d931af404f80751f4e24dc0cf885915a21b2455686cb15b2283403780f10dc61d7c7a180c701822aec3e88ac7049a2ed4073806720911b2e7d38a0d1f4e1b245568075126e01bc35e86ab10b22b44049809f018e090455d8a5301e21b8c3af8feb158e3b2c05c8aa08d931b242a185808d931af40c9822119411af67d3819f1eca05ac2458aa081df032c0778d2c8cdb2a345518ae28b031aac2c090de84ab048412a44df89be0c540cf8f430442052a26fc23d062a023426f8ca1081a138e67082811a99137e8f6819f048e0c541a88a1d03a202347a1814b0182048403b802b020a137c18b8137057e41fc0af80a70916100c7b584e30ec1137e18b8ca10caa0e2c88984e309be039218ac2ed033e01d415f81d10caa128418a825b017a1bd4060873a8cab34dc84281ae84db09b4669419d833a066c49d463183362862145c641051517962778ea481fb03f432a4035806a28ea2c3c1850f3511d609084748a6f150c29b44d98b9a1362019c0410065160e27c8f48817b061c05e454f84921b22242c9df120e276c7af87890ef6265c7dc89d685f70bec4a844638336304a1b6c4f509090c7e1a88940834b04a40d2409b86a2026a16cc12105b102f60bd80bc85e332dc0fa8d04829314dc7a9410b92e2042c7d38a448217042c4b8413b8bce3c4a085c84b108e0db4526813b1492153c122823d122e27b40cd82f101a215f429a8a2f0cda28fc23190652272215c3c486e7005e3bb43bd8a011e1208ac0a4919f010a02ac028831f02161af22a7c36d149a0ba4508413b8492245c0cd836d149a161c51785830f1e3a041238a110a9e212412089ed02761dfa2c3c54f018e12243cb436d86da067c2c38a3f02a211e40b34587967a411450081490c62128c120823d142206743568a2f0b0e4c0c221900d14690db603a85e5142209341b682e3140117964f689170336212c42382470d5229249258ed7145e28fc43c86cb0dce28022c3c4610b0e25c22a7c2a90a9e28bc1238a110fb611842c3c859147d160e3498e228a9f031c154824714223b0c39b87910492245c0cd8c3b1a6205445269065147d13fe7fa8409081d0db62a7838b06210c96837877509fe0db42f28a1b15f624641928a2f1456364c81b840d0816289c28b842f1cc50c9678881f304920cc426d832509fe24642f28d4922262daa27fc36d0b3e1b5427f837d009a07ca27fc6d50b3e161c2c18fb5066213fc7cb46d58b3e17945178d930e4a3c446a4451787fe4514013436d8bca0db4124824713ca4acc2ca8b611c1238347078d99182a485c272850506ca014429787a50daa145c66a462b95fe24622f2cf110eea1dbc35786270c4a3c7497b85e509f618ac6a486f723991dbe3ba87810ede3c74127840d0cb62eea3c0c141003218923b7c76f0eeb42540a0476f8c4a13ec84981408edb0b1c0d48f6c8ed725244a6476982d6009a3b3c0fd0caa1d6e13a8759850233520c7c4e7031d1cd64338c768ac31b9c7af455d8aba158434141bf8b8e06fa353c5391661194e4c586158416088a29bc075094214f429b8f970c2a186c329918a8a6f01d42bf93090a7a14dc35586a123da1cd42298241096e1a9c7f0865913151cd67c382228e63196498b472f8b3e0012392c4fb0b620d6a38acfb3243a168a378c4f90de2151a364c5870b0a4642363d3071edd1a8e8b6851507cd079614981e48b130f1c2c441e580ee))) (q (q (ReplayFast.packedGroup 6 0xc2427a8f4900ea048497180bf0e0e17b48d4824d042e0034257853f012a019415183a5004902fe27a804d0c360c2497191a90a8e143c00684af0a7e02547a480650c6e048447180259f6e02fc03a81af112622041578769004a3b72006c61b09ea01342a3850f06460d1c1eb821f0822003432a41678d32181c7a684aa82cb059486290c0809b091c090861b09ea0b1c0b385b110e20e2c14b835b009a1a2c31486a70311059e0d780658242186c27a8f110012420c7819085002a00b478c816710c20b1c094818b0b2a068417088eb06a2019478786a70c8e121c79585510ad62b940b8826b03b901960c584f50c36059c1638129210600540d082e111d614e4090806483433c4427a861b1e2a062c0b382c703420bdc2f841a18c3613d40c58f111e2a1a948418015104e448a0c5d0851f6e186c0b384f500ea3d24915899482cf42147db8f110c360ccc1238ebf034e06ec91583091ed609f4474887481370664482403d807a32ca032c4d70389018603084f916d5018641584f9231501361a8804d0a2209048b68fb5013601947a9404d8b3e059c0a081a10cbe091c35281ed0b6618dc314816706a2026c68b804d03160d5c287849b1d9e01820f6c40f0343059c02686a504420d4404d8d17024213d40e2836d164e1434287863906ae453c2058423202204843f882470926264c2b18c0c82cf0134352822106a2026c68b824902424c2400c80430d6e49c44f081a109ea07141b68b270da60e641e681670ecd06865a4805704924c2409080430e42197c456869523d5026e04d83510a7a114a04dc12110461a941818658809b026c1a881210b3e06841818d1705420db402687d70ed1013680883511f1e143c68b84f502420c9400c804d081631440f6841f146d0c0e09088230ce90a8627a859f02421a9468b8b2706da18e41eb83d3109a0c1a0d0c3510622026c12481210b3e111c0a08b030942216a04dc3510242167c43f8d17097a12fc188809b0606013400981a10445026e25f8311081e1a94150859f024221fc1a884470136091c24dc49b1c71026e1248351082a101400e84a1013512fe25e83510b3e048443f8d17088e1a941b684f5000a2c9c369850f0c72238c2cf83511a2e048427a84bf060600543d38a6c897f3b543b444bd86a2404c497869489373acc67f444789a2135c26486bf217d06060d48180880318f478e43f5885a41721f1c12b1d910f8634984671fb10d4e33186690b350cae1268fb3243a2462133c44716be4c5c7e0423785262a620f7c2ff047a077e2c3813c838b1684397411b841630da089c1250235017e0ef805f0d45037e47088df04f9025604a80df02263bec03a8fa71e7a03f433989bf1101044e02180750a223e9c0d4918d1191037e04a8efb00ea0934089820d01be496479e86730476160c1f041bd835227a2089c11306e2025477d8075049a412484a92591f4e4b8c1d181c48227025492c854c812b0254089909500ea06f411084df01ed06f611b84f509f20254089909500ea093407b81bd00ea025405c80430a9a024c0cf873b03de054425e8e6e846f02540218075043e093411b835d09423a84452423780ea09340dec09500ea4254089822101ee02cc021821f024201dc4a5819f1052190c0de823704ce156c3f0426782ae0a048df40f79ac21d9c0ab4095822601d484a8ed50fae03dc04a8023254e099c97183a320920cac126830109be22fc398432ba12a044c76a87d701ee0254011826725c60e8c824830900ea128409085c506564c5c27a854e86574994126426780ea42540898ed50fae03dc04a8023254e005413387fb0d0619d47c38b6a84cf0a9c28540f780ea0dc45c28b990a9a4c248a992a2812b044c03a90951daa1f5c04a834f1732153498492a707460f6c824824d0d5e0fd407b40959f0e0cac84a81130fae3b5426b91351742048404a8266865742547c381131daa0cac2a0853b1e72088a195c113212a3e1c97187d71daa44d45d08121012a490c13d81dc812b01ec04a864285ab0bfc16a411384e20d4c08984f51e924b8c090812913623dac1c58026822709c41a98c2b0a1a153403b84f523524b8c1848113142e01d4090832b20922e4c5f5854f15d20f8c126818d18e210041808eb721210cae13884f500ea04840898a1706a64b8c41a85bd00d2147c25f85a906563cec6c4432b962a1dac31d82b50d2e176c30387c90f622e04195819b093518ee590825f1621126e58686c116210d4e13884f50226285c03a8121212a01a428f85f70c36171c7c3854f09360d4c2d4ca2b145a244c12f8a248937171c2e686110c2e186c27a8121212a3cdc09482a5173e144402d849b0466221c41f831b0c8218ec24791d886a712fc1568dfb1c12380469f804106a61ddc20d8e0702da352225fc4bf1249153e4df8b92897f29ec53c825f14ed0ac62bb8c8e84e33e1c650425f81a615ec158411380f612fc02282710a9e01ec27a80d502260d3c022801504be35222a7c2a900f612fe25f854d258a0d3c02280150a9e335465b885104be377a2a7c54d258a0d3c02280150b0a21442a74585850234fa2a7c25f231512fe2a680451e62035416184f516d5073e19181ce855725bc0cf8f43167a28b415582a90d410aae26f8a0f0556292c25f887b14850aae2a782ab0b9a197a2a7c48b12dd) (ReplayFast.packedGroup 6 0xea43b341d786ca35ba0e0cc4b1aea0ef46b841958bc635620b4cbcb1add052e722916d1b59051618b814509da139c0028e708287001464d4133a2da0cc208ec295174d04261cf83a1098e355a083cd3d095643f43c7857b0f622b2c3fa8ab4820b4714571410183e2050a071ca2b25362812052c5250a52042a044c9f91cb500ae07188290329006e24f83231195005e2728d74800f0524788801b029200ac00c8089002e0cc46b78017196e011c00c85e3194206bc27d85b11ae635641ac8d210272001c07183972399001e6ba8225020a04640888d6d045e21f469487510de61c64003811c802f32dc112801700ea06bc13b80a51a7d022604480750032089400b8281178206bc052c1e509b5022600c828105e23352015c02b03e600145b5402b803605240158089000a3272044cc0900620894811822d1a5202940808d6d035e3bdc41581c107520f2c1e38d710112358a052cd29036e35d465b8c4b22aa021438b86df020235b418681090d8601ac05241018b76317a015c02b01ab0a0404bcbfd03ee3412015c01b0292001404b802b01aa07a407fc287186903561438dae812f144411a84f7044a005c1208f4901aa1874341863d012e00148c5409785260fcc869405f85264622015cbfd196e07a4660401b829205a407f821d00360644811401b80564aec00d800506f9006e0a092bb0056006c1be830105fe0a6c27b91ed020e3d242cf8096803700ac0a0805f09ee3c64791829321c6006c288821f02023d242cf85a1119a052c25b898a82031574494821a80bf4aec1be802b8282087408090230056131427d81e10526462a015c141043a0404811802b002204ca015c141043a0404811821f065a46ac0eb840b081a0f4c852906b220a017c1498f1905860afc795802a83af08746504133a22e06ba080c141043a048400281d7020204cc0f48c9c83af13dc22990e305363d4c48a801b0dda15744588fe081ff05a40a081690292075c07f41dba3da164a0ebc149038b3c440c8c005194103fe788902303220a4c88b81e1003a1344131822301fe19bc78c82de83830df474a40ff837e0a4c28a82370b4603fc12641bf85260bfc1808a98832301d40c8824d15f6298c16d81d113150646788902305fe077a0b4c149032205a40df41bb8032091c50d858119fd05f678880470032055483f805b02fa246414c807f048e2bec09c82db0446262c3b8808d080e23620b4c019024205a40d282a7256e1c9486f41a5831607120b4c16903433c442c28cd482d3011c00c85e31e2201a415481f902aa41fc02d817d053a01fc124903720de311c94484f104461c5448c809f03822edc6c691fd02d227742a241918292011c00c85e31e2201a40908191055207e411c907f1f6a016c0be8715099e146410f84d304924adc48c868d0d621acc81b81a5086a20145748d8d23fa05a44cf89dd222906460a480190bc63c4409081a11a7e35646b98d6f06b206ec69081bf038a17dc161816d032235b20e2cf110032178c65084fb2226103431580750b720934180851c837f3c440d741bb808e006411c907f1f6a016c0be871512320a4c75a821f09a62bec35984dc834300647888281035e33545e0818b852641fa0bed07f00ea142412641498292138a0b8ca3106b905266708149050a38b20a4c1711bae08746db8e2b044231cc0028e29210a30740a4908307260ca400a8d9f0592473428281f118f20a240eb417184d633820a4cdfb04ee3382098cf910eca3d7a097c005058104b611e82ff0f81040666082851b5d03ae2b492fe81bf15a423392fe817f0834452406581ce1d3a026c0ad2459001600684f5000a1c8c0e5400580ea048400684f5000a01340a089bf0afe0064021835d24de1284984873b08ba114c0d388810b4216ac0328d17106a13d42a58d1702423dbc1b686d32245019609086110ffe03ac4c5404d800a003427a804d0a1e152c0a0850f142e14dc12c404d800a003427a8141009a052406a404d801a01346cc8d2104f63302026c00d0282001403a800d09ea0064229930900ca013429b867508960252026c00d000a13d4229806500ea4c2400c81211a2e153441a906f009901964df83e6809b13d42a5850d0dda165468b800d08960e8c76a84b91c12324c6b78e4d1cce079c080402b8ba6262c2d682dc800b048400684f5028201dc002853b0c2e1844127802b04ca12ec8f687e30cfa10044c5402b801a05040028543012a184430b853b00f60dcc4df8075024206fc41f881f11320f4405b850a800b00340a0807b06e20dcc03b89bf09ea013429c8f1b0262091c2cf81210b4200142d5800d09ea019479c821508ba00ac10f812f07a215cc431812d04322b92032c075001a02fc0cf817d0b3e04842d080050b5615fc0a084f50446019433c80df0aca20f41ff8402817f167c09085a1000a16ac006857f137e1bfc45b827d00cb1a2c7b7404d801a05041b989bf00ea048427a8f49012a0c2497191a903b6013400681a7027e04940a0807700f604844f484f5235202541b980b716d20f441a68222809b0934440823b041a0e9a006c04d0c3613d48d4861b009a3dac006861b009a0484971836c804b003402681210c3613d468b86c722760db2006c61b009a153430d804d1ed6186c02684f523523d2403a80bf0e0e0934614861b009a)) (q (ReplayFast.packedGroup 6 0x2401c800b1812075c00381490012090400d80170b2a01243d187ab00a6104c326840d1aed014e0048039003616542b780bf038101268598d691ab245b469040418b7606ba01cc51f001200e4020808501b5010602081490bc6075c604404186a2147c18b91470d6e37e201cc009196e147c00480391812090410f8a1b024235bc0208149000e04cc69f8581034a05f40dd4041801235bc01c8c090036087c6948557049204842ca8317246623c41d480f7092e12740b0815f0e8e1b3c37988851a9500e60048d6f0a3e002465b80690062006c10f8d290aae090400b82490b2a00e40039023062e23c484689e50752055c24b873d1ab2018c35c80531dc23b8a01cc009002e165406a8d2113ca27546ac401b8012006c6ba40098442002200dc041000e13a42ca8e670036000c120800b007230cc1b28b750692012437d401b82860104003851f00361604085401b8a3e399c619836502922bec09085fd1cea10343158149081a39b480880070492048420581ed08aa006c6438efc8287399c02080070292147c50d8afb0242178c81b8581021617f473a840d202239b451c840b064618ac0f641338a3e0aa430190eb0215010602084e90a3e1654733835f026636b42668f591ad104ce00883170a3e04cc12081708267165461989e506aa391206ac365162502c669f86031add017e14080030cca1bec35d84ef001609042ca8bfd1a0a0d246b48ced22da3302008c00b0022035400182730502341a024d31b0295002e0058011800a0024650400b8012000c024800b1aea32dc0428011000e0eec53887470de61b843b14011801200441238049001602146b78cb71aea005c12082490b2a000c05881331ab214bc3cf87a50f461ae438187450f5629c40a481431a42055483f8fb500b60cac95b805f16ba12520a1c0091aea165443e910f03aa35b40a184070381050e7548ea5045102c60048049001602146b582410b2a178c8b6814917424c4469040859ade05a41ac8194801700240248017002235ac1208595010a341c73380b116ea1bec35d800b06be0d640a485e31c89002e4f1800a8163133483f829304de37a2042c0850012012400b801120de04e46b58a1b048209242ca800307520eec0a48007008e178c5ba86fb0d7604cc29783510162424c39d92e518a2131c89a41338a023ed46d240b18bc640dc1a88a3721261aac72440858012012400882471ad609042ca800304460a0409c81af03162f045ba91410dfa15443d5816313a215ba024c009005b35cc1408d04802f13a400b4011802200b402481e10492286c0088351005a052426d90eb0482001c042804702424c240de4085943601a41248247021629cc1218a7d0d32066c21984ad0f1e3a0407a80d10566279a024c5e3029100b6120800900220c5c45c8133002200240168049085635ca024c01100120d7c6b78011085600b618b800307764bb41af8e66802300241208595000600b4024831724424b9c1dd92ed248607d411386fb0d760042024c02d001216540018149000e01247068d3f0d1200e45ba8e0b0df6103435d8d930a65012601680070292286c05690eb0216364c20681e718a100b6004824100061654016803b24420c743a087ab009202146ba8d3f11e215bc26086470cfe14b419885f70bfe3ed45ae8d76810b41dc1988b6b02aa3ed448c92b716b901266b982751c1900b62ca8149000e0c940168d731ce2450433285550dfa39443d583c509aa39aa016c02d09d200e45ba86fd0df61eac35d8d690a5e1304280856d1f6a36b2016cd7509ca00b43d486bb21660652016cd750ade3aa46b183c508250046859800b9ad2052a004c595000600240058011005a3c440a4803b0776021410e8f110292421402440859e2209241a880b0809323c426085571b7a36d46e085ff0a5900b600581408023002c0a0800b1c1e421413c8e748017002c00880491ce90046004800b1ce23c440a4814500064214683821d186636fc1b180850c161f5c2048e5f1332399a005c0091e2205240a28003007609041248595077600b48419085048e0874008800b010a3a942ab87ad11e21b7c8bc8d5e801705246de918f182200d46c5839306f20cac005402d80063c440a483bb007616540a14009960600142ca800300123c440a483bb1e7600b40a1c21d18ea331c1428dc0821301d425040038436000c61e827718d102c63fc88b88007050c64b8235043a317411b82c901623224001882d02120e4c26384d70abe315c7cb916117e60a243334003846e0b2464c8557046a050c64b84e7075208e464d80031d5908e611a831707ae050c64b84e7210a461c61e84090fce3242058cc990286325c11a80b11e2e193438b8c9b0e8a42143e38bf2821308748768075105a0e4c08483a518e230dc69d90c91d9619ec16a824c846f08dc64d8329187a09ac63041438286003464d8237850a30f20a1c14318d209fc61e423598e63c4410dcc4b050230f210cc317000d085e23b9018842b06644cd41f98db6308c1ac8c3083db02b428b41e78c0639aa07ccf11035e079403a932503ce13ec2d881ed239a3c445d3909119ba005401184a108d2184c169832301f2088a0f6c1e70b62188c09f41e7a64a23040f2cf11017f1034650400f833e1c4c00740138046004c05f41e19c1a38041ac8e0883bf) (ReplayFast.packedGroup 6 0xc6e0048592848f18e43dc41819f4e06020adc24722dd038e2658812815f0744057800d00320e240ad8094815f0024006819f01c500960cf8351001202bc01280e38a9a03e41a783031dfa4b3c0928b6c815f0d44057803104423fea057c35100123e9c0cf80e3015e0c5c003804c815f0d441548d1b0292042402980af1eca0d7c16891030901038e1a8819f01f2038c0a48cb906be120218ac5910b1e0c7a071c0930586067c469825b02123eda026c04d01c6024c18a40e3a4d600240cf80f91f4e038c0cf80f90409038e15582a90d0e05241af80e3190a0a0e2b48e66809b3e9c00482ab05520a0c2c9924b208a0c545c580a500990c56682828504d60a047398de7065235ca141c10b1f4e002415582a9167a1a1c2928e710b4e17cc14140af815e3992188c29304750c361d9841c807f254c01f85dc860f14948c141ad835a430a12ec25b04ba007486c4303800a09c2152c00905490bde0048c2f012a39aa178c03108990bae15d8527091a19ac5aa42c187f219242f18414807f06640af403d8b720b02019c03f006600f2172c26919910b8600484df0b2503964fc8e7880eb01d407241218242365a029c07500a5026e03a809a80570484015412d80ea04b209dc12102750b760908400833b01d40ce42db80ea121216ac1210bcd094e03a8252859304846a542c18242147215cc12106350ace09085c4855f048430440e182420382152c07513290a8e0908618854301d449f429d8242235214dc07510190a660908344852b01d423f428780ea2fba141c075068509fe03a91ea84fb04841a0427b8242172213cc075261109de090872c84e704844f4426f824218f2133c12110c90996090883e84c7048441e420380ea080a12cc121105109360908810849301d447c424580ea3eea121c1210b19090603a90bc847304843fe423782421fc211ac1210fd903a603a80e8845301d43fb422780ea1fca10dc07511e5085603a890e83f301d449541f580ea24320f9c07511e907b603a891a83cf01d44a741e180ea24c20ebc07512ad075603a892c839701d44a341c180ea24420dec075123906ee03a8954836301d449c41a580ea247a0c8c075124105f603a88fa82e301d4482416380ea23da0b0c075120d057e03a890282bb01d447e415780ea25620aac0751265053e03a8936829701d449d414380ea2402099c075121103fe03a893c817701d449a40619e220dfa02cc00500c100c602285cb00ea1fe403f93090942016402b90851e22072c10e84c90062190c07f8fa7026602ec962814281773c4405d413381fe3e9c022807f00ae00c432181cb09920874788908500b201d425093090ff20afc0a140ff808a01fc02b80310c86072c26484c7098a08747888221210a3e1c02c807509424c243fc85cb01fe04cc15f84df0287105420b8ba5089210a40ae867922c104ce072899513fa0c7c68c832105d503fe022807f00ae00c432181cb09923c44842805900ea12843fc80ff24f62e9207fc24700fe015c3218075094202ee1639039174900c602281cb099208747888221210a3e1c03f805900ea128498487f90b9613f417686a1017604cc01880ff081e0a92099c2ed0876286c57d8a47248629cc81b916103622a4205dc4fd008a072c262821d1e2208847c385cb00ea039418f843b017500c67c380750ff23c4401840ff8c4a465c44482bb16a503de004854c81cb087467b40bf856e0ae4085409788de109a042c19b042a3e9c55640638b62091415f91cd09423372024c9b5062a018c580804915fa26d40428461167a2baa042c085136a49ac583806316022abc15c87da810b26d45848aaf010a0b94549814f2035021603a804915fa025c584862d00c62c04349845f1286066c05f8aeb091e0394981844315e20e0471e8a5d01a20f841d7808481cb012457e80631602066c832878f1d0205d407a80d580d2074205fc4891369025e24589b4810b001c15540639f4e26d202fc4711041012642c89b4808308bc10588a0806b2c6c6a4403193ee465a005c301057e0c2a004c00b00120642016c00d1941006e133848e8017002c004802c8023027c823400b848200d40188011000e147c005801b00822ff40248d00808300c4001801b00820ef401a80110292002c02f8c2f081a03fa02fc05f06ca00c40208035002200240a48c51081a116a02fc03500620044003851f00be006a024c36500bd010601a8031000600440038009002e01048ae86fb0d761bf43d5800b003616548a08ea50982304429783651b7500c602080350036147c2ca804900620ea40318cc717fa025c1f740638062031c1d480490a3e091c0208035003600242ca8cc700c617943d787011112089c53181488063012428f8247008200d40048afb00621d9c826806305063424042814914c610344ff83831a05021628f8009009200c40318249062e014c0724063800e0c5c0b88bc08063012401a851f012e012403180350012005c2ca803117fa07241a486fb19da1aec4f28d691981018e0048d5d02920d448398ca080a7010c1a8926f1171012614080348083087c020801b006a0044003851f00bd010601a8009001636241b2828117f900e60fc91c6806b00e4001851f0012002c604802f0036005c2ca8cb700924b9c1b1803511e2348426088cf03e61f9c0208d6c8093)))) (q (q (ReplayFast.packedGroup 6 0x6dc69541cb815e05020c2c20f103d04be08a8b051f4e26e2093c1151df62c1208ac1cb030a01a400481150db229840978376822b0614018812f0946117c100811511961c146a441158402117c0c28115033e3a8c3cb80c701f20494093826307562bba100c115058a12644dc4185830a117c10089b8830b04bc53a811523da0b72097c1150586050408a92c506ba0454018812f258a04d618c831a825f0b0c097411580121a740e5819b161604541bc8877026a40e44dc8efd1d461424034805d055202bc0268ab3040e2d2429387db030a1efc4c683bd07ba1e6208acb0b14ea045415a8a22822b29d458581cb0012066c51185270e360454530887706fa01a47b98af30b22039c1f381cb0012066c08a8877025629d42ed86b70bc60b044dc83dd0b390b0616083f90b7a104422f816686fb04ac77e89b880a3014411543798396002458591930f2a1ce434e819b14463f6c97d837914c10dde1bb8a7486f308f45594377847a0b7651187e51565093e33483530e9a166209dc099049e2d6418d813b05ba410a1b9c0a50555012624384711a5e1024206848b0026088c8428149028a009c0a4800316f607741dd8ecd1332397a004c009009101d600480748137002404d409580120252155c00905550b6e00482da86e3002437840dd80120372129c00904a50a9e00482a686db00242c1436580121e821b1c0090e39064e004819285e70024179429b80120a6a1adc0090d5901f6004807c835700240d5434780120d1a17dc00905f50d660048bce86af00245c5430980120c221aac00924a50d3e00492e2838f00240e3434d801248ba1a4c00924550d1600491b6868700248e4434180123d22198c00914a90cb60048ac8837700240dd41b1801206c20b8c00902e10cae00489a68653002456f42f780122b6215cc00915150a8e0048ad284bb002453241578012055a12dc009130508e600489c8841b002459a41db80122cda0bfc009114504b60048ace822f00244ef40e180122c8a064c00915c102de2e886a90079022e86886a9057e20ca03cc0090d0901c600481da80b70a4c12e40138442004c00a804300963c6410f8f1f23ae06ba009c0130282016c24584870442087c0d780090192022c122895b0482440c12d8aed23b61424179405b80b616e40098099044201c403c8b8d035d01e60048fb705e501c632f8013043e3afc03c8221035d016e0a08013843e0ca40098487064616e47fa805b001201dc932895b137e0bcc8ec8fbd18dd016e0048013090e3fd434a80050ba20ca419180b7043e026403b8103024204e44ad841123b2045c36e805b0b2608cc67f405b8d52083409680e1067e00f2009c01309be03f4932401380120ca410f82210b26004c24582f7048a090407e858b12b62dac204823922061694038827a802700242c985b900b6004c45282f3019205fc7fc405b8cbe174404c805b12b6023412082b901fa1d9c88182a313ee34fa194c009043e0264084807f06ba1adc2a680570652091424585b909be229418d432980121a5424385d10b7200f435482f2864b177c1ce8da6864312645e9431f98aa316c1d68c52819f033c07a42f787922c6216bc06713490ae604880c881cb45d458c80e4856709e47d3827e855b06840a440fb876a03ea148c009052104be2f486af025e189a148d1ed0a99083615f823d1a19048e3378f3c81c7170c2df8eaa80e7003c7d38026801f002431f8abb001e066c55e869d041a038c25687890ebe01cc55a857b226e483c083c32f0e9501ce0078107157e0f8c55b8abb0c7e2af434e819b01c612b43c687270156293c14882c314d2048c0394291801e08340a0410781c6003c1068abd0c7e2aec0cd8a050a4e0454154814081c7003c10680e316de4b3c01340e3801e083455e863f1576038c55a80d3140a001c18b837f06ee147c1978ee881c7003c0558a4f15762af434e863f03360f8c55b80e314d2048c08384ab0f1a1c9c0394107801e117c15940e3801e0834161814080e728142f082ad23620a4454181cd0235003e31f8aa5001e01bc502400f820e00240558a4f157a2aec552863f00e60264560869303362814294889f004a2ad482480e301ce30c4789800e820f002455e8abb154a18fc039809915821a4c0cd85eb140a01bc29482f7020e123c07184cb156e10b46164073957618fc5528abf140a01bc318807301a22a5a039c63f15762a9421991930f1e3a040cd80f501a2293c34c9115156a2af494b8fd680a3014403942b3811a2aec2f5887309b22dbc095833d0c9102ae112831a80e700bc03980ab0da1038e18d8abb157a08345528031012a01a431f819b209238f419783811fae2afc04c8ac1140a14a4718842d156e0b4407192a307d61a3a106c2b9041a0acc01342b9957a2aec31f8027026e01ec03b8069055e032c42b845f01190836502807b00ee025455e80690c7e2aec0cd89bf0636001c106831706ea0cbc7bb8ab519860ae4013401182620e0400881a2822b43c48c2866b02290a76817812b067a13fc212411f8ad211941e040ef88be0b24060830f024a0abc03480ee81b319ac23e409988ea02648f685cd118618d43198639081e49ac06c9261053a0b0c04a82d70312047c8c542f5827203e2126c3870955084e3f185b305ea084c126431d8b12080a042c1990109) (q (ReplayFast.packedGroup 6 0x38c0b340e580de10cc1b540d78336033c15d8d5101ca03c40fd80f51d8a00ec06880d723ba22cc16785d706761c240ec40e580de01b406bc00921e60bac158409180ba003c15d801b068600a40d580f7075238340038e7106360a3c1638317076e0eec98c90470442024410f80cb09021fec188400f805206ac07b801b00ba2b6c194800f15622b5403780d700e611840038e7107763a1206bc9a9033e031c9258f650cd902b6068863080ab49cc6a440298296075400d814f0362017415d802902960aec0ea814f086600947044029807e0e3a00dd259095e015402e802900de03fc0568529035201a400d80f702964b2c039856920da39e42188154805302b400d84af025e496407b81ab036e00a202ad25900aa006c7d3899b030a03f400d81ab01ee035c09d92cb062e4c6403940d7803606ac07b805d259601cc18b820105663e9c084827900160c6c2c880e701ca3eb406b818106962e7432140e5862e1cd41dd883701c9080687788b8830b006c07b81ab18723e9c0d4906d133610c44d04181a61a0c6a07ed259003609e407b81ab01fa081c30f805706360614258847b08d601cc1d2828e81fb006c0d580fc8277060435b820881fb03dc673800b0502354a056cfa70655006e00d8029a59601ca00dcfa7256a12bc01492b5075202b418d859d1c7a04a4697801b10d102b61d49259015a0b3495440ad848215c4259827f06fe0d1c18484f511cd00a619589ab133e00a44d1405d80ba0804506405d80ba02b4039845f1fe2258a05cc0c701f901764b182ab042a3d7c3c787b10f121d7c02e8a0702620e041078a130d220aac10a8f5f00ba281c09880d301721e3c740819b02760d44420420f842a0aac9259195140a1f44505405d81720cbc4b182ab042a3d7c3c4877b041e0c6c822866113f60e047dc805d141502e64b1819f1e860aac10a8f5f0f121d7c09d9137140e083c05c839b0636039c2c8814d0276030417981031ec20aba107c20f140a258c0cf8f43055608547af878f0f6204ec509886f13ce039c0a680c102060954157420f92c6067c063924b1eca31b20f1c0131f3504ee155813b1406078c50984af141a08540cd89630aa60e3a104c47b0969078e0f182019f4e258a0f1ca0d055604ec2fb81ab140610cc10a819b0c8e03743c787b1250219342cb402980521a4209dc10b041204ec50181e3013201a44448025028104ee10482011412042c10a82ab02760aa416189f112c6067c049819301f227ec8d8872b0f223bfc7af42098412042a100c10b0402082692c8a0c8403042c1ed832f254604ac20c82150556128c34e819b04020cf450380d30af63ddc8a480691dfa02642ac42018256078c0348efd12c5078e10a810b0132284c15581e325460fac23183f91415078e501821502160aac34e8a09085a0fd47c581ad0f1a281c068877313ce41241978fad258a0f920d1d049063503f624481a2818717dc07e40b5818602d44ec402980521ef20e0c6392041041e0348106836f15a47384195802634c20c7cf1d000a49b2067c06b019d063619e912a83070e041e8401181a61a74008414988660c1a091c3f10eae0e4208ec3390411041694982ca8063011460a400b801600c207ec52b06e502760c6811c801f26a404e8ae300aa2b6c19480b1001e041423384731cd902c60a8886a813b26a402ec479203901567d389a8809f3bec18d40458eb200de0058d3e8037088c005d085001500662fb8099009d002e10e82211e2200640a68695001647540278695008a3cec4c58037050a09b42fe8cd080173c4403b804505aa0b6416f91f90cf219bc33d800b24da0114788807723f2002c00c8695044205347cb8f3b061629cc0f1823d1b262d4a005caed00160a6a00cc221029a01dc10e80450032105c00d818700aa43b44ad82df0246123a02ac4151d661952027c98b23da356a00dcf97099204e432182d51142195200cc0950442053403b821d008a006416c8f97098a13244df801b1f7a060c02781a71316476c152404f937e15fc20a8273115208fc228809c803719c42078e8b13150066110804523f2048404a8625029a01dc20b84150afe26fc0bc845f013a0e0422284051156006c4ad8d9305b5005e1108cb700320d446b7805506de052402e83031ae6013c3018d3f002e010c32b8c0f13b1015602a8303103a006202acd6f060635cc65b804f0c0634fc00c8ca101fa01541ba840d011901566b783031ae632dc02786031a7e03f400c801706a201741b78149181e0b2200cc019062e328404f86b713c200241818cb71ae6015429380b1021f07040048069055204e44c68a0300c606ba00ccca10292001c00c9073081635bc6b9810f0bee178c965912b147101fe8f6813a80ab35bc027c10f029248cc28f8ca100862f2c24e873d0e861cfc35c87790d76063c6ac83750a0632a4178807f021204e402786cf18fa10dc19b8d6d08320f642d7840500aa10242278305079a09120c7c05d021e0524919849d0e861de43a386f30a3e2f2c6aa8043086e10640ca8b7d1a42063c69f8657110a27620cacc0f04c5043e6508317081a001c6ba80171ade35c40db8d63081635b40ca85310f3e0ec408741b79ade005c18b8007194213ec20683c70122274c1a8836f0816356418e8d6d113a140c298841b07b24b343cf41b38366) (ReplayFast.packedGroup 6 0x34c0178029001e017486187890ebe1dec01080ef15ae01b403988910fa22b2c0738591105e3ee40498a8e80db0e24035402180d600bc014802107122242010c05d01a600a4861878f0f62021c0358351005e008403683a9018e028c06680070c16000a051c1ad00d208da036c19b038e430c7ed8a510f1e1ec403985350d2215a42ba8ac52306147c036809f01660304742806902063bf2036c073038e01941c08d2f077e088c18b803b80160dfa010c05d01a600a4861878f0f62021c0cd8e81019e1e2c3ae87890ef6071c7ed806b06a200bc06a80730a6a1a442ba8577063601b40518895000e000c01d8020814701cc2b490c30f121dec1a880e50142028c03283811a5e3ee41df811d1b8503962b48ca280db15a40cd85350af215dc04f8221043e047c1f08e85078606cc1c2817500da0fc47b840d58052017406383a90c5a066c1a8808281a701ac1a8802f0052071c02e81b101920a8c1ac819b0c5a034c01481b1033641943c78e8102fe039406a80f081cb01cc02e8029033641943c78e81019e0d440518021000d021601481b1033641943c4877b001e3ee404982b8804341943c4877b0c5a0ebc1dd843d1f5200840868c9480d700bc01481c700ba021403580731122001c25287890f1e1dec74087b101c606c406482a3033601bc05480f5075e05d47d440e3a49e15a41dd80a901fd01ae042801b005e00a402e83a900d60d6414390c30a5201bc3c6878f035a1d4c74087b1019a0dac05488dd249d01ae1d48085005e00a40e3805d094a1e343c787531d021ec403582a315ae02ec294808700de02a40d6836b019a0f3a035c029038e12943c4877b001e01ac0b78197033603e407f80c703063ea2035c3a9010a025c03540a980de03c204bc029038e12943c78e810f1a1d4c02e809703620324037862d1d8a03d419680cb02ea0344066844306620e042c883e9065e0da41b38523079d025e01481c7094a1e3c3d887890ef601742948b29249e483c2bd80970452089c07f80a903da078404386d70e92130c1c6843d1f720fac1f681f902aa2ffc08d40978a52483c2bb857b094a1e3c3d883530f1a1d4c03781ad06d605d406684431fc63a6485a4085803600bc01481c700ba07540428115179a2aac316809701a70ea40638082810f14842b385968107001c00181450c16020c0438442812f038c004402f8052003c02e80e5005e025c037811501a6024c1738a8081a701bc4cd402f81ca01a401780eb02f901ae0638002805f0c6c072805d00d601b4014819b01f600bc1a88069001e03ac195880f21860c343c6878b02ee033406987730eba267c7d183e300e634f44d085690a6a460c1e083c30cd615dc2bc85212162048c21040eb801e05440c980eb0442116a07dc0e500d226ac0a8830f01d500be017831a81df071c06480ff14ae336c861402f81ca01a401480fb005e2d0c19589ab0ad2460c73b851f03ca0dfa017c029038e006c07d803f01ca05f4256878f0f6200bc21c80731f460cac4cf80ef135503ee072809f00d2054407540ef833615ec81e8f830d222c7c07d40eb9f4a07940e5837e81cb00a40e38097222a0c6c07280eb01920cb47d1807323361e3c74080f1013e2002075c029012e0c6c07290c30f1e3a04078809f01d6085c03940eb8052025c861878f1d0203c402e80070776399a072c1c7222a0cac4cf89ab1f46038e1418072812f03fc18d914b011b0b9c0fc40598132003a014c01b05ad003e014800f0036016456d814b0d3a26a40cf808d0123053412a80ee80cf44b489b81071d89016600d82d700ba0864033809100e6016423880130fad0166014805d0a4e019c048809700e6038c009834b01ae0c6c6978059186d038e014805d0a4e019c04880730036117c245803f1e0e1e3c3d88597002602d202cc0590681035e71e831a816b001c1dd8002812f01cc02e800700263b7c3eb931908e20d3c1cf409180ce121c0f1800e80cf003c00d809100f601dc03380b516c6003c048807b00ee019c05a89ab00ba00a400d8097001e024403d807700ce02d45878343007e12ac3c787b10f1a1f1417540b584b221aa033c097012201a400d8343005201742938073012a02d4033889101ae15a44fc80ff15ae0e040cd885721e605d4334844281af0254014805d0a4e39c205ac09500e600a402e8527003635e405a848f15ba15a473d4097801e024403b80690052017400d809710b2269405ac01b007e01cc014805d0a4e34f4783878f0f62165c2b489aa812f0c8c0e7809701ae200422b80b481af149c0be825f133d025e0a78067158e00fc7b9409180360b5c014805d0a4e003c00d809100e6025c0e889ab1a7a03aa04bc1d102f902461a18527046e00fc0be81411e320aa46a889a1012e2c3c255912d1fb6267c9418976805300a403481d1065500ae105831a8053003c00d82f703620ca4014812d085e464c3c78e81065616d40a64029825600a4751832a8053003c195831b02564b3c0cf807b00ee00ac1fe8cee801f006c16b800f0052066c02e82bb0356354407b809101ae03945548e0d058e40b407140e583360aec6a891dd11660e3c2ea832f206e04b2071c01b179a004c698899a81af066c02e82bb00360d0c255878d0f1e1d4c38787c51d021ec473880d701ca0024445888d21e60bac33585770af2))) (q (q (ReplayFast.packedGroup 6 0xa3411c801102360d52010cfa702e1006e0078fa700360aac03781708037003c37582a900360aa496580691f4e12bc27080210266050c01385d904a100862188142803701a400881a91f4e01bc3f4843120da25a2007c00f004a004400d82bd1fca003c0128021007e0c6c00d8011057a4304399870f0186264c01481bb0fd6120c0f3811b039a07ec1b080068053082c008803f057a430439b86e90e661c3c061806f015244440fe401b804a0044010803f001e030c155801b0052016433585fb241e25b202cc0c3007e25b4219885c805303640b2401b8042003c03385bd06a200940088021007e003c07b86010b7a0d4415580c301ee43041c7801b1472004c34a840f0cbe28ac71c840726310096014835b034e008400780c306a203dc0128301057e017403685bd00d6016451c833300c6002c240406d83a6476c868883280d70aac06184332502086a02ec96d08660172033c5c112e500a600780c306a203dc01482ed00cb002c0d3848100c60b42014c0290042003c032823d00ce096c056817080cf0e3c0b9819b03e615f43e1925b020a058c0e6917f028501961a8800f0186008407b884302bd017615580c300ca086c97a928120ba01743258f7880cb0aac06183130a9205243c6866b0afa1f142fa864d00bb08f44f7405580aa2daa02cc2ab018627cc11e85db13d61814624927680530aa4012c35105d9008626f800f018600a2007c00f00b200842a9802906be009415640298aa60d4407b80251c190086007810b00420d7c0034021801e00842b189da8043016400880210052042c1fd82b716a646e40098117048e40241fb847d02f6061c2ba88a9053e0a9202cc23d00430c6c26f81170216276c34e8161130a066c83c400f8216003c18d8021014a01640b0898525ea276a02cc00f05c100860ed825d02ae0344037819b01ea3a043c780dd094e1aa422f865d0c6e083423080e12496045a007c00f03b608f400892030aa6045a007c0290042003c11e802f817e0042010c3510216008411680f7043a491a014c23d002206740cc81d6804308f41168231045e00440c0920305c62a7a007c0a50216008411e800e80431a7c17e92030fd61ccc0eb8b250e1e01bc8158c3680370aac0ff810a80230164007801100362b5c4d18093010d006e02c800f00360324195809305ce0ae200dc05d043200bc01080730052066c02c81c70022224425587890ebe1f4402e8fdb00ca003c00d8067091e01ac0368acb14ae262c08d84111e3205042dd87d480db15a427992fe80cf071c0cf81930122105a032c059001e019424c899a80cb017402c8011004201cc014802f0336071c44884ab0f1e3a043d8800700ca038c05480c9075e021419540659556038c1514021802201640108029001e019c032808d0b9e171c121806d15ae020c1ed8299072a0a2c043c2e7150d01b6007806500ba00a40108059005e004403383d9010e10b404b8ae700da0fac95189a0812f067c11a8025027d021e0338b3d133501960338011005200bc0cd8059038e003c02e8007062e081457384ab0f121e3c3bd8e81012e021c55380650011021e003831700de02a4762809f0306021a04bcaab0546227c562408d80ba08641ec8067002200a4017805900ba105c20a845f09120fac4d1806d8336071c255878f0f623a043c4877b133601bc05480f502ea01b2041caab085a2b32033c011005200bc0cd8059001e006c191808d01060a8c7af87890f1e1d7c7408067158a0f8c0d180d7067e0e54132860f1a6d020e00d800f00b200441918083011b117c5878193082d020e02c8083071226aa041c029005e066c02c81c709561e3c74087890ef6003c041808d065a3b140348237065502360cd84ab0f1e3a043c4877b0ebe019c04383810172267a043cfb9133e024c54240838052003c0d180d7067e0e041ca843d04ca0fac477406d9ee2110421f824f01910046017802900b20174008807310b2066c0e38b4309560cac7ed89772296262a035c19b038e2d0c255878f1d0201a400580f501e2034404f865312ed0046058846f001e132c014802f00b2071c010832b13562684216899b039e267c008806b07023e443af87b30c9e4a52035c46f1f3e262a032d0150262027c051402f82fa016407f800f01260232010c059005e00844d180210656019401481c70036008401f802f15ce12a43c78e810f121d7c02e806b202a11643e8809f0702021c039406b80d601b40328029038e006c010803f005e2b9c254878f0f623a043c6875300ba020c054924f0a5201bc1b583bb012d020e01481c70036008401f802f15ce12a43c78e8100ba019406780830d721cf40038e670ad24c3a041c3370f26141c2a4406b86360174014801b004200fc032806b038e00bc57384a90f121d7c89b899f00da18b4014802f00422b9c00d803f038e017471e8e631cce123c2b483c9010501b601089aa80d701bc718406582fa0086035802f0052071c00d805d004203fc05d8287094a1e243bd8065018e01b4051c381010f4684003406d875218b41a88fa902de020a032c029038e006c0178021050e12943c787b10f161e743ae87890ef603fc05d862d01a6003c03985690b32460c328831b0aea15ec28f85bd03c201941c08d2f1f72047c7d48c3703f2027c0a3831923ee1f541c986208043) (ReplayFast.packedGroup 6 0x6e01c8b8d2316006c1bf403b85c60d9200dc203003500e60f7813480672fdc0f88cb0806300246c2864d1b0d008e0048b95188a009a00fc009002d006e2058b9a801333343ad802305fe002400f801b00960afc78c8fb704ce0444047815280471d6c00d81c5003e2f1418d85b109f60bbc10f803100123bdc866802303a212cc191821900722592018c0091f6e08ea00fc01f178a1834004801f178a0bfc04e813c803f006c0e281c3178a0c6c1118319041610340b580590925006e018875b003e002411e801100363bdc02d8b8d01260264174837b183226e200dc059003e08f43ad800903a2006c16380991111006e0e1875b1aaa0a2414982c30042070c004803303921be4381900f0035007e00f8031800a2f1200fc75b063606fc00481c31aaa007c1408031201e00ec0fb8bf88063002465f808117f5007e00481c30771006e1408ce7197e433c5fd40098012070c00f803100862f140d784fb05ea006c1b781c50b62444c0208893081a1aa4119803c808700c400481c3003e010c02382f9009d011e2d88047003608f4020c2ab02161a5c00d807700f604dc09c82a900d200441638b8d02b2010414b812104ee088c12b80cb013e03b417181f4808f0b142e681931111010e004801f06a20172018c031003f007c023800900860bd40108bc5139a2cf44b24043803e09d40d0401f8012070c00f8043013e32840028053021d010e13a894b03be014200fc00900ca019c1d48095003e0084021804d12c901768078cea803f070c00480670752025403282a7058a013400f85cd0ca5007e03280670752025400481c300ba007c8078c8280cf019409c81c30012019c07b802120ee33ac111806b00c6013a035c31b009a082c249406780ca070c00482a7058a019c00285cd009a194a033c06504e2070c004805d003e41dc641405d8586042402e406580ca09d4028406585020772028c00900a1015e192831e80a310ac156404389be2592004c0090eb2015c028400980ae0c6c09c80090386010c032807b00ee019c1638b8d052e01ac117883904ed01ae0e180090445019e18d82c3044608bc05e864280cb070c65080570086042418d800903861854881405da39a348a021cbc5000a015c18d800903860c6414082690085015e0e181a700ce015c162815b00ca018c02e848080cb015c15f82190386029a02bc06705d900c603482750061013e14082e4808701cc3624009978a001413a8069001200c402181c300ee04dc027876709be0abc18d823300ad013e063800904ea01a40188657024204e403b806b00ca013c0628013131501ae0048067847a09d40348031057e41fc032cbc5000a01660e1805785022f02004c00923da015c02c805d89be01f202cc29100c9015e17680099692015c1ae827503860c6c17986810ce6163c2c8805901ee0084178835d013e45a400480f7002201a43ef898d054248f202cc303000e0c5c04c805306410156010843a80a30adc008404f8bde062a014c23d00010076284805480370c6c000c4df1df60d4400182ab0afa0074014869d0a12086c4b988071006257c0cd8535004e47b4085800112c2093428d8897115e35fa000c5db033615f429a80d10d3a18bc19a80010dc61c7c236801b01e900a626f896c803b137c77d896d09be086c93282bf0552026408584df000603440148807003900a615581b5037220c41158729240d00760d384df0d52499415f824b0552000c155857d06a2017c014845f22723d7c45a8561003a0ed43c4877b12c23ee44b540298556191c079819b0132042c35487070cbe18d42de85d1000a09ec01e8e2104fa0cbc19f8fc7146500760688f5f0db21e24776801b80a23c22001c0290636000c03884df1309000e00e804f0036149c02c80df0636137c4c3801b009e149c02c801d0026001c00180b5028a028455c92fe80b30c6c26f81f280370c6c02e804f0a4e007400d8069063612bc7d389870ad2165c75f87b712ea1f142ed82b516a9013e027831a80370c6c00d804f89be096a00dc04f0a4e006c18d84df13020c6c26f81f3003a0c6c26f819b04be25f406f898724ca0aa46a8829d12fd006e2fb831b0036137c4bc403b997633140f48c00803b01b418d8067054e008415f84df00b200744bc83230076029a00ec31b00b21ad403382a7057e069c26f80290b7a01d403781af02da02748e68ba70046007406580e90106063409e8d0f00d2117c035898104b6215c0c8842f10ae0692041c31b034e018a037c5bd0636016435a806d00ce0a9c01081a70052002c836808314be06f4004806f14b62964940408380163f5203ac06d0636019c1538021034e01640148f110646018c037848080e707ac65e406f94be149c004406d800a071418d8067057e01b400580a680db019c1538309000a071418d81a700b23edc19988ec80cf019c18d814100ab002c0d38edb047e0bb40908d3b00a901ae12d81f313021d544c24067863604a4248405d89be260202cc2e1004d00a618d84df12b900961a6821d06c608ea010c0210036003c7d384af16a5006e00d80219df6003a00dc00f1f4e12bc444800f0036004418d802105d2004415e869b0636030c7d384af0266066494884eb131a272c0e6809f00ea194a010c0110d36030c7d384af0556026c15e82fd09d61cdc0e686e90042)) (q (ReplayFast.packedGroup 5 0x1402a8009143a01f2001c007000a000c0058ca08007001c0008291015600347db8002801b00b4003400180020504006800186060002006c00f23da000400780111e7600541808371001a071419985b6802300040078309001a0afc17f8cdd2315003e0008303000202bc000800f002e006410e800d0cee1874008877d1315005e000800d001e18748c58019002300042a081c502f247e48eb801704de084a007c0011f6e3c64007836d06920a92007c00d231601e4184800d038a00e48fc82608003003c000801d0281003e00880070282003c0224003804a000a00cc22500e1005e17780028027410c001400980123512008c02f0012001c01b8140801f004415b807e800f003c00380090042002c17a8168800f001c26f8001000e00441748195025d001e0078001027209e40058017058a0afc00c802b00c6120411e907f0036004c0038357204207043da401b8bc6103405b40198002003c00b82c50272002c093801900c601f42404019801e0004005807d0061005e00d800f06360004084800b1942005c00f9102802f091c0c4400f802e003c1628020802f003c26f800f00460afc53580171e220884000830105fe0ccc7db813d024a259400c8033009200a42438026806716dc32c401980be21d200bc00f058a003c0008017024e0aa419980188057476c045918a8047003c00082ff035e018c6504019936e17040ae89b3135e066c7104017999e003e0e880170636006478c8fb7004600ac0078c19062a0b0c36682a4805708740008bd31e3e0622011c1a920c21db200fc31b0026185200bc009002d006e0008bd28033002478880179e323edc00b802101b60a9c16188d700321b340c0401780022f4c0c4802b1e3d001e0048ba08003005c26f801b003e005c16282bf06020bfc00d800b0002029c00382231072048401185b1174e424408c82d3052a06341ef851306e9008e00d800b000e088c41c8017057e000405382c5006617e485290ad07aa008a019c12100160b54089840907ae008a003c23d002d000600b8317047a001c00040178036005c00f814c802f002400d8017003604dc09c831b001605640908ca10446094c117823104160444388803301321912019c00b090200ec008401b80360c3c0a6801a8053022408080568037018401e82ff00363edc15f803f174e00cc014403f827a049478c8fb72316234c0a9837f04220c9c133403d803600f47db8f190072006201ec01100360aa4163876d1f6e3c6401f82fb0e6e1e4401c82e31d760d148dc899304921c344c8403380121204601826b006500e618d820b05be19ec0c0401b80c207bc00d82c31f41) (ReplayFast.packedGroup 1 0x10016000a000c0010007000c0a04001800200148f680ab0212000c0c7857f002600d2002c00300020bb4000800316d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25067 : (runProg 6 (evenMask 217) (s25067,get4 s25067 0) p25067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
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
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h14 h26 h30 h40 h74 h76 h84 h86 h88 h94 h104 h106 h108 h118
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25067 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4046,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1037,(R Z5256 u84 84),Z1037,Z1037⟩,⟨(R u106 Z2116 106),(R Z6745 u74 74),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3087,(R (R Z7653 u40 40) u104 104),Z3087,Z3087⟩⟩,⟨⟨Z194,Z4492,Z194,Z194⟩,⟨(R u30 (R u26 Z1305 26) 30),Z5653,(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2388,Z7001,Z2388,Z2388⟩,(R u127 Z3257 127)⟩,⟨⟨(R u88 Z396 88),(R Z4762 u14 14),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u88 Z1650 88),Z5783,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2594,(R (R (R (R Z7153 u40 40) u74 74) u104 104) u108 108),Z2594,Z2594⟩,Z3496⟩,⟨⟨(R u79 Z745 79),(R Z5098 u14 14),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1871,(R Z6226 u118 118),Z1871,Z1871⟩,⟨(R u127 Z2834 127),Z7287,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4174 u14 14),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z5275 u84 84),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2215,(R Z6846 u118 118),Z2215,Z2215⟩,⟨Z3119,Z7744,Z3119,Z3119⟩⟩,⟨⟨Z251,Z4540,Z251,Z251⟩,⟨Z1389,Z5704,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7028 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z529 15),Z4811,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1737 u42 42),Z5812,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2660,(R (R Z7181 u40 40) u104 104),Z2660,Z2660⟩,Z3542⟩,⟨⟨(R u79 Z787 79),(R Z5142 u14 14),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1919,(R (R Z6424 u40 40) u104 104),Z1919,Z1919⟩,⟨(R u88 Z2903 88),Z7359,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4238 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5306 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2318,Z6901,Z2318,Z2318⟩,⟨(R u127 Z3165 127),(R (R (R Z7777 u40 40) u104 104) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u86 Z290 86),Z4600,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1427,Z5724,Z1427,Z1427⟩,⟨(R u49 Z2514 49),(R (R (R Z7061 u40 40) u74 74) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3324⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4864,(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1799,Z5963,Z1799,Z1799⟩,⟨Z2687,(R Z7233 u108 108),Z2687,Z2687⟩,Z3635⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5161 u14 14),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1948 u40 40),(R (R Z6576 u40 40) u104 104),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u26 Z2978 26),(R (R Z7473 u40 40) u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4426,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1286 u90 90),Z5472,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2350,(R (R Z6964 u40 40) u104 104),Z2350,Z2350⟩,⟨(R (R Z3229 u94 94) u118 118),(R (R Z7822 u40 40) u104 104),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z341 79),Z4712,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1499,Z5751,Z1499,Z1499⟩,⟨(R u113 Z2540 113),(R (R (R Z7130 u40 40) u74 74) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3380⟩,⟨⟨Z712,(R (R Z5061 u14 14) u84 84),Z712,Z712⟩,⟨Z1833,(R Z6120 u74 74),Z1833,Z1833⟩,⟨(R u113 Z2744 113),Z7264,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3682⟩,⟨⟨(R Z965 u84 84),(R Z5191 u14 14),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2024 u104 104),(R (R (R Z6646 u40 40) u104 104) u118 118),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3037 63),(R Z7610 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4130 u14 14),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1049,(R Z5262 u84 84),Z1049,Z1049⟩,⟨(R u106 Z2168 106),(R (R Z6757 u40 40) u104 104),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3094,(R (R (R Z7668 u40 40) u104 104) u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z213 1),Z4506,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1341,Z5659,Z1341,Z1341⟩,⟨(R u106 Z2392 106),(R (R Z7009 u40 40) u104 104),(R u106 Z2392 106),(R u106 Z2392 106)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u1 Z415 1),(R Z4767 u14 14),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5787,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),(R (R (R Z7157 u40 40) u74 74) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3505⟩,⟨⟨(R u79 Z749 79),(R Z5118 u14 14),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1886,Z6243,Z1886,Z1886⟩,⟨(R u127 Z2846 127),Z7294,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4184 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1153 u24 24),(R Z5280 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2240 u108 108),(R Z6858 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3123 u108 108),(R (R Z7751 u40 40) u104 104),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z4548,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1394,Z5711,Z1394,Z1394⟩,⟨Z2477,(R Z7032 u118 118),Z2477,Z2477⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4837,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u106 Z1755 106),Z5853,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2666,(R (R Z7195 u40 40) u104 104),Z2666,Z2666⟩,Z3577⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5146 u14 14),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1924,Z6448,Z1924,Z1924⟩,⟨(R u49 Z2932 49),(R (R (R Z7378 u40 40) u104 104) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4246 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5310 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2328,Z6909,Z2328,Z2328⟩,⟨Z3185,(R (R Z7789 u108 108) u118 118),Z3185,Z3185⟩⟩,⟨⟨Z295,Z4616,Z295,Z295⟩,⟨Z1447,Z5729,Z1447,Z1447⟩,⟨(R u113 Z2527 113),(R Z7097 u74 74),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3328⟩,⟨⟨(R u15 Z634 15),Z4870,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1813,Z5996,Z1813,Z1813⟩,⟨(R Z2696 u84 84),Z7237,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3642⟩,⟨⟨(R Z887 u22 22),(R Z5169 u14 14),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1959,(R (R Z6603 u40 40) u104 104),Z1959,Z1959⟩,⟨(R u106 Z2997 106),(R Z7488 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3862⟩⟩,⟨⟨⟨Z141,Z4436,Z141,Z141⟩,⟨(R u30 (R u26 Z1293 26) 30),Z5599,(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R (R Z2370 u14 14) u42 42),(R (R Z6975 u40 40) u104 104),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R u63 Z3238 63),(R (R (R Z7826 u40 40) u104 104) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z349,Z4720,Z349,Z349⟩,⟨(R u30 (R u26 Z1513 26) 30),Z5757,(R u30 (R u26 Z1513 26) 30),(R u30 (R u26 Z1513 26) 30)⟩,⟨(R u49 Z2545 49),(R (R Z7135 u74 74) u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3397⟩,⟨⟨(R Z721 u94 94),(R (R Z5067 u14 14) u84 84),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1843 u40 40),(R (R (R Z6144 u40 40) u74 74) u104 104),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2767,Z7268,Z2767,Z2767⟩,Z3688⟩,⟨⟨Z973,(R Z5212 u84 84),Z973,Z973⟩,⟨Z2029,(R (R Z6651 u40 40) u104 104),Z2029,Z2029⟩,⟨(R u127 Z3051 127),(R (R (R Z7616 u40 40) u104 104) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4146 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1057 86),(R Z5266 u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R Z6786 u40 40) u104 104),(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨Z3099,(R (R Z7672 u40 40) u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z227 65),Z4518,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1366,Z5663,Z1366,Z1366⟩,⟨Z2401,(R (R Z7016 u40 40) u104 104),Z2401,Z2401⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z446 65),(R Z4774 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5794,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2624 113),(R (R Z7164 u74 74) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3517⟩,⟨⟨(R u79 Z753 79),(R Z5132 u14 14),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1897,(R (R Z6266 u40 40) u104 104),Z1897,Z1897⟩,⟨(R u127 Z2852 127),(R Z7327 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4201 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1159 88),(R Z5284 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2250,(R (R Z6866 u40 40) u104 104),Z2250,Z2250⟩,⟨(R u63 Z3140 63),(R Z7759 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z277,Z4566,Z277,Z277⟩,⟨Z1399,Z5715,Z1399,Z1399⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z7037 u74 74),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z555 79),Z4851,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1770,Z5862,Z1770,Z1770⟩,⟨Z2671,Z7218,Z2671,Z2671⟩,Z3614⟩,⟨⟨Z811,(R Z5152 u14 14),Z811,Z811⟩,⟨Z1932,Z6536,Z1932,Z1932⟩,⟨(R u113 Z2947 113),(R Z7389 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4322,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1236 26),Z5459,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2339,Z6920,Z2339,Z2339⟩,⟨Z3198,(R (R Z7800 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z308 15),Z4680,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1490,Z5743,Z1490,Z1490⟩,⟨(R u113 Z2531 113),(R (R Z7102 u74 74) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3353⟩,⟨⟨(R u79 Z648 79),Z4882,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1818,Z6028,Z1818,Z1818⟩,⟨Z2700,Z7253,Z2700,Z2700⟩,Z3651⟩,⟨⟨Z925,(R Z5181 u14 14),Z925,Z925⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z6631 u40 40) u104 104),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u106 Z3008 106),Z7575,(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3868⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4456,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u26 Z1297 26),Z5605,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u106 Z2380 106),Z6993,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3249 127),(R (R (R Z7830 u40 40) u104 104) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4732,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5765,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),(R Z7144 u74 74),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3417⟩,⟨⟨(R u15 Z727 15),(R (R Z5071 u14 14) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1854,Z6184,Z1854,Z1854⟩,⟨(R Z2778 u22 22),(R (R Z7274 u40 40) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3703⟩,⟨⟨Z980,(R Z5236 u84 84),Z980,Z980⟩,⟨Z2102,Z6723,Z2102,Z2102⟩,⟨(R u127 Z3062 127),(R Z7624 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4155 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1069,(R Z5271 u84 84),Z1069,Z1069⟩,⟨Z2189,Z6839,Z2189,Z2189⟩,⟨Z3110,(R (R Z7734 u40 40) u104 104),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z238 65),Z4532,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1375,Z5676,Z1375,Z1375⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z7020 u40 40) u104 104) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z452 65),(R Z4783 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1733 u42 42),Z5807,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2635 113),(R Z7171 u74 74),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3525⟩,⟨⟨(R u15 Z766 15),(R Z5137 u14 14),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1905,(R (R Z6324 u40 40) u104 104),Z1905,Z1905⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7336 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4216 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1168,(R Z5301 u84 84),Z1168,Z1168⟩,⟨Z2295,(R Z6875 u108 108),Z2295,Z2295⟩,⟨(R u127 Z3154 127),(R Z7764 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u86 Z285 86),Z4576,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u26 Z1407 26),Z5720,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 Z2509 49),(R (R Z7048 u74 74) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3318⟩,⟨⟨(R u76 Z608 76),Z4856,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1789,Z5870,Z1789,Z1789⟩,⟨Z2679,Z7224,Z2679,Z2679⟩,Z3619⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5156 u14 14),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1942,Z6568,Z1942,Z1942⟩,⟨(R u113 Z2956 113),Z7452,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4358,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1280,Z5467,Z1280,Z1280⟩,⟨Z2344,Z6929,Z2344,Z2344⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7813 u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z331 79),Z4696,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1494 u94 94),Z5747,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2536 113),(R Z7114 u74 74),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3373⟩,⟨⟨(R u79 Z659 79),Z4901,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1826,(R (R Z6076 u40 40) u104 104),Z1826,Z1826⟩,⟨(R u49 Z2719 49),(R (R Z7258 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3665⟩,⟨⟨Z943,(R Z5186 u14 14),Z943,Z943⟩,⟨Z1977,(R (R Z6639 u40 40) u104 104),Z1977,Z1977⟩,⟨(R u63 Z3024 63),(R Z7592 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3878⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4476,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u30 (R u26 Z1301 26) 30),Z5621,(R u30 (R u26 Z1301 26) 30),(R u30 (R u26 Z1301 26) 30)⟩,⟨Z2384,Z6997,Z2384,Z2384⟩,⟨(R u127 Z3253 127),(R (R Z7846 u108 108) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4756 u14 14),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5778,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2571 113),(R Z7148 u74 74),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3488⟩,⟨⟨(R u15 Z741 15),(R Z5092 u14 14),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1867 u104 104),(R (R Z6207 u40 40) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u63 Z2811 63),(R Z7278 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3729⟩,⟨⟨Z990,(R Z5246 u84 84),Z990,Z990⟩,⟨(R u106 Z2110 106),(R Z6732 u74 74),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3079,Z7644,Z3079,Z3079⟩,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4121 u14 14) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1038,(R Z5258 u84 84),Z1038,Z1038⟩,⟨(R u106 Z2119 106),Z6751,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3091,(R (R Z7660 u40 40) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u1 Z199 1),Z4498,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u30 (R u26 Z1306 26) 30),Z5654,(R u30 (R u26 Z1306 26) 30),(R u30 (R u26 Z1306 26) 30)⟩,⟨Z2389,(R Z7004 u108 108),Z2389,Z2389⟩,(R u127 Z3258 127)⟩,⟨⟨(R Z401 u104 104),(R Z4764 u14 14),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1655 u94 94),Z5784,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2597 49),(R (R (R Z7154 u40 40) u74 74) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3498⟩,⟨⟨(R u79 Z746 79),(R Z5099 u14 14),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1873,(R Z6227 u118 118),Z1873,Z1873⟩,⟨(R u127 Z2837 127),(R Z7288 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4176 u14 14),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),(R Z5276 u84 84),(R (R (R u86 Z1127 86) u94 94) u118 118),(R (R (R u86 Z1127 86) u94 94) u118 118)⟩,⟨(R Z2236 u108 108),(R (R Z6849 u40 40) u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3120 u108 108),(R Z7746 u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z260,Z4541,Z260,Z260⟩,⟨Z1390,Z5707,Z1390,Z1390⟩,⟨Z2454,(R (R Z7029 u108 108) u118 118),Z2454,Z2454⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z531 15),Z4827,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u106 Z1749 106),Z5814,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2663,(R Z7183 u108 108),Z2663,Z2663⟩,Z3543⟩,⟨⟨(R u79 Z788 79),(R Z5143 u14 14),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1920,Z6428,Z1920,Z1920⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7360 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4240 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1217 88),(R Z5307 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2319,Z6905,Z2319,Z2319⟩,⟨(R u127 Z3166 127),(R (R Z7779 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z291,Z4604,Z291,Z291⟩,⟨(R u76 Z1430 76),Z5726,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2524 49),(R (R Z7063 u74 74) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3325⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4865,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1800,Z5968,Z1800,Z1800⟩,⟨Z2690,Z7234,Z2690,Z2690⟩,Z3637⟩,⟨⟨Z864,(R Z5162 u14 14),Z864,Z864⟩,⟨(R Z1950 u40 40),Z6580,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u26 Z2980 26),(R (R Z7481 u108 108) u118 118),(R u26 Z2980 26),(R u26 Z2980 26)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4428,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1287,Z5477,Z1287,Z1287⟩,⟨Z2351,(R Z6969 u118 118),Z2351,Z2351⟩,⟨(R u63 Z3232 63),(R (R (R Z7823 u40 40) u104 104) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4714,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u30 (R u26 Z1501 26) 30),Z5752,(R u30 (R u26 Z1501 26) 30),(R u30 (R u26 Z1501 26) 30)⟩,⟨Z2541,(R (R Z7132 u74 74) u108 108),Z2541,Z2541⟩,Z3392⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R (R Z5062 u14 14) u84 84),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z1834,(R Z6132 u74 74),Z1834,Z1834⟩,⟨(R u113 Z2745 113),(R (R Z7265 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3683⟩,⟨⟨(R Z966 u84 84),(R Z5192 u14 14),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2025 u104 104),(R (R (R Z6647 u40 40) u104 104) u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3045 127),(R (R (R Z7613 u40 40) u104 104) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4138 u14 14),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z1051 86),(R Z5263 u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u106 Z2170 106),(R Z6759 u108 108),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3095,(R (R Z7669 u40 40) u104 104),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z221 65),Z4513,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1362,Z5660,Z1362,Z1362⟩,⟨(R u106 Z2393 106),Z7010,(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u1 Z421 1),(R Z4771 u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5788,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2621 113),(R (R Z7158 u74 74) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3506⟩,⟨⟨(R u79 Z750 79),(R Z5127 u14 14),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1892,Z6244,Z1892,Z1892⟩,⟨(R u127 Z2847 127),(R (R Z7300 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4186 u14 14),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1154 u24 24),(R Z5281 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2241,(R Z6861 u118 118),Z2241,Z2241⟩,⟨Z3124,(R (R (R Z7752 u40 40) u104 104) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4550,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u26 Z1395 26),Z5712,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2478 u40 40),(R Z7034 u118 118),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4838,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u106 Z1756 106),Z5855,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2667,(R Z7200 u118 118),Z2667,Z2667⟩,Z3578⟩,⟨⟨(R u79 Z792 79),(R Z5147 u14 14),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1929,Z6460,Z1929,Z1929⟩,⟨(R u113 Z2940 113),(R (R Z7380 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4247 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1228 88),(R Z5311 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2329,(R (R Z6910 u40 40) u104 104),Z2329,Z2329⟩,⟨Z3194,(R Z7794 u118 118),Z3194,Z3194⟩⟩,⟨⟨Z300,Z4618,Z300,Z300⟩,⟨(R u30 Z1452 30),Z5731,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u113 Z2528 113),(R Z7098 u74 74),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3335⟩,⟨⟨(R u79 Z645 79),Z4872,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1814,Z6000,Z1814,Z1814⟩,⟨(R Z2697 u84 84),Z7249,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3644⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5171 u14 14),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1968,(R (R Z6604 u40 40) u104 104),Z1968,Z1968⟩,⟨Z3002,Z7568,Z3002,Z3002⟩,Z3863⟩⟩,⟨⟨⟨Z147,Z4448,Z147,Z147⟩,⟨(R u30 (R u26 Z1294 26) 30),Z5600,(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨(R u106 Z2375 106),Z6979,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3241 63),(R (R Z7827 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z353,Z4724,Z353,Z353⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5758,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),(R Z7136 u74 74),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3399⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R (R Z5068 u14 14) u84 84),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R Z1844 u40 40),(R Z6168 u74 74),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R Z2775 u22 22),(R Z7270 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3697⟩,⟨⟨Z974,(R Z5218 u84 84),Z974,Z974⟩,⟨Z2083,Z6672,Z2083,Z2083⟩,⟨(R u127 Z3056 127),(R (R Z7617 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z3984 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4148 u14 14),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1058 86),(R Z5267 u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),(R Z6813 u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨Z3101,(R Z7679 u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z232 65),Z4520,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1369,Z5669,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z7017 u40 40) u104 104) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z447 65),(R Z4775 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5803,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),(R (R (R Z7165 u74 74) u108 108) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3519⟩,⟨⟨(R u79 Z754 79),(R Z5134 u14 14),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1899,(R (R Z6268 u40 40) u104 104),Z1899,Z1899⟩,⟨Z2855,Z7329,Z2855,Z2855⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4206 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1161 88),(R Z5286 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2259,(R (R (R Z6867 u40 40) u104 104) u118 118),Z2259,Z2259⟩,⟨(R u127 Z3151 127),(R Z7760 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u86 Z281 86),Z4568,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1401,Z5716,Z1401,Z1401⟩,⟨(R Z2503 u108 108),(R Z7043 u74 74),(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z556 79),Z4853,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1786,Z5864,Z1786,Z1786⟩,⟨Z2672,(R (R Z7220 u40 40) u104 104),Z2672,Z2672⟩,Z3616⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5153 u14 14),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1933,(R (R Z6543 u40 40) u104 104),Z1933,Z1933⟩,⟨(R u113 Z2952 113),(R Z7395 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4326,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 Z1238 26),Z5460,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2340,Z6922,Z2340,Z2340⟩,⟨Z3209,(R (R (R Z7801 u40 40) u104 104) u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z309 15),Z4686,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1491,Z5744,Z1491,Z1491⟩,⟨(R u113 Z2532 113),(R Z7104 u74 74),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3355⟩,⟨⟨(R u79 Z656 79),Z4893,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1820,Z6034,Z1820,Z1820⟩,⟨(R u49 Z2701 49),Z7254,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3654⟩,⟨⟨Z926,(R Z5183 u14 14),Z926,Z926⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z6632 u40 40) u104 104),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R Z3013 u90 90),(R Z7576 u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3873⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4458,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u26 Z1298 26),Z5606,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u106 Z2381 106),(R (R Z6994 u40 40) u104 104),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3250 127),(R (R Z7831 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4751 u14 14) u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5767,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2551 49),(R (R (R Z7145 u40 40) u74 74) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3420⟩,⟨⟨(R u15 Z728 15),(R (R Z5072 u14 14) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1860,Z6196,Z1860,Z1860⟩,⟨(R Z2779 u22 22),(R (R Z7275 u40 40) u104 104),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3719⟩,⟨⟨Z984,(R Z5243 u84 84),Z984,Z984⟩,⟨(R Z2104 u42 42),(R (R Z6724 u40 40) u104 104),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3063 127),Z7627,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4156 u14 14),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1075,(R Z5272 u84 84),Z1075,Z1075⟩,⟨Z2191,Z6840,Z2191,Z2191⟩,⟨Z3112,(R Z7739 u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z239 65),Z4534,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1376,Z5679,Z1376,Z1376⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7021 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3271 63)⟩,⟨⟨(R Z455 u74 74),Z4802,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1734 u42 42),Z5809,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2636 113),Z7175,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3536⟩,⟨⟨(R u15 Z767 15),(R Z5138 u14 14),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1906,Z6348,Z1906,Z1906⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7341 u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4218 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1181,(R Z5302 u84 84),Z1181,Z1181⟩,⟨Z2300,(R (R Z6876 u108 108) u118 118),Z2300,Z2300⟩,⟨(R u127 Z3162 127),(R Z7766 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u86 Z287 86),Z4582,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u26 Z1409 26),Z5721,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u49 Z2510 49),(R Z7050 u74 74),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3320⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4857,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1791,Z5871,Z1791,Z1791⟩,⟨Z2681,Z7226,Z2681,Z2681⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5157 u14 14),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1943,Z6572,Z1943,Z1943⟩,⟨(R u113 Z2958 113),(R (R (R Z7469 u40 40) u104 104) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4362,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1282 u90 90),Z5469,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2345,(R Z6930 u118 118),Z2345,Z2345⟩,⟨(R Z3226 u94 94),(R Z7815 u118 118),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z334 79),Z4698,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1495 u94 94),Z5748,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2537 113),(R Z7115 u74 74),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3375⟩,⟨⟨(R u79 Z660 79),Z4902,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1827,Z6100,Z1827,Z1827⟩,⟨(R u113 Z2738 113),Z7259,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3668⟩,⟨⟨Z960,(R Z5188 u14 14),Z960,Z960⟩,⟨(R Z2001 u40 40),(R (R Z6640 u40 40) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3025 63),(R Z7595 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3880⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4478,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u26 Z1302 26),Z5622,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u106 Z2385 106),Z6998,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3254 127),(R Z7849 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4757 u14 14),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1606,Z5779,Z1606,Z1606⟩,⟨(R u113 Z2575 113),(R (R Z7150 u74 74) u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3489⟩,⟨⟨(R u79 Z742 79),(R Z5093 u14 14),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1868 u108 108),(R (R Z6208 u40 40) u104 104),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2814 63),Z7282,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3733⟩,⟨⟨(R Z995 u24 24),(R Z5247 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u106 Z2112 106),(R Z6738 u74 74),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3081,(R (R Z7645 u40 40) u104 104),Z3081,Z3081⟩,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4122 u14 14) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1046 u22 22),(R Z5259 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2135,Z6754,Z2135,Z2135⟩,⟨Z3092,(R Z7665 u118 118),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z200 1),Z4500,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u30 (R u26 Z1307 26) 30),Z5655,(R u30 (R u26 Z1307 26) 30),(R u30 (R u26 Z1307 26) 30)⟩,⟨Z2390,Z7006,Z2390,Z2390⟩,(R u127 Z3259 127)⟩,⟨⟨Z406,(R Z4765 u14 14),Z406,Z406⟩,⟨Z1659,Z5785,Z1659,Z1659⟩,⟨(R u49 Z2598 49),(R (R (R Z7155 u40 40) u74 74) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3500⟩,⟨⟨(R u79 Z747 79),(R Z5100 u14 14),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1880,Z6230,Z1880,Z1880⟩,⟨(R u127 Z2840 127),(R Z7290 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4178 u14 14),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1129,(R Z5277 u84 84),Z1129,Z1129⟩,⟨(R Z2237 u108 108),(R Z6851 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3121 u108 108),(R (R (R Z7749 u40 40) u104 104) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4542,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1392,Z5708,Z1392,Z1392⟩,⟨(R Z2475 u40 40),(R Z7030 u108 108),(R Z2475 u40 40),(R Z2475 u40 40)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4829,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u106 Z1752 106),Z5833,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2664,Z7184,Z2664,Z2664⟩,Z3572⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5144 u14 14),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1922,(R Z6432 u108 108),Z1922,Z1922⟩,⟨Z2912,(R (R Z7363 u40 40) u104 104),Z2912,Z2912⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4242 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5308 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2326,Z6907,Z2326,Z2326⟩,⟨Z3175,(R (R (R Z7780 u40 40) u104 104) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u86 Z292 86),Z4608,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u76 Z1439 76),Z5727,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2525 113),(R Z7065 u74 74),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3326⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z4866,(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨Z1808,Z5980,Z1808,Z1808⟩,⟨Z2694,Z7235,Z2694,Z2694⟩,Z3639⟩,⟨⟨(R u26 Z878 26),(R Z5163 u14 14),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1955,Z6600,Z1955,Z1955⟩,⟨Z2992,(R Z7482 u108 108),Z2992,Z2992⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4432,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u30 (R u26 Z1289 26) 30),Z5506,(R u30 (R u26 Z1289 26) 30),(R u30 (R u26 Z1289 26) 30)⟩,⟨Z2356,Z6972,Z2356,Z2356⟩,⟨(R u63 Z3233 63),(R (R (R Z7824 u40 40) u104 104) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4716,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u30 Z1504 30),Z5753,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u49 Z2542 49),(R Z7133 u74 74),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3394⟩,⟨⟨(R Z719 u74 74),(R (R Z5063 u14 14) u84 84),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1838,(R (R (R Z6142 u40 40) u74 74) u104 104),Z1838,Z1838⟩,⟨(R Z2750 u118 118),Z7266,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3684⟩,⟨⟨(R Z967 u84 84),(R Z5209 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2027 u104 104),(R (R (R Z6648 u40 40) u104 104) u118 118),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3049 127),(R (R Z7614 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z3978 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4142 u14 14),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1052 86),(R Z5264 u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u106 Z2179 106),(R (R Z6772 u40 40) u104 104),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3096,(R (R Z7670 u40 40) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z225 65),Z4515,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1363,Z5661,Z1363,Z1363⟩,⟨Z2394,Z7012,Z2394,Z2394⟩,Z3264⟩,⟨⟨(R u1 Z424 1),(R Z4772 u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5790,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2622 113),(R Z7162 u74 74),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3508⟩,⟨⟨(R u79 Z751 79),(R Z5128 u14 14),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1894,Z6248,Z1894,Z1894⟩,⟨(R u127 Z2849 127),Z7324,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3760⟩⟩,⟨⟨⟨Z35,(R Z4188 u14 14),Z35,Z35⟩,⟨(R u88 Z1156 88),(R Z5282 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2247,(R (R (R Z6864 u40 40) u104 104) u108 108),Z2247,Z2247⟩,⟨(R u63 Z3127 63),(R (R Z7753 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z4552,(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R u26 Z1396 26),Z5713,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R Z2479 u40 40),Z7035,(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z550 79),Z4849,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1761,Z5857,Z1761,Z1761⟩,⟨Z2668,Z7215,Z2668,Z2668⟩,Z3579⟩,⟨⟨(R u79 Z793 79),(R Z5148 u14 14),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1930,(R (R Z6466 u40 40) u104 104),Z1930,Z1930⟩,⟨(R u113 Z2943 113),(R (R (R Z7381 u40 40) u104 104) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4250 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5312 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2330,Z6914,Z2330,Z2330⟩,⟨(R u30 Z3195 30),(R (R (R Z7798 u40 40) u104 104) u108 108),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u15 Z302 15),Z4636,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u30 Z1455 30),Z5738,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u113 Z2529 113),(R (R (R Z7100 u40 40) u74 74) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3341⟩,⟨⟨(R u79 Z646 79),Z4874,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1815,(R (R Z6003 u40 40) u104 104),Z1815,Z1815⟩,⟨(R Z2698 u84 84),(R (R Z7250 u40 40) u104 104),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3647⟩,⟨⟨Z917,(R Z5178 u14 14),Z917,Z917⟩,⟨(R (R Z1971 u104 104) u118 118),Z6628,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u106 Z3003 106),(R (R Z7571 u40 40) u104 104),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3864⟩⟩,⟨⟨⟨Z153,Z4450,Z153,Z153⟩,⟨(R u30 (R u26 Z1295 26) 30),Z5603,(R u30 (R u26 Z1295 26) 30),(R u30 (R u26 Z1295 26) 30)⟩,⟨Z2378,(R Z6980 u118 118),Z2378,Z2378⟩,⟨(R u63 Z3247 63),(R (R (R Z7828 u40 40) u104 104) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4726,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5759,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),(R (R (R Z7138 u40 40) u74 74) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3412⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R (R Z5069 u14 14) u84 84),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z1847,Z6172,Z1847,Z1847⟩,⟨(R Z2776 u22 22),(R (R Z7272 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3699⟩,⟨⟨Z978,(R Z5220 u84 84),Z978,Z978⟩,⟨Z2095,(R Z6712 u118 118),Z2095,Z2095⟩,⟨(R u127 Z3057 127),(R Z7621 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4152 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1059 86),(R Z5268 u84 84),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R Z6822 u40 40) u104 104),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨Z3106,(R Z7685 u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z233 65),Z4521,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1370,Z5671,Z1370,Z1370⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7018 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z449 65),(R Z4781 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5804,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),(R Z7167 u74 74),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3521⟩,⟨⟨(R u79 Z757 79),(R Z5135 u14 14),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1900,Z6292,Z1900,Z1900⟩,⟨Z2859,Z7331,Z2859,Z2859⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4210 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1162 88),(R Z5290 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R Z6868 u40 40) u104 104),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u127 Z3152 127),(R (R Z7761 u108 108) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z282,Z4572,Z282,Z282⟩,⟨Z1403,Z5717,Z1403,Z1403⟩,⟨(R Z2504 u104 104),(R Z7044 u74 74),(R Z2504 u104 104),(R Z2504 u104 104)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z557 79),Z4854,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1787,Z5866,Z1787,Z1787⟩,⟨Z2673,Z7221,Z2673,Z2673⟩,Z3617⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5154 u14 14),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1934,(R (R Z6544 u40 40) u104 104),Z1934,Z1934⟩,⟨(R u113 Z2953 113),(R (R Z7427 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4328,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 Z1239 26),Z5461,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2342,Z6924,Z2342,Z2342⟩,⟨Z3215,(R (R Z7802 u40 40) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z320 15),Z4688,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1492,Z5745,Z1492,Z1492⟩,⟨(R u113 Z2533 113),(R (R (R Z7111 u40 40) u74 74) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3357⟩,⟨⟨(R u79 Z657 79),Z4898,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1821,Z6052,Z1821,Z1821⟩,⟨(R u49 Z2706 49),(R Z7255 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3656⟩,⟨⟨Z940,(R Z5184 u14 14),Z940,Z940⟩,⟨(R Z1975 u118 118),(R (R (R Z6635 u40 40) u104 104) u108 108),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3018,Z7577,Z3018,Z3018⟩,Z3874⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4470,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u30 (R u26 Z1299 26) 30),Z5616,(R u30 (R u26 Z1299 26) 30),(R u30 (R u26 Z1299 26) 30)⟩,⟨Z2382,Z6995,Z2382,Z2382⟩,⟨(R u127 Z3251 127),(R (R (R Z7832 u40 40) u104 104) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4753 u14 14),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5774,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),(R Z7146 u74 74),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3460⟩,⟨⟨(R u15 Z732 15),(R Z5089 u14 14),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6200,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2806,(R (R (R Z7276 u40 40) u104 104) u118 118),Z2806,Z2806⟩,Z3725⟩,⟨⟨Z985,(R Z5244 u84 84),Z985,Z985⟩,⟨(R Z2105 u42 42),(R Z6729 u118 118),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3068,(R Z7628 u118 118),Z3068,Z3068⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4158 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z5273 u84 84),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2192,(R (R Z6841 u40 40) u104 104),Z2192,Z2192⟩,⟨Z3115,(R (R Z7741 u40 40) u104 104),Z3115,Z3115⟩⟩,⟨⟨Z244,Z4536,Z244,Z244⟩,⟨Z1382,Z5701,Z1382,Z1382⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7025 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3272 63)⟩,⟨⟨(R (R (R Z481 u12 12) u14 14) u42 42),Z4803,(R (R (R Z481 u12 12) u14 14) u42 42),(R (R (R Z481 u12 12) u14 14) u42 42)⟩,⟨Z1735,Z5810,Z1735,Z1735⟩,⟨Z2645,Z7178,Z2645,Z2645⟩,Z3539⟩,⟨⟨(R u15 Z768 15),(R Z5139 u14 14),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1911,Z6412,Z1911,Z1911⟩,⟨(R (R Z2885 u24 24) u40 40),Z7354,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4222 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5303 u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2316,(R (R (R Z6894 u40 40) u74 74) u104 104),Z2316,Z2316⟩,⟨(R u127 Z3163 127),Z7767,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z288,Z4584,Z288,Z288⟩,⟨Z1412,Z5722,Z1412,Z1412⟩,⟨(R u49 Z2511 49),(R Z7055 u74 74),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3321⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4858,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z1796,Z5872,Z1796,Z1796⟩,⟨Z2684,Z7228,Z2684,Z2684⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5159 u14 14),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1944,(R (R Z6574 u40 40) u104 104),Z1944,Z1944⟩,⟨Z2965,(R (R Z7471 u40 40) u104 104),Z2965,Z2965⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4366,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1283 u90 90),Z5470,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2347,(R (R Z6939 u40 40) u104 104),Z2347,Z2347⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R (R Z7818 u40 40) u104 104) u108 108),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z335 79),Z4706,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1496 u94 94),Z5749,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2538 113),(R (R Z7116 u74 74) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3376⟩,⟨⟨Z669,(R (R Z5058 u14 14) u84 84),Z669,Z669⟩,⟨Z1828,(R Z6102 u74 74),Z1828,Z1828⟩,⟨(R u113 Z2739 113),(R Z7260 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3672⟩,⟨⟨Z961,(R Z5189 u14 14),Z961,Z961⟩,⟨(R Z2002 u40 40),(R (R Z6643 u40 40) u104 104),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3031 63),Z7596,(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3881⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4480,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u26 Z1303 26),Z5648,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u106 Z2386 106),(R Z6999 u118 118),(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u88 Z391 88),(R Z4758 u14 14),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1631 u24 24),Z5780,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2576 113),(R Z7151 u74 74),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3491⟩,⟨⟨(R u79 Z743 79),(R Z5094 u14 14),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6216 u108 108),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u63 Z2815 63),(R Z7283 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3735⟩,⟨⟨(R Z996 u24 24),(R Z5248 u84 84),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u106 Z2113 106),(R (R (R Z6741 u40 40) u74 74) u104 104),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3085,Z7649,Z3085,Z3085⟩,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4123 u14 14) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1048 u22 22),(R Z5260 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2167 106),Z6755,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3093,(R (R Z7667 u40 40) u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z201 1),Z4502,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1308 26),Z5658,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u106 Z2391 106),(R Z7007 u118 118),(R u106 Z2391 106),(R u106 Z2391 106)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u1 Z414 1),(R Z4766 u14 14),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5786,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2606 49),(R (R (R (R Z7156 u40 40) u74 74) u104 104) u118 118),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3501⟩,⟨⟨(R u79 Z748 79),(R Z5101 u14 14),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1885,Z6232,Z1885,Z1885⟩,⟨(R u127 Z2841 127),Z7291,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4180 u14 14),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1151 u24 24),(R Z5279 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2238 u108 108),(R Z6854 u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3122 u108 108),(R (R Z7750 u40 40) u104 104),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z270 u22 22),Z4544,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1393,Z5709,Z1393,Z1393⟩,⟨(R Z2476 u40 40),Z7031,(R Z2476 u40 40),(R Z2476 u40 40)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4836,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u106 Z1753 106),Z5837,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2665,(R Z7186 u118 118),Z2665,Z2665⟩,Z3575⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5145 u14 14),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1923,(R Z6444 u118 118),Z1923,Z1923⟩,⟨(R u49 Z2920 49),(R Z7375 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4245 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5309 u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2327,Z6908,Z2327,Z2327⟩,⟨Z3177,(R (R Z7781 u40 40) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u86 Z293 86),Z4610,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5728,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u113 Z2526 113),(R (R (R Z7075 u40 40) u74 74) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3327⟩,⟨⟨Z618,Z4867,Z618,Z618⟩,⟨Z1812,Z5992,Z1812,Z1812⟩,⟨(R Z2695 u84 84),(R Z7236 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3641⟩,⟨⟨(R u26 Z879 26),(R Z5164 u14 14),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1957,(R (R Z6602 u40 40) u104 104),Z1957,Z1957⟩,⟨(R u106 Z2994 106),Z7487,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4434,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1290 26),Z5508,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2362,Z6974,Z2362,Z2362⟩,⟨(R u63 Z3234 63),(R (R (R (R Z7825 u40 40) u104 104) u108 108) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4718,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u30 (R u26 Z1507 26) 30),Z5755,(R u30 (R u26 Z1507 26) 30),(R u30 (R u26 Z1507 26) 30)⟩,⟨(R u49 Z2544 49),(R Z7134 u74 74),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3395⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R (R Z5064 u14 14) u84 84),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R Z1840 u40 40),(R (R (R Z6143 u40 40) u74 74) u104 104),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2764,(R Z7267 u108 108),Z2764,Z2764⟩,Z3686⟩,⟨⟨Z972,(R Z5211 u84 84),Z972,Z972⟩,⟨(R Z2028 u104 104),(R (R Z6650 u40 40) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3050 127),(R (R Z7615 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z3980 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4145 u14 14),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1053 86),(R Z5265 u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6774 u108 108),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3097,(R (R (R Z7671 u40 40) u104 104) u118 118),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z226 65),Z4516,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1364,Z5662,Z1364,Z1364⟩,⟨Z2398,(R Z7014 u118 118),Z2398,Z2398⟩,(R u63 Z3265 63)⟩,⟨⟨(R u1 Z426 1),(R Z4773 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5792,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2623 113),(R (R Z7163 u74 74) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3510⟩,⟨⟨(R u79 Z752 79),(R Z5129 u14 14),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1896,Z6260,Z1896,Z1896⟩,⟨(R u127 Z2850 127),(R (R Z7325 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4194 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1158 88),(R Z5283 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2248,(R (R Z6865 u40 40) u104 104),Z2248,Z2248⟩,⟨(R u63 Z3128 63),(R Z7757 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u86 Z276 86),Z4556,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u26 Z1398 26),Z5714,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z7036 u118 118),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z551 79),Z4850,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1765,Z5860,Z1765,Z1765⟩,⟨Z2670,Z7217,Z2670,Z2670⟩,Z3613⟩,⟨⟨(R u79 Z794 79),(R Z5151 u14 14),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1931,(R (R Z6468 u40 40) u104 104),Z1931,Z1931⟩,⟨(R u113 Z2946 113),(R (R Z7382 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3817⟩⟩,⟨⟨⟨Z88,Z4318,Z88,Z88⟩,⟨Z1235,Z5455,Z1235,Z1235⟩,⟨Z2331,(R Z6915 u118 118),Z2331,Z2331⟩,⟨(R u30 Z3197 30),(R (R Z7799 u40 40) u104 104),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u15 Z305 15),Z4678,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u30 Z1456 30),Z5740,(R u30 Z1456 30),(R u30 Z1456 30)⟩,⟨(R u113 Z2530 113),(R Z7101 u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3352⟩,⟨⟨(R u79 Z647 79),Z4879,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1817,(R (R Z6004 u40 40) u104 104),Z1817,Z1817⟩,⟨(R Z2699 u84 84),(R Z7252 u108 108),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3649⟩,⟨⟨Z922,(R Z5179 u14 14),Z922,Z922⟩,⟨(R Z1972 u104 104),(R (R Z6630 u40 40) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u106 Z3005 106),Z7574,(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3866⟩⟩,⟨⟨⟨Z160,Z4454,Z160,Z160⟩,⟨(R u26 Z1296 26),Z5604,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u106 Z2379 106),Z6992,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3248 127),(R (R Z7829 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4728,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5760,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),(R (R Z7140 u74 74) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3415⟩,⟨⟨(R u15 Z726 15),(R (R Z5070 u14 14) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1848,Z6174,Z1848,Z1848⟩,⟨(R Z2777 u22 22),(R (R (R Z7273 u40 40) u104 104) u108 108),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3701⟩,⟨⟨Z979,(R Z5221 u84 84),Z979,Z979⟩,⟨Z2096,Z6721,Z2096,Z2096⟩,⟨(R u127 Z3061 127),(R Z7623 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4154 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1063,(R Z5269 u84 84),Z1063,Z1063⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),(R Z6824 u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨Z3108,Z7733,Z3108,Z3108⟩⟩,⟨⟨(R u65 Z237 65),Z4524,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1371,Z5674,Z1371,Z1371⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7019 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z450 65),(R Z4782 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1712,Z5805,Z1712,Z1712⟩,⟨(R u113 Z2634 113),(R (R Z7168 u74 74) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3524⟩,⟨⟨Z758,(R Z5136 u14 14),Z758,Z758⟩,⟨Z1901,Z6300,Z1901,Z1901⟩,⟨(R (R Z2882 u24 24) u40 40),Z7333,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4212 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1165 88),(R Z5299 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6869 u108 108),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u127 Z3153 127),Z7763,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u86 Z283 86),Z4574,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u26 Z1405 26),Z5719,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R (R Z7046 u40 40) u74 74) u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3317⟩,⟨⟨(R u76 Z599 76),Z4855,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1788,Z5869,Z1788,Z1788⟩,⟨Z2678,(R Z7222 u108 108),Z2678,Z2678⟩,Z3618⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5155 u14 14),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1941,(R Z6552 u108 108),Z1941,Z1941⟩,⟨(R u113 Z2955 113),(R (R Z7446 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4356,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1273,Z5463,Z1273,Z1273⟩,⟨Z2343,(R (R Z6925 u40 40) u104 104),Z2343,Z2343⟩,⟨(R Z3224 u118 118),(R Z7806 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z328 79),Z4692,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1493,Z5746,Z1493,Z1493⟩,⟨(R u113 Z2534 113),(R (R Z7113 u74 74) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3372⟩,⟨⟨(R u79 Z658 79),Z4899,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1822,(R (R Z6075 u40 40) u104 104),Z1822,Z1822⟩,⟨(R u49 Z2707 49),Z7256,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3661⟩,⟨⟨Z941,(R Z5185 u14 14),Z941,Z941⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R (R Z6636 u40 40) u104 104) u108 108),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u63 Z3023 63),(R (R Z7590 u40 40) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3875⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4472,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u30 (R u26 Z1300 26) 30),Z5617,(R u30 (R u26 Z1300 26) 30),(R u30 (R u26 Z1300 26) 30)⟩,⟨Z2383,(R Z6996 u108 108),Z2383,Z2383⟩,⟨(R u127 Z3252 127),(R (R Z7844 u108 108) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4755 u14 14),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5776,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2570 113),(R (R Z7147 u74 74) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3465⟩,⟨⟨(R u15 Z735 15),(R Z5091 u14 14),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z6206 u40 40) u104 104),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u63 Z2808 63),(R (R Z7277 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3726⟩,⟨⟨Z986,(R Z5245 u84 84),Z986,Z986⟩,⟨(R Z2107 u42 42),(R Z6731 u74 74),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3071,Z7631,Z3071,Z3071⟩,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4168 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5274 u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2214,(R Z6843 u108 108),Z2214,Z2214⟩,⟨(R Z3118 u108 108),Z7742,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z247,Z4538,Z247,Z247⟩,⟨Z1388,Z5703,Z1388,Z1388⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7027 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z524 15),Z4807,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1736 u42 42),Z5811,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2647,Z7179,Z2647,Z2647⟩,Z3540⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5140 u14 14),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1918,Z6416,Z1918,Z1918⟩,⟨(R u88 Z2892 88),(R (R Z7355 u40 40) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4234 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5305 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2317,(R Z6900 u74 74),Z2317,Z2317⟩,⟨(R u127 Z3164 127),(R Z7774 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u86 Z289 86),Z4588,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u76 Z1426 76),Z5723,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2513 49),(R Z7058 u74 74),(R u49 Z2513 49),(R u49 Z2513 49)⟩,Z3323⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4862,(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1797,(R Z5960 u74 74),Z1797,Z1797⟩,⟨Z2685,(R (R Z7231 u40 40) u104 104),Z2685,Z2685⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5160 u14 14),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1945 u40 40),(R (R Z6575 u40 40) u104 104),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u26 Z2969 26),(R (R (R Z7472 u40 40) u104 104) u118 118),(R u26 Z2969 26),(R u26 Z2969 26)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4422,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1285 u90 90),Z5471,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2348,Z6961,Z2348,Z2348⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R (R Z7821 u40 40) u104 104) u118 118),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z340 79),Z4710,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1497 u94 94),Z5750,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2539 113),(R Z7129 u74 74),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3378⟩,⟨⟨Z706,(R (R Z5060 u14 14) u84 84),Z706,Z706⟩,⟨Z1832,(R Z6104 u74 74),Z1832,Z1832⟩,⟨(R u113 Z2743 113),(R Z7263 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3680⟩,⟨⟨(R Z964 u84 84),(R Z5190 u14 14),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2022,(R (R Z6644 u40 40) u104 104),Z2022,Z2022⟩,⟨(R u63 Z3036 63),Z7604,(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3884⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4482,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u26 Z1304 26),Z5652,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u106 Z2387 106),Z7000,(R u106 Z2387 106),(R u106 Z2387 106)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u88 Z393 88),(R Z4759 u14 14),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u88 Z1649 88),Z5781,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2577 113),(R (R (R Z7152 u40 40) u74 74) u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3495⟩,⟨⟨(R u79 Z744 79),(R Z5096 u14 14),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6218,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u63 Z2826 63),(R Z7284 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3739⟩,⟨⟨Z1023,(R Z5249 u84 84),Z1023,Z1023⟩,⟨(R u106 Z2115 106),(R (R Z6743 u74 74) u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3086,(R Z7650 u118 118),Z3086,Z3086⟩,Z4044⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25067 ok25067)
