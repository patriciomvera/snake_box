import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s32262 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342691) (lf 97863514603556) (lf 90117)) (node (lf 22542605918217) (lf 100067101294636) (lf 9002920943954426413126) (lf 22542605918217)) (node (lf 6241738821) (lf 105015708942372) (lf 6241738821) (lf 6241738821)) (node (lf 111225898279995991998988336) (lf 846751503984590856) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 11476787339) (lf 13087752250) (lf 936839989206581286) (lf 11476787339)) (node (lf 12617883818) (lf 119852807864372) (lf 12617883818) (lf 12617883818)) (node (lf 1089988771729391762) (lf 12818677808) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775554745) (lf 828755793682972684) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537312403) (lf 1008885487811231760) (lf 990902974870536240) (lf 10537312403)) (node (lf 93091568025198314593222676) (lf 117653516173384) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 68725987057693) (lf 108858899685446) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034785) (lf 134148204101644) (lf 8658034785) (lf 8658034785))) (node (node (lf 990895282853224596) (lf 774711500521963560) (lf 9002893914660080746552) (lf 990895282853224596)) (node (lf 138551150198940) (lf 12818186252) (lf 138551150198940) (lf 138551150198940)) (node (lf 16443547845) (lf 7231790284410349322248) (lf 16443547845) (lf 16443547845)) (node (lf 3359031) (lf 882786897804951572) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 3309941) (lf 103361341259812) (lf 1597587)) (node (lf 57727649128457) (lf 1080958476085690412) (lf 936859780147445834) (lf 57727649128457)) (node (lf 12249124504285802430476) (lf 122610311200804) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16577880275) (lf 9002920909869565952008) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301985295) (lf 16913031292) (lf 891806191956049962) (lf 5301985295)) (node (lf 26941189365801) (lf 123157516910646) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761367) (lf 1004406083345154104) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 7248150540) (lf 16846119099) (lf 16846119099))) (node (node (lf 12416376969) (lf 756690504137375772) (lf 134148204068912) (lf 12416376969)) (node (lf 9076653869361651925142) (lf 9298276037806919712880) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778331) (lf 1004418179583852624) (lf 778331) (lf 778331)) (node (lf 3293449) (lf 747678908983590932) (lf 3293449) (lf 3293449))) (node (node (lf 1826971) (lf 100066832859176) (lf 101162318364728) (lf 1826971)) (node (lf 1728707) (lf 111057050353676) (lf 1728707) (lf 1728707)) (node (lf 57731273269289) (lf 891787497707962376) (lf 57731273269289) (lf 57731273269289)) (node (lf 3195205) (lf 8117504222524730900500) (lf 3195205) (lf 3195205)))) (node (node (node (lf 107762072748165) (lf 3506557) (lf 111057654333476) (lf 107762072748165)) (node (lf 102815948431499) (lf 11677532206) (lf 990906274479308880) (lf 102815948431499)) (node (lf 6510223433) (lf 1004418176765280294) (lf 6510223433) (lf 6510223433)) (node (lf 112434676557187077582258228) (lf 765693303332175884) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 82209907429036952849055752) (lf 8855193839290336739344) (lf 97863783039024) (lf 82209907429036952849055752)) (node (lf 92487031319405306755432466) (lf 15033172040) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16644833494) (lf 891820484734795844) (lf 16644833494) (lf 16644833494)) (node (lf 1153060609606975708) (lf 103361072824332) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6107389979) (lf 10469408796) (lf 882803390747803698) (lf 6107389979)) (node (lf 33539064487979) (lf 882810539452432392) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101206689) (lf 122610311331932) (lf 15101206689) (lf 15101206689)) (node (lf 3440925) (lf 6789203541226405904404) (lf 3440925) (lf 3440925))) (node (node (lf 303139) (lf 981877083783888936) (lf 990895279094595644) (lf 303139)) (node (lf 117661100425350) (lf 134153237331980) (lf 117661100425350) (lf 117661100425350)) (node (lf 16846250187) (lf 882780298319101960) (lf 16846250187) (lf 16846250187)) (node (lf 3440975) (lf 828753594659684388) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1122313) (lf 13087604776) (lf 801731996492890150) (lf 1122313)) (node (lf 59927477723179) (lf 1008908577555300404) (lf 59927477723179) (lf 59927477723179)) (node (lf 131956429430928) (lf 122606955888682) (lf 131956429430928) (lf 131956429430928)) (node (lf 16712130791) (lf 3221520396) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 1008885487811067920) (lf 103361072824368) (lf 12013723795)) (node (lf 29140480991253) (lf 16912449620) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810525) (lf 107759388057668) (lf 1810525) (lf 1810525)) (node (lf 2105535) (lf 990902974870536204) (lf 2105535) (lf 2105535))) (node (node (lf 85837127537679366701088780) (lf 1080949679992668188) (lf 7231970454783723536440) (lf 85837127537679366701088780)) (node (lf 33539064504365) (lf 74773770788872) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990891) (lf 846751500762972168) (lf 1990891) (lf 1990891)) (node (lf 3506473) (lf 828743702276407316) (lf 3506473) (lf 3506473))) (node (node (lf 88859811120682653817520134) (lf 9298167911833444024360) (lf 8117504248913009967172) (lf 88859811120682653817520134)) (node (lf 12101532530700077006856) (lf 1004413777510744084) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7449731119) (lf 6936804508817045258248) (lf 7449731119) (lf 7449731119)) (node (lf 3359067) (lf 103358119936036) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 882806686598234148) (lf 1106053)) (node (lf 57727649128487) (lf 8264979109117012951084) (lf 936857581392625734) (lf 57727649128487)) (node (lf 6241738765) (lf 107758515421220) (lf 6241738765) (lf 6241738765)) (node (lf 16175186128) (lf 8117450172732132589576) (lf 16175186128) (lf 16175186128))) (node (node (lf 13624500363) (lf 1597524) (lf 828755793683021866) (lf 13624500363)) (node (lf 26941189349415) (lf 123151745450036) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327672045651) (lf 1004403883919212594) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712114361) (lf 93465468026892) (lf 16712114361) (lf 16712114361))) (node (node (lf 5838921751) (lf 1080943082922950672) (lf 945870276460675120) (lf 5838921751)) (node (lf 93696104730989123407855638) (lf 136347495596104) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369885) (lf 1099000917913403462) (lf 8389369885) (lf 8389369885)) (node (lf 17249050849) (lf 828743699055018004) (lf 17249050849) (lf 17249050849))) (node (node (lf 221207) (lf 8855211866882985787432) (lf 7674755362948341383224) (lf 221207)) (node (lf 516151) (lf 122607492284428) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 7748299118475156291592) (lf 7047274567) (lf 7047274567)) (node (lf 3522871) (lf 7674737328758622568468) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 936856480001851428) (lf 1409359877)) (node (lf 101166412513416) (lf 1008900880974118956) (lf 945866979402203210) (lf 101166412513416)) (node (lf 100949364644900102929432590) (lf 14966161444) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16309182643) (lf 936823496532164616) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222795) (lf 6420169578360718196752) (lf 936842188229836842) (lf 11745222795)) (node (lf 62125695688745) (lf 12482838586) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104422856248573974) (lf 1004411580903374904) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329366077) (lf 936846584397053964) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319061) (lf 8855193845887406506012) (lf 828760194950823986) (lf 1319061)) (node (lf 31339772813353) (lf 105012487356424) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827035) (lf 122609506025552) (lf 1827035) (lf 1827035)) (node (lf 3375377) (lf 765693307493105684) (lf 3375377) (lf 3375377))) (node (node (lf 1564815) (lf 8264979106917989695528) (lf 7748515319844572790844) (lf 1564815)) (node (lf 15302435010) (lf 115461539381260) (lf 15302435010) (lf 15302435010)) (node (lf 66527500509225) (lf 74773770305544) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162439) (lf 8117513229723985657876) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617319431) (lf 3408255) (lf 990906273405468708) (lf 2617319431)) (node (lf 8633913991695816810658) (lf 119858445107246) (lf 1098992666073202768) (lf 8633913991695816810658)) (node (lf 6510223377) (lf 122606687453222) (lf 6510223377) (lf 6510223377)) (node (lf 139104933028083) (lf 846758097832804364) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 114358941237384) (lf 774698305979777040) (lf 891813885987192880) (lf 114358941237384)) (node (lf 837769598262853778) (lf 688206) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825608357357895706) (lf 1004413780731969604) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1139548161054572732) (lf 909834881834975244) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14698127515) (lf 100066027552796) (lf 8117459203021131530290) (lf 14698127515)) (node (lf 103916399648939) (lf 891787499385962504) (lf 103916399648939) (lf 103916399648939)) (node (lf 942183) (lf 7248609375) (lf 942183) (lf 942183)) (node (lf 3359007) (lf 7453286327881157722132) (lf 3359007) (lf 3359007))) (node (node (lf 1368227) (lf 92364614516776) (lf 1098981670956892220) (lf 1368227)) (node (lf 57729259987013) (lf 122605478903828) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584194667) (lf 990866690986606600) (lf 7584194667) (lf 7584194667)) (node (lf 3162451) (lf 91266444738596) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9740205152082650513412) (lf 11544059948) (lf 936839987327270950) (lf 9740205152082650513412)) (node (lf 59926672416805) (lf 14362001460) (lf 59926672416805) (lf 59926672416805)) (node (lf 63227757764691) (lf 122607894986800) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880247) (lf 107756703219724) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161436819) (lf 102264245534736) (lf 909834881834975280) (lf 14161436819)) (node (lf 33538930286613) (lf 136353804124246) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332555816989) (lf 1099000917779185732) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056383) (lf 945870276460675084) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736230924) (lf 1116978477548601372) (lf 7748479288848530505784) (lf 85837127663781805736230924)) (node (lf 68723570860077) (lf 1098953083654496264) (lf 68723570860077) (lf 68723570860077)) (node (lf 8929278100447367282850) (lf 936823494652559368) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309867) (lf 7305757411287486660628) (lf 3309867) (lf 3309867))) (node (node (lf 100616656707719) (lf 783720896652492844) (lf 8117513256112264724548) (lf 100616656707719)) (node (lf 5302214667) (lf 1004423673115541524) (lf 5302214667) (lf 5302214667)) (node (lf 16040943791) (lf 7674674271766769500168) (lf 16040943791) (lf 16040943791)) (node (lf 3318163) (lf 115454224236580) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 990893079265738788) (lf 1597573)) (node (lf 31339370061861) (lf 117659287601196) (lf 990900776652734534) (lf 31339370061861)) (node (lf 5436383245) (lf 111063492804644) (lf 5436383245) (lf 5436383245)) (node (lf 1990771) (lf 7674737322161552801800) (lf 1990771) (lf 1990771))) (node (node (lf 24740957921293) (lf 15033983072) (lf 93465736511530) (lf 24740957921293)) (node (lf 96218744414351) (lf 1135026961187029044) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158293) (lf 891817741525762098) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615707) (lf 101158828245004) (lf 8389615707) (lf 8389615707))) (node (node (lf 1761431) (lf 1116971880478834704) (lf 1098992666072973360) (lf 1761431)) (node (lf 135802102669491) (lf 1135043453861691464) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218653) (lf 1004423676739420234) (lf 139103322218653) (lf 139103322218653)) (node (lf 3187075) (lf 909808493555646484) (lf 3187075) (lf 3187075))) (node (node (lf 1319067) (lf 8264925063722461151272) (lf 8117504242315940200504) (lf 1319067)) (node (lf 1564847) (lf 103360468844556) (lf 1564847) (lf 1564847)) (node (lf 16040911015) (lf 9002677715489687502856) (lf 16040911015) (lf 16040911015)) (node (lf 3359035) (lf 891794097328144404) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 1098986069003108388) (lf 2483134469)) (node (lf 101166412513416) (lf 8855446056262632734764) (lf 111057923014730) (lf 101166412513416)) (node (lf 7583965263) (lf 860285396503117862) (lf 7583965263) (lf 7583965263)) (node (lf 66528306159669) (lf 9002956938666584981512) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 26939175837705) (lf 9150287701274697891856) (lf 1098971775352242218) (lf 26939175837705)) (node (lf 62125695672337) (lf 131953878499386) (lf 62125695672337) (lf 62125695672337)) (node (lf 16577650887) (lf 122607895412792) (lf 16577650887) (lf 16577650887)) (node (lf 114852675792886373586534460) (lf 909828284765110284) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12416458889) (lf 94568469331996) (lf 846774593460338738) (lf 12416458889)) (node (lf 11511308765289750364200) (lf 105012487553032) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 12986944728738600452128) (lf 115455701016658) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522833) (lf 846758097833033748) (lf 3522833) (lf 3522833))) (node (node (lf 6509830173) (lf 117659019165736) (lf 891816087292264508) (lf 6509830173)) (node (lf 1630279) (lf 120952655151116) (lf 1630279) (lf 1630279)) (node (lf 108807751456828358694338600) (lf 6789149491433807593480) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375433) (lf 990873289130475540) (lf 3375433) (lf 3375433)))) (node (node (node (lf 10134560903) (lf 89619861979152) (lf 990907372917112868) (lf 10134560903)) (node (lf 1417261) (lf 138550143057966) (lf 1098993765584830546) (lf 1417261)) (node (lf 62127843385361) (lf 122606955397162) (lf 62127843385361) (lf 62127843385361)) (node (lf 138555110105330) (lf 936830091722391564) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1204243) (lf 9150359758868735950864) (lf 101162049536048) (lf 1204243)) (node (lf 8929061901273685835922) (lf 16107044942) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139083) (lf 945863680263340100) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056879) (lf 107759387836428) (lf 1056879) (lf 1056879))) (node (node (lf 14698111115) (lf 10469670940) (lf 909824988243640370) (lf 14698111115)) (node (lf 138001394393259) (lf 1004413776705437704) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925349) (lf 134153237332076) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 801722104780570644) (lf 3195173) (lf 3195173))) (node (node (lf 88253503491431971867082756) (lf 1008898681950863400) (lf 891820485338775620) (lf 88253503491431971867082756)) (node (lf 57729259986953) (lf 122605479002132) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389533805) (lf 6789203534629336137736) (lf 8389533805) (lf 8389533805)) (node (lf 3424597) (lf 828755793682972708) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9731907717) (lf 13087653934) (lf 828753597881057318) (lf 9731907717)) (node (lf 33538124849165) (lf 16643981364) (lf 33538124849165) (lf 33538124849165)) (node (lf 102158438002440724053245970) (lf 108864469516336) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2039929) (lf 120952453365772) (lf 2039929) (lf 2039929))) (node (node (lf 46732801187861) (lf 117657408552976) (lf 107759119401008) (lf 46732801187861)) (node (lf 64325255864341) (lf 138553095848026) (lf 64325255864341) (lf 64325255864341)) (node (lf 8389369947) (lf 1004417079401119814) (lf 8389369947) (lf 8389369947)) (node (lf 1958111) (lf 1098992666072973324) (lf 1958111) (lf 1958111))) (node (node (lf 103914654638229) (lf 9298167905236374257692) (lf 9002857885863061717048) (lf 103914654638229)) (node (lf 68723570810909) (lf 122605478772748) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047258181) (lf 1098953083653816328) (lf 7047258181) (lf 7047258181)) (node (lf 3408175) (lf 846758100785922068) (lf 3408175) (lf 3408175))) (node (node (lf 6715398561535624495238) (lf 94562832252972) (lf 9003002007648207601732) (lf 6715398561535624495238)) (node (lf 128657491845314) (lf 105014500835364) (lf 128657491845314) (lf 128657491845314)) (node (lf 62129856913489) (lf 828737105475076104) (lf 62129856913489) (lf 62129856913489)) (node (lf 3473761) (lf 134148203610148) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 882808885621522468) (lf 1597575)) (node (lf 57728185999397) (lf 136350985551916) (lf 1098987168515031110) (lf 57728185999397)) (node (lf 7315628101) (lf 115461539381284) (lf 7315628101) (lf 7315628101)) (node (lf 16577896691) (lf 9002902895471056437256) (lf 16577896691) (lf 16577896691))) (node (node (lf 80999653353768227677749252) (lf 16644595832) (lf 9002857878166480322602) (lf 80999653353768227677749252)) (node (lf 855780147877691534) (lf 12214452278) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135043605) (lf 105015306682418) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599019) (lf 111055640854540) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429905047) (lf 9150666003643397701648) (lf 120953259130928) (lf 14429905047)) (node (lf 135801968418983) (lf 1135039055815114836) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553297944732) (lf 122609103372362) (lf 138553297944732) (lf 138553297944732)) (node (lf 3293443) (lf 81370840072212) (lf 3293443) (lf 3293443))) (node (node (lf 1826977) (lf 963862685005807656) (lf 9002956965054864048184) (lf 1826977)) (node (lf 680003) (lf 122608700391436) (lf 680003) (lf 680003)) (node (lf 1108016365720617126) (lf 801715503818375176) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522875) (lf 909808495569223700) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630814725) (lf 3391869) (lf 108858631045156) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 9298276000423524368428) (lf 945870277937086544) (lf 90068884478223274941366282)) (node (lf 44535523123217) (lf 1004410480183771174) (lf 44535523123217) (lf 44535523123217)) (node (lf 66528305913909) (lf 74774039298056) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 82209907356971112272592904) (lf 92368640737296) (lf 882803388063301680) (lf 82209907356971112272592904)) (node (lf 11216124826914660876304) (lf 639048) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16711950551) (lf 1004413780195098684) (lf 16711950551) (lf 16711950551)) (node (lf 141304224719069) (lf 101162317971468) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 828750302433935496) (lf 95667980976156) (lf 7453367409167124955186) (lf 828750302433935496)) (node (lf 16711622839) (lf 860280996443275272) (lf 16711622839) (lf 16711622839)) (node (lf 15101305041) (lf 1099000918718709842) (lf 15101305041) (lf 15101305041)) (node (lf 3293461) (lf 990873288056373268) (lf 3293461) (lf 3293461))) (node (node (lf 15100813469) (lf 136350717116456) (lf 936852083834486844) (lf 15100813469)) (node (lf 98531217821735768226848834) (lf 14966128652) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8255266891) (lf 765686710691774472) (lf 8255266891) (lf 8255266891)) (node (lf 3539273) (lf 1098959680724369428) (lf 3539273) (lf 3539273)))) (node (node (node (lf 13355835527) (lf 13087506460) (lf 1098999263142838308) (lf 13355835527)) (node (lf 59926672416811) (lf 1116988373153202222) (lf 59926672416811) (lf 59926672416811)) (node (lf 16107962577) (lf 1004410480452206634) (lf 16107962577) (lf 16107962577)) (node (lf 2023543) (lf 81371108376588) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 9150368766067990708240) (lf 891816085010481200) (lf 10134659219)) (node (lf 64325255864371) (lf 14630469716) (lf 64325255864371) (lf 64325255864371)) (node (lf 8191345281055680184474) (lf 107764958167108) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105595) (lf 108858631045132) (lf 2105595) (lf 2105595))) (node (node (lf 33537050976269) (lf 131951865233436) (lf 990889781536456754) (lf 33537050976269)) (node (lf 9224227824150620029082) (lf 1004418174752014344) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925351) (lf 74769206706184) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 7453313349478921994260) (lf 3326245) (lf 3326245))) (node (node (lf 88255274414894044026257412) (lf 8265105207707556298792) (lf 8117477227315245695044) (lf 88255274414894044026257412)) (node (lf 57729796874249) (lf 882786897200971796) (lf 57729796874249) (lf 57729796874249)) (node (lf 110016824881924623630630956) (lf 7748434226463977652232) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3408215) (lf 93465468026916) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1138699) (lf 12215148598) (lf 891803992664358950) (lf 1138699)) (node (lf 90673421238059478307602444) (lf 117653516124212) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 133605092909203) (lf 122609640030256) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872496543863466164280) (lf 936839987327189004) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10182981059645553156114) (lf 136349106503696) (lf 990900775847247920) (lf 10182981059645553156114)) (node (lf 64324987297813) (lf 136355548954736) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725987057749) (lf 990900776048754758) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067577) (lf 120953527566348) (lf 8658067577) (lf 8658067577))) (node (node (lf 846764701413228692) (lf 6715389554328785485864) (lf 7748515317645549535288) (lf 846764701413228692)) (node (lf 139100906021021) (lf 122606686879756) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693605) (lf 666607514862911496) (lf 7315693605) (lf 7315693605)) (node (lf 3162419) (lf 7453367392674450538516) (lf 3162419) (lf 3162419))) (node (node (lf 8486322024707295297670) (lf 981879282806980652) (lf 7674755370644922777670) (lf 8486322024707295297670)) (node (lf 5436432453) (lf 12818186276) (lf 5436432453) (lf 5436432453)) (node (lf 62129722499121) (lf 7453331357280361742344) (lf 62129722499121) (lf 62129722499121)) (node (lf 3162467) (lf 891810587452260388) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 155653) (lf 3178857) (lf 97863783039012) (lf 155653)) (node (lf 57727112241189) (lf 8264961094718503436332) (lf 7748569368537659473990) (lf 57727112241189)) (node (lf 7315480645) (lf 122607894986788) (lf 7315480645) (lf 7315480645)) (node (lf 111225898279995991730552880) (lf 7305793433487435923464) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 13624270987) (lf 1335368) (lf 9002956955159259398182) (lf 13624270987)) (node (lf 12617883818) (lf 123151745400884) (lf 12617883818) (lf 12617883818)) (node (lf 1089990970752647314) (lf 7248535600) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130745) (lf 846770192460890124) (lf 16712130745) (lf 16712130745))) (node (node (lf 10537312389) (lf 1080943082922901520) (lf 111057654333488) (lf 10537312389)) (node (lf 1499191) (lf 123151745400904) (lf 1499191) (lf 1499191)) (node (lf 8389369941) (lf 122608834936902) (lf 8389369941) (lf 8389369941)) (node (lf 8657969249) (lf 747678904554389524) (lf 8657969249) (lf 8657969249))) (node (node (lf 270363) (lf 7895981175048344272936) (lf 7674737348549831868472) (lf 270363)) (node (lf 1135011022429847708) (lf 14965669900) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16376438980) (lf 7305577260705321746440) (lf 16376438980) (lf 16376438980)) (node (lf 3408183) (lf 882786898073387028) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7158066364012550996100) (lf 3342709) (lf 1098981670956531748) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 1116987273641525292) (lf 936859780415881290) (lf 57728185999369)) (node (lf 44535523139655) (lf 12818645028) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880243) (lf 7748569334452799012872) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956875) (lf 5637734435) (lf 9002902914162754109482) (lf 9731956875)) (node (lf 26941189365777) (lf 131953610063926) (lf 26941189365777) (lf 26941189365777)) (node (lf 65426781003847) (lf 882810542673657912) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298289549712696230074) (lf 134148203610124) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237129) (lf 756690504942682140) (lf 134148204101680) (lf 1237129)) (node (lf 9076653869361651826838) (lf 14965792804) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 990906273606893648) (lf 778327) (lf 778327)) (node (lf 3326217) (lf 747678909252026388) (lf 3326217) (lf 3326217))) (node (node (lf 1237135) (lf 8264961092519480180776) (lf 1098979471933636664) (lf 1237135)) (node (lf 1613893) (lf 122609103093772) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 909801896485879816) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260741) (lf 936830093333495828) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1105927) (lf 3539325) (lf 111057922768932) (lf 1105927)) (node (lf 102816082649227) (lf 11677581358) (lf 9003002014245277368400) (lf 102816082649227)) (node (lf 7583965257) (lf 1004423674323501094) (lf 7583965257) (lf 7583965257)) (node (lf 112434528969722038816768052) (lf 81367081844748) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 114908697059465) (lf 774698304234946576) (lf 1098976173398310960) (lf 114908697059465)) (node (lf 102816619585683) (lf 16107044936) (lf 102816619585683) (lf 102816619585683)) (node (lf 1794139) (lf 1004411581708681284) (lf 1794139) (lf 1794139)) (node (lf 1153060609606975676) (lf 103361341259788) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10537361555) (lf 85766739230748) (lf 9002893911361545863218) (lf 10537361555)) (node (lf 94902964506261946789871642) (lf 882780300131205128) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9445746397716005126304) (lf 1098999263142862940) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3473693) (lf 6936777493816350752788) (lf 3473693) (lf 3473693))) (node (node (lf 319523) (lf 1008898681950765096) (lf 990895279363031100) (lf 319523)) (node (lf 126457193447558) (lf 134148203995148) (lf 126457193447558) (lf 126457193447558)) (node (lf 16846250155) (lf 891787497708060680) (lf 16846250155) (lf 16846250155)) (node (lf 3457359) (lf 846767993437601828) (lf 3457359) (lf 3457359)))) (node (node (node (lf 40134926016521) (lf 92369916166184) (lf 828753594659766310) (lf 40134926016521)) (node (lf 59926403964941) (lf 589876) (lf 59926403964941) (lf 59926403964941)) (node (lf 131956429430928) (lf 105015306240048) (lf 131956429430928) (lf 131956429430928)) (node (lf 16712130775) (lf 97859890610188) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161207443) (lf 1080943082922737680) (lf 103361341259824) (lf 14161207443)) (node (lf 64324987412517) (lf 119861129461846) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332555817045) (lf 122608700719172) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056439) (lf 111057654333452) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280084) (lf 1116978477548503068) (lf 7305757431078695960632) (lf 85837127663781805736280084)) (node (lf 33539064504349) (lf 105012488142856) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925315) (lf 882780298318807048) (lf 1925315) (lf 1925315)) (node (lf 3162411) (lf 828743702544842772) (lf 3162411) (lf 3162411))) (node (node (lf 100617059377319) (lf 9150666016837537234984) (lf 936856481612562500) (lf 100617059377319)) (node (lf 1663051) (lf 945837291984273428) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 7231952413996934955016) (lf 16175194347) (lf 16175194347)) (node (lf 3391835) (lf 107756703318052) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 891813885987192868) (lf 1138821)) (node (lf 31338833174537) (lf 11543314476) (lf 9002947965552190685254) (lf 31338833174537)) (node (lf 7315480589) (lf 122608700391460) (lf 7315480589) (lf 7315480589)) (node (lf 140753663541456) (lf 882780300735184904) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 24740152582155) (lf 14362894422) (lf 846770192460939306) (lf 24740152582155)) (node (lf 91277957943850287122169870) (lf 131948912214068) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132995624981) (lf 1004406082942500914) (lf 51132995624981) (lf 51132995624981)) (node (lf 17249018041) (lf 93465736462348) (lf 17249018041) (lf 17249018041))) (node (node (lf 1237139) (lf 1116971880478785552) (lf 990906273405468720) (lf 1237139)) (node (lf 93696104730989123407757334) (lf 138546787287112) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218715) (lf 936859779543466058) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249018097) (lf 846758097832935444) (lf 17249018097) (lf 17249018097))) (node (node (lf 221199) (lf 9150359772062875484200) (lf 8117477220718175928376) (lf 221199)) (node (lf 516143) (lf 105015708942348) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 8117233999950018412552) (lf 7047274535) (lf 7047274535)) (node (lf 3211577) (lf 7748524305053594992660) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 945863679390810148) (lf 2483101701)) (node (lf 12349415590) (lf 1116987273641623596) (lf 990902975675990090) (lf 12349415590)) (node (lf 1712209) (lf 134148203995172) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 9002947931467330224136) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222791) (lf 85771570872336) (lf 945849387484594218) (lf 11745222791)) (node (lf 62125695688721) (lf 12482936890) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430134471) (lf 1004413779926663224) (lf 14430134471) (lf 14430134471)) (node (lf 114852675792889672658288700) (lf 1098976173398310924) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12416360585) (lf 9150341751067296202780) (lf 828760195219259442) (lf 12416360585)) (node (lf 66524279136309) (lf 74773166129160) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827031) (lf 1098992666073096272) (lf 1827031) (lf 1827031)) (node (lf 3408145) (lf 765693307761541140) (lf 3408145) (lf 3408145))) (node (node (lf 1826959) (lf 11274879016) (lf 882808888037507132) (lf 1826959)) (node (lf 13222035588) (lf 115455096930316) (lf 13222035588) (lf 13222035588)) (node (lf 108807751488355205487820872) (lf 74774038741000) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3211591) (lf 945837292588253204) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764803079) (lf 3473791) (lf 114356189265956) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 123156980039726) (lf 990907373722501202) (lf 8633859947400709554314)) (node (lf 7583965201) (lf 1098983323579875366) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028069) (lf 882786895388639244) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 114359947894926) (lf 7895981161854204739600) (lf 909828284765110320) (lf 114359947894926)) (node (lf 1089973376620322978) (lf 14362001486) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510733439179) (lf 936856487451033668) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609204125884) (lf 936856480001851404) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12550627475) (lf 102265050841116) (lf 891810589734125618) (lf 12550627475)) (node (lf 103916399648923) (lf 1004411577682149384) (lf 103916399648923) (lf 103916399648923)) (node (lf 942187) (lf 14966161512) (lf 942187) (lf 942187)) (node (lf 3440927) (lf 7674647256766074994708) (lf 3440927) (lf 3440927))) (node (node (lf 1400995) (lf 1008898681950814248) (lf 1098981670956924988) (lf 1400995)) (node (lf 40136939708425) (lf 860278798225293332) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389501035) (lf 74773770403848) (lf 8389501035) (lf 8389501035)) (node (lf 3277139) (lf 91266713174052) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9740205152083120300036) (lf 11543273516) (lf 91266444820518) (lf 9740205152083120300036)) (node (lf 33538393350157) (lf 14630469684) (lf 33538393350157) (lf 33538393350157)) (node (lf 47834460741651) (lf 122608163455024) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577781943) (lf 108856349065228) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 9664266256) (lf 936856480001851440) (lf 7748434236364146507923)) (node (lf 64325524332597) (lf 138552827412566) (lf 64325524332597) (lf 64325524332597)) (node (lf 6241869909) (lf 909835989198389318) (lf 6241869909) (lf 6241869909)) (node (lf 2023663) (lf 990906273405468684) (lf 2023663) (lf 2023663))) (node (node (lf 103914386186389) (lf 1134992876326518812) (lf 8117414170323392626744) (lf 103914386186389)) (node (lf 68723570860061) (lf 1099000913752653832) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 990866690986311688) (lf 1876069) (lf 1876069)) (node (lf 3326251) (lf 7453331363877431509012) (lf 3326251) (lf 3326251))) (node (node (lf 127004935774343) (lf 95669054717996) (lf 9002956971651933814852) (lf 127004935774343)) (node (lf 7181393995) (lf 81371108990996) (lf 7181393995) (lf 7181393995)) (node (lf 16040911023) (lf 7748461248061741924360) (lf 16040911023) (lf 16040911023)) (node (lf 3375457) (lf 120952453464100) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 101162049536036) (lf 1138823)) (node (lf 26940786647049) (lf 119858310889516) (lf 990900776921169990) (lf 26940786647049)) (node (lf 7315628113) (lf 111057050353700) (lf 7315628113) (lf 7315628113)) (node (lf 7852679251) (lf 7748524298456525225992) (lf 7852679251) (lf 7852679251))) (node (node (lf 1946296333) (lf 16107462768) (lf 1098971775351783466) (lf 1946296333)) (node (lf 131403384971431) (lf 1080987063388209204) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045637) (lf 1004411580500721714) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615675) (lf 103358119936012) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 1134986279256752144) (lf 990907372917112880) (lf 12282159251)) (node (lf 101717107859607) (lf 981902372551442510) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553499295962) (lf 111057654505546) (lf 138553499295962) (lf 138553499295962)) (node (lf 3195139) (lf 936830091722522644) (lf 3195139) (lf 3195139))) (node (node (lf 1319063) (lf 11274715176) (lf 936849884542795832) (lf 1319063)) (node (lf 565315) (lf 122608163454988) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 747672307484622856) (lf 16577781959) (lf 16577781959)) (node (lf 3391803) (lf 9002902902068126203924) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 909835981346619428) (lf 4630618117)) (node (lf 12349415560) (lf 9150593961442522431532) (lf 1098989367538286666) (lf 12349415560)) (node (lf 5436465169) (lf 1004400584578973734) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867093) (lf 990866691792273416) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44531361882121) (lf 6346436645261274316816) (lf 1098971775352274986) (lf 44531361882121)) (node (lf 62125695639569) (lf 136351925076026) (lf 62125695639569) (lf 62125695639569)) (node (lf 14430036119) (lf 1099000916973879352) (lf 14430036119) (lf 14430036119)) (node (lf 139105067245789) (lf 936849882931986444) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319049) (lf 774704902646890524) (lf 846774593728774194) (lf 1319049)) (node (lf 1405189058262892584) (lf 122604673597448) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 12987084341976450695200) (lf 115461539594322) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178773) (lf 882786895388868628) (lf 3178773) (lf 3178773))) (node (node (lf 6509830161) (lf 119858042454056) (lf 9002902924058358759484) (lf 6509830161)) (node (lf 47834058006599) (lf 122610311200780) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925227) (lf 747672311913824264) (lf 1925227) (lf 1925227)) (node (lf 3424585) (lf 9003001981259928535060) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11208302727) (lf 1008895936393117712) (lf 1098993765584617508) (lf 11208302727)) (node (lf 26941055131685) (lf 95662746697774) (lf 120953527664732) (lf 26941055131685)) (node (lf 62128917192721) (lf 860285396771553322) (lf 62128917192721) (lf 62128917192721)) (node (lf 136355885498596) (lf 945837291111350284) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 3422724115) (lf 95667175669776) (lf 101162317971504) (lf 3422724115)) (node (lf 33538930286643) (lf 16643981390) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510733373595) (lf 1004418178778546244) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007735) (lf 1098986069003108364) (lf 1007735) (lf 1007735))) (node (node (lf 14698373275) (lf 117658213859356) (lf 9002920932959310135346) (lf 14698373275)) (node (lf 102816351084699) (lf 1004417075240370184) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 134148204101727) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 9002812830075578630164) (lf 3227941) (lf 3227941))) (node (node (lf 88255274414894044227608610) (lf 1080956277062533160) (lf 891820485607211076) (lf 88255274414894044227608610)) (node (lf 57729796874309) (lf 1004400583371014164) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930605) (lf 7231925392399170682888) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490133) (lf 846770192460890148) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11342520453) (lf 1335348) (lf 828753598149492774) (lf 11342520453)) (node (lf 59927477723173) (lf 16912449588) (lf 59927477723173) (lf 59927477723173)) (node (lf 102158438020455122562727954) (lf 122608834625584) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528306077753) (lf 6979616780) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46732801122309) (lf 119856431841296) (lf 107759387836464) (lf 46732801122309)) (node (lf 33538661720085) (lf 131956428636256) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241869853) (lf 945864786217418822) (lf 6241869853) (lf 6241869853)) (node (lf 1958079) (lf 990907372917112844) (lf 1958079) (lf 1958079))) (node (node (lf 121506840682645) (lf 9150666010240467468316) (lf 7305793459875714990136) (lf 121506840682645)) (node (lf 68723570745373) (lf 12818087948) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047258149) (lf 666607514057605128) (lf 7047258149) (lf 7047258149)) (node (lf 3506479) (lf 846758101054357524) (lf 3506479) (lf 3506479))) (node (node (lf 8486322024707362447522) (lf 94563234906156) (lf 107759388131396) (lf 8486322024707362447522)) (node (lf 119860392116362) (lf 122606686879780) (lf 119860392116362) (lf 119860392116362)) (node (lf 62129856913457) (lf 9002839845076273135624) (lf 62129856913457) (lf 62129856913457)) (node (lf 3490145) (lf 828760191729549348) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204363) (lf 3506545) (lf 936852081955274788) (lf 1204363)) (node (lf 57727112224777) (lf 138550008840236) (lf 1098987168515063878) (lf 57727112224777)) (node (lf 6241689613) (lf 115455096930340) (lf 6241689613) (lf 6241689613)) (node (lf 16846332147) (lf 7674755336560062316552) (lf 16846332147) (lf 16846332147))) (node (node (lf 1171471) (lf 16912449571) (lf 7674728333653995716650) (lf 1171471)) (node (lf 1071961176664260774) (lf 12214501430) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544308438262509879364) (lf 105015306715186) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980599003) (lf 114354578391052) (lf 16980599003) (lf 16980599003))) (node (node (lf 10134659209) (lf 9298239956233342550032) (lf 120953527566384) (lf 10134659209)) (node (lf 135801968320663) (lf 9298276023513268551766) (lf 135801968320663) (lf 135801968320663)) (node (lf 138553499295900) (lf 1098989367538212938) (lf 138553499295900) (lf 138553499295900)) (node (lf 3350935) (lf 81371108507668) (lf 3350935) (lf 3350935))) (node (node (lf 1269911) (lf 1008898681950601256) (lf 990893080071340088) (lf 1269911)) (node (lf 1614019) (lf 108858027065356) (lf 1614019) (lf 1614019)) (node (lf 62129454243913) (lf 828737101985251336) (lf 62129454243913) (lf 62129454243913)) (node (lf 3350935) (lf 909808495837659156) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 108858899480612) (lf 10000343173)) (node (lf 90068884532266470469812234) (lf 11677368366) (lf 945870278205522000) (lf 90068884532266470469812234)) (node (lf 62128917192783) (lf 1004411579695415334) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727329169461) (lf 1098953083654569992) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 82209907429028706310520840) (lf 756683907067609104) (lf 936846584397054000) (lf 82209907429028706310520840)) (node (lf 1466419) (lf 688200) (lf 1466419) (lf 1466419)) (node (lf 1843415) (lf 1004418178241675324) (lf 1843415) (lf 1843415)) (node (lf 141304224719037) (lf 1098979471933243404) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269787) (lf 783712101901647900) (lf 7674728338052042227762) (lf 1269787)) (node (lf 16711622825) (lf 122604673695752) (lf 16711622825) (lf 16711622825)) (node (lf 17248821469) (lf 120953259155548) (lf 17248821469) (lf 17248821469)) (node (lf 3326229) (lf 81370840170516) (lf 3326229) (lf 3326229))) (node (node (lf 1319057) (lf 138549740404776) (lf 9002947960054632546364) (lf 1319057)) (node (lf 98531217785703672605851654) (lf 12818677772) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181262891) (lf 801715503818473480) (lf 7181262891) (lf 7181262891)) (node (lf 3391821) (lf 765703198936973348) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208417415) (lf 774711505823563816) (lf 7248609316) (lf 11208417415)) (node (lf 33538124898341) (lf 12214255668) (lf 33538124898341) (lf 33538124898341)) (node (lf 15034097808) (lf 891817740988891178) (lf 15034097808) (lf 15034097808)) (node (lf 8121147479) (lf 1098959680723648524) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 9664102416) (lf 936852081955274800) (lf 10403094675)) (node (lf 33538661834789) (lf 15033172052) (lf 33538661834789) (lf 33538661834789)) (node (lf 9224371956933029675162) (lf 107759119622212) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105591) (lf 108858899480588) (lf 2105591) (lf 2105591))) (node (node (lf 51129237020685) (lf 136349911810076) (lf 990889781804892210) (lf 51129237020685)) (node (lf 9224227824150619963546) (lf 990896930509520904) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990887) (lf 765686706262343688) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 7674674278363839266836) (lf 3162407) (lf 3162407))) (node (node (lf 1368103) (lf 9150548923247225389096) (lf 909834883848290372) (lf 1368103)) (node (lf 12101532530700077023300) (lf 1004410478975811604) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1957999) (lf 8117369107938839773192) (lf 1957999) (lf 1957999)) (node (lf 3424599) (lf 93465736462372) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2885787659) (lf 12214362166) (lf 9002902911963730853926) (lf 2885787659)) (node (lf 12617883818) (lf 123151745351732) (lf 12617883818) (lf 12617883818)) (node (lf 133605361344659) (lf 120959097602096) (lf 133605361344659) (lf 133605361344659)) (node (lf 13872528070710259417144) (lf 91266713174028) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10182981059645083369476) (lf 138548129792016) (lf 108858631045168) (lf 10182981059645083369476)) (node (lf 93091568025198314593337380) (lf 138554572243056) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332555767837) (lf 1004423676470984774) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067569) (lf 1098999263142838284) (lf 8658067569) (lf 8658067569))) (node (node (lf 990879889489084564) (lf 94569274638376) (lf 8117450199120411656248) (lf 990879889489084564)) (node (lf 139100905906333) (lf 105014769303564) (lf 139100905906333) (lf 139100905906333)) (node (lf 7852564549) (lf 6567707497755597504520) (lf 7852564549) (lf 7852564549)) (node (lf 3227955) (lf 7674728321559367811092) (lf 3227955) (lf 3227955))) (node (node (lf 1384489) (lf 1008900880973856812) (lf 7748542346939895201862) (lf 1384489)) (node (lf 6241787979) (lf 14965669924) (lf 6241787979) (lf 6241787979)) (node (lf 62129454063665) (lf 7674692286165279014920) (lf 62129454063665) (lf 62129454063665)) (node (lf 3195235) (lf 909824986230177828) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 155655) (lf 3211625) (lf 1098976173398310948) (lf 155655)) (node (lf 31339370061863) (lf 9150404810258172526636) (lf 8117504250012521594950) (lf 31339370061863)) (node (lf 5033730061) (lf 122608163455012) (lf 5033730061) (lf 5033730061)) (node (lf 111225898279994892218925104) (lf 7453367386077380771848) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 11476885643) (lf 1597512) (lf 1098969576328986662) (lf 11476885643)) (node (lf 1540269) (lf 131948912164916) (lf 1540269) (lf 1540269)) (node (lf 8929206034056095482002) (lf 134153237332016) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249018101) (lf 891806189405683724) (lf 17249018101) (lf 17249018101))) (node (node (lf 85771907383428) (lf 1116971880478736400) (lf 111057922768944) (lf 85771907383428)) (node (lf 31339772796967) (lf 131948912164936) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241820701) (lf 1098987173548294214) (lf 6241820701) (lf 6241820701)) (node (lf 17249050873) (lf 81367081975828) (lf 17249050873) (lf 17249050873))) (node (node (lf 270359) (lf 8043555127638289121320) (lf 891813888269008952) (lf 270359)) (node (lf 138551150084252) (lf 105015306240012) (lf 138551150084252) (lf 138551150084252)) (node (lf 1892455) (lf 7453151213295266594824) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 9002893894868871446548) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 3252619) (lf 891820483057057828) (lf 1089541)) (node (lf 89464347826477860678582280) (lf 981879282807193644) (lf 9002947967751213940810) (lf 89464347826477860678582280)) (node (lf 100949364644900102929465414) (lf 12818677796) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846315731) (lf 8117504215927661133832) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956871) (lf 123156241842254) (lf 9002920928561263624234) (lf 9731956871)) (node (lf 62125695688749) (lf 136351656640566) (lf 62125695688749) (lf 62125695688749)) (node (lf 12618104422856248672326) (lf 882806688410271800) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2072701) (lf 828760191729549324) (lf 2072701) (lf 2072701))) (node (node (lf 1515671) (lf 8043537106642709839900) (lf 6936804531906789441586) (lf 1515671)) (node (lf 9076653868811560468630) (lf 122606687084582) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 1004423677142073424) (lf 778319) (lf 778319)) (node (lf 3178765) (lf 765693303735009300) (lf 3178765) (lf 3178765))) (node (node (lf 1564823) (lf 9150404808059149271080) (lf 1098979471933669432) (lf 1564823)) (node (lf 5704851525) (lf 114355585286156) (lf 5704851525) (lf 5704851525)) (node (lf 66528037642281) (lf 936823494652755976) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293509) (lf 936830093601931284) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1006706695) (lf 3359103) (lf 1098989367538040868) (lf 1006706695)) (node (lf 129205167055019) (lf 11677630510) (lf 114356457898064) (lf 129205167055019)) (node (lf 5436416017) (lf 105014501376038) (lf 5436416017) (lf 5436416017)) (node (lf 112434676543674628493180980) (lf 801722100888010764) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 114909770817673) (lf 94567664025616) (lf 846777889042399280) (lf 114909770817673)) (node (lf 133603213631667) (lf 16643981384) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278219) (lf 909834889686761540) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345000124) (lf 1098981670956531724) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10537361547) (lf 85767141883932) (lf 7453376416366379712562) (lf 10537361547)) (node (lf 94905178124558541550665754) (lf 1004410478170505224) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843877) (lf 1099000919389798492) (lf 843877) (lf 843877)) (node (lf 3490077) (lf 7231925398996240449556) (lf 3490077) (lf 3490077))) (node (node (lf 352291) (lf 1080956277062434856) (lf 9003002003250161090620) (lf 352291)) (node (lf 1035945575395639430) (lf 134155384815628) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772246187) (lf 909801896485978120) (lf 15772246187) (lf 15772246187)) (node (lf 3490127) (lf 909818389160312868) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9740061023700435124228) (lf 783720904101576748) (lf 846767993437683750) (lf 9740061023700435124228)) (node (lf 33538393350181) (lf 639028) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728595) (lf 122607492284464) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 101158828146700) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 100065222246416) (lf 1098981670956531760) (lf 12013756563)) (node (lf 64324987412501) (lf 123159664394326) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510321755) (lf 1098986074036666436) (lf 6510321755) (lf 6510321755)) (node (lf 2056431) (lf 111057922768908) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736280076) (lf 981870486714220572) (lf 7453331383668640809016) (lf 85837127663781805736280076)) (node (lf 68723570860085) (lf 74774039224328) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990851) (lf 891787497707765768) (lf 1990851) (lf 1990851)) (node (lf 3195179) (lf 9002839851673342902292) (lf 3195179) (lf 3195179))) (node (node (lf 96218610196615) (lf 9298239969427482083368) (lf 936856481880997956) (lf 96218610196615)) (node (lf 6107553867) (lf 1004418175557320724) (lf 6107553867) (lf 6107553867)) (node (lf 16175194343) (lf 7305739390291907379208) (lf 16175194343) (lf 16175194343)) (node (lf 3490139) (lf 108856349163556) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 909828284765110308) (lf 1204357)) (node (lf 57728185999399) (lf 11543363628) (lf 8117513257211776352326) (lf 57728185999399)) (node (lf 6241787973) (lf 108864469516324) (lf 6241787973) (lf 6241787973)) (node (lf 140753663541456) (lf 882780301003620360) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1140957195) (lf 14631329882) (lf 990885382684278826) (lf 1140957195)) (node (lf 91277957943850287122137102) (lf 138546787287092) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135158341) (lf 882810542271004722) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153058410315284664) (lf 1098971775351734284) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1237127) (lf 981863889644453904) (lf 114356189265968) (lf 1237127)) (node (lf 93696104730988573316399126) (lf 1080987063388209224) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709890977949) (lf 945866978798223434) (lf 123709890977949) (lf 123709890977949)) (node (lf 17248952545) (lf 882786895388770324) (lf 17248952545) (lf 17248952545))) (node (node (lf 188431) (lf 95668786282536) (lf 909828287046959160) (lf 188431)) (node (lf 1564859) (lf 101161445556236) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 666607518621007880) (lf 6912794663) (lf 6912794663)) (node (lf 3277113) (lf 8117459186528457113620) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 107759119400996) (lf 4630585349)) (node (lf 11342758024) (lf 1135001672419541036) (lf 990902975944425546) (lf 11342758024)) (node (lf 5436465225) (lf 134155384815652) (lf 5436465225) (lf 5436465225)) (node (lf 2007157) (lf 8117513223126915891208) (lf 2007157) (lf 2007157))) (node (node (lf 783705509597364358) (lf 702640711539064848) (lf 990885383758381098) (lf 783705509597364358)) (node (lf 26941055115281) (lf 119859250413626) (lf 26941055115281) (lf 26941055115281)) (node (lf 16577650899) (lf 1004418177973239864) (lf 16577650899) (lf 16577650899)) (node (lf 114852675792889672121417788) (lf 846777889042399244) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1220745) (lf 9297915703657241051164) (lf 9002839868166017318962) (lf 1220745)) (node (lf 66524279136297) (lf 122604673400840) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843297) (lf 1099000918584492112) (lf 1843297) (lf 1843297)) (node (lf 3457297) (lf 801722100888240148) (lf 3457297) (lf 3457297))) (node (node (lf 8191210140627507527822) (lf 11274928168) (lf 882808888305942588) (lf 8191210140627507527822)) (node (lf 125357547602052) (lf 122609640030220) (lf 125357547602052) (lf 125357547602052)) (node (lf 108807751488355205487820840) (lf 1098953083654012936) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3260743) (lf 9002956945263654748180) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4765048839) (lf 3539327) (lf 114356457701412) (lf 4765048839)) (node (lf 8633913990596238000266) (lf 131953073193006) (lf 990907373990936658) (lf 8633913990596238000266)) (node (lf 62128917192777) (lf 1099000915765919782) (lf 62128917192777) (lf 62128917192777)) (node (lf 1135043461982863588) (lf 891794094777597964) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 936836693155233928) (lf 8264916043329066860560) (lf 936849882931986480) (lf 936836693155233928)) (node (lf 1089971177395601554) (lf 14630469710) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138003542139091) (lf 936856481008582724) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056891) (lf 990899676335603724) (lf 1056891) (lf 1056891))) (node (node (lf 14698111123) (lf 10469572636) (lf 9002902918560800620594) (lf 14698111123)) (node (lf 138001394393267) (lf 909832137216704520) (lf 138001394393267) (lf 138001394393267)) (node (lf 106994141370981130044981282) (lf 134153237332072) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 8117369114535909539860) (lf 3490079) (lf 3490079))) (node (node (lf 1466531) (lf 1116985074618318888) (lf 7674737355146901635140) (lf 1466531)) (node (lf 57729796874311) (lf 1004393986301149204) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792478765) (lf 74774038839304) (lf 68726792478765) (lf 68726792478765)) (node (lf 3293523) (lf 1098969576328445988) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9731907719) (lf 13087637548) (lf 1098969576328527910) (lf 9731907719)) (node (lf 59927477755949) (lf 15033172020) (lf 59927477755949) (lf 59927477755949)) (node (lf 102158438020456222141603906) (lf 107764957872176) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577650871) (lf 111055640756236) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 9664315408) (lf 945863679390810160) (lf 1220629)) (node (lf 31339638464533) (lf 123159932829786) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725718605909) (lf 909835982755938374) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023647) (lf 114356189265932) (lf 2023647) (lf 2023647))) (node (node (lf 121506572230805) (lf 8265123215508996046876) (lf 846777891995222072) (lf 121506572230805)) (node (lf 33538661785629) (lf 105013292728332) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315726437) (lf 74773770108936) (lf 7315726437) (lf 7315726437)) (node (lf 3457325) (lf 7674692292762348781588) (lf 3457325) (lf 3457325))) (node (node (lf 100617059360903) (lf 837764092583641132) (lf 990899677141106756) (lf 100617059360903)) (node (lf 6107521035) (lf 122605479493652) (lf 6107521035) (lf 6107521035)) (node (lf 1080995317913796782) (lf 8117396129536604045320) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3408225) (lf 6979715108) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 101162317971492) (lf 1204359)) (node (lf 57727649128485) (lf 123156845821996) (lf 9003002008747719229510) (lf 57727649128485)) (node (lf 6241787917) (lf 122609103093796) (lf 6241787917) (lf 6241787917)) (node (lf 7852679219) (lf 891787499989942280) (lf 7852679219) (lf 7852679219))) (node (node (lf 3020038157) (lf 16107724912) (lf 7231925411090868355114) (lf 3020038157)) (node (lf 131403384971407) (lf 1135030259721961524) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995510293) (lf 1004417078058942514) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255135803) (lf 107756703318028) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642899) (lf 9150548910053085855760) (lf 115455969345584) (lf 14429642899)) (node (lf 135802102669479) (lf 1008926169741606996) (lf 135802102669479) (lf 135802102669479)) (node (lf 123160135155868) (lf 122609103339594) (lf 123160135155868) (lf 123160135155868)) (node (lf 3219847) (lf 945837291111481364) (lf 3219847) (lf 3219847))) (node (node (lf 1319055) (lf 92363808997416) (lf 936849884811231288) (lf 1319055)) (node (lf 581699) (lf 107764957872140) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 765686706262540296) (lf 16577781927) (lf 16577781927)) (node (lf 3440955) (lf 7674755343157132083220) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 936857579513495588) (lf 2483200005)) (node (lf 1400875) (lf 9298167914032467279916) (lf 1098989367538319434) (lf 1400875)) (node (lf 53331750412361) (lf 860288695038050342) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727597867061) (lf 990866692060708872) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 44533509398541) (lf 6715371526736136437776) (lf 828760191729549360) (lf 44533509398541)) (node (lf 91882494582086001678942224) (lf 138550948364346) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 118211661586583) (lf 1004410481660166204) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067245757) (lf 990893079265738764) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1515681) (lf 8264916049926136627228) (lf 9002857882564526833714) (lf 1515681)) (node (lf 12416639145) (lf 860278797419986952) (lf 12416639145) (lf 12416639145)) (node (lf 106390194929471084095471648) (lf 115455969452114) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3195157) (lf 936830091722620948) (lf 3195157) (lf 3195157))) (node (node (lf 1319069) (lf 123156577386536) (lf 909830486070214716) (lf 1319069)) (node (lf 56630151028807) (lf 12818645004) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315742795) (lf 747672312182259720) (lf 7315742795) (lf 7315742795)) (node (lf 3457353) (lf 81371109064724) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13355786375) (lf 1080953530431176720) (lf 120953259130916) (lf 13355786375)) (node (lf 33538393350187) (lf 1008901980485648430) (lf 1098999263142969436) (lf 33538393350187)) (node (lf 101553901350691461298454544) (lf 860288695306485802) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 138554908754148) (lf 990873288056143884) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5570207763) (lf 783705504831881232) (lf 1098979471933243440) (lf 5570207763)) (node (lf 31339638579237) (lf 16912449614) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003407855819) (lf 990899676537126980) (lf 138003407855819) (lf 138003407855819)) (node (lf 974959) (lf 936857579513495564) (lf 974959) (lf 974959))) (node (node (lf 8043618171440365453450) (lf 119857237147676) (lf 936846586007912498) (lf 8043618171440365453450)) (node (lf 7010609527555859234970) (lf 945860934235734024) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876163) (lf 134155384815724) (lf 1876163) (lf 1876163)) (node (lf 3260709) (lf 6936804515414115024916) (lf 3260709) (lf 3260709))) (node (node (lf 88255274378863047984037892) (lf 1116985074618368040) (lf 9002902928456405270596) (lf 88255274378863047984037892)) (node (lf 44535120437257) (lf 1004403881905946644) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584194605) (lf 7305712368694143107080) (lf 7584194605) (lf 7584194605)) (node (lf 3539285) (lf 891806189405683748) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11342585993) (lf 1597492) (lf 7674728331454972461094) (lf 11342585993)) (node (lf 59926403915789) (lf 5235081268) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438020456222074355730) (lf 111063492804656) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872528070710259515496) (lf 7248052236) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10182836931262867980292) (lf 123154966773776) (lf 1098986069003108400) (lf 10182836931262867980292)) (node (lf 64325524299813) (lf 136354475212896) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725718605853) (lf 945864779774967878) (lf 68725718605853) (lf 68725718605853)) (node (lf 1827007) (lf 1098993765584617484) (lf 1827007) (lf 1827007))) (node (node (lf 121508719763613) (lf 6420241649148895789096) (lf 7453367412465659838520) (lf 121508719763613)) (node (lf 103916399599773) (lf 6375637004) (lf 103916399599773) (lf 103916399599773)) (node (lf 7852630117) (lf 6124985639985762959368) (lf 7852630117) (lf 7852630117)) (node (lf 3178801) (lf 9002857866071852417044) (lf 3178801) (lf 3178801))) (node (node (lf 8486285992611741450374) (lf 94563637559340) (lf 1098986069003403332) (lf 8486285992611741450374)) (node (lf 128656485138570) (lf 105014769303588) (lf 128656485138570) (lf 128656485138570)) (node (lf 62129722695761) (lf 7231970428395444469768) (lf 62129722695761) (lf 62129722695761)) (node (lf 3514795) (lf 846774590507466788) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335435) (lf 3178869) (lf 990895278289027108) (lf 1335435)) (node (lf 31339370061833) (lf 94563235069996) (lf 7748569370736682729546) (lf 31339370061833)) (node (lf 7315431437) (lf 122609640030244) (lf 7315431437) (lf 7315431437)) (node (lf 16443662547) (lf 909801898499457032) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154255887) (lf 16912769148) (lf 882798992701292586) (lf 3154255887)) (node (lf 1071961176664260750) (lf 117659958689846) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544308438262509879316) (lf 122607492759602) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980598971) (lf 120952453464076) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416376981) (lf 756690502795198492) (lf 1098999263142838320) (lf 12416376981)) (node (lf 7010591510958326464662) (lf 9298167939321234718810) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 1099000918181838922) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 1098959680723779604) (lf 3178761) (lf 3178761))) (node (node (lf 1269903) (lf 1080956277062271016) (lf 990893080339775544) (lf 1269903)) (node (lf 1630403) (lf 122608834625548) (lf 1630403) (lf 1630403)) (node (lf 66527500755017) (lf 846751500763168776) (lf 66527500755017) (lf 66527500755017)) (node (lf 3547567) (lf 9002920916466635718676) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3441021) (lf 1098987168514752548) (lf 13221568645)) (node (lf 102816082665643) (lf 100067235512366) (lf 9002956978249003581520) (lf 102816082665643)) (node (lf 53331750412305) (lf 1004417077253636134) (lf 53331750412305) (lf 53331750412305)) (node (lf 112434676557187077582389332) (lf 1098953083654602760) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 82209907429036952849072140) (lf 8043537100045640073232) (lf 990889780730806320) (lf 82209907429036952849072140)) (node (lf 32439284441139) (lf 14362001480) (lf 32439284441139) (lf 32439284441139)) (node (lf 2040023) (lf 1099000917242314812) (lf 2040023) (lf 2040023)) (node (lf 141304224522429) (lf 936852081955274764) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3959660571) (lf 8855220867485170778140) (lf 8117450195821876772914) (lf 3959660571)) (node (lf 136351858475176) (lf 860285394489851912) (lf 136351858475176) (lf 136351858475176)) (node (lf 141302345474257) (lf 120959097733212) (lf 141302345474257) (lf 141302345474257)) (node (lf 3375389) (lf 81371108605972) (lf 3375389) (lf 3375389))) (node (node (lf 1843361) (lf 92364211814440) (lf 945859282820808764) (lf 1843361)) (node (lf 98531217821732469624815622) (lf 7248535564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943819) (lf 828737101985349640) (lf 16040943819) (lf 16040943819)) (node (lf 3359055) (lf 91262686642212) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355901063) (lf 819747502097350696) (lf 134148204068900) (lf 13355901063)) (node (lf 24741897609229) (lf 100060390408244) (lf 24741897609229) (lf 24741897609229)) (node (lf 16107839632) (lf 105014769811498) (lf 16107839632) (lf 16107839632)) (node (lf 8121147447) (lf 91262015537164) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 79169669464080) (lf 945859281344233520) (lf 12013707411)) (node (lf 33538661834773) (lf 16107044948) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956933029609626) (lf 122608700686404) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105583) (lf 1098987168514752524) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569877) (lf 138548935098396) (lf 1098976173398753330) (lf 51131384569877)) (node (lf 9224227823600260169882) (lf 990866691188293640) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 74770012012552) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 7748461254658811691028) (lf 3211559) (lf 3211559))) (node (node (lf 30239724216359) (lf 8855446054063609479208) (lf 909834884116725828) (lf 30239724216359)) (node (lf 12101424440460528091144) (lf 1004411578487455764) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7584211023) (lf 801715507442368520) (lf 7584211023) (lf 7584211023)) (node (lf 3473751) (lf 97859890708516) (lf 3473751) (lf 3473751)))) (node (node (node (lf 5033271307) (lf 13087719478) (lf 9002920926362240368678) (lf 5033271307)) (node (lf 12617883818) (lf 131948912115764) (lf 12617883818) (lf 12617883818)) (node (lf 1089990970954113218) (lf 122610311200816) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872528070710125199416) (lf 1098969576328445964) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 83418980840616371454885892) (lf 79170072281104) (lf 108858899480624) (lf 83418980840616371454885892)) (node (lf 93091568025198314593337364) (lf 138555109113976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8389402717) (lf 108858631249990) (lf 8389402717) (lf 8389402717)) (node (lf 8658067553) (lf 7248609292) (lf 8658067553) (lf 8658067553))) (node (node (lf 990895282853224602) (lf 774711499716657192) (lf 882806689014251576) (lf 990895282853224602)) (node (lf 103916332482716) (lf 93464864047116) (lf 103916332482716) (lf 103916332482716)) (node (lf 7852564517) (lf 6789068426640514777096) (lf 7852564517) (lf 7852564517)) (node (lf 3277107) (lf 7748515297854340235284) (lf 3277107) (lf 3277107))) (node (node (lf 26940786663461) (lf 1080958476085526572) (lf 909835983359918150) (lf 26940786663461)) (node (lf 7315529803) (lf 105015306240036) (lf 7315529803) (lf 7315529803)) (node (lf 111225898279995991999184976) (lf 8117414143935113560072) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3260771) (lf 936846584397053988) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260777) (lf 846777889042399268) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 102266124582956) (lf 936857581124190278) (lf 26940786663433)) (node (lf 7315628107) (lf 107764957872164) (lf 7315628107) (lf 7315628107)) (node (lf 17181843694) (lf 7674728314962298044424) (lf 17181843694) (lf 17181843694))) (node (node (lf 13624369291) (lf 1597518) (lf 1098969576329019430) (lf 13624369291)) (node (lf 1433647) (lf 119852807913524) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 134155384815664) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303956283577) (lf 936842186350477324) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1237015) (lf 1008885487811280912) (lf 1098989367538040880) (lf 1237015)) (node (lf 30239992635415) (lf 131948912214088) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718556701) (lf 1098987168514957382) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050865) (lf 801722100888141844) (lf 17249050865) (lf 17249050865))) (node (node (lf 270351) (lf 8264916056523206393896) (lf 9002902921859335503928) (lf 270351)) (node (lf 516155) (lf 97862910623756) (lf 516155) (lf 516155)) (node (lf 7986815079) (lf 7674512142180183867400) (lf 7986815079) (lf 7986815079)) (node (lf 3506487) (lf 7453376399873705295892) (lf 3506487) (lf 3506487)))) (node (node (node (lf 872488965) (lf 3375481) (lf 909834881834975268) (lf 872488965)) (node (lf 101716168335497) (lf 1008900880974069804) (lf 8117513259410799607882) (lf 101716168335497)) (node (lf 100949364644900102929465358) (lf 7248535588) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315699) (lf 936823496263729160) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745239183) (lf 131952334995534) (lf 936842187961401386) (lf 11745239183)) (node (lf 26941189333009) (lf 138550679928886) (lf 26941189333009) (lf 26941189333009)) (node (lf 12618104422856248672278) (lf 1004410481391730744) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329366109) (lf 882803388063301644) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10805747849) (lf 8264898035527627112476) (lf 7674674294856513683506) (lf 10805747849)) (node (lf 1515577) (lf 122608834625599) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 114356457824336) (lf 1843423) (lf 1843423)) (node (lf 3293453) (lf 8117333085738890510356) (lf 3293453) (lf 3293453))) (node (node (lf 1826967) (lf 102265856147496) (lf 7305793462074738245692) (lf 1826967)) (node (lf 97926681115941660810297348) (lf 122609505796108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129453998121) (lf 990866690986508296) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342661) (lf 9002947938064399990804) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1543577607) (lf 3383707) (lf 945870276460675108) (lf 1543577607)) (node (lf 6862972516324592599178) (lf 117659421818926) (lf 1098992666073170000) (lf 6862972516324592599178)) (node (lf 7584096337) (lf 105014501408806) (lf 7584096337) (lf 7584096337)) (node (lf 112434676557187076642734132) (lf 828743699054886924) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 87970662170760) (lf 774698305577123856) (lf 882806686598234160) (lf 87970662170760)) (node (lf 133602945163411) (lf 16912449608) (lf 133602945163411) (lf 133602945163411)) (node (lf 104576584825608357357961242) (lf 909834883244310596) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606779068) (lf 891820483057057804) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12550643867) (lf 1008892084880834588) (lf 7674737345251296985138) (lf 12550643867)) (node (lf 94905178124558541550600218) (lf 891817738707189768) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942181) (lf 12818677864) (lf 942181) (lf 942181)) (node (lf 3522845) (lf 7305712375291212873748) (lf 3522845) (lf 3522845))) (node (node (lf 417827) (lf 1134999473396187176) (lf 103361341620284) (lf 417827)) (node (lf 44535120453701) (lf 105013292859412) (lf 44535120453701) (lf 44535120453701)) (node (lf 1126030764498567338) (lf 936823494652854280) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3244369) (lf 936839987327189028) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760605864921497911300) (lf 11543085091) (lf 882796790993518630) (lf 79791760605864921497911300)) (node (lf 26941055082509) (lf 688180) (lf 26941055082509) (lf 26941055082509)) (node (lf 50033618231379) (lf 105015708942384) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880279) (lf 103358119837708) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161240211) (lf 9150404794865009737744) (lf 891820483057057840) (lf 14161240211)) (node (lf 33538930286629) (lf 131955757547606) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725987057755) (lf 1098986069003329604) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056415) (lf 1098989367538040844) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663780156267462668) (lf 1008892084881096732) (lf 7674692312553558081592) (lf 85837127663780156267462668)) (node (lf 33539064438813) (lf 122604674187272) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990819) (lf 909801896485683208) (lf 1990819) (lf 1990819)) (node (lf 3244331) (lf 7231970434992514236436) (lf 3244331) (lf 3244331))) (node (node (lf 127005338443943) (lf 9298275998224501112872) (lf 9002947964452679057476) (lf 127005338443943)) (node (lf 7181295691) (lf 990873288258060308) (lf 7181295691) (lf 7181295691)) (node (lf 16175194287) (lf 7453313342881852227592) (lf 16175194287) (lf 16175194287)) (node (lf 3539291) (lf 114354578391076) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 936849882931986468) (lf 1335429)) (node (lf 57727112241161) (lf 11543412780) (lf 945864780378947654) (lf 57727112241161)) (node (lf 7315529797) (lf 122608834625572) (lf 7315529797) (lf 7315529797)) (node (lf 17181843664) (lf 9002893888271801679880) (lf 17181843664) (lf 17181843664))) (node (node (lf 1946263563) (lf 15033720928) (lf 93465468076074) (lf 1946263563)) (node (lf 91277957943849737030778894) (lf 1008926169741606964) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 46734814781461) (lf 1004410480989077554) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615731) (lf 97859890708492) (lf 8389615731) (lf 8389615731))) (node (node (lf 1499287) (lf 1080943082922999824) (lf 114356457701424) (lf 1499287)) (node (lf 101717107957927) (lf 1117024657037197384) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766813) (lf 990902975072010314) (lf 139103053766813) (lf 139103053766813)) (node (lf 3162371) (lf 891794094777729044) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572614215221262) (lf 783718698971414568) (lf 9002920936257845018680) (lf 86441664369572614215221262)) (node (lf 1564855) (lf 122607894986764) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 666607518889443336) (lf 16040911047) (lf 16040911047)) (node (lf 3326265) (lf 891794097059708948) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1409392645) (lf 3473785) (lf 107759387836452) (lf 1409392645)) (node (lf 101166412513416) (lf 9150548925446248644652) (lf 9003002010946742485066) (lf 101166412513416)) (node (lf 6510223439) (lf 105014500917286) (lf 6510223439) (lf 6510223439)) (node (lf 66528306159701) (lf 945830695518486536) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1187857) (lf 8855139796094808195088) (lf 93465736970282) (lf 1187857)) (node (lf 62125695672361) (lf 123157785346106) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134423) (lf 105015709368376) (lf 14430134423) (lf 14430134423)) (node (lf 114852565098911132447113276) (lf 882806686598234124) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1515669) (lf 774704901304713244) (lf 7674692309255023198258) (lf 1515669)) (node (lf 66524279119913) (lf 1004384089891045384) (lf 66524279119913) (lf 66524279119913)) (node (lf 12987084341976450695248) (lf 1004423677276291154) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3490065) (lf 828743699055116308) (lf 3490065) (lf 3490065))) (node (node (lf 2214830097) (lf 11274977320) (lf 9002893916859104002108) (lf 2214830097)) (node (lf 125357547602052) (lf 120959097602060) (lf 125357547602052) (lf 125357547602052)) (node (lf 108807456308923179341512744) (lf 747672308155727880) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3342663) (lf 990873288862040084) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9597689991) (lf 13087408144) (lf 1098992666072973348) (lf 9597689991)) (node (lf 8633913991695749628042) (lf 136351119769646) (lf 9003002015344788996178) (lf 8633913991695749628042)) (node (lf 53331750363153) (lf 105014769352746) (lf 53331750363153) (lf 53331750363153)) (node (lf 1135043461982863588) (lf 909808493555515404) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 114359947894920) (lf 8855211853688846254096) (lf 990893079265738800) (lf 114359947894920)) (node (lf 1089973376418857106) (lf 15033172046) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510733439131) (lf 1004417079266902084) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056887) (lf 107759119400972) (lf 1056887) (lf 1056887))) (node (node (lf 12550627467) (lf 10469621788) (lf 7748542335944778924082) (lf 12550627467)) (node (lf 103916399583387) (lf 909801897895477256) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892581) (lf 134148204068959) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 801722104512135188) (lf 3178789) (lf 3178789))) (node (node (lf 29140078370853) (lf 963862685006069800) (lf 8117459212916736180292) (lf 29140078370853)) (node (lf 44535120453641) (lf 105013292957716) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129722662957) (lf 1098953083654111240) (lf 62129722662957) (lf 62129722662957)) (node (lf 3342675) (lf 93461709930532) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11342520455) (lf 1080958479508570156) (lf 7231925408891845099558) (lf 11342520455)) (node (lf 59926672416781) (lf 16107044916) (lf 59926672416781) (lf 59926672416781)) (node (lf 102157552558725185994768402) (lf 122608700391472) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9150697582724241866934) (lf 114354578292748) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46732801122323) (lf 9664364560) (lf 990899676335603760) (lf 46732801122323)) (node (lf 64325255864357) (lf 136354072559706) (lf 64325255864357) (lf 64325255864357)) (node (lf 51133398294557) (lf 1004413780866187334) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023615) (lf 114356457701388) (lf 2023615) (lf 2023615))) (node (node (lf 121508719730843) (lf 9298140883638609985564) (lf 846777892263657528) (lf 121508719730843)) (node (lf 68723570810925) (lf 81370235961356) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852597349) (lf 74774038544392) (lf 7852597349) (lf 7852597349)) (node (lf 3359023) (lf 8117414150532183326740) (lf 3359023) (lf 3359023))) (node (node (lf 127005875364007) (lf 11543150636) (lf 990899677409542212) (lf 127005875364007)) (node (lf 58829174300683) (lf 1099000914557960212) (lf 58829174300683) (lf 58829174300683)) (node (lf 1974385) (lf 828737105206640648) (lf 1974385) (lf 1974385)) (node (lf 3440993) (lf 7248150564) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1098979471933243428) (lf 1335431)) (node (lf 31338833158153) (lf 131952938975276) (lf 108858899759174) (lf 31338833158153)) (node (lf 7315529741) (lf 122609505796132) (lf 7315529741) (lf 7315529741)) (node (lf 7718199347) (lf 891787500258377736) (lf 7718199347) (lf 7718199347))) (node (node (lf 3020136461) (lf 16644333688) (lf 846770195682263082) (lf 3020136461)) (node (lf 131403384938639) (lf 12214403126) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672045589) (lf 1004423675128807474) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599027) (lf 108856349163532) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159239) (lf 8855446040869469945872) (lf 1098993765584617520) (lf 12282159239)) (node (lf 100617327796375) (lf 1117024657037197396) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135030266232520860) (lf 111063493083210) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3285391) (lf 990873288056274964) (lf 3285391) (lf 3285391))) (node (node (lf 1564833) (lf 92364614303784) (lf 9002947957855609290808) (lf 1564833)) (node (lf 614467) (lf 107758515421196) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 74770012209160) (lf 15503777959) (lf 15503777959)) (node (lf 3506491) (lf 8117477200926966628372) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630683653) (lf 3375485) (lf 990900775847247908) (lf 4630683653)) (node (lf 32438747504683) (lf 9150666019036560490540) (lf 8117513262709334491216) (lf 32438747504683)) (node (lf 62127843434569) (lf 1004403883113906214) (lf 62127843434569) (lf 62127843434569)) (node (lf 66528306044981) (lf 9003001974662858768392) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 44533509398537) (lf 6862945479326081286160) (lf 846774590507466800) (lf 44533509398537)) (node (lf 11216124826914795094032) (lf 8265123232001670463546) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798001593970114710) (lf 1004411581171810364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067049149) (lf 101162049536012) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1515657) (lf 783712100559470620) (lf 7305793456577180106802) (lf 1515657)) (node (lf 136901614297257) (lf 1004393985495842824) (lf 136901614297257) (lf 136901614297257)) (node (lf 12987084341976450596896) (lf 122609640243282) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3277077) (lf 945837291111579668) (lf 3277077) (lf 3277077))) (node (node (lf 10805813393) (lf 131952670539816) (lf 936852083566051388) (lf 10805813393)) (node (lf 43435608825863) (lf 6980100108) (lf 43435608825863) (lf 43435608825863)) (node (lf 7315742763) (lf 9002758780282980319240) (lf 7315742763) (lf 7315742763)) (node (lf 3490121) (lf 1098959680724336660) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11208351879) (lf 10940022812) (lf 120953527566372) (lf 11208351879)) (node (lf 26941055131661) (lf 1008901980485697582) (lf 134148204101736) (lf 26941055131661)) (node (lf 132506252353681) (lf 882810541734133802) (lf 132506252353681) (lf 132506252353681)) (node (lf 138555110105316) (lf 81370839941132) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 5570453523) (lf 7895990169053459496976) (lf 882808885621522480) (lf 5570453523)) (node (lf 31339638579221) (lf 14362001492) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029675210) (lf 1004423676336767044) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138689183988937637950) (lf 990900775847247884) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1286173) (lf 123155772080156) (lf 9002947954557074407474) (lf 1286173)) (node (lf 9224227824150620029098) (lf 945830694914506760) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876131) (lf 666607512983797768) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 7231952420594004721684) (lf 3309861) (lf 3309861))) (node (node (lf 88255274414891845003001860) (lf 1134999473396285480) (lf 7674755369545411149892) (lf 88255274414891845003001860)) (node (lf 57729259970569) (lf 1004406080929234964) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389500973) (lf 7453286321284087955464) (lf 8389500973) (lf 8389500973)) (node (lf 3359063) (lf 936842186350477348) (lf 3359063) (lf 3359063)))) (node (node (node (lf 756683911430455428) (lf 12214255651) (lf 882796793409601574) (lf 756683911430455428)) (node (lf 59927477723149) (lf 5637734452) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605361377491) (lf 115461539381296) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710259515448) (lf 134148203511820) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10182981046450943836164) (lf 131951059927056) (lf 936857579513495600) (lf 10182981046450943836164)) (node (lf 64325524299797) (lf 138553498501216) (lf 64325524299797) (lf 64325524299797)) (node (lf 6510321749) (lf 1004418178912763974) (lf 6510321749) (lf 6510321749)) (node (lf 9445859000902036996286) (lf 120953259130892) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121508719730837) (lf 774711498374479912) (lf 7674728341350577111096) (lf 121508719730837)) (node (lf 139100906021037) (lf 14965571596) (lf 139100906021037) (lf 139100906021037)) (node (lf 7315693637) (lf 6272559592575707807752) (lf 7315693637) (lf 7315693637)) (node (lf 3244337) (lf 7305793440084505690132) (lf 3244337) (lf 3244337))) (node (node (lf 8486322021408760414342) (lf 963864884029063212) (lf 1098986069003436100) (lf 8486322021408760414342)) (node (lf 1053962173196812426) (lf 122606955348004) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722695729) (lf 7305757404690416893960) (lf 62129722695729) (lf 62129722695729)) (node (lf 3539297) (lf 882803388063301668) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597579) (lf 3277173) (lf 103361072824356) (lf 1597579)) (node (lf 57728186064937) (lf 1008900880974020652) (lf 8117504252211544850506) (lf 57728186064937)) (node (lf 7315628045) (lf 120952655151140) (lf 7315628045) (lf 7315628045)) (node (lf 16443662515) (lf 909801898767892488) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301739535) (lf 16912449603) (lf 7674737340853250474026) (lf 5301739535)) (node (lf 1071961176664227982) (lf 119858981978166) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544308438262509764628) (lf 1099000916571226162) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16846315739) (lf 6979715084) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237141) (lf 92369446043676) (lf 7248609328) (lf 1237141)) (node (lf 9076653869361651925158) (lf 9298276025712291807322) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794719) (lf 945870277333106768) (lf 794719) (lf 794719)) (node (lf 3211529) (lf 747678905225494548) (lf 3211529) (lf 3211529))) (node (node (lf 1564827) (lf 1134999473396023336) (lf 9003002001051137835064) (lf 1564827)) (node (lf 1663171) (lf 111063492804620) (lf 1663171) (lf 1663171)) (node (lf 66527500754985) (lf 882780298319003656) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178821) (lf 7748569341049868779540) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221666949) (lf 3473789) (lf 990902974870536228) (lf 13221666949)) (node (lf 96218878664843) (lf 102266258800686) (lf 990906274210873424) (lf 96218878664843)) (node (lf 62127843434513) (lf 945860936248999974) (lf 62127843434513) (lf 62127843434513)) (node (lf 112434676557187077582389300) (lf 81366276538380) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 82209907429036952849072136) (lf 8264898028930557345808) (lf 97863514603568) (lf 82209907429036952849072136)) (node (lf 92487031301390908245950482) (lf 14630469704) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2040033) (lf 891820491177246788) (lf 2040033) (lf 2040033)) (node (lf 139104664395965) (lf 990895278289027084) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6107144219) (lf 9150368772665060474908) (lf 882803390479368242) (lf 6107144219)) (node (lf 1531963) (lf 860288693024784392) (lf 1531963) (lf 1531963)) (node (lf 17248821457) (lf 120953527591004) (lf 17248821457) (lf 17248821457)) (node (lf 3391773) (lf 1098959680723877908) (lf 3391773) (lf 3391773))) (node (node (lf 15100813457) (lf 92364614467624) (lf 9002956967253887303740) (lf 15100813457)) (node (lf 126458200121538) (lf 14966161420) (lf 126458200121538) (lf 126458200121538)) (node (lf 16040943787) (lf 846751500763267080) (lf 16040943787) (lf 16040943787)) (node (lf 3408207) (lf 801731996492808228) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13356032135) (lf 11275624488) (lf 134148204101668) (lf 13356032135)) (node (lf 59926403964965) (lf 12482723892) (lf 59926403964965) (lf 59926403964965)) (node (lf 131956429430928) (lf 105014769844266) (lf 131956429430928) (lf 131956429430928)) (node (lf 7986667575) (lf 93461307228172) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 79170474770448) (lf 990895278289027120) (lf 14161191059)) (node (lf 64325524299827) (lf 16643981396) (lf 64325524299827) (lf 64325524299827)) (node (lf 9224371956382669815962) (lf 107764958199876) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105567) (lf 936859778536783884) (lf 2105567) (lf 2105567))) (node (node (lf 51131384569869) (lf 85767544700956) (lf 1098976173398786098) (lf 51131384569869)) (node (lf 1548349) (lf 1004423672310235144) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 828737101985054728) (lf 1892515) (lf 1892515)) (node (lf 3326247) (lf 8117396136133673811988) (lf 3326247) (lf 3326247))) (node (node (lf 88859811084653856798556166) (lf 9150593959243499175976) (lf 9002920942854914785348) (lf 88859811084653856798556166)) (node (lf 12101532530700077023240) (lf 909808494965243924) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7584210991) (lf 9002812823478508863496) (lf 7584210991) (lf 7584210991)) (node (lf 3490135) (lf 101158828245028) (lf 3490135) (lf 3490135)))) (node (node (node (lf 5033517067) (lf 12483584058) (lf 936839988938145830) (lf 5033517067)) (node (lf 1417386) (lf 138546787188788) (lf 1417386) (lf 1417386)) (node (lf 981902380672499858) (lf 12818645040) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130805) (lf 93461709930508) (lf 16712130805) (lf 16712130805))) (node (node (lf 10182981059645553156100) (lf 79170474934288) (lf 936859778536783920) (lf 10182981059645553156100)) (node (lf 93091568007182266614972436) (lf 5637783624) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6510321693) (lf 108864469827654) (lf 6510321693) (lf 6510321693)) (node (lf 8658034801) (lf 134148204068876) (lf 8658034801) (lf 8658034801))) (node (node (lf 990895282651873428) (lf 774711500119310376) (lf 882806689282687032) (lf 990895282651873428)) (node (lf 138551150198956) (lf 122606955347980) (lf 138551150198956) (lf 138551150198956)) (node (lf 6778560549) (lf 6936642379230459625480) (lf 6778560549) (lf 6778560549)) (node (lf 3424565) (lf 8117450179329202356244) (lf 3424565) (lf 3424565))) (node (node (lf 31338833174565) (lf 1135001672419278892) (lf 909835983628353606) (lf 31338833174565)) (node (lf 5436432397) (lf 122607492284452) (lf 5436432397) (lf 5436432397)) (node (lf 111225344864161882050265136) (lf 846751503716155400) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3309923) (lf 990889780730806308) (lf 3309923) (lf 3309923)))))))
set_option maxRecDepth 524288 in
private def p32262 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c0fa429d83e207dc2c8829ca6d300dc1d352f181fa4bc41d353678f0e1f7e3fa87de8f0b20b43c253658bce181a9b1c14702f14d8632183a70f4a20829afc0d326714d7639c8820a6b7165434642978dee0a5c0d6535980be165c1e25357815602a401143a787260e9a9aac38f0cca043c19053539e72437c0ac8e9ca6a30ab415788f689030e8424052918722029c94851e9892247a29a7c151014606b23fbc70109f6493c0d887f702c61d1e3ce8746a69b050434a8467098d4d2e0dd8138a6931a741ab45378a3e14da1d7c03d075d4d1e295852709814d162f285e30ad14d0e1c7810f06394d0628f87010a664cfe33a933d8fde20ae416882aa49f147c0d884fb0a653b9e201841d1dcd47c67d991f1091e493a99dc6db0dc61b0299cc393006e03ec97883a6890318a424053378e0e1b0a99acbef1a72123c67453339eea46fc24791aea66343d479f848f222d12060748480a65f1c1c95d93210ad10d661c68358a65b06440cd8138a65716dc03d854d047220043b5c79b0ed54ca60cc81a702714c9e06f8482a64b014c0fb53238a5214ac23e53218b2a164437b531f847a0d5a15fc1c7057d4c760da8138a6370aac527427784da09dc73053198742037c24053178d3a0d6295dc70725754c561d08480a627162402585b100d2202640487218fd21c82988c10f06454c3e2a681e10e3620021adc38d06b54c361c6869d06b54c2e0a3817ca6131714044824c9d1714442314e838df218d43554e7f836e032a14fc391053d09861308e7f1d0609647614e7fa4b2095474542619cfe3a4c1308ea0a4e709ac93953078ae216c2982c29b260717ac2f48568a5ff071403d823aa5fb4bf497f8ecd08063be297fd2fd25fe1004768530187ae15c41d352ff880e4bf67728ee108323b2297dc41508220ffc8ec40b7816e36f40598e90816f02d405b8d5e9b6b36d46e682091c714be6204840523dd01fe0e2807f04751e963f487a4a5ef035401a82f909224a5497ad29301f51ce63f48738a5e71afc32852f18f4e1cee3cd873aa5df106420d8d6e9c634bbc24b848b1c614bbe71684911c6d4bb62ac855b0d454a062cb9280a5d703c40b152e98df61a442e884f10d5a180441c883b10254b9e05380caa5cb147c38184530a694b8e3b1874ea5c3033c39952cfa59e1c1437b52df873a14ac1e2477980fe08e2067c8330ef10326067819501914b7615488d2a5b703a4242430987120c2296cc71f0f414b5e1ce805907890b1e0119287058e0c8296ac149028a0fca3b7c8470edd4b4e3f692d190761cfa967c6990d2e15a2966c5bd0bd907d60e481f4a503072494052cba21e100c87f52c3a446479496191d6a447488c20284031ddd488e911841d1dbd4b260c580bca58f1a6c28786c6a58b04fc26452c38816100c76552c19c0e38a420e8d68a57f4afc8f2841b1ddd4afe20c841f1d9549067759241083a47823f9c7f50fe54af634a814106894aee2f186f6875b00fc1d652b98c5203a416641818c3215a4330865282ff05fc0c88180a56f15cc0eb52b580ce4ace3a8871f906a1c7a305c5e70c154ac617a827303b14abe0258068a55b055c28c52ab83821d3c3cf880303ae0e9c31c85b0a5531a7437b52a78436497a952c5550a9e0f0a951c6a7092e1912950c1c1006209d40ec529f869e06b2407c825101d4a7617a86a98d52191294dc66d02320c8294cc01f00160eb20eac033038a09742bf81d4824f049c08d81aca52f124406a80fca52b15f417c81d8a5271d5439bc8110e6d4a462f3829ea4db1e0442388268f531a6c26d460f8c1e09a41338d6e8c1f35641378daa81b70e7c06d46098c121b7430740db8b8a02241fa40d981b603640d6475ba5221d6a365c39105391b2636486d90d951d7e0e6926c8e371c6c3af47118e221ea2948c83310054a3e1cd928e8ec720cc3b147cb822206b23c7c71b0f1d1c5e38b87ca900b16241dd47158e2a20123bec7170ef91eae38a87aa87570e6c1d5475d906a1d72947c581075d0a661c88298a51b20cc3ad477b87360eb23b3c77b104a1d9a945c7f10e5b20643965289836e05ea943c1170226008a942c10d0216008a941c69b0292136a940c05f03ed195e06e82cc8ca3195c2a98650a4ff49fc5528329137149fe195832f134149f693d8e7f04ea424293dc26904ce094c7454fcf9cc23fbc1318fcea4f3417c7f8826f1ced49de13a82691d4549ce1378257212d49c6938927306c249d650984e3142949ce55784e3155949c65078361155549be2fd85f9234149b606e861f0599462e936917b080a462a936c409083645d2935c14502920fda8c6d26b231a10748ba526b881610148bf5269832a06740be525f83820752896c1c90ab60b140fc5125a25a49a4892512fa4be44bc16982e71ff944be89782d5203549a6934902305aa44d2896d12d05d60b4c1739004a4cb499417582e71fe149a616c82ef1fe9499e44a884f055621c2892d125225b44b416f82f51fe544b680b82db225949967ef82f521a94496803912505c645c2931d2630bf217d48705263a1c617ec8e34b0da4c2241c58684491205241e2208445085a241a930c443088e10c4581525fa24e403c16d9166a4bb015c02d81aca4b7496c92e8027005638fa92ed25b1ae600c46ab525b805200bc01a8d58a4b3098413682731f9d) (ReplayFast.packedGroup 6 0xa6c14c86eb281550360f1829f2817068c1914769800e1da2028c03b00a2008aa04d31f26e9501e01e83aaa5974b2c87554058aa2158432953f584824fd2a01c699049950063f187eca7ff027c05e53fda7820e9a0dcc70903714fee0da8178a7f31c1c30553a58dca4e929fbc111096d4fd61618022868f04f41a353f38286051401153f1847a0a021a3c36b068d4fbe3f187bea7db051c98653eb8db61b8c36353e99d3a3a542008e98a7cf101487953e587ca4f8e2f084268c47188c37b428b8bc20a2a9f0c5b127bf1c543a853dd8c2a1fe29e8c14727a14406880841b081243a2880d0ef080a44029edc69b0a161b1a9ecc7b307bd4f5e3f58530a7ab140437e8534a7a708f436c86dd06b606749d253d1847a4e94372835a868f1a4c1a347cb8a561f2a9e7c1030202008a9e6c7db09514f2e03a80c8a7930a6414f85e904994f1e09e93c582ca4b443f68530a787075c9e0c7590f4d4efe3b78728a77b068c09c53bb8d2a0f942645287a50e0c8a9dcc32702714ede0508428a76b029c9d653b3837a150a972c6a109bd18160d884530562024497286050fe2062c39680bca763146c26e53af8766197c08484a8a75b01d49d5c1bb018d4ea60878320a71b17749c653a78aa60b329d2c23d0d954e462e886fb0a1204fc34883e50d5a4e4426453a38fc21cf29d0c15309b9210e3a388429d0f09d4743539f849e09fa9cec23504fd39fe0538e7ea737014c0fa539984960d72995d32b0a694e5e9648164837306e42888542a72b052426e53918f6e2102302c1b1272117fe30286d10bfd4e4e05386caa7234b949698164a71f029c9bb538d813e109a9c5d0ef08223a729c4c40f1d294e1e0b292d30a694e162ee83b308514e0e09181aca7030ecc1ef537f80a201da9bec13f0d22119c263537b8fe6206a9bcc7bd0e514dde2f386caa69f04dc0644743835e024c0b280c10e5a1d0a9a6c691098d4cbe40f87fea6571ab498fc81f0fd94c4e972928b017d4c461078feca60b1e943a553018ed61d3297cd0d3218e107474852f78ffa1faa028c04f00a206b23fac6910fe94b762468f32a11f3a7c88f8263211d4b160548298a57f179c14d52bb8f220d1295bc0e90c520b3a955c009002a0412951c1c9265d4a762bd92aa852f0e4414b5295838a4caa163c38f058d0a760e4829ca4830e3c988484d87224c12425c3d1262514ce3808532909315d495148478afa4a72422d2bf248120ee294934e907314849a6483588164be2419c02d260120b634c92ba84ef09cc13b482587224c7a40cc2b325b920160e092f68ef316ec3bc47f58a424b123f4c39510091f9601a92948f3b070495b41d183820742145c38b051508ee0e2823a8473071411c45358a3e14d21dcc39507710ef61ca83bc86170e2418541e1838607820efc1c303bd0a361c5828c861b0e24186428f87160a3a0ebc1c103ad074e0e081d283b307040ec42c1838e0b02238c39908e10eee1ca83ba88db0e642364475873211d2237c39908dd132629084c8884f149421347998f3a1e623c4c79d0f111cc63ce8730831f1fd40c747d38fea1f4a3a2c7f50e891f163fa87c48f6f1fd43f2472f8fea1cba3cdc7f50f6d1d663cd87588e471e6c39140078fd2001a393c7e90e4d1f363f487cc902f206440b47c390321f0a3dac8190f691db640c876c8fa320b43e8477f905a1dfa3edc82d0fb51ece41687b2903f20ec41c47e390761f8a3ddc83b0f751e4e41d87928ffb211c3fe4719908e1c623f0c8470fc11f5e42387d68f7b211c3de4791908e1e423c0c8470f012046408881e8f1b20443c647c7904a1f1a3bbc8250eed1e2e41a878a8ff320cc3fc470f90661c3a3e4c8330f911b5e42586d69003213436b47ff90921b5a3fec8450dad15363fe854c8ff71fec2a647f98ff215323a6c8010a991d2e3ff854c831f1d340c747498e96063a38cc749031d001e38c80068e271c4c003470f8e1e001a39fc1b10a3e14d43f6883b0e7e04f40b188390d261aac3f588470f220b941a252b1838215d49584343870e0d0a1a2c38706890d1e1c38346898f148426344a58a461292253c523094d12a629184a8884b149421244298a4a10a2239c39908e54dd628f85328a5f147c29745318a3e14c29a4c38d26910ebe1cd83ae8f5314a43d4532583924c9298bc38d262d4c9e1d09326a5cb06cc972407f8b7601fa96ac39f25a94b6e31492daa54315e4950537380aa4a9295ec38725790eb61cd83aca507143c9415371807e0eaa14dc3910535091e0e582468497072c12542498396092226bc52909ad0ea61cd83a887e70e7c1f943f1873e0fc232bc1cd0cad0c7e1c7831e86470e3c1914325871e0c9223ec3a108f90d761c6835c86af0e341ab4355871a0d520fbc1c903ed07ce0e481f283f307240fc424d83960932164c1cd05910b360e682cc890b0e84242447f874211fa0f8c1c903e112de29584b6863b0e3c18e4321871e0c82168c1cd05a10b2e0e682ca859f0734167424f8396093a1e2c39d07890f0e1ce83c2877f0e741df43c1873a0f021fac39f07e90fde1cf83f689070e8424144df8a52137a26dc52909b5136629484d889bb14a426e526b873e49aa2a1c5270a854d661ce9358a6ab0ce49aa532387424c8a984c1cb26114ae60e692b8a5370e3c94d536f807e4a3a9b6c0cd26d7)) (q (ReplayFast.packedGroup 6 0x2d1c3268ce51682337ca44822700a607ec6368ca303f209a42fb82d50a9e156c0e987510e2a2d542d64b5b806a2c0a326d4a3071e0e4401c864d16c6354467f9489044e014c0fd8caf03f20b542a7855b0f3a1d4438a930716ab19c4329464d80722d1ca518403169a531432685b30b6e52ec59c9489044e313c62a85f705aa316c1e481fb295e0762326c403169a532c30886170c992d3601c8b4729462d3467594c129120f240fd94be8c9b0e3c1c8864d03f607c40f99489002615645aa83f7099610645ad464d8c9a1074594464d80722d1ca51838f0722014c0fc854f0ab252ec92f87530ea2203c38a864d0bee533620e8b808c9b16bc2d685d9079219c4352864d1a09532e201803907262d1c0e3838d0e9a1d64a6581fb0f3a497c16a825104be53049848c55044e2ce2a65c38f072207c40f99489002615641fa8b4c968f528c1c783910b0a16240fc8053168d5306374838d0de60e3c1c88251297615642e381f90026091aa5dc38d07220944134825f0492313a0eac1d5043652da0ead4a303aa32fc6068cff18e331c42018cea98e30f5c01c94a3298a316c12f925f0eae1d443908715297617dc63854bb871e0e442d7858503f2010c03441d583aa52de6038c25083a2dca665c02d07a2012ca5b47e9805a53220eac58907a2012c01581d519be52ec3a787570ea21c4439087150fd2019c2d780af0bde10fc22e8ccaa977497c13a8b9496f700ac1e8804b2975075601583d12982075420e94c924be097c5bd54c987a2529e02594a683ab00ac1e8804b18be529c0ea8bbaa98f00ac1e8804b0e3a01a2a60c5892982531468b8405177553161c6839129871714044824ea983107420194c101122e7aa60c38d0722093c12385c504a252fe92f875118ea1c54a5ec5f70b5d52ee3d3872300d152e6a53925ea96f1c840344907920e11c2a5ac02b05c61e72a58c589072a52c2a59c99907520e441c7854f03f200241d554b18ff216ec2db83f51a2d52be9ef85aea95b00343bd54ab8ab20fd2a54c55b05a14f862b993e10f39529e9598068a94b091c6294c458492314a581c0d305c23112483c7cd0ead2406003875691fb23f44838b0308662402a51c38f072252862cb805f03f1527e01a82ed188952761c7839107e20fcca4dc559002607e2a4cc4ab07890ee62c483b8a92f12aca47c0550789522e2c083a8a77317dc2ec4c31a5ea076231fc755102218fa3b3c5390a2908ee1c6838f01d218a416840018002000c11d8767058130be47c82a3149d2fc607d935d0c8506960d2819727712f2e30f82ca93332fc44cc8c31185e0b845e582d5291d311ea4581d6988b03ec949879c985f30bc62286f30dc2311c30385f714dd524e1e8858900960ef2a48c03529194c1e1e48589260d312e2559318987f16041d74999933207ec1c6838f05960b2495c941b0c3e034461f8bcb1896124417c80350afa523697a81d6a917190ca2ec8110ea926665f8948b071e266452d53678e7203ea61ad48d06792cd630a8642933330d41938bf1292619c4a48812f026e12f45e58c45166a00d42b9821b1096266432f810928ba4d9c25454958c3a4c9a61ad491186a2fc462282191325524ea48838f14e20cf461a832d1325523637086ef025e1a32a45d48b18620e3ca465491a91630c41c78bf1291b0b541718c35291a312aa47c12f18695236344833ca9170e341c782cb2836187c5e58c4b05f22fc2a44c38f0722521e02981f0a90b0e1c34987fca907298c1b28aa8a7834f0492f44798ab60f0c23c54818396072414d447988f212daa3fc70b0c0d188e3138622a8fb1a4c356547b9eb6465c17c900ea8f314e422d5477812606bc0b254758cb619d2a39c70f0e6603ea9f1c0a127c551c636d86eb0c0d51be3f987b70a6a060c26454218366027ca1085368da3027c3ee87d70f861fac21486d128bd51b601582170afa0bbca35c0692566075aa34c1530d42136aa0cc6fd2831519e05180a5004551960a2814328c701c40368022a61b0ddc9865461836610f49ff545f8366113c29b545d8cbe042418547958f0a1e52a2dc7590e99516687d83cb21e1515e10b8feca8ab4c7c3585453a8a65154809821321a15156110821b1fbd514e6de8def042a366aa28c65d0615513ea27827504de3fb2a27ce9f04d239caa26d44d1d2209a4732544d84ea09bc7ef544b9d72099c80a5449a0b6447c1338efc93cf168c4f35447823212daa22c65b0ced510e0a18178a3b34bf441a91d9083a48b2073c0e701c606b2a20c5d50ba228e2a1fc4fd09fe13944b7543d84de415aa1dc17d261605141265439871a051c0d65437828e0d6a845cfe11d260974845541582125052a1ac24b0102032a9f6c37927d923f62178449088223f298bc147262d50ce30f8652a86304fc27792eaa72f06bc3978745272d1e1e04981af08924f5494580bc831f042432f818f0f0e0c22a17c0ab03da0a7aa11d423029a0b22a16c04903c150ae14c81a30649508e95c9423059550a62e1824ca84f11742a154258d221ab2a11c62709b55086213941f8f861fc2a0ec2bd2579506e06e82c8a8334dd4a0bd31f0d55296604f809d14b14cae37e932a89b30e841cf84d8a82b197c18454138c7603c47d953cda79a1f02a08c14d0359503636d86dd2819503e3a287968e7f140439f540b83c6) (ReplayFast.packedGroup 6 0x1544005808d208938862058e20a08b102c1fa8e20811b154c2a8856b0a9e002c046846f88160fd4822408d81aa0094006800b0012070413a821b24be527c3a787570f921c8497a82e105e60234024804b20f60f14250846f09860fdc205907ca0f7461c8a68f2920f541f68c7915320fa3ca618782cc811b1f249468025001a002c00483990e1e01ec03e8f29059a0b3c181808d07a242141e284a108e211bc2a484c303c20fdc83e830f231d421685183492365023604680669e53002c1fa91528ed3174458343ed8aa615ac012800d07323ca406a83ed24ae417477f8e3b04ea1da4317c1c1004a003417082f305da511c8ae91c923460c3c16790850692080402490b10c5e497a3b4c0d5004a51aa1f6c0d50aa2153c012800d001600241f6905b1c723bf417c94a30c260354012800b001211c423984a109860f141fb92172462012c03e947287db184c06a85530aa2153c3b48e731ada0be4a529473295211cc26183f707da3b8aa54c2f92945529606a804b1db20f1425094a308e151ce17c81c101aa0e64a39476981aa0e64a4d8da9294a0b9417b82f12002407c80982cd059e0c3c19f83491f923f640e180490b6e098c03d876925fd5296a4d861301aa102c82083f7098611cca51cc8d0f9d526e13a88049e533ed47db8f191b1a395c3098f2125421d5440886450c86528c353867109423ebc2608539082e3e8a790c27505c60bd4177949b1e9e3dc47b082cf061e0cfc1a48f211e5208042db925f25c64bfaa51c61325421d3c3aa87c9102211b432284c30d4a1a9c20b8faf1f46527629c8512a9370b8c1668f4ea8d74bd4950544785c20b348ae535f810e02241ad53198cda511a983c5510a9e0f0c982c01307e94b6601c81d8819f035c16d82c1019e076294ec0cf03ad35463ae87509a9b132c9934d338afa18540eb82bf019f033c3a74cff8d124bca679c0d70c2e11ca675c4031775339615581de81eb1d5c39c80f499b31a243294ccb8d121942646c73b01f52dce9b3882096db2db45b94bc182ae4a5a5d4d28d03bd2db615d8b6d0afe15f46724b6d97822e546388b6d04762ea401c8c8d03a607f45c04cbf8c220b2a646c2f9191a075a651c38d071e2f2a648c01b0591323624880d525e91aa624886130d5131c61c6838f28352f061c6838f17962f0262dc5610595315613a925e988b0f642c4804b0b5e019c21f83ba986b0f449574c2580ce20242d74c238bf616ba000c341000130661518a4c982316242d74c0d8c3a4c52603c0d501f52ff695792d9074d2fd617781d68b7700b41d392d900cd01fe2dd930100fd26661c6838f07220924a4d824683a752cc0e989990ae615c4603499999b215fc61141d3a966074c4cc4bc78bde16ba5bdc4cb08f92d5624c935e969b00e45fa81d69203012c4804b478d1a2d063398a70961f00d410b946a9203086ca35462f80f624020eac61d2631074e0ea81d31a9a18bc5878c2305c63262587cd4d0c5a528c1c78b41181a30945fe83c90c2a0b641728b0f18022f1c5988b4703f630d25a0cd4d29460e3c1c882e30072324464d83c9294a07c40fd94af24be09a4631462f980e0b8c64641d383aa528c3178cbf19b2301c66f858903a62d041e8821b005635440eb41d3a94632fc2c49489044e07ec6368ca304d217dc33981d30f4b4f7c2d6462f83aa528c3d2861516aa18bc6068cff169a086c6384b4da94633fc20194cb169a16dca628c5a8c5f2d543178c2500722dec5b19489044e07ec65781d70ce62fd63a88715260d2dee01c83c90b1218540e383930096086ca638b7b0e221fe41d383bb092612341f38d3d1a66345c265949c8c5f2d541e48615071e0e443178b0f16622d1c0fd81f103e6004c2ac840307ea30425a3c589038e0e4c2018c11298a2fd42db8ccb0e952c3e31686f30dc21bbca4482270c0e2fe4600868d0bee19cc587462f8c2a0e341c783910c5e07ec10d81f103e65224a6580130ab216dc1278b388f4b07545aa8393294630646068c9119fe070401c823b188a33cc0fd8613091a075c3a787570eaa1e9440888330c8a2d1c2e5c5cb0ff130661e48c55047631140fd8c19184a34cc01c848d189f4ff40eb4c19988a07ec11d83c90b120e4c1c6838f072218bc60c8613091a313c0fc85590ab60b4400d80dd049e2f1c5fa8037038a16dc98283a6989f0e4c1c6838f0722004c00a805305a22cc42b08833049e1e7c5fa81c5296131161c6838f072207c40f98015295118be01c81c1079216241c981d7253a1d5c3a887a50e2a0e9c98385af0c5e17243fc41d583aa313c6758c44a96f1fa40eb4d518ea21c542d785f718d93156a51838f072232346488bfd193600e4a5281f103f652bc3ce4c45a9460e341c7839118aa33946a68bfd193600e46a88559294a07c40fd94af24be094412f8c44a95f07ec2c487510e2a16bc2fb8c62a94b35442ac8039071a0e440098053049e2cf4629821b0fd2097c92f4d5180720e341c7839103e607e40fd801300a62cf43f4925f04a2097ca524d4d871a0e3c1c88d4785960b242ad8d05802a07e262ac38d071e3152672c38d071e3392675c38d071e33ac672cce517963232675d4a3071a0e3c1e48c5599222f2c6824c4f871a0e3c6a68bcb193107560ea8bb599b22d566a3841d1769193629c846283ab0e3c1c881d5296e))) (q (q (ReplayFast.packedGroup 6 0x3ed47db8f191b1a395c79092a10eae1c8439982131e751cce72b840b1f324c1c7c7804b00ca02c479d47138096019206bc0d71b1e355c2a8840b07ea361223ac13507db04940d640d78aa615442b5854f07da035c3b587670aa215ac2a78713043609d492f87570e420fd423a84171f2911d62448f970b960f0c7c34005898611d400280648d53052426f45cb87a2012c03385c9815e51e206bc39900fa102c7dc8f1b0c2607042e4874f0f921aa42e58f5101ae1c3c0258f91078a12841f584748b973ee478d85c90ea21c543a7928d0436172c73183030599172e7dc821b0e6635442e547339e4619cc3e646a98b921d3c0e0861307321fe42c485cb87863e422e4c21b0e6652d47a843ed8a9e396471f8e5b0436172c1e194c91c99023e0028068811b154c2a8856b0a9e0094006800b00120e641f6808d011e172472c8e3f1cb6070430985cb0e9e1d543e48811108e39241fa8e4f0b6a1fe42c48e4d078a1284410846d1c8a130c2628e550e6a0ff429c8e508b97086c2a9856b256252d492f8e491c8a097c2e58e408b93154c2a8856b0a9e0e642e48fb91e36184c0e0821b0d523e441e8804b10921c743a78067012a497a424c5890e221fe41dd83e70ed70fd47cd46a98436184c1e284a110423d44399876b0e9e3e6c3e486a907ed208610d861301ae241ca5a476b8436070430983990e661d3c3aa87c9102211b41ff83eb0812130c7d287f91f62162c791876b05de1f36166830f1ec51dae32286a529391cce92f827104ba3dcc79585cb86920b3a2e4c5530aa215ac2a785cb0e661724205876787ea3e722e4c21b04ea497c3a887150e9e07041cc861307ea102c2e48613043609d492f87551022211c3a787c9082e3dac7c38f95078a128423684c3083e3e5c29c87358a2614541bc82ce8b9715442b585cb0e9e1ccc10d8c548e67102c389c3f51e21172e2a8854f07321f242e58f1d1e0e184c0e380d719e611c426184a107ee0f147888f0f00fa012c38745cb8f9215442e58f5319e6102c26183f71f39172e13a856b0436497c3a88715038215441cc86130b960b8c3898f470b9316241e887f90b9216ba389d30708163d222e5c61304ea086c92f875510221f2420b86450c861a9435386710b963d2c7a685390982144c25086a9898611b22e5c7c901ae33cc238840b098612841fb8f971f2a14e4260408f8aa615441cc8d8f1ae636446ab8613011e4a843a787550ec61f2440888471afe172c6bd8cf309860fdc2058d848b970b3c19f8349206e35da047c1c10aa615ac17182f505de35ec6bf8d7d059a0b3c187833f069235d46bb858b0b6e4c0481b408d8aa615442b5854f004a0034005800901aa0234309808f0b9636ac6ac86a91b3a1c4c3e787c90e761dac40e873305ca3664167833f069240dc6ca47339b56184c94b86451092055c3528da70a3614e420b8da48e2711cc26183f70b9b102c6d145cb8c2603541cc81c105f2172c6b785cd08e211cc25084c3078a0fdc6b28d670b1216d4262854d1ad6204439b8645252e1a9495645cd85f207043e787170f921d6440e879d0fca1914321859f0b9a15322e5c2f90382172c3e7873b0eb24a5c04b87e48b97526c17c81c10c2603541cc847108e6128426183c507ee385c70f8589098a38d41ff83eb1c52153429c873717821452047c0d50aa615ac2a7871316e6323430980d50aa215ac2a783991cba105c39981c705ca172c39c87cd252e055c0ad87670096023c00347338aa2102c1fa8ffa877716241e8804b0775172e4108e5d0c260e6432286430ce2301c39987c90e6a167c2d488a30b95397630980d520060b9472e8e7d104240ca73ec0d526cd39761108fee96e715ac2a78e5d16e607ec111820f1cfa405483d8fca9cfb15449d3820f044639f2354c2f70d5205644108739252d39f620583f5201a0c3c7e24b738a9e15ac72e861301aa154c2a8839916e60bdc17882cd059e3eec3d787cf101611c423984a109860f141fb8e7d0b120f4402583bb0b5e228c1f2874d0b92410a73ece7d20753eee19f83030ed61c6c7318fbb061e4054803903706923f427ddc33f1f9640dc7e183491f7540de2db826325fd1d9e23884730942130c1e290350ece40da5b9c0d516e6153c2b58e5d0c2603542a890338c8619c4a5187358c26035423884730942130c1e283f7098203ec39a871f206630d481d50339092105c81983d1206a14e481b5033a55e39f620590329cbb0354646c2f91cf91c4e30980d507321c4c72e8c8d1cfb086ca464c8d8732184c72e8c8d1cf941ee18781f69cfb184c06a87cf08e212841e28e6b07a229da646c3990c26397406a8c8c9cc7162ca164e5d85f20bdc17882cd059e39d47338e6506060c3c1a48e5d1cbe070c2c5820f009216dc98747138e260b9417c8e628e271c4c110821b1cc11c4e30980d501f61ccc39a87370f921c7c3aa84710f3a12841e28c351cd502362a9856b004a00340468e771ae2086c3898b031d5535462c483d10b611c4e06a8e770436527c75d8f01291a086c17982cd059e3b14181830f069239f4746858b0092097c0f08d5124bd023606a85530ad600940068399011a417c71e81c10436527c8d2907b22be41f417982cd059e472c181830f0692421c859858b009201ec0f0875d0e2541f6a46905ea0f7086c0128b02811b) (ReplayFast.packedGroup 6 0x16742d08c4699e351740eb4cdd9876333e113805320f530ce64993591865010e0218c4f195131062958c4126b233da654c58b0b12314604c8b9c989f03b499440438086395c2c48f9519ee04b45e68c4f18a203542a280fb0e6e1d543d18c6125620e9c2d08c9d83ae2a02630c6df0dda30fc83e4c4f8b12162c2478491256230fc94e404380862f346278c51806a2a02627c043179a069c37683210b12162c2c286df26523e5461d8c93264a07ec5408b03268e1a346bd8c3f19ee123c9584043834e1bb4190858b0b12308c2a28585150208640968b370056075c3ab8721169630ec02183d9186d010e0348043046607da5a5c52b077d2cde2958b4b26b22cda61bd0a319e1308e2958ca926b230da5cec52b17392fb6113932497d34a3438e4be18072313a59dc12f0e492a062959224901f085410d8b3a901b203416a82e71915203665082db19110fae18782ca87cf14a41f583e715011c9e2b9821518451c965b8809997c2203c04c8e77083a2f6a2ecc41d181502665dc880f17c239dc3938d750ada3c842938529083a31649588cd3038a01ec13185b70732314420b8725101a333c09685130a2a2d143528157004e176491780988e4f39dc3934b198c722c625e8c0271095203e03c8c288b67184c321407997c22ee45f4807917da203c2d98cdd1a6d203e295858b0b124b822d9cc611e42203c2b981c10a522f442d983f098c33c8440780310ae61d3c92f92a704322d9c0958cb097a30e643b187f925fe185c309833f193a47246aa407980f231845e85101861e07c2630cbe100f214a41f88551083a0eb46374c518b6e1d8c3fc90370c2e184c19f8c8f239233a25f4cbe11e4201e4628480f84ea0974630407997c201e473b87271a82106c6714727883a107c66b40798de21b7c3038bb9285a1d4c40787570e4e099c01885730a4e14a41f985150a260fc403c81570d4a16cc04c80af016a117c9dc8d2897c32fa45f0930f1a32511c37386df1e461b0c88092f4a88f149c294935ca61f102c9879084a85b00c42b98267042a497a9f4c459199d4e9e55882ab147d4d9e3398a18a6bb05dc28a530fa5be440420e8cc8a603162c024820f03bd4bd62028ce2a54f15cc95352e19a064d6462452df82ee149c2948efe96a70f5c1e483d319e23e545a952258b1616245f9cbf326b2303a858c5270a5242c48804be197c2102c5f64be9a44a2fa25e6c52b0b1616245e6935917b94b662958d84a44b489484252b18a56162c2c492ad98724d6466152a9842a31ba94ec52b189a4d64684522f815e17bc22f50858dbe1bb48424c438a56162c2c48c4326b233ea912cbe926de4894917840519ad48be20492259a22106c6644fbb987e3eea5f4cbe908122f828e4c61f2367037416751538afe4b62880c52703320684294936f1aed42c635f8512a14b184c7209296a1471bc436f85270c0e116273ec3f10aa20eba6a5d33d0cf534563ed874897732ee468a8e7d1a95421e02a92dea10b04bc83ec68d268d4116294852b206711fc991900d8aa652b27e2c581075e4dbc7ddd3291f2f1a249a34f958a5632327c8c00d08fd3376295852907e60fc400d856109092ee666e8bb89e47149c29485129e4314a415ac08905693c4630f82ce99bb352c20e8e7719b93bfe35f85169cfb102c5dc4e778a520fcc1f8800b1cbb15443bd4e578a5614a46ab4e4d81f639069ae8644851702841454da38cfa4cf42974d99a6f6180a6c7c831104e076c3f987810616061429b4d8587820efc004854f0ef535d629585291ae935f624c848f178a2eb46bdc61d264535de0bc85149aeb037c23f4d5787424b6a679c2f903ad33962d78ce500cd2e765ce935916f1323602a83c0988b1bf4358496b92d6139c4b24c078d42054c1ad4bc1a2024fa25b9c1c90455241e28f84f90c6614cc481d33d0ced228e38392a890930cd419142c181a6185417280fb25c20b02423c0e72629208611094bc8f9b0c3c89682cc8eef01340ef476b84ea1f923b3c76705c60b946b947679af60be46cc473581ae0ea2317c69b09ad11be125855903e90ad62e283f681af00f401f8025001a002c00485510b02023406b8491000a38f48228d70800b0024005800d004a035c24584910c5e15442b5854f000a3c0473b8efb04360ad492f874f0eae1d4438887210e2a11bc1e18edc8b970dec142446f988a172c77842b581aa094412f82731d1a3b14126833f06920ad475540058012002c006802501ae1244002905f0aa211ba399c2211fe11c4e2f780b38a721162002c0090016003401280d7092218bc2a8856b0a9e001405983f524690ad630b82e1253a0b02059c4910166099c89140b380fa124410d81c101aa0094004839924be1d3c387804b0786486a002c0090016003401280d7092218bc10d856b04ea497c3a787570ea61f2439087270eee203c248848b0aa215ac2a783f501660014205922e8167032430480b30816441c91285f707b2240a059c0b101664442002c5cb000a02c42059106800b14e4205910724020f1425085f70816441c15a8287000a055c04c807b214a093c125854b86ea0a12002c51b0a2a1a94002854b0bb118be06a85530ad60e6492b905d1dfe38ec13a862f25421d5c3908733224202c4389840b24651c4e01293070e264862399c2132241035e2a9856b01ae)) (q (ReplayFast.packedGroup 6 0xf242b88b2d16660264017859f00f24ff207bc047043216c402283c90ae22ddc04c802f00f203541d387a70e76022e07b85270a52055c77f83ee808f0ef4097872500f200dc02283c90ae20e9c3d3873b0b6203543448047011603dc09b92f3101e0fba2a4c459161a4b0a1f7cb7702b63082023c5b1077a04bc39280d500f21a2404581fb008a0f241f38047006e15c41d387a70e760fbc10a854d17061c7463543ef96ee30142a4871c877b300c045821518d1022e02283c90ae20fbc01c808b171e026403c83a70f4e1d64a168c6881170fbc01c8045079215c41f38689025e1c9403c83a70f4e1d640eb82e101160ef462a942d0b0e2d9a1decb89077a2cb2045c3ef007215c402283c9025e1c9403c83a70f4e1d6402187a10e2a16bc92f879f0b6203540e08395009616ec38782b101162e0a1f7cb7707de300a38ec15901f90fbe02283c90ae202640178079074e1e9c391813707dd16c602283c90ae235ec5d68099005e01e41d387a70eb216c460e46f58fae209a2d8d42d18f1167e17681d68b0f0ef4632454d842a0b8463245498a922ffc1798c8a8a930b8416e8c0488d331a410a8c0287df4abc59943e7a14630f45bc841718910ef61138046857f1bd40d582f905e60bb417082bf189a32f46598c9f00a6089c187907b0ab6152215fc2ed187e04dc65340ef847a4c3203cc04501de0ef415f807905e60bb41f78ca7026e0f9a1f7cd7b092a123c6978cbb19fe32b21f3cd7b006a15cc6698b45196a122c10d884b19ae19c49794079857e0ef401a857301de011403c83e7168a0f4448043e79af600d42b9848f079224045ac4079857e35ec1de8573008a149c2958079091e04dc656821908d101e61de80350ae603bc02285270a5604dc653821903ae01e43a887150ae6010c29385b10b5a0f342f793e8857f0ef401a80ef008a010c2958529057e30e467482f90922334c1d092db08fe4c8c64780d10036156c308856107ee33241f78b4507ce2fb418192a91a650f9e67486df0dda1a345a08ca6857f0ef42b981c101de03b402283950086149c295852909324cd462683a125b611fc9918c9f01a2006c00a855b0c22158417083f71a3a0f9c15f830303ee07ec234c07916990fbe2b981c1072a012c2d0874f0e221c3c3fc83ef07750f9e3be83e70a990ef607783bd1816126461643bd877a03bc6bd8cd31af634dc20e8d7c877b03bc2478c0a81df01141de855326461604393940701dd0ef61d780450a5614a42cf858701df03bc5ac849121622daa077c0ed24b639dc1d180ef183a12447dd8c2c81df012c1e884e1072a010c0e0857304364abc425871d0e461c7c338871110161d441dd83bd0b5e168432d86ff05f20bcc17680ef0cee1c3c41887d3093611a43fc83ef1a3a4bcc65c459f8b3e03b47dd87278e4e35142488d2e8e4f125c2458d388b3f14ac2948587a95a11fa022c04500d101e633884c080d314ac5f940458b0e4a740348c41008a2cdc015821b0ae64214392807905f21244a46459d805615cc410826910161d64953458798a201a462080ed0b3a123c7dd85868b3b011459b821b00f2527c7cb8c2280d301a46bd929c80d314ac29483a125b601a42ce859f093211fc991900d0b0d167e0228b37043600ac581459d9aea1c922c3c52b2559161606e8104890b0f04004877a80f303540698485188218a40344047861e0cf2022cf95186e3e540228cb7181e01e45ce404598a23e5461d8c0f0dbe10ac378860d18e6014c023855b0dea06ac01a804505c20bb40348c23061e089c2a4c2cb06920a72022c5fb0086149c5428a93086a011203cc0470ab615cc03c848505e600d413881590a8b03d40ec44858a5614a406880d5090a3102035c2f11681011e0358069008e421c2a28c61198515168438b9d083a340a0e3c4910c8501ae8438c3b00a6010c37881ab034e1bb40e382bb026e308c19081f703f207ec60786cb0ae60b547908cef072e01ac94e8c51006a075c3a78d7b1882185c1f387f880d7308c36f86ed0c5a2d1a022c573042a1c9c9ef81d6808716142c58589008a2cdc84380431951011e8438cdc8087162c2c48045166e010c2c28c3b15020b841768069199e308a022cb27167616242c58047253a167495883d7005a010c59285870a8a1524293851d0a52126417283a70f3e1e9c3d187c90e761c8c40880691cae310406a847101ee11cc0ab813f008a167c31e86a509ea145c62140698a5630ca023c5890b162c9c0978bcd0b3a4ac41eb802d164a161c2a285490a3a35ec620848f01aa0e9c3cf87a70f921cec391847108e603dc09f804504362a02022c06b00d206bc02380451a2a12a2593cca900c2313a2cec0430b12162c2ce8c2319520bb4540459d967616145a580430b12162c2ce929d0d121604329861f19260b84540459d80860be454040438b12162c0218137166e2cec2c4858b164e4a742ce92b10a8a14ac2948029150216843ab8739188e40cc6204c4781aa124407d4b279f2e010a2d0c21b03ad16762c4858b0b42167424c848f253a35ec620459d8b4200dc2a280430b12162c2ce929d0d122c9c1d387a70eb229c42cf8c9c964f16242c5804307ae04dc59b459d8b4200dc2ce8a80964b14ac5939359164916762a285490b39168659d80428b3b16749b083a70b3e4f0a2cec5450a92) (q (ReplayFast.packedGroup 6 0x174956d3c9253e0a6294ad2ad0bf24a52956d05b0bf64132954c5390d81193609b864c99df017c1e1464d9f964aa494e905b0bf6168c8268a190c9a1a2438e905f19de286a954c5f90bee117482552a7a0b642946d5529d9682231a941cb0d08c24a0c94ac5f720954a0e5868461209948d69ec87c0a45f01d477f522d968201d44635225a02a17dc80951cd941a282c1d98a10a16325fc858897ca2bb1ed44175157869e02149e4514d869e0932858c3b3130542961e8903aa10f1c046a55085814e4eaa83dc32b140141261d984a8a06725ec15489eaa04f197433b4fcb8376398a7e1c1a3018d20261e883d723a5019e40480669f771a5497b4a2b93ea28b431a8a2a9dff27ac15588c49b6b13c41f2922c99df27bc31d8a0e84db08846da425584aa09b46774d4b9a9614da736c1e3109109b61368581205a10747394e638aa2153c06380a70bd909b637286dd0d8609b480f4d338cba19ea136c26d142e09b46994e2f855a26da709c8c5056625ea708d33d0a6d381e05387a69c07051c1ac4d338ba2286a68ec6ff0cba17f433d882b10293456053829899df095482d43eb8fe2205c2fe425587d60952590c5d71641095665b8255202a087c4bd823326e640ec6778581205e0f245054cefa02a1b74375905f0d1a4d9a4c5c9891316168c4be4ccf93de32ee5038365143532b650b897b0b4a286212ac25507d732dc1f5492f925e409c2058e68925f10742018e6c87d717dc50b4255996e154412a8581205e333c2c0902f07d633bc66e43eba042154c2a88c791fb60fac656900284ab09542c1892f1927501c116492fa0be40842a98551044e36ac68a8c93061e195c73a82cd1e3602c40ac814b05ee230c65d892e9a2b40844f782df05ee400c8d98f1a947318ec31c8a389a0706440ce80c699ef47dc91a84051e0133be2a8854f261217b496283f4996b0384166425584aa17dc65a8209142e09b412c8fc319523f4a672c40f082e39a265accb7131109566729021041208847e58ca91fb6095465a4ce5996e25ea5f4c02d07ae01249808be900cd333e6678cdda086101473a4ccf8dca4d7c1fa4cbb836e05e265cc055078532de65b826d04d639d265bce6704de4082654c5510a9e32a265ac5510a9e36ac029939b20f60a4c64990031fb632b61a08a068f4f06dc063472380921e7c3d387a1251a1c8c38a8ce499530a4c0fa8c9d8026092a649c6e506ae0d641498c8b810a092a63cc293049131ce24890a4819f185c06748479af6211a03fc39700fd063e291818e98df098c94a42c78aca0b1a2cec4e30b39241e37c8906904315b441046d188721b42635c43d28412d362b88b4c961f0bb45874c69a89e5122480c50728251cfe1b2873e90172404405477d83621df22d8c4e90b6116862b985a098ab00c462a459f806a167a1f7c57107dd228e1c688a28ed707043b54c6581424f92630c37527a131460a093ba989f10dc9c24c4d89de4df2299c51f0a6508e6131823883d3045c0f44c4980564a9a621c20f1cc521260878848988306c49ea4833872620ca3bcc1c50ef11f960e087e4987b14a49414c3b832206740654c39879a0f4c8124c3786fe0e140a3835c9867514c108821f1b5108e603d85b70471308e26583f697fb4f2412340d981b20412184c65d06112fce29a8beda83e10a25e6c14909b52e765ce83d9079a384a5ced20f079e38ba5c9c05d078111e60cd819302f5045600a811508f12e262c783c296ff01640d6491788821114221891683d307a41914b79843a088ca2b4b59959e10e45604b47836e02940d64b418562282a407cb41168e24041e8880e968f2d044058e07079a382a5a0cb4712022d044074b479016380a5a0c90107b2473259bd04b079e40e2407c80f23c524061ea8900964f0f241e99034964b2c941e483c7248d2c9690c83d324152c0e2c581de95032a0417082f922ad2a067d382e31e9525ae4b582e305c23e4a4b5cf4705f245324b3c96722ba0be47a7496785c60b847db490187ae0f2c903480f87b20f3c8e8480b9016389c1e48e1090170f4c1e38e148fd3188c167477d89d24dd22e2c5c50112143c1fb473b9f42412417c92428c03174c37d86008e4f027c21f85dd08511c7e04384d307ed1c7636e86e50d8116ee0dd883b28c614a4a0845b1827e161a2cec839280214c22c3c1b102c91536380944488d30be41728bfe87df0f249b443bd905619da15fc35f02f1022e30f8f28808f011c7e28ce3008e3f145cc80471f8a01141ca808b181615cc1f7807908d2316401a8d7b19a60ef492f874f01aa070403d870f00962d1415f948c88d33c84664840b17310fbe0218725025a2d141e8859d18dd0ef61348c6e81ef25ac4b3408b808e022c07b80ed1f764aa460540f78e4a04bc234408b8432088c6058c3f1665011e0228571079216c4023808b01ee08646028b77013200bc0ac807901aa0ba497840f78116011c2d880450ae203dc04c854d16ee2e4c1de803905ce52da07bc045079215c403c803701aa0e9c3d3873b0eb2167c6028b7705d21c72045c04701ee0fbc1de854d01ee011c2d88045079215c403c803701aa0e9c3d3873b0eb2167c045454d825a1c921f7c0450ae200b41f780990e4a2ddc5df87e903ae497c16a825f17122dfc1a491c887df00b402283c90ae201e45fe43bd808a) (ReplayFast.packedGroup 6 0xbe4800549f878e40b21f5c44d07d5527637e84f926e94f369e68428a93701d460c5381964e412a3bbc4370dfe168c2fe87772701523609b868ca8f34b440b35473874a0f8284fcb2704a6426e84f83c9213551ae2238a1f086e289aa2ecb2523cd2c9e5939028a8af029c9a84e0ba05a084c7054e279c4e088410a8da4a3a30e948e8544989ba135c0a693149c4f412c1098e26a8430e9428284209053207c41454138e0614daa08c7030a5d50064b38f18a7d30cec1194ff995762b241d98ad692d725ac7fc53e1874a03c47bb8d8107a23e029ecc50b09b94b8e31c8676831b06342144eff98323bfc50b5033a5ae40cc50b528b87ae0f44812518d9b4a40a41eb904a87d7168c1f55081a2ae06b27e5c58927c1019e0258067182131561a981ac854b0a9498085a3149d0fae38183eb0a6d28b628186b0884b13f451641df8aae077c212807518a93b6e07281ac9d13463475c8eaf08063ac2742ce391c3a102c6b64d5b9be210746af4c558aae3f2c0ef4ba982a6052c2414255805631241e8804b2569077e12a84250aa2153c2f681df24f60a4c1da822c8f630464191479b88521ef43d8459b9ab63a141e88e8883bf095421281df142d0ed609b822a83bf4f640ef82b111da099c134854f261e32e421b8edb1dde0ecc23088f118d2168c25c936883bf0ed42fb854f27b23bfc65c928b253a283414381fb0ad61e6c2cd8c550e9e4a3422e907f03be481a2cdc5f72516166a3cdc5f71dfe4a2c14381fb05264b8a2cdc45d1dd90ed62a793d91dfe32e4945929d141a0a1c03081fb076a0e8c2c0879b044e1174777924521024824a16859b076e2ea43a7479ba5164a7436e85db0dd61a3450c86ff0b4617f41f087778f36206a1dac54f27b232e4945929d08ba1dda0efc3b7076a077a84ed0af213a0f2485053e59dfa3b441e48eda8eef1ddc92283c924114f669ec927b18320a4c11653d99dfe4a2c94e828703f615ac116829327b217dc971c45d1dda429c62a92e304714f6611681e5171211749eace29248a0f4490453c3941a4f0c50853d19dfa35bc1e88edaa7870ecc39352db9c7247cc1e59216a517232450e843f118d1dde8f285fb23e502e60d98537251602e22c6c58d0eed2326228843711914ab69188efd080a47ca73dc5391bbf4bf441a923123b610649154ca981ca4ab2212ce1304aa1094134927b04ce3b0c96b8ca9052a455c73d81fd1bbe3f6496d89d3280e0e947684ddf84ce09a493d80db1dca07f437289ad08620f9477789b301661372212ca17206625ec50682550426085470980a70bb6282c96d81bb00da2e246ef91cd142210c41ef87b1084a1ef43eb86cf189e063425452db818e4b6c064442588621ec43d987bd102a10942fe840b1db1377e2aa85530de61bc437581110b7612dc07384828ecf1d9c6c882e11bbd4ee69dc8d8ca777470c29c91b882d303c40b3c167030605a2465c4bb11954ee61708ddc8fef03c43fb4ec384ca09a41338ec2a5a7140462092d302d1384e7178e13142d1cfe37e873e9cc70f0c05582988c9b017c5c443ed950a238c21e8a9284ab095473180750c9a0fb412a8e5f18320a4c115538591ca0cac46d537d856223ba9b4c2b111f10956731864d04aa1bcc3788e2f25ae029c72f8ca922ae4da40629382a6d338bc96b80a726cf06ec0655361843e08147e44e6387da193411993611c5e4b6c7315361819238bc60c82290526397a60ccc1905620a94469526fa4de46542fb9192a6bf016c0fb5351837603326c9c21d040a364a9a3d05b1b560f5c8174fdb93720abc57c4e5f9cbe3f6a7fcd03d1e1e0b947fc530f95860ac44754cdd99ba40ba81dd03b18d20f24912826f1cd140ee735826f207538be7179351056222e21f6c13707d93396672902f082239d2980cac3054a290296bd2d7054a0abc4c64fd995860abc4d543ed8c9a0fb47ec822d0a9e33bc56192a704de31a430783d11cd53f66152822d0a9e33bc7ec930f14813f66116829326013ed60a9835c87db3ed47ec864d04aa0fb496bd2d7136d3f5602f81f487db1bcc37880a71faa455c0dd83eca647364c1048da89fab153c6548fd4a5ff2b0c94acad1086a2bca7dac64d1fb2095497f82af054a153c4d5898d252a06fc7da930f8baa4a9a94ac45925294bfe65493009fb33f643264fd59faa2b0a7ecc45d25fd3f566778d959b2a4a9c12c8fd907a23f52980cc690bee3f6e7ed82571ce91d6e2c593010eb616ba6cacdab04b2365272fc26f04b2397a986c7671b594bfe97f8c191c5e4c345614909a61e10b4484530f88722b42986c22d03ca0a4c5c492a704b23f647eb83d91b294bfe15888eb11da10dc97bd04d04de39ba97ac635120614da58cc63516314bc632e8906a2af06748ab8298a5c3386471d83c91c1d4ab61a582ce9833306447b4fb5a55a3ed296bc2a1149938be717935111814abe92385f724913ed637986f1078a4b5c00992ae9f4b3ed47d252ad8de61bc42598b89002602ac9564fb58bf617e47da4fa59f4a17dc7d140cd88b2033296dc1bf08b13efe37c86350ced193650b864d1f7d4a0e83d8a18a44b416c81d83c9205d3efe7df822b0466489403a922f13de078c941907b258b12fc50c4fbfa44a282c4bd85a7043a27bc6d4832f26e6286481c84bd23993c0e78182e51f7d4ac63e28830a55f))))) (q (q (q (ReplayFast.packedGroup 6 0x166e36e86e5255109b6338826d0d4a1942136c9ef0c1218d41368a0b141a153c25d83bf14220ecc29c921484db140c50740f383be0adc07981df0bce1b9436e85db0dd6166c3dd81fb05424db45218a3b1482073c13685d714a2192c360868d09c20ce425e8a3d148e210c9d781870fae4f5a136ca410a9e09b42c0934719724892136ca41148607ec36e86eb0d1a04dc19c84bd03e60efc523826d0766485a3ddc1df0bce153c3dd81bb107601d4435c233045a0cd4435483b83be03cc3dd883b0bce166c4d689b9254e02844c98d8f0c5a368c3258b109b471bf41b784fd0bae1ac442087f30841363e36e85db0dd61a3419c84bd1342210c4d8483b8bce293c4c6807527d11eee2cd80f303be179c36e85db0dd652d43dd82a311f223b419d80a10d1a236c316864b045623ec47781db0dfa0dbc27c94f08f771b742ed86eb149e290c469833b0366027c346864b097a29045288a45148e1bf427c83b317e5166e07981df0bce1b742ed86eb13d6283450c8a0b07d24edc3e087bd0fb61fac2108a1b0c961a3419c84bd14024ebc50844218dfa53a21f4c3b3097a2842079c1df056e03cc0ef85e707d210841508a3a88430fa4079870103be179c2a886f30dca176c6c781bb1476368c03a8a6514c610845398ff90a5e1fac3f687bd0f764f8c9db8c6507c60ec41d98a6b14d24e5408889411076025c1258a67284209642cd4ff989ee299a210c70109fa175c29787ed0f76207ca67826b0842299a6d1c0f31325363e1f480f303be179c51d82a311b5219e0a4817a87d303cc4f742b98c661aaa079c1df0bce03cc0fd82b9076e0a84953843514850ede505843514190ae60ef85e701e607ec19787010dca176c15c82a1254e290c2d483b714a253dc33e88310fe61f1429b852f030e06c42728427127229241f19394857303cc50585a9065e1c04507863909ee368a079c1df01e60ade215860882d34a9c21a89ac81e7077c2f392e301e60ae415b870102d201d443383e890d707e402b80c687d301d4a77886b07d21c0429787eb0f7a1fbc41587d10bb61bac31c858d0a9a197454e8a97153204441d293b709360ec4a5e43e98e0201d40dd94ef10d614bc3f587bd0aa21bcc37286dd0bb61bac5648a9b27c64edc63283e907c60ec47fc8ad90d861b0408884b7272a20ec26792b927320df2435c4e109ee1c7454d83e98cba1c0431686771b1e08b20b4c6e5135a0fa429787eb0fda1ef496893e318ca0f8c4d99395123e26bc1b6809702d10fa627b89ae85730adc07992e3057201d41f48867864e08ca1f4c70107d20edc3ba852f0fde1fac3e887bd15aa176c37593b707620ecc5758111096e11945708639074a126a3bac4f715c10fa656383b786de539215cc2b701e61c0433881df0bce176c3758b11135a18d41b780a109fa53c4a7181db064e490493f40f38a5a28740ef92e3015e0adc38085ef0bb6283415c886710d6282c3ba8a0f0c7213dc1d2852f0fde1fac3e887bd0936127c9f193b701aa03cc1f483b70e1d53e61258081275953d63f987c50a5e493c9f184e311560f8c9ca88f2a9e314bc3f587ed0ede207c14782591889240e0d888aa8b1b1c0431c84f712050ade0ef85e70bde176c97180af29ea294c4c68a43056e01d43ba928d29ee53c4380865d0cee20c441387f30f8a1e0429b8187030a10a42c6830aa9ef18e45224a538a5a110452954f58bce0c9c4c694f380ea08caa78ca3d29df0cd411952e38a5a53040ef52bb90564b8a0c1c83703064aeaa76c63b01e21272a75c65d1a660af46a58827030a1e0418454e989fa14baa73c6390c6a275aa72c4fd29c71c0431a852f29c31fbc3f6882b103e19dc3698e82a9bf119426f54dd8102092a84fd09f2702094c8534b119436294415089ba94ff2c44585863914fd4fbe6288a55a7de3192529ca55085e294aa6ac10929a9536e21693cd8142210e08493cc82c71aac4218162a9b310b452154d78c7629c2a6ac42d27994cbe9979424a9a7292c15089b4a9a310bc2208ab8a99f28b4533546f87ca1a44a12946f10814f361d9865f27994db64dc82a1149d4a9e4d582a1148136ce1258081018d289e10a81fd1b65287650e8441085a289a83fd19323060f248bb4cef99de32e41164b25964a47d41e691d4943b287c2178a1c9207240c2974fc79f8e412c0fe907ea4f74e6c9b64fc7842a08247e34fc98442081c1098fc89c6f077c47585d711de18cc28183a50c1249ec71b85810a7247ba93dc0610a9e08b467792a704ce4f42516c6f90c6628b272fd27b1cbd108628183a5084138de2c194070a7238daa65c4f70bae18cc622835f2993099465b54c789f223ba9cac50f2729242e485842d120953161a48248a983116c30443bd877a20f2a5fc7010a6d24ce0498932a97b119425b54bb8036005405654b7a96652d446282a111a552d645c94b3a9660ab415389eaa96725ec151898ca963235415088baa95f084c78c52d386e24b4aa04d40918895156380863528a952b64159026a953259c4b583d10ecd528e08484a6a8ab1404620837128a950060f1822a93c71c044f1530d8442084c986496792ce4c36a0094a320b92a06540904f1e260b947fe47678ece4c327e8ceed0ce63bc2740cfd11cca094c7404fd184ce095c7e84d1d8b463472a52cd691dda0f5c76554a385ca) (ReplayFast.packedGroup 6 0x28f483d8a44a5530b3c192529d9cbe0332939d4d1159e10b4560522fa9a22242912c42f0a6140ee0c99224931f40ec06648d591aa0ab44c74fbb876212da3bec51f1f761df2626c6350e023132859c4ff270d41ee0d992f0a07742cc12b8f009c2b16fc12445e98bd24912592d03b04ce4f92130d27304c1232ea26944a87d322541578860876f072c0e481cd2855060e37581e9253604645c4830b096d03360668183119603cc2f185e507d212fc50a85db164a0edc36e86eb26aa187c3464b258306033419c85db076f12f45068a0b086a0eda00bc0170785284e0508435108520ee1d98fc90b5238520c1c18314310c0622b93ca830720ec0c188cb08ae4f2c180483b819a060c50585db0976284c465830103061bac2ed80cd1416283c4f7863909762c948e693a90bca0efc079886d141a28444629345076610e430f920b075210ac4f58a0d014220ea592c335142728344628439076f27ac5068a11279a2802180c183119603345e694b685fb2c94a2e4183943228544f782fd1196283c2f285e3019a03cc3758301064e41ec8e693a913d621b450682bb061615a41628a07030630f450984e318a210bc52a4183940e18e450d8cbb09f21a4c741818328310c0618088cb141e0bf407983b6a25b20ac33c43b78c7228341db8a010cba10bc2c64981836610f429b43b790d217942f1886d0ad21bac087833506420c2c30f82c5253a30f41f88981231d0c064658a0f05fa0c049a88a01076e19742c64301941e4d4406687010bca178c07986e513d621a44368a0d0ad20edc18084f70b1a14bc32d87eb14221ef49628c6514250c069a88b1109f2538c1af922f19750bf64658a0f019a03cc18089ef0bca178c37286eb05fa0c9c83d93a9239a07a44368931109215a4954912d0fee04f450342fd85fa24c431c870126ea493a17ec5e50bc61b94375810f066a0c848e682bb126218e438080f1249e1fbc436877f0ad24aa417e430193de1c0431c935112f624c4927830126eb1fbca568a00860318e438085e3019a03cc37280f1249e1fbc434886d0efe20ac9a28679255208541805351865e25ea465c8cb142d4d1e2ad85610bd94c364f983e513f126064c08a0ca5d7137c06d835ca5c708d41ae52c588ee30f2954c35f06c648bc503529d86fe32ec8b8411786420c7c08b81f4a45f0b141ab8c8b06b148960d180ca82c7141c0b152158df24852465d225097e03cc9128a0b1432168c50783a90886232a916c1f9046131169ba94190fde1fb4369882b103e19d42fb8c44a44b489406685ef20660cec9175225942a27bc5078a190e0618e4223922d1062033450c92250bde40cc917d22f046548b63f984f7282148962f79033064e0cd433b865d140148560d88ff8a3a304f41b192eaa39b07240e6831ea04b4cf433c4ff986e2140431a8c4da9c24dd23ffc523189a1a443f187fe9c6f465c29c919e9a971be43198676830b10e442140cd819a179c50b40cd830a12fc0664c3386e224c22f4c53924a506160c293b50bd1232e1d291f323c614e48f6841f1d9d17a606681850dd64a7450c8e6d13de280432e86ff0b46283483d8d3310621f7c3e285e9119619ee08490488bd312ec9e140cd942a17a405381850bce03322f4ca0d0cf62314381945f0fd61ef439383b12786176c63580f30bd617a41f486eb022212dc23b898187ca284a066c1bb00ea033233dd29d014e06142f3922d26a10fa64348ff8861707341d086290ad106162f38a1701e617ac505818509760efc1f491cd0b4e0c2c50743e98bd6282c2f3818509760efc07984bf21622864619898106170ea48e841858bd6282c4bd85a7141a061450c83e9097a0efc185867b23090c2e344812f13de48647c782f9207106164bd8a0d142a282c2d3946b0bd606141df8a11239a0c2c33dc21120710c2e32d87031a9619ec0c388310f8a313a0c2ca0b12f6285438185a728d640942f38e130376029c37986f102221f2c71b8a01065a19746998d4b104e06140d8878112620c2ca1c814503b64f2271bc1110bce384c3758e37263218a430e93a9026e04bc4f791d3a61a1d9a812c5e71c261b3c2f485eb01e63fe643685689c6f17a42f586eb0c9a0f0c68a832500260b1412644c78d2a05042634da3a0720f2c8164d8f8872027c4214c338b4616a44c446cf8396072468a467d8c3a194a33cc67d0d9e19e20efcc33043a514a079c1df056e03ca677ca41054623aa435d4d9054210b44d6426d948a0a844d740f384da03cc0ef80750376179c2a7886a81e733bc0ef826d01e6179c5e694d299df077c13680f3142a2f3622b860884db077c2f380f304da1eec5e684bf185d2f360ef85e701e609b43dd94b70a9e2f346d188ed11d623ec30488ef074a166c2c08cef0976363c4784da383be179c07987bb296e153c1518a43148229443048a45074a166c2c08cef0976291c6c7c3b3204a09a48e94bcd84da2f340ef85e701e61eec71b94b6979b077c2f3826d296e153c1518a41012a175c5e6858119de4f925e6c26d03be0a8c04a85e70bae28ec31a8f008f7723d41518a4a84db03cc50a92c503be03cc50a8a0b0bce2314a59826d143618244f58a0d0142153c67787bb0b0220ee50783a50dca176c37584bb0a7228441d98843239e28042758505066a4ea4509893109022f323ddc1df0c12)) (q (ReplayFast.packedGroup 6 0x4fa64ac93e5855624e29ebcafb055629429e1c2ab14794e6637e8bf2a70f18d431c8912a25b18e4896526d8cba2b2c56a941524da3efa9bdca3b14c629945349375814206129b6ca5911aa2b4c21c8ac4a6a306442a1532b94de0aac51d509fa13e2b0a98dc5d114a14b4e96988f0a53f4a7c47a52d3948e0aac573529fa53e2bca95dc8f926362be294fc2ab1495427e1558a40858f1bac1638321213e4d12479c07511e548b6050828ea4231be457b42c385860e02903c0e9263146e61b18aa8a36f3ebc82a82e122b142be1ba8280a143021474643eb8ba20faa3beca5f14d625041c3877ca13f0084167509da37217dc8db5099880a3e0a840c5d1265541ee78d82e5200536e69fa8db91d193f6e30f82cc9fb30b8c7a848218b1220827e1c05b0f253a362df824e9c5f002c9cf4db980360b3a6cac58f077d34760c98fc294a7153c52942c783d20b1a645c885085a221a617c27f050a0dd41274bed839609fa588c28106b2093a529c5510bd929264a68ac7242a2b024c7cabb15ae2a6c4218ac8861703c47bf410d821a049418548f3a75a02943bb48d5958a2ba4569884315491dde37986e50de21b743bb47938de61b9437886dd0f2521ae2de83f48eef08cc11683350f250c2e185922c83072a5c0c68a9882d3060c0b487770bce38bc066483b8de61bc4149829521011f7637986f11c2a537494f47d78012002c056434b81ca0d2c164405980b20f0a3bbc18302d252da157c8d5054652c20c6c65b0766063425442a1814e031a0b4c183019a05a4150806d055e179c25d8b891fb603347ec8c6911e617ae2d489b6855f060c819818301e60a840368169037603342f18457171250d41d792a710d6427a150c169054212ec2f583bf0306179c0668fdb1fb223cc13689b715a22b9c149883a854306ec06680c701461f5a0b4c18302d217bc06682af05421f7405386cf1fb60fa47ec89ad136a168ca27806103761bcc2ed83eb0eee06c44d8891f28ca1f2a479c2af0bde3f644d689b10b460ecc81c8269242d1f760c185ef20651f5e72f87bf8b7e092a33dc2bd282905a60c180cd02d20a847ec8183019a3f6c4db8a6f0b520cbc0e7813720250a860b49457030640ca136cd9504a609a485790a107a236e2130c0c7014e40ca0b4c1830bce03349b685e50bce06ec06685db0dd64a9ca69816904da0984150939b0cf63f1c4c689ad026e048c5098323134119ee2f185e70376033437986f10186397c091824b054b02140d642a18bc6179c0668db31cbd09b606685e702d24a9c08882a10bc617942f380f307520334136816929a61c0495385db074a13dc29787ef0fd61fb43d987bd103e532c58882a5076219341ee87bf1f9226b2152c0cd01e61bac25b82a50cf60e840e585688f7f4edc1ee83db0442263233dc0cd0dca1b7437584b7054a187423b82490e3a1b0c1bc8514854303cc2f185e50bce06ec0668cb9075e19eca1a909e82d3534c0b482a114a519ee2f185e70376033437980c31cbe0d0e64587ca84c326c41508a468307098406687bf26d21bac0c18c191cda0ac4472865d0dfe23b41a185eb261e12ec21b85a311e20efc1d9867b240e1f743eb85390f6a209c9be921107b6124c33a47bf868603340c1826118321bac7368aa311ee2b4404f85db261e12ec21c884315cd1eee9bd941086871bac0c180cd04c2306473685db261e2c34230834305624da42d188e511b60cac68e826f1dd90d0e3758183019a098460c8e6d15f22bcc5518a6f11ee1c0432e832b28be1fbc95d8adc854b36541298269213909869da83430306033413085d5054a42bc12b8efc84c3060c1308a4c8f274c840fc426183060982362c1b125a50d0e2df94f886171644118426194de098414380750bda0c062c8822c84c316fc2b0818315f203340798add0ca618e44c7826f04b23a320c1c0cd0dd6179c0c18261185e12ec1808849066a03cc2f185e50dd6043c190830b057647342f380cd19de1b9436e85db068621c44698a43148e15a421c809f0cb60ecc162861f085228ec51f87c10f7e0d843ed879320924af40c48a49068a1a4c528850b187a0df436243438dd6043c19091cd019a03cc1a19098860312ec2f38cef0bb60c044698771947a290c6c78a468603179c67785db054623b447294db11e1098618081838bce033407986eb04c24d44617907b10920cd41a187bb0bce234c521843d013e1c042f185e501e6176c0c18a41148e517c1d98bec8687178c2f286eb27520c2c15d81db0de61b9437885db054623b442780a125460b1446d88e906c208dc14787710f264af41a188f3027a30f4455507b819a41ec2f387bb14821c042f388d3147628f4a2f832b0cba1fbc95d8a44a0f7033415188f511b6239432e832b0e0223b437288eb086a23bc31c94f5106219da130c5e30bca179c06680f30dd64d44617938716e641ec9d4909910e215a41628e1504c142662f185e50bce033407982a311f6213c46d856906de18d430f82c51c2a0dfc4748237213141ee2f380cd26ea41ec51d832b14794dd606682a311ea23ec47688db11ca0dbc1959374a70f0cd419380cd270e41ee2f3907b0f754e1e19380cd054623d447d88ed11b60dbc9bac8eb086a531ca7153518bc6179c06694f91cbd294e5298a4a84c30dfc13052c584d2425a83dc8d314a2) (ReplayFast.packedGroup 6 0x380c2c182bb03b61c043be87450fd61fb496884490ede1c040d985db051e1a3c2ed8791257a1b9463583e310ee07844aa48778366024c9e3468f929e4744564428f947e02749ce828e8aab1554347477d8e024adc2f18e2f0dd607a45f686e50bb621d45348c450d1e196c1f182c703c21df20a0c3870dd618c44248229021e0cd49d4854d02d201fc2c185e31c5e07a436e86f30dca1bc444c8af50892256c34792a30c3e4cdc360835f1566050427087778366024c9e2438791e623d41c38631021e15340b4807f0b0623cca5e468f97da154c6dc827e8b0706d41bd85828c6305a4114854d0219160e3c48280821b04342c14141827a05044ad8aef06f64b1a2c1c5e50bc609fca10824f0f12004c09887768a9b4bf403fc169021a01fc7fc447787c607860a884de830737cc0588eba80ff05a437585ed0a9a0434114816917da235403f889115ee29b455083890cba0cac0c18a4b16b22b3c31a92110c62119456785250c6a484437285db1f7e20c441387c50fa61ff49f1869107c62bb49d0847709c2194456d934509360e8c2c1418380fe15345ac807f14962b3c5728a6d11aa2a841958af70c6a48442ed85b9158101fe46a854d021a08a40b48183089206cc380833f04a207ec2ed81e1113618d444f832b147a2a6443b887b013a26044a483710a023104a2a8bf30fde1fac3f6882b0ede1ef440f93e31d061b4c347807f0ce9227e44d81b30e02296404f8981242a227c4a44a599532227e32e8fc2913706cc38085db0dd6296c532865d013e26044a0850118822fcc3f783b10fa212dc531846514ce18cc9a083c9093507860d987010bde07ec2ed8aa728ba29cc44d889f14a22b541c4809d130207844ae49818dca176c37581b506ea4c2c0a3835909c24ae47dd8bf2830723542a68a59130211240d98183153a4ac632e832b1f871c0497a41838c6a06cc38085db1f8614dc19587ef0fd61f6c3de8182930306cc380851f0dca176c5348a5b14ca311432d81090712027c1f189810fde1fac1f287db0e3229ac25392678276537a52cc5db26e923562a6810d02d22bd42248afd15a6296453881b311aa499c23292b106ea256c2808c410fde1f44a768adea4cf176c37584b707622b7c27c939891ab153452c8af50892176c46a454d82d204342a68ff9850a09fc1c081b50f11380e375864d096d15360b486eb0bda0e1c08688f302d24e142a688f511a623f4472865d11da236c47d86350df218c495c8e0306ea48544554e038dca380c7fc454d91e64e141c388fb11ea236c47886350a9a20c43f988fd08413f0e3808e110a9931165368c6b14c90e1e47988f8845305a41c381bd04520434400430187020a12114c169188a09fc479838702d22fb41208229048216fc0de86f30de20a141a78301035908a64799267250a3f0c0398125045142ce2de83f0988b1bac2f6c335298d0c062f680ad00de0c021c3c8f30dba4aec0b486e5253e1c04622932b036650ac1c390b3036a0dec36186c70502112431684e10f1214d4088810f0fde4b4c9e1882b06561532859c8f325763114a15932b253e1c049f493a7027a0d8c2c3c44921650e1e94f932b0e02147c2ed93d70b0e06d49d383650d260e1c9e19485821e200613f87898de61bc42df824f214202040d64387870e197419582bd10021e243cc916f861206241a24587a7ae4cac1c08281274e45bc11a8586a85723cc933816917da52143cb942aa90b1b9437886eb036a051c1ba943702f20d64120810302024f3c94294b5287150ae62281690dd65214a1594c7a75252fe13f8349050950ae47992bb253e4cac0d993c3065650aaa42c8f325764a7c622932b03660c9ca154c4591e64a7c0b48c45290a23ec2e588f3257652f646d88e911560d8c09e87f711dd521647988e911b64a7c95d83650d2652f446d88e9297e1c0428f85db0dd6521432d865d11e24f0c08893a903d24adc5c484b6a97f1a4c1b287010a3e176c19a93c30cba5214a5ec837298e3a0a622c8f311b6499c0b48bed0de61b9437886eb25fa23ec62281b5028e0dd4a1b817906b209040818101250a4f3c0d694b580ae21249a382cc988b4aec31a929f0e02240c455850106e2311447b52fd82d21e5e1bb82848e8b06cc22485348b0f4a7c9f48501274e0d1c09e87970fe61d1462080b50b0d42ce0d990b2a3b318cc27c9418906b4bf48ec8835083e106c8ee522598ca507c912531fa63e3a0a859c09321654ac614281688e9b14e430445b9876616e4a22471b9d6602c46f4463787ca3b7a13dc1cb04f518c62ed86eb096e0ec433b85b9a5624eda0f0c70113021fac3de84290fde20ac635851f0cba34cc3fe86770b1216e431886370ff2200c60883d10173024c05c407f8b6a16242b6874d00fe1c6c147804d03c14bae0a992eaa7874f0c4725375a6ea2b1aa59c133046545be1b1836512b945968b0916f08064592a58c3651565295e04f809d14ad17e62fd85f924ad04360878123021952b61798fa6a8d7209c7df545d94e60cac5534aad8d222ab2a2bc1b3297d513e5288a3b06ca28fa7fcc9030e0223ec4558ff911b5512e2319192a86b0d94558542b8e024fa47fc93d6a84308cc115806f03f150460748482a7eb142c36047718ee229029bdd37b14b54f0e9e18aa2a70b4e1447c5375954e294456a937515d5))) (q (q (ReplayFast.packedGroup 6 0x182a959c6fd09f218ec34994170a5d4a5638684570c1549f62f3947ea4db0ce49204e6d8cca39b2930c70d0c1948463819210a4b31c1436052118366114c29b50c9839e09e2743c4b500ba0f1223dc47b09bd372e86489b6841b372c7438219041a3ef2828d051137d46861df8d952313164c37b517986564f0a876d483158d427e84f88eaa1cf4cac46d50c9931a0aac45c41d5987a1a6c0ea86c0a1234d646ca829ea0e3040c080839126ae06b40a293ce945f5204011935700a60a7a4cec5a3133928160fe821120e1061651188d1145e0614502481b8bba1bfc2d18603102a206c3ed9090a153043c09c4fe59fca3e8a07ac03501ea075a848c7c5031941fe875910b092a3cd25a0d30f118e2d045105073941e4df456e506b94324da457c40178abe005a158ca6f0562236a834c55b00b12e765ce90ef223a126479c505b892a43b26e5d0d11b963f7a82cc5dd1b1d41464ea85a313a541268779113091e3ce2815c5c107e13fe637286d90c0d129637f844d094930960878324931f0a2c9f187c50ee5011e0238bb881ff1c2c30640f98afe123c06a949080cb02c4133898f00c9000e07f800301f1132602585f70ada08842c483d11849109e1f285dd0df6174427886910bfa206c3db87c50992062c213415f82b6057c7984fe59ef60f247c44fd79fda3f9c1e68fe49fab1c0c37e8afa930312644c04fcfa23243e41e490ee8bff169c2ff4583a0fe160c8be83c723092b2e72f8aca8aef15fc2bb4fc98d364f627e3c5e1276d31e62df8c78822b199c08a45a1805616827e1c69b27291ec633687b09f77165c7ea4fa986f24c5a76cd0d1218e0f248644e87a0d607fc7f64e2f9356380e562832d152d372e10190629b734b0c6dc840f082e0ff47644ae395c6372c20784171d5d372e759841d22ed2b8e8ca917f08223ae200ec39f003a21aa2a1c1bf0a852b2e7e78acb24fa0974750425f84be2b8c777825d209936e66dc83ff082247726dcced107f23b9200ec01d260536ce4e2844713852d667e38b589b5f03940aa4121824206b26b2cadb12a213a456c4c4593562b0c1548a409883110c94a4bf38b1e32e246cc05311b1226e2008ede90f721ec44d8f1c90f7123424c8f14858f21ec163933097d3105420d90ea973b2e7479f84931e652e7624b849521e92d667f3910d040641a2577cb9d2472480c1e88e2295c7097c8544a278b2207ca424ca271091097e571825f1d0d2b8e73782631fad2b560dd80c7014e36ca566cdf120e645fc46a91a095973f3c12f927c9593357c1eb8eae956706c448f4a9fa1a2431c1eb8dbc953b35941e48d6c95330f5c1e5921894b316a42d38b1694af414478b849120b1289e7e48a272645263e95981d09303454c2bf803927f9256e7ab8f65091a3d724aac32d1401245610b8dae92170354247933891e715f489148e78ae6495a2bbc5770ae2416a472c5730af215fc8f948d98b2207d246ac20f17d1227e44f8499091e466244fd181092245e244dc48f20a5212644d8dcb1092365a44dc89b26223ef244dc21b040241aa44ccdcb0432365a43dd3310922126487648498436080c6d748438c261912413d02b1e1a124481847fd83624f123e9c7d31b8e44341eb90ea8fa71f4c1e983d91b811f4e6e583d521e11f0e3e18dcb1b860f246e047c3a8b20f441eb90e68efb4fdc2604771a2ee37a41eb91928e9b3e041ea8d8c8e8b00ac95a81d68e7b18a4a0846f5806a3602378d2f704d23bbc13392f68daf3f9c13a8e9a8c6318c4845468f87fa103c874428f8d1e0a3c87883c721f51a3e87590f707924432318d2592122096c7f745eda4c24bfa2dcc43118c9160e83f83d3079a45ca2aac6f30de21536073847e894b504c2d18d9888ef3ea42468f7e870f3a7c3398ea2858f4b7479b428f879a0f4c873427d87963b62114c23d06ee09f20f4c6350c722b820f0c137045905060398232821b10148c4407f82d201fc0de8141290a05a4114810d028305a437585ed25fa01fc25d85db028207849ba937b03d210cc0f0822900fe12ec97e81410bb64dd49bd81e9013e149437c828f06562a5c51e8a9d07660e2c32d84290f821f0c3ed86d7094a1a442328a9f0e9a51a2147c07f09764bf40a081bd03c2176c9ba937b03d218d40b48771051e0dd498581470ca205e4270812f1c6d0a3e1c5809f0a4a18d437c86e50bb60a3c54e89530cba0ef41b886771062209c3e287d30ffa4f8c34883e315c6054c9d084df09c21194358898f0806126a147c38b013e149437c86e50bb6196c2dc9445152e25344188827021206bc3ef87c50ffa1c6425393e30d2204ec23283e309be2afa0f4c6350df21b942ed8a4315322b2c1c5865d06560424291926d0cee0aec41888270fbe1ff4253869108ca4bac56641e182824bf403f88f3270a12ec47d88db11da239447888eb0cba042482486f51f7d050603f84bb0bb64db44798ad311b2028403f84bb122a2414473890b0bb6210a03fc2290bc605a45f686dd0dca1bac03f8631066a043c9d481e9057615347178583256e0e1c0a08555058e006c78893370d820d7c0f08a57155e2b3c4ab84770e7a2d641474477827a1384a3b428f8dca176c3c887bd257a109c23b8aec83c31b7437283350dd64ea45f6810f0bc638bc0f48555058e006c78886c109c24cdc1af8849256e) (ReplayFast.packedGroup 6 0x3a8c13190928473168c69241c586ca0af4a0e87952829009e07384cb0a9a375c25785610b91001e02585890732009c2b681c500f616dc3fd874b0f56001c2359492811324cc4634005883a001420591390472020c0438259191e022412a84d28113001420e8089226e102c89c82390106021c12c8c8f0096134e38f8dd28113107420b80052276107c89e8539081644e411c8083010e004c12c8c8f00be116c1e0906f011212cc02481ad018a374a12ac41d000a09540449137035642e2044c41d000a102c89c82390112425412a805f20de16b485c4239800a107485c84d320de095411c942d1fed08e620e8005081644e43a787630472036c84a471f82664e0a2d6c20904720a243b2875d1605134e12a856d081610740029139082e44ec20f913d00be44dc85c85f70356374c7fb90b9285a085402f91370b121d4438a85ad0a72134c061845a89a719c412c84c102661f2c26983f28357009c0d545c98e3e06b2268c5c109a20fda12ac41d000a44fa06bc08307e500169b880051e9e102c20f80d7083e0014585841726e23d2c7a68f0704ea172412a4b0b800a102c585808d26e23d1a585d3711e910236983877b0012002ca5583c2800b001400683aa800b2c2c6ec806101da102c20f80051da20ea4a4583ab011a3be48a7400596163764205841f1da23764076840b000a3d0e1d48ef98aa23b6e1d5800b07e90016030914f0752522c00283aa9da34c542558ed122b2375c8a84ed19da20f448a48dd722893b462b6931509423b446eb8edb1ffd3b462b68ffb1da2451276dd1491da3086c97e94929bb71c441dd4dd98816107c06b4dd78996120a06bc3a9280e0eac2a88ddb1bae002c06b8c231bb139f617182f505f23d0a6decdbd05c20bcc89a4dbd9eea0b6c7a94d9983c60a7a6a2c66524d935061b886350d61059609e836b02c934be2a885610ca9095610d825497e326ec15988fa84730a2411c418785b229c2060c61301aa2fc205dc0bb030e0302692c703089a53aa688c2a3013a02f2123c2e51fe1045e12382490036045a67dc54f0ab619523c0c3650f010a961238081054924560ff82011b79177e48a906285570aac2ef87032422114c6cc4cdf899a11f24adc89f12b5045e2ac8561059e045a64bcc971e023b4c2078ef099af1cf498c42258b4a0892662c41508263b4264bcc97082210749244c97a3ee105c8f34c7d98fa104420e924498fb47cc20b91e2821b04347578eb307f23ac2086c10d22ee0ffc8ba410d88220432264c40f099131b60bb828498af4a2c8a182e11f092c86208841d209928dea208b21146d30861c8870d0bce1bda089c38f02263b6c5d9c66506412e569f9817896bf4d143034b139b7214e441a4259962609fc12c4b1399be0e341c894c31625096666f838d04b24c24589ccc508162e5212cccdf18da315c5898259072227aa589c1d30512315a264c3a3108a10442068ef8872b00ec06c816d024d057e2f093cc82bb057c721815d1d2501e603c8c20835702c42644079992e06ac5af85291a4a335c03c8e7d1a2101e60d58b5f1a4a335c03c857d187e351203ccbb300fa06ac5af8d2519ae3e5467d8395006231f40e0925f0eae02645898007009a01e461f8d2f1a8901e603c8bb89a5f2c4c17c94909a4b2ecc20e8d40835701845d981ab0a4e06640638d2f1a220ffc22d8d249a5f350420e8e7719ad33f61eb8bb899e315f4678884298fb35041348c7c962703540698b12992f2ee410a8c7c9627325c72b8d2e96031bf4a0447e381aa124430984728fb315cc10d8c4927be35423c0c32b057a1974349946b0f021e448b747c789de50c49d1883888ab1f8c3ec43b9836e05f205ac5230a4214945a180b509762c4a05ac455168602d42928523291633f425c8b010f8e32341dc4cfd9686142c7e44cdb82a233f25a1c51f0a4a2b3a2fdc83d1056352a22ac5fb08a90d6628d946882a7054c350835887732d0c1dc8cda96870f4c1ec8b429f93194405a4cc18b021dec00785688f8f1f1c1e983cd19812c2e2a983a88ed31da45854cfd829a008a641c69b09bd2d860a992e496931c2428593511f911f1e67e83c719b50ee61ea8b60816b0ee420780b526211d4e25584cb1846158423e45fb8826105c5d844559a7e10545de43b9877202d605a83a887734c5c67040b58f8e02d422a85530bf60ee469845fb8756501c0068b61262a0f3c2558cfc88ab0f641e6854f07720eaca038009169252645ab43b981ae0eaa05ac7c70ea6115405a8c27082e2dd205ac553016a0eac006803f007a035c5b78b2b17560be498a85a10e9e1c441dc84ab173502d605a8417190511565db84171a9102d6292851f0bf650b405a845497eb08645fa532385f2168298bc411177911b629085230c2611b23e3c7c719c24c4620b8b968f8f10442078bbc8ea7354c20b8bc28773149429183b88b3f08642cf445588aa1f1c3a952fd8f5e1c443ac88031892175460852f788a610fc541405f80be4bf2975c6630d19497692e81f8a5174bac17c82e31e8924ce04a89329b474bdc9458da2a61f04dc09794a8a5fb165c1e152f79b52367c1e48da0a5eb0d44a1452eb9e1a0b947fb52dd8c460b2a969c13d068e503ca3b4a7f94fe4b0c53b863516114b0e31994d68c43189431086f6815302a4365461b8c36186437b52b58a72)) (q (ReplayFast.packedGroup 6 0x4e4444a43dd84ca0c7c42c88a106e20e041ee831f0a9209944508859110e4a5444a85090ba210c49dd43dd84ca0c7c44088a110b22244917873e863f221c18f83dd111a0f947fb888907d30e6c1cf8885191642e21eec50b16910c7e1cf839b003e099418f8db910b221b404b889109fe48bc0d885490ac60e8422c938f0a6209343f68b6125a2223413b85b0863f2244132885909fe06c41148881110e10bc29887ed25a209ae44491d110e909962a482651fee144473f85eb08b10996135888d1142099444a888707360e741cf85d107ca109c8ff91dd07922212135c5491142099473f906f08b109962a48265014e318444081b70542018473f842b110e0e4494a8891110a13f421087ef0fd61ecc3f08c51111a14a40a481ad11120f741d98111111509962a48887003e158c1cf83a110da09ac4508265271e4a541268891245e2d842eb902109fa1bf4446835f28dd09962a4826b114209944368887036e029c00f839f074222542ee86fb0ba60fa40f18d150f2a4f243758b61111a21d46da836f20421384a128349107e0c7c0658817066e10ac0b4860087d321b413588a1112a174c443839f07420fa426c8b61111a0f9488244d990da0fa445088950df617744408369086218049748813111a207c26c84e1218509ae2a480a7073e3f0c446826510da221c0db8391003e158c1f2826b0bce4a449c78d99049a21847d48875062e073c60a426b8a92221c1cf8fc3111a0f94132886d014e007c44a85d504d644141bc83e903c64f22132c86d110e39f413288a10bae4082132c54904ca007c2b1938f049a159401082cd1f51099673e886d110e225413285d504d70e7c7e1888d10da0f9488291b5073e09ac7724265910e225473e886d073e0e8445085d304ca438c882836922910996443886d0ba60e7c1d082650a92221c00f8563073e0e848da9043049a4e4c37286a92271410e443839f074244f2810c86d003e158c1cf83a1228a410c81091b504a6450c84b5043873e0e84132c26506d2410c8a4d13d11014516436801f0ac60e7c1d08631220a450e126913d96c244e61f2888c9cfb152443680a70032007c2ae8e7d10c207dc94893c9112a0fa41bc88a110ea174c0e78fee9cfb4ed42a44db5873e36d26dece7d1b7944d61cd839f1625430e2e9947ca12b1c042974b49873e0e84317454987360e7c41a8b49112242542a450b9874a14e48eb509d909e0e6c1cf85110a1621644468889110a024c1f283a51d91425638692b4969314b41cd839f08b636e231bc4d91119058e078863b02c515261cd839f0a92213c4438895087e0e6c1ce845d110a18dc45085d1241247941e492448c6f213c1cf81b91692216444680930c6d41be28684d8a0c70daca3e502f836602fc39687f124214016440869120032d8444646d187661b449d7459d8366167226cc14909b13fee8f68e0907a2473a151c84f10da0a8c4384ff787360e7c41a428ba8c24efc14547a99e224adc07287a89f8f153c2ad8b5e9e934dc40bd4ef9a4fe264a66ec70d26c924be0da943880ab017c02a40b9925e337202ac0b900aa4a4430493650e1a116a433c1b510cd17268cb904f05ce46ea180c41d1d750a6e11e830080ab02e41c88f9500aa017c2e48c8d07862e240ce8195014e153c2ad829b26fe003401d8ef9047a0b3c62a84bd09761184586865315013be602a80b90b92029c7094db3a06246041768f849413245c6d9460d9ee6408417c91ca85bf0b7c17a8dbc85bf183478e82df1e0d183616e82f7200917265c4829e89ab1bdc26a860c87bf45741ef40b99e92172405c8dcb0e162fcc30340b99372172405c94b68c1b188424140b98b9201843068ffb136a22e42248701131a247c04e80b8917b530c41a460d8b92015403b803b036a231c142835f06f626ec306817b02923fec50488bf117a139c77c4a09936a282427389b28c1b17246e584e11df226d45f9870d0a72183277cc8b9141306cc4d38693132618d4a0c48c786ea4d8a336c3230b2619b4a4747cb85da03e22e4c7cb1df23eec03083b1118e1722501ca090f02280a2e4cc45136e26344dc89ad0b9210dc91a8fc68f97015430483c30ab23234088801726e60ebc22b80c317e601c40dd839d0c0e1b843838ff70f953ffe22b92609ff712ec646496589ca13fc27b89649fef16ec9f983f10a2f145c41a4fc986ea0d3c9d885169a2f10742028d169ea7021c1fb4f4d8b860d441274f499f76231e09b8209918e4d841044f4789fa13dc4eb43dd874a0f7277cc4bd19192a4e21a8a9288d74a2c23543a78afe0e9a62aca6f11b60acc4c94317862e31526ecc86b1bb13b461f98db89bb3036c14d4d258c3a120a472c0810106171a2bbc8e50aee40bc2b6902c991f19243258568874f00e49e083a6837f06fc0654c7d93722be415988f898af0acc4d74c4fa4c642725f0cc7d1dfa31f47768c7d081e3b3a585ca4505522b72581ca45054e23ba502cf1905ba400240cc819149a0a9c47b493381460fd2104c8c71f82082480948c7842a28123fdc5e700fd1eae2bf8be08f2b029c14f47658e6a0eaa3aec09f189e1d2ea0f9210884f10c4213471f865a296a2f5c70726c917262d185ea8b5b043c9af427786be532413b8fef04e23a82269c0cd0c0d12be86182e11e7d11ae62b903084c7132c39e4255a246) (q (ReplayFast.packedGroup 6 0x2d6617880c0969b212442f4b49883e43ca59bc3c5101d2c9e17c8f40876f07340e483b694ab43547ef82e32169180e3818602945f3cfc79682e31e09284e52a820880bb01745bf491581264e5a453c88102f522960da932d02f122861679124913b408c1728ff4912f06cc8ec489586ba06b4148936a9127114c0d9931288e7035423948918bc248b2447c6eb0dba1a32132c58f2311007600e826480230044647488d80223f1a445c011198122260088b5e910f004466d488580222e52441c011145d220600893f290ff0044838487d80224a1a2ddc0110b7521e6008946290eb0044a3248738022519a438c011279d21b6008930280a30044028486980224d12432c01125452136008884c90c3004496741818022060242ec0112509008e00880228ad300442b448598bfa1b5433a485790ae49e2054c0db07e642cc0544293852609fc94e485784ce09a47804247848e3f7242ac1370031214e01a8c3090a32cdc6d444f18c7613e43554165833e05921d0c1b10741082627882088c03180442f42df86be0b7a264c42b0991213e0fe8914907715cc5fa46cf90761b3a423c62519bd167e2b9859e88f7149c610414d829a11ea05ac0b51999206605a8d22902702d45d247f5816a349a3eec0b51a151f0605a8d1e8f1702d4695473f80220a1c00793568e5339ec6dc46cf8b7e1f72366cc39164d1ac630e8846831f0e240c74253873a3ef47ef820b1b2d058e12b8bed10d1033e067816304a51abe8a080051d4d09ee0bf817d24d620d49b786c882c7058c13d886906c221ca356c1c90c2f006409b88488c03003c154889288ab1c249ed4163839a072c0b1934910fd058e0b18253019d058e44e80cf04a207340e5837308aa058c42b40cf84f621a2000c6170002033a2fdc6fd0a6d003e2fd81c90396345400743b7a686217211ccf1b05ae400a007c2390bf6003c357845e8473180442f85fb29021bac1db88790bf652040e481cb257e1ab444981cd0dca0a640ce835d10fe2dcc43983270676225c11c88828d5f07240e592be8c0317ec0e481cb257e17ec36786ad0d5e180442a843d114d1abe0e48b588d5b003c44746a9827a161a300c00f0d52180442946a9801e114c21f88a48c6f3ff480782d71e25180621d885088ab21a444e836910fd007622a8838801f003c2ab877b0bf652042b3801d1b7217ec36781c903964afca4086dd0532065429c94268bf72fb4432825783962b2a129c1cb0bf6094c73382571fa5094e12992c48bf7072c84545df8d621b3435745d58e0234ca2d8c4ab26b1166633f86850ded159633085988ac706540ce817a8abb00f403b4549a49a3bcc20592268a6b13bc28384fb163905760ae935289cb06c40d788f489b320646e544a79d3243a420e9104885f2b7462b88ee885310a46fa83d1235510a61e583c91bfd109e1e8917287d3178450943dd9bca0f246f743b987960f5c8c242658cbe09921d0c4fb23a10e7e7f38b4d21d50e7648a85de87371e2c3a8438b8cca0c8a18fc65d0656352a0c4c467094e06249a6430ba3163ad2183c5fb14590a8e8f68ecf0812476a145ccf71dce477c2058ed284d711240d99457012a1fc43968d1084cb119ca5142378ff6181a106ce8121123f7c12e8e9084130f943fa416583421bda0b1c14706a904ee0e085790b6a516c0ec40218d1a007e37186c2803308241064011a26a224400f8859110a00841cd801109fe006443a88890a2a04141d2830a803344d4448801f10b206c400c842b09fe14c43f692d1073e0e845b0826b1101007e443839f02ca22847e1888d003e06dc00c842b226a058c438828b11021a741bc814704ca116409d8c65266e22243e087d1046d0a2e0b18871073e05944508fc3111a00642159135112213949f7426586f2051c1dc413b8276221200cc885226a22440b288a107360e7c4438435003221647e1888d07ca475c09dc3a51111006689a8891110a0e741cf8887086a058c43880a10bc2147c0b288a1071615940108019073615741d081b109fe14c43f587bd085231941d9888d11162d84132931905a2222409d81f910fa0e9438c9075060e44ea00fc01f110d09961cf83a1190508de270839f074218b435986bf093e137c0768d76803f213c132889107ba06cc7fb84e102c621c411b801f244a223200fc16511420f740d984e102c6007c2b1839f07422d8461e824f11022164049828106be4f1a11bc84f07ba06cc0b18871073e0e8443682a3012a34441458729046e1ef44408c65200109967fb816511424274443416587d2059413288890c7621d20b2c31f1122059442c84e109ce18da1f4c31f245d0f7621e888684cb3fdc1ee831f11221bf413286a502c6007c2b1839f0742144c2eb8b6110da0fa412787ed0502207c1af86aa87bb0c7c9178ff70d4a0c7c1ee84c30a250fa618f842111210f76446831f112213f437e82650a5e1fb440f86ad07420e7c5b0888106ca21d218fc16510b241bc4468ff71112221c1f283e884cb0e7c1d086932009059689a889103621bf4284816310e20e7c1d08887245e14d43f587ed0f7a4b4440f8c6527c622345b0888102ca102c831416390ea099418f885907420e7c1ee8b61111a04fc4508691084e224437e83710362058c44444278a924a54132831f07420e7c1ee8b61111a21644508371110e) (ReplayFast.packedGroup 6 0xa9c523472385e60bd479f4713835a0e12387c70f05da0b547a5470f9eb60b8489346f785ce0b5485b443b94fa29d421d8a7a81d703ac43946ed829e052c01146e7851e2fcc3e9468fa5961a3c88283f921e51b7e1c090c48c7b06549de4629871e043c034462381461182310c1bb014e01a230dcdbd113a3c2a2f8c52b0426085471d45d986924ada02dc05b00ae01a22d5c0e90c523ca2249c3d704361eaa23bc35300d10c5e18b84771f5a124c7be4477890e12247c2431788ee3eca089c0c50186043c19c935500d216ec089831710ea02140aa4599810a01a22a6c2f9130114ae7f891210436373a294c3f507e6170426d40438086225202ec04300b9099602182648243010c09045278086166228ec04325b9135602184d48947010c497431780860c5a23ac04308e90a9602182a4804f010c013439580860e52089c04302251216021854c88e3010c3f44423808621fa1f3c0430c410e66021861a8573010c8d042978086497206cc04301b1049e02181268387010c5a341ad8086228a0d3c0430c450686021943881cf010c0734051808601420ccc043052d02be021882c8133010c432407d80864c8203dc04310c101e602186f680d3010c0d6404d864e2de40ef8898808f1be415c4045854e23c2021c0470086103c2088bbe8087011c0218bb921462d4a021c04700862ee42b8812d0e4a428c0224047808e010c36f85270a561bb4a4684c0808f3f145cc8fc5009a02640178046809b01f403d8c50808f35ec7e28cd301aa010c7ca8cc3008e013409b8ca71772070c1cc870f0e9e167c605404387ce010c03483270dbe149c29586ed0d1a1302021c079015e3f140768bb901322e645df8043081e2e9a057c069064e4ca203cc069064e069c0cc813901da2032034c06900f2302c5dc92d9181e2ddc5998c2903562fea03cc0691666108c5dc812f17920e8c057406987ce01e40348bb9008610742088d2880d301e41f38cfd08460f9c03c812f16e235f403487ab04262e0a03cc42316760f9c21180ed174601e42938199034214a428985150d4a055c0bc8cff06f611c42428b9904ea338a242c02b00d241145dc85730b421d5c39c848504ea2f146398bac890b01a469b92971aa911c603489ee87cf2cb41f38b451cee2d442058b66815f01a4605857107ae242c60e8d7b1cae30b41f78bfe808b01a44858d211af6395c69683ef1929010e2bf8069008a086c1eb8745015e15fc03485270086086c2d087510e2a2f1c22f44698ea21c5460844238332069c5c780ed02710fbe2bd8b5487cf2d9c20e8b2c8763156c32942d394d20ecc532406985a604bc37385d906be2f4c03483e7185a2f2424883b10ce22ee46108423182e0fbc3b28c0a87df010c5d1807907de0f243d087150e2616aa211c04301aa12445918c39079a108c60583ef0f3e1e8c3d087c910221c5423984710c7a16ac2518468884739dc57f8423182911a637d8691174614742f885f5265d0ec603483b108d2149c376877c87cf0f9c17c872487cf01a41d884690dce0b4c29386ed17de00d45dc8c210efa19c409b8b2f0436212a034c4690dce14ac0348b6b26b23e541f38bb90e4a2cbc100804318420be401a92d90ebe4cd441983d70e46321a034c6e717a60e642958c2d1872303c0348bc91f2a12445dc8b3318421fe43cf883318162d2c2a784848ff3010c0e187f917ee30a25b5c6e717ba0be46844b2f8dce2dac17c8b2e8ebf1b9c67482f917b517662ec86e79f2e0b4a2ecc5d9185a32f4179875f17dd17663738c0505f217623afc12f05a51b9e17a82f70ebd11a62328d7b1aea2f4a169c2d30dce32cc2348ca105ea300a234c2d30dce32cc2348c89174601e460182f917aa03740bb8bd7194e00fc0824bd785a62f5a5c7c099171d2f5e5eb8cb097cb006c1264bd7883a2e3a373c2d308d2322430f86ed034e011c0ed832305962f5c37381a106b63c846558cb108162e3a234c46905ba0b6c406c09916ed11a6169880d05ca11a46508f97197911a6406846905a60b946598bd7974601e435f8f2288d3203407682bb174611a403c480d85760b4c5d180790bb220345ea846999fe11a2406cba300f24b7c169812f17ea32ca3afc2d3186117665eb82d3025e3282169cba300f2149c29482d30ebe176461682eb26ba30122ecc2d30ebe0bbc1738cbd1746511c03c42d3808e0b4c1938be5174601e43af86bf0e4a0bb416b8b7717fe187c32a85810bb230a23afc75f185a0bc45e4475f85da0bbc5f742d3864e1bb40d381db06461b7c83e8327174601e43af92df101a2ffc1698c0496ab0b945aa4be597ca315c5ea82e717ad315e17682f319412f966018bc905d23012000c34100012f4e294852b08d2355c5e98be498a333247908c589873184c30a8c3918392fde2da85b7182a3c845fb4c399cae2ffa495c5a30b4e24aa618cbc9025e300a5fac2e318052f4e69c82f9183911a62348bef17920b8c5e9446988d2327c1708c2c808b01240258044974714a45fa83f1174530862b7857318592fd65fa8ba397462efc2048d189747107c2038ba297eb154429483f325322fd4671841f17312fd620c841b177d2e961d583a900124a925cac219042e3a122a1c50b0a85062642087b7107a1f6c0c44b7f8cbe528a5afc1371db104c683d82f91fb1048604281310241)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ec03a82511a3a1b3c0d683368f7f0924057837e8db315e447946cd967620b41778fa68cd319a49d4464d810a45322e3c701267e517a156c0850499090e37185c681e70ab41218251296e0ab412192d704a22a1412180f30376397c5bb86090186183e091892f069e0a92156c60f01e6090c542825116ee397c32686070db604dc091813304560a941a4834f27520ab4497464d8bc63854a6e834f125d0fe61fc8ee08c1f03cc121949a8b8f171c33442af8d423ed2136c6cd2702527c81c41698e0e181a079c25117ea03cc0b1860904da1c1c30381690bca178c5e3845a84db2fd407982430db21c2c30385e30c9a0abc307826d18422e22307c0f304860abc12887bf0c1e004c5c4464d97ea1c2c30385e30dca03cc0b1888d048609441168b250c9a004c677824b04d91b665fa8b7701e6090c5428251296e08b411986d9070a0dfc0a3833513311b6612180f304a22fd40b494b7045a08cc67786070db22a141368a93186d2c961168233164a07e2610c2510026092c72f4c19a5364d62389c3e726290ac609a812f02f5099e536863515e903ce07987a70486094472f94dd0ab201640d6860f254d06b6128822d04660cd415840f397ea090c5428251035a0cdc07985e3253a092c00580130ef62e2413392a6832f065c0d480c6835b2a14128837d17ea094454283370bc6090c72f8c9d03590cde3038707070906b65fa8243150a094411682330e260c5419b838502d206b2389c1f90f2616543894c17803602b2337c3990ca6153c3374bfb80b607c25facbf5048653bc96b4bf584863064681930125ae094411694a104da0ab49d54bdd80fa0a5a597cd0505992c960ed81d3062a0cdc0b48078953b1adc5ee499988ea0ab64cc819505590ed6a24847c8563266468187a7036e0ab6a6e8559052d090e1218e5e81eb15cc07a429f8dc60d34190427da02e3fcc1728f0884cf099c137c3b5153a0f5c13e426980ba0f02121c2b1050e003c5428251182e4d943838bf504de0a440298243070a06d4314887504d109be2f382b1053e4a44055826980aa2cbc2ae8b2504de09a45fd424385622fd402a8c1726ca1c1c14893250a9e090c15683af0bae2c94597424397ea305c9b287070c120a1c0078391150a094403880c504860e0c60ec875125d0ab64dd82ad11f5303e2ad931497eb305c9b28bf50e1a5302307cc69181e183a5facc1726ca1c1c542825117e9305e1588a8504a2384c05381bb26ce4eac0388243261211646108c1d0c5202141268551182d308612882b11c26029c1c88a8522ae24ba60ed3250a9e305e1d78b12979340545e48f62982b036c5894c0f84ce0f449e882691cd5099e133826f18d242943074c0b903e177a602c07d03ed2fee5fd8e68876b3b1c76783d11ac50ac61589365076a1c34304938f08b52efe5df92549807125418b4ba7862e12648f843b5856217ac1da4895912a2bd257fc1b325610ed65d38a8504a20e141bf807315fe0ed25ffc56104992fee73583c91ce5241e0d988970da6241a553ca6315822a9c55f4aeb89da2bb2553c4e729c525ae5538b7f15d5019e3b3896700ce25aa5d3c2b10bd60944542822d052208cc1c88ba706fd2bc627184f915e12fde008888e97eb381c1c24bef81ce4c525eec6bd00f12f6e84c8f9a97af392c72c84031c9d2f565ea8495092e46025ead17b0932467a5e9cbd31f0236341e58f8e97a72f4c1eb83c91b052f4e6c083d11eed2f166f4919307a2460a334c66b0cd215a2121c287001e0e44121834f10ba01a2158c2b11cbe2f1411581e505220a1c0078391150a09440398123026601a41a7888106f917062e08078978b04dc158c233067608b472f829104662f141c88a8504a211d41a78085049a15442b082b104a241ac83986530c72215a5e2c07517892f26170912a978b2f141198251067605a25e3c0110b352f1654293930466029c1c882511c0e2e9c1be4bbf8932125c8f74bb9a012404c1e4900a95ff0a1c007829104862bfa5d6c44711c1237e9c388de974f0d3c23a4ba38d061a2c03c4b99948e092a5c7ca63152e0cac5624b83810202b25bcc3d322c12dde37086f30c0d2dc672080fc96d7426c8534809a5b6202470683c91c2d2d9e8b68de107b2459a456c097012a22b2596c11f025201a2214c429165a469a5aacfd11d652b265648eb696a7036c6dc4b51911e51fa5a5c7050d852d1e37186d90d192d168c68b451b3e0f648164b4587a60f546d44b3b905a3c4a599c3d100cd2cbe4d582ad11d52cb68d883d71bed2c8e8b882f91ea91d163a291ba95ff217425144b389660f02090c08102412a4e18794a0950b3b0c65b4a83889e29b2523c085125d27c61789022930301f40fc492f8266242e091806891e3220403444af81ba008a123c4af048d232e4658e750ada39ca465c5730af23bf2451c14702f5227617682f11fe122661768fe6912b0cac550487f9fe249dc89146f1a50627ba36bc6f10dae443a432ce71287a3faa138cfe71d3609c486d4861832e06a4065482d85da0bc4827480d854e28ea3fcc27f069e0a12257c2f9095d1e7e465879e8fd315f401a8cf28f43261c4bc897d12fe260c1f489748f3f5134869475f810e020c093474585f23db221ac9f113f610d44f941a7834e0b3221dc43b0e8a10dc549474588762a142268a828e4b) (ReplayFast.packedGroup 6 0x24de69e841d175d1e5ea668c8083fb07f40e9449b82a20a1424d815106ea51c449b845704fe036c4cc871f0f2d2666385868d0a362646a45883493071c2c346493782a2126c1c686090ff2030c497449b926e126c22b804d10012516051824e926f115c24d81510e3e09fc06d880100324c942a783af1d1120064dc89a1134e26ec3c089928f2f347422b815104fe036c744937126951dbe86384111d21126e385860726ca2ddc0a8828504fe0e0474681b70146291c4004457979a054422b879702a2115c24d87070c0e4d9409b876e912326944ed94d513991e261e3907888af1e2422b934e8f130544142849b0f12054409b8d03032e06ec150827f01b604dc11682970a9e0ea444847898936054409b837502a24eac0518d03032e06ec150827f049e156414b822c893704dc681819703760a8424d8bfb0f120cf2448c51b10691e2609b84bd10921e223c9c2c9022a0b2a3c4c9911385126e24d81bb026e0494150815103761c1c142827f06ee1e24303476f84fe08b474680130f25126e24d828502a10826a1f8a71212a1fac3b787e1112208245324891926e22444a2420994e60824535449b893614b40a88983032e340c68e8ff903764eac31080a3045a09fc14b80db0a9e15641d4824f1f9220d24c1c0750937126c4c187070c0e3fe419e85e30bca2d624c1c49b02a21c1c09b83771a3a065c681862103762004303458d8b1a359c2018d6e8b1b10742028e1e894f129c2c64979810a093a4b5d1f1174e47a418b449b867a126c0e481371699126e09b860908561c2c0dd852d111a181c9b281f30bc6212409784bd1306146c55989af178e14c43f787db0fa225e41d18765093625ac31d899293070544463880092f34eac441c933106920060a88d1d10011dd61099054894f129c201840b1d29163625393e71d410fe661692fb07f1108627e877482a30544a798882815f2dcc3838b7728e222345a880af002106b64348078818b0314061806882a306b419386090856115c441833b066a1084383936502a10fa6385888c82a30c9c0a881ad12f210ac22b83e912f60cd45008a1913de285432e858c92f34f2c441458d8b1a283a1f4c3390676261c4bc897512fa25fc1f484bd1305108650a8a01143227bc50d865d08424cf47df488382a206b44bd424781da091a42acc3314350e0e2d681bb00b618840fa4207873a3f7c6cd82071f8105460a8804d02a242141c1484f9b462f4c179842887070e0c427830f02a207ec0d68fbb14162154097948b1b461f0c5e982150426377417089ee90ab4c3c4f7484f83f60cf40a8804d070607ec19c947f0a2f179c513439d873a213c10982111b610e0e424815182a21c1c0fd885511b2181a0a8c13703f62154a4481c900e201b4441810f02a24e3c0538621010a16ec59f887502aa0394a38832082a304b4441810f037601b4038885503f6522446c8fff026e07249cd854f0ab2182406183af070616ec0a88999110a145a600c32f1431220e42a812303f65224038806d03ee07c42ac938f110618820fecc6703fa3002630c34d0595316604383f298af016c0fa4a29884a28a2266c4cd0a2531463808639204a493a61ccd33140130de34e933698631b943634c21879a3862598cb311842407c10b8dfe984308641118d9c966345b4803821b1bc121e624c84912351039e07384828cdb052c43c420b83a619b410581ff166125564aa8a18967f0e34610466d83a62cfc1008c0089ef3eec336407d83a601f209dc3970275109627b8424985b478497d8ecc98531c2c3054b99a9ba2e62351c3d11b490546029939b290e156c03e862902a2221c011814b0d453086376892e97eb033c0be817f00762202431c82d12810d9e1b3894086b70d6c0a581a706ad05460a8814f0d451ab6356886293b337b48cd821b2021272e4da83e91361268e3d2879c882b0b3461b43fb882a0fec2068ec89323268c4c889d9139610b40af4bc789fe13dc491404d809a514a580c50116012efe01b8e3e89bf4c5426f48d98bce23625c4cff104ba424a1c1c071070624ba5c0c38d00d11c7e93f871e835b06b43044b59819e00443614b3b897a3652592c495177d25be271896e8ee31dc459283d907aa45f2592cde307a637ba56ac3fd1dc52a1661f868c870701b443a86ed0705266636d91cd0dc249049cd810f0c5216ec2ac8f5292bb0f646d0490b879a0f3c6d4460fa7aa183c90b83d91c2d183e1e683cf1c71170e0148b5884e709cc88741c38b8609220d6cacb04ee070c0d6870b04a24d9430385e3298a4d520d6cacb035a070c38582510c0e178c56a44b380ba12cc03441ad88ee09dc0e1870b039622340d682510186031499292910c1d11de0798b81190209d45fc4119871e046423b929a8e3f3be438f8a708f7f43846df83d721ad0cde7f090e1043636fa0e1c7bf035a09440cb8d031a3a09dc56581cb121615642a885610b7e222419b94710e0e1e9c0e1837f014e07d41a4832510920cf477c879e92172b2c3df825115a9220e042824d0496052c2f388828f7f0314061827715961efc1c6834f12151efe565827704a251c45bb837f0bd61efa479cf3105f243920d6c1ad04ed0dce1b98a72905b0db41b7895c84e303cc138463181e618c213bc0f304ee3f84749827521c506b60d68aca84ab03cc12a41ada76a)) (q (ReplayFast.packedGroup 6 0xf042ac93048773109c1dc83dc811322b40444ce3881e3ba42478e5089ab338c57144ad895a1352671c539196d337e04c94c095072a0c46d4cdb8d6a149a5fbc1630bc617945fb415382a6144a669c41d1c11124e6e38fe7221a124c8754887910e298a213d17d084e378a666c08307ed32de65b8ccd083610748ce4ccd9d72106475a4cc9812a025c4554cc58d3a0df2661c9311983024c4624cbda86e301c8154cb7a2fe45ec20f8eae81d303a44d54cb387ce11f24e3c211043a369238dc71b135525564aa897a86670ccc1cd81d69383271c9c889c0996301f462b432380be0c8a600c3a722c12eb635f851a9727117c36b489b8132116a38dcac5065e298a323cc0113dd164e932889b175a43921cecfe71b8e085c866425384a6081c1ce8d92816f02dc38d90cc86471ec41df8b930b260c8a168c0e105a119061a981548a8f191c2a38640990f0bd48b34c2d85764a6a601c09911b92c8e5919006975b0bbc7f0496f81c20b3a44dd265218914d629a84f912dd221e5638371129907be33281ee90f7451c89d83c922a907be43681ee908b2b142d28ac2904f226c1e24365955e0d9457b474585ea52b2264c74520350fee42284c9198a47bc20b8ecc87f321ec413419b87f20fec0cd8c868c37221c62c401d95422bb4572801d155d07be0f7807a85bf0b7c30d4b51910a407a590cce51641226e97682648337106c44d41938336064a4ccc17502de01a2437c2471339003e079800e8f2b026481980cd0f29090e375824285532eb4782400f801e216c154886e92d7008c070c0e113310c5e4b58317092e2d425ebc6ef0dc21a3251dc0b905da2f5a200ca3b13250c2e8c5830b185a10047584bcd98062f32511c97d144616945104bdb9ec2404c170912897af2f5c5ed840b083a3de20f7c1ef0ac90a6e14d827e995f03cc10a83a6995716f41f844879e66121c79b4c23984615846eb4b81853a3452072cfdb0c3e03940708b810595329e44e8fdf1e5e0be486a499d94e226744ca85a514f926762d4899c993f0bcc64f4b49994e3a545a490ee994f329c20c841b1d41329e88d841d1d393286565834904ed327e17090b6993b3f841d390d6964340a45908e6e947729bc1548a3a992b1c143464c8f8c3e19522e0cfdf1e5e0b8485a45bd8b7a1702645c0cd272640ca644c4cb08fd321e765840923ad227644e8f0505de3cfa5d6c2f71fe10fb61f692f71759320e10f8211209506de0db88c6878f0f1c7c7489991323cd2639c2c70902091a1ffc3ff1fd923ce4798fe098c3192c03d4aa7954e403a619cf3505f24442517d4bf1e210ffe79d82f92241091e1238a2e87fb30cc1fe83ff1d410ff620b83fd1d3130ce74d90ff0816443a1ffc3ff220930b68c58eae92f300e44bc4c038b522e2c57c4bcd971626da0e8d15312f207425bccb7912b113462688078977f143c0bf438b80d20a441c5466b8cd64e6a5ddc2b311e92c2e58589ae975f00cc5df4979806200d47254973828e25e2495c2b502a6530a494c92b12e616a44944ba7a2c645b41e491609717169c2d189b896f3247c154893896e74bb403e429da912014ca4380a70539221644282f305b63d3a442d13105c23dc243fcf3b1fda0b8485f4193832605e242bc85710fd170e24885c2831313b40c444f18dfa13c242ac0f32191033e0678884884706d4211406584260192426c0f3211d0fe621583f8905b20b442a44d381e6134a40dc43710350dae284836a84f3058c42641ff81e609e20fec1ff03f92c463138c608c430e4431045438e12150a34fc43f2719053634f814c9607132c2a883f70036154c241407d83b601f2060c491018101960158064948f1be46a047c786c61f1a513c3652565075628781d486d70dac969475b841e1d6a066c0f30199269617982f51ec924ce7f190f304ea3a52446c0f31e0a3cf413a8e428827104c4d2432d95360cb456f464f960626ba22bd0f51fc60be479943838d9a51ea074c8eb054e290204ccbcd08ae03a49aa809884132bdc2818ada82a3033c43893fa813322346818457071e347431080e9144e0544a388ff927520c940ed838300be153c2ac855b0132193c9d580a31a062c4449980c9085608241ba939e84130d7c1c092e30a3613741938a47261e0824536488d88ae03a4a38813727510fee1fc921f1dd610148f043f987f60fe2074c0e90e1607344468a2708ae0e3c5b98d03070635125b9c0e90e1607344468457144e4d949cd8d44928b09fca5f824e81d30544a5f94710c12115c0878a27071e054413f894516e615642b08d0327560e0c02c92a901d21df24a2c1bb04fe2dcc9d582a112892dce0e680c3018a16ec04288751b5d2d462458c0323d52d365a68ea127123a6a5a6cb4d21d610748874b4d882e1044879449b9bd2084c807441389361034209917e9567004c0fa4aa7842a464a523cac5154e2b1a43ed1cd10f9289e22b833529e5126e8ca91770832464222bc49b08ae53ca4e1cb7922d9126e4e1871f09361c1c22b93650c0e178c2f28a2717ee006442f49db86ee093a4e6ccaf04b210745c549c389361c1c30385e308ae270c68e93ab269624cc9b88e889387126c38381510c0e18245bb936501860a141bb892f214209fa4d2d19d22f6103c8c8499981ca01a20ffc1d303fe08145fc493784b224dc20c841b1775) (ReplayFast.packedGroup 6 0x3ee2662c66f00f1069e0d382cc93b31b0466286c889db13b44ec4d278f6235142604d21865228021d8c54f0761316e34d944886a702141a98bff12dd2d468dc894c95d33cec1eb8d7886e720b41b94a23850a40cc1478ae904ee288a1b9c37313dd2ba68788e9f083a447a0d3d347034d1c3e18e83210b2a49ea161c1cd058621ca31bc70f0c6d1e5e3cb825895a72b2c4bd4a058772368c1778a98910b22145028b5095a3349c20591da954b281c1b18930938b08b40e48d38937b26f47678efd08323bda4dec9bd23e6106c92949bd883e10748f6464181321164064436186c20d9a070c38f0c520384320422fa6b208ba3bac9bd0b462b4c5528ae902be293a33bc6770ee91b662b9856f0ada417a2dbc6d91fde15b47f640018b6e0002320c0850c81270677b9253081648aa422c1fb1089262ea5f8c5b128920164c590b1100926f65688a4d1546057c573426181320982422cbcd108925de09b93aa909b26744268976900b48649078f8f100a40e2336c9bd138a2704490429d80ea521c992829d0c421564156414f829e19b24f4d0571f620b848ad480d901a236a21ac43513d132f62078d6e997735947054c9f9c1a38142058d62990703cc50c439fa21a0e7c87b4a3385b63cb2431cd791b7a373a1b9c37310c5280e0668eff072201e2210ca0314650826210820893e73cc464f8fe0834f36640d349e993e627a44fc93ef13d9109621285031469271e0798a0e898b441c88e84c5222d0e761ce849b938e126a553ccbb19062a9a65dd10d1fce08648664c87854e293a3bac7751c652e0e7f390db05e63cd2279cc8714d903de27980f691af011446b480d901a264a54acdfd01623afa499c215044235ca27cc291170513b66908e330432369a047c721011d139e27384f9152a13b4547425b81e624ca000c25b000113ce27f84f296bf036c65e436f86de32ea1f4c55f07d126962df89a496b3138441a44af839a12ba033d4a900cd0d0ea6e83428cdf1b6c337411382263512021c38d00852ad65af87c280030b6c00049718e0a2d6229ac705291903de07b853512e1139e2738a889297024405d436d9caa3bec2488ef286c30db41b0894a86df0d841b78ab49b6f3d548b5815b1d592c8e6db906c86cf297c1b389ee93e303cc4f749a5852a537243ec33521510bde17b84470892233a17bc8cd089628c20f6d42f03da1bac43e42eb85ee381c17589f11e150bae17582e91e390bde59189a5202e0bdc7844c878366236a2e4cc870b920bac177901a990f1724643900e9803300480349038366240a6fbc45f161a0e0a6f0cdf71bc1381e17682e705de3dd26ffc093127117f637f85fc9bef37dc79f82e921c937de17582f11e61378686290d505ee3cba6ebc0e1059113ce28484f29bab0f449024dcb9ede407417c91c4803b007456d4dbd85f2365a6d4cda9092e12247cf455d80a615726dbcf1f05f23ef26d8cdb11b6b00bc01a8e6e9b633c4c0188e509b5f36a491b84911f4136b68898f39092244726d4cfa7247a122c9214da19b4244623ecce23208e480c3ec92389b4337247f587d921f10f1e1e983c69213110c4844d9f86220d3403c4d9d9ece0be48d74d99871a0b22584c23f05312c1e58385a51611364e17c8bd29b070f246ea4c25984a34b669683d307aa38ea6bed3d711f535ee84880ab07812c767bd8fa307ae361a13cc27900be153c73144f389e62c72399c849061e305a2f8c5f120ba1ccc6d64c17a3a6091a14cc73f053119de11082151b4d0c5e3808676820b14e418b40d9a556036460b81049acb088410a8d9e89a314ec2684d579356355c4754d47a09212b6245905a805b00b401b8d7281bf037c256496b83b6074c0e5829103ca08fc4b5496d861e351a16ec2dd193e3f724b2c96512da35926bbc22d066a26026bac0b32511359e25584809aaf0acc561427980be09e4834829897d3078c116440d881a4e2c885440d97d23a542068e9a9aab06740ca81789a97389c7f3910d0436371a6a0c73f0d9534f67f591190436372269cc873275534de10d82031b6d34b670783d923e9309692391e707ae38aa603cc2506792ea60b9816d00d12dce53e844b11b92a4617982f51f092a36221844511812a1e22588fe93cf2dcc0fa49e593ce2792496c5050a0624b2273ca8d09ce2a1a27cc4e309f22a42312c1b51a590d5e603873d06ae0d543128ba892db13ac282896c95d72bac57b497192e213b44b64d338d3a1472696c17f261646ca695cdad20ba083c7e64d29812602ea019c0331cdd1d1680e8f0b02b6399a264c4c90e8a413c17b8f129a4f101420e92308c8f191c4bd46698a9e15642ad91b30cd1348e9778e0d083e358a690c21704464152564cac91a3f12fc66f4a99a5c22a648ea83d123e934665a9827e9a2b11dc4bd4d11874a193a685c3c1077133267fc93368657299c54d832b15bd0cb619689ae998733246614ac98462342c38f8d1101321dc456483b908b612ec29c83dd2315344668582311c5e08c410389aa9a1751c49204935919a024c49a4d09874a3fea294c0690e26020c2944d058e02384467ec7010ce933de0408b2c8c8b175c32243ef87de435244ac89514d933ce0798a0a99df1c7c571459981021662674c0dd08e13396339856f0b852026404826f083e10747fd4427871a51a465543dd877e))) (q (q (ReplayFast.packedGroup 6 0x2fd212bc00f280e003c02c80c302a201d41508c1d03962b2c12b42a1801e01b40dd805900e2033c02c837b001e030c03a8099024624bc4cc88750aae159c3008655173a1ab2134c1b7273d054609b800f819201640a881030202003c1d685571a71054e7d48152801f0544007826902a10a764228bcd1355099636e86e50d85054602c80991a0635d2052c3491bad003e13280590202040c04c87a71a0634e405180a502a2003c0bb8b4884cb0164080810304c909a602c810102062712132cbed1a71083e18e866b2751082e2128a28840b1d9c4b3821b041e3c0c695414f84ca0f12070cb5114c5031e2c68c9e80b30164430805903764b9c07082c3280e04b425f8059018e053c04c85ed154e17b44d589af074a43ac7bd829d16f1038602c81bb25ce053c02c80c70376082c1618123280e038425d8c3b019609a40518aa7040a0a8c150420b8132053c02c80c70376038425d80c90246501c61d80cb04d2026c18582a104160cb2150c1bb019601c404c82a0865b0cb44d589b7074a0a3c8f185f30b462242185c1bb0196028c06494070547150c76840e1829e016406384c102220a8c16180e11a4e33ba161c05901910a8e9b894072695081604c80c9290e08146228e030edd08161478583043e08143c4907685431c3c1618a22841726ac4db84371359081ea738633133d016604c8059022b12fc22c4059818e053c02c8207071e082c03680710186501c49781150a722fb430d830b05422f0410f8dde85430e3c497807100da0c0c1db861b1625045610580c3040e043c1c780c70982349c0e485bb0229082e1038099029e031c0dd90a926e2190429c8323210a082c6228b4884171f0c5858b790a0a3422103c0c7029e081ca03820b095a14e47178cb6841712b429c84bb018e01641039407018601c4036842b029e02641058b8101b61c7c185420b865a2fb41d28259125e186c3ba82a2840f053c06381bb096e082c1cd8e2f040e0a846818bfa896f02640a780c70376190429c839b124226fc7178505219e0a84622439b8c8212ec063814f0376347409c937107350cb6073832d161643421cdd2ab0e3e342a194ca6706522a6a063c0c7097e04dc32041f98d3a2d2a063c059018e522c09b8641182a09fa063c1bb026e190425d80c7019214fc04c80b30146065c09281f90c42053c0978059050a09fc1af8f4d01b632c436084dd109219b406d8099073627044968b0b139d0e6e073839b13ca24044ce439b925224844b185a512c10a76078840083f306744bb414fa9e601d406493ad014e029405181a900b212b429f8075050a09fc7a68d76822727a42fb91b6818b168c33c4059813207e403a8113014e016481984bd037606a40ce8269029e12fc0628137037e4e6c2a783af051e282a0dfcd4500321e820a7c05903f2044c25e81bb0352067413480a701e6031409b807500e201b40a781bf051e00644d541bf814e028c2378aca80b307e409b80750132016465681bf014e40cc32390d084af072412b405980b207e403a80c5025a04dc03881bf18d2029c0a780a301e6026414e8651194e267214ec54307e61a3a0dfc059018a06fa130c39b0f39039e073905080b307e403a80c5024604dc26080e100b2217a12bc01910b5038603a80710376072407080a710e6017ca4392070e1d038603a9489039201b42dd811503ee4a042ad859501c212da08ac05f1391016604c81f900ea04dc00c80f30982031409680710226029c40289ab029e0a3c02c84ab0a9e0b1c00b8873022a194a0a7c77b15961544a6e4113818a4d9a073ca59160d03860dd85bb01cd03160fc80c3025a048c09b807500e201b40dd80e1097a12fc062814f0392522459f85bb053a044c12b8a0f280e098212bc0991915053e00c897a818b07e4070812308ee031412b81c9029e0a74089837d0c61095e0fc8071024611dc062888301c204dc00c8257024603cc25f84bd018604b403a81bb0b7626bc130c51512ca0982256c09908b103860fc813700ea026407084bb191a12b465686b10392522404c8075195a501c091807100da031430d87288d6300643ca90b121f512b60fc80c301c2501c25d8c8d0a7204dc096812300ea01c403681bb013203cc23b80c5095a00640e4861b178112b607989ab139e3f3c5ce86b1095a0e9479940e183f204dc03a80e112aa522442f495583f2026403a80e1195a1304091813710be031406180750392053c2dd829d0a2a25944e480552231217e04c8cad1a4e1e544aa90d081c307e40918477018a03cc26080c3026e06ec42f81c9029e16ec14e851512ca4a6c74e8feb01c20974846485f83f201c40918477018a220c07980c3026e01d400c89ab10be14544b290ef074a26ba42fc07510be16ea4e4ccd72535220e3bd8acb04ee1544326480593a226fc4e489d51246274c0d885dd094909865ce86b1209107e60fc84bf0c8107e60dd80c7014a34740fc864109760f04402813926e2013413087c31355201632084bb019214e429f81f9025e02640dd80c7032e02940538805037609845a4480587820eaca4583a9001a153c2a88a530e2607d4a6e8849159620120fcc641046606ec0638335019214e405280a7045a07e42a785590752220a4ffd2c3147227fa6b2c6b90d6605924e7c9cf13aa274c40d89c8826304c48af905f05c2) (ReplayFast.packedGroup 6 0x2144351890b12b91a8e35190348ecf1d9c8c283cf1bdd1d9e1e683d91bc90db61b687670356122c77a47678912125c729475b89123622394ca570e523c7424590528e53122424b8f148e47431487082191fc10f4e6c683d31b01156e2ad854f19b11c3e562870115811a865608453158515ee2bd904b0ae240a22bdc5730afe478a2b3c2f923e9137614289db04fd13360078462835713746c88fb91e7e396c7db81ab099a3e4a26ed40709ba3e1203bc05300ed13767dc841d1cb51336266841d1f091336046840b1f3912ce2b983d70091030e6b480c31dd9116e8fc83d11c351056205922084d309a492583d1241908de386823686d308ac03e942086bb05fc26e434d82fe24c2121c24327510bf64ac93e511550b0636d86e30dd6060214ac1d3071a0e3c1c893c321ce0a541448c5f18a631742fb82bd15610a561c783912786074c12f82bd167a326c64c856d0bee1d6a12fc38d072228fa0d6c0f310ca3a7413a911a834f29cc1bd894083370ab40bc4153852a09fa085c36f14e61a94667836914bd03fe0408566809f051c1c68163097e12f4027810102062cb439f80ff02ee054c5af848116c2144c38293ed035a0c7402b8d45034d03fe25f800f02c6013c0808147071a2cb4081845b0e7e4dc4097812d036a03fc93483790216351402d88710106066a085c10b0e162b2439182968217116c77f840c81ff06d41ba930a809f013c060c4bf08b1013e25e84bf036a042c24088a302a60b04085825f034612f42408fa9097e003c47e8147071a0cfc0da8671099a0d742cc86cf1746149c98e9407009e30a406082fd01fd097e25e8481071a06d42428bef055e154c1d48b52821712fc00782c1028e0e340da834d034224bc314810b02f20e340a384b311fa0de445185130d422d8406d84150aa60ea4407825f14150d360a381b502f60b0438783790346026c25f800f11fa0e3427085130d422d8404180db10d62e8c293931d00c2013c12f8383185227ec46189fd13e2224a160c1b5118d030679a90cd222243ac2bd849905e200dc16080c12176120488442fd897e003c58684bd071a323409b8fe5051e160c06689f105ae0bc443d82fd069a149a07fc0cd01fe2d02391ccfb26b506b6385838d186e1acc324864b0cfe06b2387c1b526c51b1e6f982e31ba11ac635f8c94857f03b415f46ada74a20920e3c613038d19b695d917921cd19ae10b87ca8c9b15f401582ef042e075a234c573043631241e88468861715cc10d83d100960c2a320c3d1182118fe3328c948a83457c0028eaa8a23132c15a4003a526000a043c087125d0ca63838e12855323cc39182a8830301e42939405030109ee586944a803f1b6c00f4201865226ba0dcca91036d012602482010615037e13d851101be1c247fc86c081bf037c28881b90a82188425d8c0d187a13dc4c8462182c6003400a88a68b773bfc12343f18c9a05ea13dc1b903ab003c22e40dfa6e206e42a087090a22037c363869904f5037e288837b1692033449b85bb0e120fc461e80df03a90fc62dd87090a22188499d8cdb280a0fc2310d02b00f1186ea4a93270d2e1b02300c233132917ce5a386c08b774dc4589458d806200ac6ae4567a5ea269403c45578afa0bbc31f81d68a871a24a1944f798b205ea26ec63102ba24c225bc50909fe28d2256d2b928d2508a08ec11d032507260ed81d3039231821cfcaa7219a22641cf445991361162220c61501a62dc221bc6510d6a3312218c4310e06278a218c9dd0dfe277a212cacb19422f94164440585920b2c00d8bfe880325e45d743b79a2e33ac5cf439b880a463a1b3c6dd18610d8604c88b880ef003c03b4343819a3504a5b432d8c664094a4e431180f20c4428e430b805652e20e5c1cb10ba0c2a18ec1030202072c011888119ed0c2e126824b0e7e128a161c539113602ca056cd1101d1013e02780ac854742fc6dd821b1fb90a861c48a9684d31cd471641619cc2357410d8e9e82a306bc04981608173031c10d80b88197032c0a842578daa421a0fec70504ca34cc5a541bb9f46491c17c904a836f367480c419f8a9e154c59741519442111c50f4127824e0f646104127a4320f3c71d40eb9c56491c1e8920a819f36a46d740cb8882110c51840c387a23b52053c193054a064c0d040a39b262a6203aca0d10362842038c9670bee04c2036c361154a0d9a02ccae91e65005e2ba856d2241003e00b812d001d005e00b819f00b24fec00b800f026e01d403681fd1a2901b602c8017033e4a2403692f3097e005c04c845910c101b6007805906f604dc03a8017071a1b841c786ef03fa1a344004017801e04b400b4019897e17b200bc00f280e003c03681bb00b201c406780c302a201d40658c3b014e4a2400b801925e61afc67d8d2f097a12fc62b8b99159606fa00cc017018606ec81d80cb001e01d40a881bb014e02648198ca701460a3c65c8c8d09ee4a042ac84bd0686006442640a3932a29f453a8431154d005e02c80c30376032c05380a3001e01b403880cf06f6005c6978268802f003c038807502a2030c0dd80cb207630ec02c81b7002e029c04c812704ae0a3a00bc0a7191a13dc00b84ab0f2603aa12bc0550802160c17e82ef04d9049e00781bb0186032c0538075013231145a640c3801e01b402c81bb0186095c093839502d6)) (q (ReplayFast.packedGroup 6 0x1340e3c63112f5005e09d82cb1fb61a7400a807910da2602008c1c7094a003c6a280170672199425e9359097e1c14338801108c22c34119812d150a0e7a008c331038e12940078d45002e0ce43328c950c964d5430f8163097a4d640f784bf0e0a098400881c9273607d42df804d00121184318897d0ef61b9a130c07d10b61a740e191c906b9071e00b83390e0a2fdc3034017838e4d5400b91c90c3e0cc408592b7067209843858cfb1a5e222c269842684c3071c9aa80170662042c8e4835506720c0c33884a5218a43847f0872305f609820e3c331002e042c25e8d45067219944c181c7094a431487090e51b7e4d6486c83d1009651b47f04017809e0dcc1628017038f351419893550672199418186711306129425e812d09024d641758723038d005e1628331009e0dcc6a29355067219943388983094a12f487190c521c243946df848126b2005c11190dd21b2170c4258355004a1612162d355058a195402783730b02138c214813b06624d5419c84bd0a4e04b42408ff9094a109a214c581009e0dcc19c83311662351411984bd26b210a44d544e38b0215ac198804f06e635149aa83390ce2033425e848126b2138c59890e121ae3f8486c8dbf0072212a271c12d084f0d548628fe105da138a198c57126aa187c1989355097a1204342948b097e19940278bad084e20d2198c37f06fa0b3c8d986bf066115c619c863f0a8f0e14027837e866306d43104261866200d413044e3a1ba0d5486b872301f23f820e3d0c521ca438486c90dd066215bc3c6878f100e208c42281c71b7e04b41aa44a5801e384c7368efe84af12942d1844d04ad0e0e0058382868f1fac3c88346898b04ec5d14477827606d447843b7846e337a1c1c01b16110d361c18bcb0c6d0d1e9ce834682bb09dc0ae834c875b04ec2df8cda872727d44fd84fb09c624c461e89f886574ea41954391a95e36321c7c00f10190e3600790e686d318942c243559ee23dcc1aa8f7306d23dac2058e4886d30da46bf8f0b062e3d9c7b9808d1ed211a413a8e4886d30c5ca038f6686ab17dc79843179ee610747244089801e0222182c13b0edd0a5614a80c9060a371c7f3821b0dae25ea182c3cd07b2370c6cb8a8d0b4e21249ac8dcd04ea32b446784b9089e28c214ace9b07b2357212fc1370fa5096648985d1121d08ee11e8355033a1ab2101d1110a7213120f0d10d219a44440358f3483a715e42b9911e834b226c23141978b3e1d5440882ed0ce6125c3538546830f0eb42a98c4a811f0be4047413b801e04ec37986e10722097c0c381d303b607820c3c00f02761bcc370839104be1ba4370838f07220da209dc1d317f204ec1018c7e827704ec6428197187e0694338818718ce04ec6428ca303a6076c3778294834b074c0c38c67027632140cb81db187e1a2411689b882772fe40d28bcf006a065c0e9857d05f231fc2c582030f3a1d54408825918ee08ec6318615060a190c24b8c7b190211dc09d87e518e90c1612c8c770476074c0c38c6703b61bbc3388137052b08b4603425983a62fe463f8203034a2f3c17c80350f3a1d5c39c874f0f92184c2488cf108e64a5c35284c309ea055c28c8c7a834b4dc40cb418798fe0e341c7818718c62f2c0c38c6318e22f3c11d8c77190a15bc33982f1038e208c3ac859f17f1061e0cb81a526de0c9c6428bd70ce6061a0d2c327032e1b843778bcf034a2a1412c806b1909096661f81978f2e09641c8838d076e065a144c65d062d097e30384d8832f003c0cb8b7707220e3c9e181d3139a19b41828bd7194621820cbcbb504b20e4409b819716720f5c3c44197826e1bcc3708bb50c0e074c144858b04b215c41c9838d071e0e440cb90e704be4f0c15e829516522d8c59e8cbf18dd0a5637986e1176a181c12c81d311aa0f5c0588b6d0529008e0378073004521865c280051935217e0078a02876f530c1db466d801e19b242dc6b30d7201f2428c4ab1819213616c8b34908b19cc1118d50904b03cc82792491c56491c90585f708d11d4e06985408e9b12ac644801b0ea500de0178029006e358a37bc87926650f4e52889bb054e23ea17fcb1d0e9a2c741ec83d283ff1db40ff40a79aaa029a17dd0c50b263f8437b82ed23923cc215fc2ff057e0bea40ecf051e7607ec10d82031af23c7c03bc03d00ed0ebe1d7854f292d1f96581877b0016003461141d98af21f3c3e48759103a1f940ec40018af2000240dc08307e910567a18065882a0b0c032408f806a1fa4a48808f0ead1f962eb884280cb019420584071ded1cf606986151c991916287873c80cb3b8c56894071dc62b449b88e1d1dc62b447cc904107520eac3b2948b0aa600349149233262a0be425591fd00960194881457585f215d430984910fc61f3c3e48759103a19143f24415882a105c56a4415882a3bb2337c6eb0cdd06a600784d881ff06a407f47758e121dd2200c3a3080113e602b84f8900b0e8c34747a7801e240a0f7c38f03dd1e8620e8ce286b70e341ad438b87220e2a337c6ef0cdd19a65788aea85bb0d7c16e455f8abe19a23cac00f11651e4e225843316091e2600780e88eeb1a6c9fa418b8316161a074d09f0c12116425f909f046e03a221ec37708a910ee53d8a75087610f4601476f8b32092a0eec28506e5049e0ee82bd20c103ae09380ea8d47) (q (ReplayFast.packedGroup 6 0x501c67c8d3b07762d7229dc46526e20ea43f283ab280e154c0069315095615542a2853a8aab102c23e45458a4a1dac205874f1a2633b46ed8b4e85a3149c04393710a4615142488c1b0ed60eaca038d3108161d3c1688d0d0e2202342a4d49319e915163b28be28a7f107c293453b88162f7a293c52719c2309c043852507524dc41d594070eca154c5f58d49001a2d9469a9315264612ac3a78ddb1a01149e161841b883634fa27bcced0fca33e223ecc13183e1f9460d43bf84ea31221b6c5250a422892168c73516ad0ab64da82a71495021e6a98c2b0f16021c67384190586350a043cbc31a9e09d4043852518921d3c38883bb0816341c0468d1a810f2da45e19407083a339a041c083010d09a63498aac84bb001c00788fd075215441d5800b0eca154c1fb800d0906001c22c923b243a102c774424385be27ba101c2c9201a0b2a033c067000e06d49b883ab07521d94a458f49001615442a9814707ee0ab4241825d24ea1522082c0652489019e0da81010c410176009831c800f003c033845d000e14fc9b2400780ce14e42a28243036a003c22e84bb0a7e0efc25f80df02f6051c2938327026e1944003887d0dce0edc168400781be090c033853902fe06d40bd8147001e149c1bf8251097e194409b847d097614fc2a283bf00ba055c10181050b7a0eac1d487650e5200242b585510aa6279c4b98475000e29fc0249082800f1ca409b85bd06da001c134930f006a125c3a942038a4e04dc12180670a7206d42a284f7001e193c55d800f036a12ec033853f0a8a0efc29c842b097e037c29d820300c626ba101c651121a244446f82028a7737146e484091ab9149e12180670a7211e40da817b08fa151427b800f097614fc1df84bf01be4cb4a03806f001e1944082864f178111f603385390486158a1dfc52708ba179c1df4067848614ec033940717c2037c25f8651026e090c25d85550d0a4b541ca8ae3192e333453f8673258601ac2b083a5163e2c6c23e84671ef91a16033940716251556033940717c204dc304805d048612fc06f865115c6325c0358a7f0d0a110c7f24545848614ea033c24300ce14ee286886680cf017425d8067094b203c28e80e99f220eaa033c4a50a76182402e8243097e037c0078d5703f629fc07483ab075208cc116882524b600342b585531e5217e43c9806681d3129400784bf01d202a406f8a7f051614ee25f86e0894b1294a458b4c894b12ec252847f08fa003400d856107560fdc34744a58c12017412184bf01be129428ec80f0eca2bba252ca7f222e448c3b282c70ed10efe2aa94bb08fd0a7e33987a51075017614f84bb0a1a06d406f853b00ba0efc0e7814725d90a7e12181b502f6147429f84bb01be051c0a484a500120eac14f451d974a0fea14fc3dd1069090e121816d26e220d496a8243a6e2058c1cc82430a1a14e414f8871010636e214fc0131da1090e0da84bb0a8a15642a8810302020e6439f800f02c64dc4097812d023e1ba422e853f1592178c02d84f9038e1474438817d11ca090c14f82608dd34dc41fd45458732206c9b88834806b00d42a2447782c61cfc11f86e880e71c34303406f82c601cc03784768dd3217403446e78dce299a02ec05d07811b9e5708ad715b22aac0e28a9a8dc3037c328442f801e10ba356c05b06611a165458b19162d19b631a91a285a336b41688f37091206aa321c0cd0d963bfa13ec27d0c8606ac32ec2e10a81190e1718b26868b04f41a240078356190c24486131e4e3ec47d780071f19190e7d583d11f1516f671881ab0eb6362a12ec72906da097413a85bc8c4b24c40d788c48c2b168401594a68883110415145bd9e5642b424590aa85a336b42458497222d019e03388e2827704ec16842c182760b022ccc13b0ebd021e09d80868b2304ec2cc4437827610da0c0c13b0301029e09d80a683fb04ec0fe431182760c420a7c13b029d0c7609d831c86a704ec1a940a5827602922b8c13b1bad159609d8d9e89a304ec268453582762ea206cc13b01b114ae09d8ce88a5304ec66d4527827632ca28ec13b0a51138e09d8cb0894b04ec413448582761c4a23ac13b12dd11c609d8998885304ec5f74427827616f21f3c13b19550e7e09d8a9c873304ec5964395827624ba1aec13b17b90cc609d8c0480b704ec02d405d82760172090c13b02410bee09d8526858b04ec28e42b9827611d2152c13b0549009e09d8026852f04ec1ca429582761212130c13b08e107be09d83e683d704ec1cc41cf82760ae20e3c13b052d014609d805080f304ec03c4069827601a20e1c767178906fe16a82ed1e9d01ee16a82ed1e89014e17781aa802f005c64a8535067612fc25e800f025e014c586800f1c26185c295807b1576298c6398c17103a16ac2488a0b039e3fa203dc00f00f6169c47b806308c6371a03dc4632219014e5048e131356118c14a910c802f1a2409d864b0e0a058c25e801700a601e403d8cdb0d3a15946bd81c30c2e08ac0e34053897e058c325864910da005c25e822b001e2c3423086d7037d005e25f86490c96003c0b180170b2221b49668461291636e200bc13b001e058c00887050c96192400b84bd26b212fc0e4807919b6216c34e805303ce384c2308b0d21ee2a9c89782d31355014e0078eff0386014c0f88233025a0d72029c1eb00a6) (ReplayFast.packedGroup 6 0x2a400780df00ae04640ba8561014e035c1248630814f158400f820f02e602a4052811b014d05d68d993ed0b8a129a08cc00f01be3ea413b80d793f627e446189ed13ee11242ce4057841e007c0b981770a1e138405480a5014e037c0ba80571f5208cc14b81a3054a035a02bd1b30cae4fb408c87b100ae0c720bac175041e007c0b9850f0152029405385610d2e199c31581c702374fb4182811b0465071ea0d8323139105d6107801f02ee143c27080a901be4c9c32285611f52092406bc6310869007e00f800f0152099477f80a5194d007e107801f02ea05bc00780a904ca3bfc05280a701be035c358863f0cc2071c11540d787da0782013c0d7004d007e00780a904ca3bfc05280df1bc2007c1f68c9503c3118c0f04265801e037ca60420f801e02a41078eff01be117c5868261a21e442c20f8e9a841f1c740b4420d825a08ca054c0a7014a02a4364819902d60404081873f073106660da817b08f20674037932c82f31c142f940a983324fe40cc80a90b9605e428780a5001e037c58685c913e243fc86d8fe704e64c32054c50f015106660bc800f19923a2a0bcc17901be11620bcc6bd0c16003c06f8b0d02ee0dec0528df70dae27ba052c00f01be04bc106837b06f2066410780a50d7a1adc586826113e203341888a80814b0994106837b041e066409780a7001e037c38e81b502f606748ab86cb03c60294586817913e20982132c199041a0de41bd812f014e003c19a82651d1606d423c817b054a0d2c56585bb13dd09960078199041a0dec77f80df161a0986106837b025e1b5c7f38c3313dd083e0078387033308341bc837b025e029c06f8169019a1c742f384e10a1e38545658435141e091c0cc896d19250836664800f025e037c5df845f050a09dc17b84c913e209745a6419986d22e720bcc463150105c622f8b52822f191c4f78011022d03fe7099377296d02ae0cc84e2814f029c09780a70b96003c055827704ca007c07f80790d2e1a748d9912513dd03fe194859313dd02ae05385cb001e05dc05580ff0e0a0ca432390d30243433c20f8e9081ff02ac05381770e3a4cec1bc85cb0a5603fc4f793a9022f34844bd40ff801e172c053837902ee4cec055871d0a561b0407f869b01be0404081861b0686433c52a839281ff05ac07f40ab814e05dc99d816b02e20de42e5816315961e7c055870501ff03fc1cc40ab8e3e043c31481170156108a053c0a7024205e407985cb0e0a1af43838acb18d206d40bd819d06a621ba090c20d02420b140bc80a70b96003c06f81b5021e1b3c3038a09172508365658178824305e405383790b96185c0908c79159504860bc80f3058a185c16380a706f2172c13081210dc6199418a831b14e20134107820d052211c436041218b96029c1bc8179058a185c13080f3058e1a940ab839f00f22b2c23c85b7035a215c4468699049a0c8424b812124b61102130c31904c201e4565801b28050b1e123830f194d0b1616286e502f2029c2e5871d02ea05bc3568617132603cc1238acb0b7e1092162c0a7058a1adc34c8179014e172c56581b507e10b16053837902f203cc16286c100f205d40b782c70b2a0e2602d81f6858f185c123899282f3172c0bc800f0487384c19484d282f305e412380a706f24adc61e82430b96283a121c25d058d05e62e589ee814f06d413280a71aaa1b2c2e5817906a609dc12140a78b96003ca5b80a70c620aa44f740a7836a029a1c3c0df08c50db66a3848720910da632282c6841b0834847867317120e1a1abc00f11990d0677685f71ddd0b46043810907121fbc3f587db0e32499c5bf40b585da03542459490810f02d45a18539010d098e00392aa83b30ec41e14087810e076420e841a83df472430f858506d20de40278650816b0764043841d0fe9021e043948b03b207bc16180b483df335420f8ce083b3021c0ec8bb1177a1064a458b9683b30b0c40940878a4a148404382d103b207bc5b7940716ea2edc59593230e9e1c443e483bb17360eac1d480090a9e0f143f184ab175507be9b881d985a22e5c0ec82d1177a10645d841d985a22e5c0ec8b6f05a22ef4043849908062e841b685210a7207bc5d5857516e907be290851f09962c520ecc2d1177a0db45ba81d9175614e413184cb26ba07ba0ecc03905a22ef4043848d08da0764177812f1719098e2018ba083df0b445c8836d0a42147c265851104c635348598b7d06ae2e1c0f783410a7a2ada1b6c81305a30b443fa836d083e20621b6c2d10fea0db43e0840b0fba1f9420e80b486db10743b280b485a3149c20e82d106da1514293808709ee4dc423e841f17cd11f604385270a8a0db416884f708ca14fc23e82f90a7513de232852509c24dc43f2847d17be0ea4a0383ab0ed6344c2a98b4f001a1d3c98a8711077612ac27b42d186da15141688527010e148c686846d0f9e1d649b88bdf0ed6304a291c36d0a8a0b442938087011a155429194070eca34c42a48b568aab1ebc3d687590e2e11b420f847d0ed64dc45f1436d810e302429382d10a8a331c2aa8cd1083e335413a84cb0a2209fc1b6455580621484236857503b22f64177812f19491516205852685a30b0c168853f0a4e107466a453b8a4a307c2a292a085a314fc04385270a4a4dc4168853b183e2f9c3b5854588161d3c6878711011a))))) (q (q (q (ReplayFast.packedGroup 6 0xca46e38029068603ec06990bb0a860e744cb40fd8f461d541948dc71fce03f488881770b020d0c2d0910c82ef0ca46e390eb1066443207ecfe70eaa0b72020d1090652371c02091110c263f9c015857d02ee3cd461980d509220cb43a787570eaa1f2439c881108e603f442184c302ae13d4352851922150cb60bb8f351fce010488882dd8652352c3f44177825e010488691111fce15f41948dc7219a0c7432690eb0ea21c5442282dc80830d741948dc71fce00ac020839d219a03b40bb910d0b3e1d5c3908c3505bb2e9487b4041865a4424194812f1e6a123c06a848b21d6442c2c08cff0a86443486d804105ba3f9c6a580f4865b0cb41aecf3526de0c92196c32d064a0d4e2c0834381da3f9c44c82e1219a150c85d432da21203541948dc7005203ec39b8755221a16847f34329a80e0c96875831d87462d3218dd0eb100a1d342064159825e3cd2020ce9b01da01040ac910b19fe436a18cc10f19690c56049809512610c463d384e512ad0bd632892c303550b3e25f8b0c83070b3c0c180b11d4a0b8c73242cf8d8e366a016c039005901060208e9a859b0a140f0815c843b0be4029821c84b3501c5d2948b075614741d480eb001a154c30793150906182448b84b90eea0b3412c8633088a110c48c4259888a0962166c4450886246a162cab9086623aa156c0010a250a667128dd5247d0a5e7d09191246e389491f8ce524850a4e7a389e10a062742139c3d1079e3e8a132c2f305ea06aa001c0030fd1092600788c284871294407851d07560ea458184cf001a154c26f421f897a4c5210ec21d280e37ca03bc1fb00ee185a10ed1a52346405c1d583a91d761d940068553077e466498a874f094212ac3889493230d07be7b18e47043a07bc7ab840b1eb21f943b28f5c83df07bc7b1421d9c8e3d7c20f8f62841f1aec0f5420d870637620f9d48b035507be20e8e4683c3003c1218e1303c21c2c26941e19c2652dc07981e119ba28520f0c0f31436271c0798a19118a06cca4e87ef0f6625ec0f0842b03de087c10e947319e507be07988c5036625ec19685a919e507863048e12839b1134a0941cb83e6185a0e3c9330721068e8918673223d01e635986b900f1066e0d9825683270ab447a41818ade086c047417d891216ca0bbd0cd1b8e3cd4875866b221105d6149807e82e71eec301416587661e6c1ed414f9b1a36046578d72828b1b8c331814e82870e04a5f838482570af42a0412780561bd208cc373286e042a029c2ed00a503fe541843a8157321c4dc40a79326247c1b189a6814b3dfc7c1841f1c9501f6007861f014a0ddc167801b0d7e1ea403e83f310690296052800106fa01f435f86bb014e04642b240a7814a01f435f811900fa1afc08d8169063208ac7098b48814b187c166801b0d7e12b403e81cd0d7e1aec35a883507ee42cc2a8818080fb187c03e80a5059d01f603e80a5801a4a3a03ec3770c3e0b34008861f00cf1604329404182b63cd201ac07d03e9007e0b18868800300040da85cb003e029c05584a300d2050c01a8f110082046c3678acb141e007c00080a7036a02ac034814309463c442e580350082046c06686bf02923494033836c8083172c00f827702fe359406680a4806b007c00080a7036a02ac25180410b96003c36d86eb0c32181c7098475006a09dc0524035803e1afc00081b50b9600d456583f1075a501201ac01f0d7e06d430c8001014e02ac25184750082003c2e586db0dd6181c70980690286052469280df02ae045c01a83930b8221fc3408cac806b3ce47f59113217a074c1708034815706746aa86bf02f500060da80410b96007c00780df0202040c08f80010a1e1afc35c86b302da14d494782770e7e52dc27180ab0dd6181c30b89890f2a261c4ba897f130a1d2c2dc40ab87ce129a000c5cb0082047c0818101036a007c00780df03de3ea409580ab06ce49a40be8149028a5254000943b17fa15640e49404800309dc07f8001072649c4871841f1d2502ae7d480410b96007c35d86b5023605ac05580cd0d9e0a641928acb12f627bc4f58a07024e2802095c103003e07bc7d485cb0082047c08081b50db61b8c9f5816b00d21cfc27182a50c2e2b4a01ac0d5006900067f591132236423486f8001217904768608fef05c23cf2043c0870e91046e35d86b500f1029e0c986bf08f1010605381b50b96007c06b819902fe0ceca02804107e22b2a08cc0cd1691010605380d7033204dc00f81192916010208cc0d7014e172c0bf81b5003e066419d940507e205ec0a186b50d760cd4193800f02c604646a0843702ca0604258858102d23bfc55a8a0a8233029c06b85cb036a007c433817b02863494066928f06da283a06bc12f041902a60da85910395029e0da801f02c6037c35c86b3014e04049b7816d0152035c03c947104660a5c02885990c4636e206bc5cb019a05b400f936f020206d4007816301be08cc02881a50b321a3a054c0a702da040c00f81010d7e1ae435981b5066a047409580690e7e0d7411640a7803e1afc2e58277036a003c9fd81931aaa4d8ca21806f114a21f43448fdb280a066c05280cd0c8651c46b240a593de015e4f982dd14663c1200fc5cb0152003c107801f02ee015c6648efe80af007c9b880a500ae299a052c20f003e05dc052859280af083c00f81770a1e) (ReplayFast.packedGroup 6 0x20f441586790b522b0202dc05b06ea0abc2c880b708dd082657a8a6d0c760c9c1af8c070cb20c1c13085d70d2628541ba8aae838b001c56d8a6d00022bdc31d801d001e23d40e28375142a0784103c0951d4507160b581a1061e0aec000800706722bd44da801d02de138456d8a6d15ee18ec193835f036a2abc3498047107a1dfc41582bf064e04dc69b86788343001c56d8a6d00022bdc31d8aa1067a013c55782bd0a8205b616482cb003615841fa814c82d7001c156412b95420d2c0954149897a0714572401d800e29b4000805127f605240bf84e1036a510c9b1800715b62bdc31d836515da2abc028816b097a0074572847f26aa119c78891be82d72bdc34a8af50ca23a0c41b8791257a0aec16f411f800e003c47a867106be047c0acc00115ed047e08f80950bae03cc37c86a5070a001c0da805104ce29b40ac85df107a210441f882b0e5e1db405d885500c226d443e8895204e2a820acc6a5070a001c104411f8d4a27bc50a8635000e0c541c286511d8904066918100822f29c4a588afc820750d453741019ad6334c71a40a9a502185a02ec1a10ae1014602e827f00a101a626c802880bb01440808103036a017423b816b0509017605480690206045c3bd855100ba093a08bc069117902a6636805080d3152c028c0d7020206d40078163023e04bc0008069028e013c251865101522b2c2c884f900a2094c4dc89af040e215a054c65103c2060408b90d480d301a4000837e80d3035c08f81b50202040c05480690e7e0a94000812f03c2042c8628acb022d02a60b5816d000204bc06b8007021602a408b820b22d502a60a4816b02da0004097811f0202040c00386310152158469788a109ce05621ccd249248a3bbc71492090ade2f421c9d2c315bd0e4600384cc82e3001c0078170870f0a4415c4369801e3bfa12cc42b04b107b600481ec824f0f4441040e381c60da2017c401005d00e601c812687071ccc02643818e4a235a16cc2d905e23c1a1bcc1ab0a820b5c13e436d897e19421b4c4b5181e3a1a191c31511a2025c45843219dfa10544de431789fa4202189c00f18f909e677490470fb209d491d427384e63e22137c37f00020df20fbc5810a8507d617682e7062d07c617882ef1e3507260e48c9483b3203c29c8808830711845868028823704bc01d82330076013401a803f0236060c38d92f8830700fc01a803b001a1f0c0c194bf06460b220c1c03b006a00fc3e1818318324d0a0c1c03b006a00fc54f871f023700d401d803f13561f0c25e8009078103267f18d9707ae3fb205bc313052201a201ac12f016e00d430440b7816e00ec01a80c906da0da401f8d5718aa13644078771168a09e4177823d2392309205bc03b006a03241b6811b007e4a6c05b8d5709b235ec40740b782364d5408d929b007e00ec5649359006a03241b681df101e22ec38d80b6806b0db408d803b007e0024007810f0306076494d934306424d6436d86e3006a4d946ab8c5503be0ee46d1826f05aa0a7445c80b11bb90766007836d02360da401d803f03b2355c62a94bf23920c8c50241d986d252fc01f803b1592040c1b6811b06d200242af81f50bce05a414d4183823619949aa81d5030647244c14183a97e0da208dc11b007604bc119417188c60fea08dc12f03e20da413f803b007e00340b881f72502094c00784d918aa0a1c11e82c90236060c46088b7116a2b3415e85f72251046e1b482850012076433f83c30b1e046c67d417183e20da413f81710e3d07de0f8836904fe07dc0b8c00f097e05c20fbc03f00761c7c1dc81f1001e355a0f8c36904fe00ec01f8009025e2b2428b81f703e205a40ef83e9047a20020b8c03f02e10db601d823286d304bc01d8363846607820eec35f03b900ce00784bf11f900c6019803900623b2a019c03320510d7630e83b4805f25e4734802f1e190d4e2f385e5156621aa1a1c42b16ce501c4e1432d942e0ca604c88c4863b003c83542f7801e078417b833b20d50bde4f8831d05ee0b1a192c0f314010c76007831b01e623140d98a1708a6078419a92b114010bde00781e1066a03cc16e831b064e00043128b4105ee14dc3f7882b1402285c2d185d4863703cc50a41458e0a4d640a281c925d50b7637f8a16858f03cc50d42618df20ef435541878c6a03120c0c9ff145505de1708d7882bb0b1c5914159a386407413a8ebe81fb471c8e0841f1d8103ee14280cd02b9034e1aa874505da36da020c0db0c6100ae14281e0805300ac19480290466010413080d30fca0ff2069cf3504c20ca407e911119fe2e0c07d80d281fb43ac7f382f90932124a025c5810cf900a6014802b1e6a012c07d911109322e9487540fb80822144006928f0635012e01580290652371c88690f707a2012c79a8fe70ae62c3c86680d3170630cc79a835319fe41fa076c3d10c2900ae88680410652371c7f38d4b005604bc866831d21d600fc0c390f707a203ec17786731f95034e1948dc7221a3f9c2d087570e4200ac6a58c3521ed00a60148f35064a00fc8868fe701a6433407680fba51e4442076c57300820ca46e3864d0ce61d543a888110e2a213442282dd2175034e0ac80298652371c01480ed008203f439b8fe702ee444461980fb01a642ec886818105bb359c87b418187a206020bbc1770b020c920bbc0fd0e6e)) (q (ReplayFast.packedGroup 6 0x2ae425d809f031e2af2070c087158a08a454b8b411aae1e2453180e1158e1e04554823d04fd021e0778aa911d62b0c0438001000e007456386a103661a4ca418316810f03bc554819103b608a454b82a111d625340d7813d010e0af45314087897a2ae455e809f0cbe0424043830c81df2b0c3c48b411aae2ae42ee819103ca08a454b82a102c6298c11d804f028212f44a686ed157a2aec07880ef0cbe2b1c37d87ff157e09542c2819c84770cec6ab419d88ba3e920c8cd57067608ac6ab40e581de0ddc34e8191033a08ec9e980e50d8508a66ab878928020cd46ab40e191d60c1c000894d064e2d043c4822906762b1415081af155204f454b82bd1572038404f8309010f1e1404340e1860e00044a68b410f1208a419d8ac51552038454b813d02122af425d8ac30dfe00044a6858715810c7ea038232860f1e2493e83b685eb298c54b878115890b7637b835485b3154461741f986ee07e215fc5d115f90abe16e8a18817302e403292ac855b0d0401442a5a6e20a2a149c0c30816116c910428f9c56482c82780ed248d089e6a58137154d034606888508237046c257420d844e0832145cd1923ca00a48f1860902b109f621993fe84db417481883c9207909a681f9057081639c211cc2392029099e17682d51ea10986923923909223e8a12ecc111666200c2198dda84ab08f4157425391d6024c4a6424f8d72194201bc0371e19082e48f82a7115508260008514840f1cd46f5416f98aa05ba0ffc00f18a907460288866838b014498e41a180a216120c5c6771a790626036869d06e5055633983d11ae103ee35282f480431c14010400b8c1211640de870d000e02640398ff926ca178c0978539291612ec2cd80fb07520eac2a9800b001a1f5c21483f50572135c0aa87f9070906167898f891f460c2c6c3416f87da00a2011c1330b22008a0b6c16d1b0637720b6c3cb07ae452a042c46506b100be304802e80eb02141ca402f805e34640078eff051d00be5a98189101e04b40b681370b0609b4176802f1a320a1c0c581fb001e05bc0e88b6b0af61d3c3b1877900ea19c41994075942e502c4628a0d0bba1a7c3de87eb2422285425d8075064a363c5084075813e177403a8184833317743818c6a83170a3c68c81e0831303cc147416f9192285a0b6cfe5078e3f947bb83cd1f0105ae61f823282b317dc0798a16804f417ca0391f7025a04dc09981ab234a014c0ac80f924a2009c92b83c9243612ac6464027a3ee1eac1458b250996009a0acc137234a0844891414d8af2239a0a4c57310a5051e20a8efc8257358c65e92c0808f0dc4023411f84fa0de417782d8816f1fec0b440a5814a000405280070525029602d892d124614244eb405b80b614144d7405b978e249c25f89211372248c2758925178e249c27083a500b6247431c80b7026e04b422a8775196e029403e82d70d5d02de02d84bb0e121a6c05b862f18b605341ae84851b2a2a6205bc05b09760f740ec405ba9161dd2023c6fd03161e1a00ec051000e00741af8adb14da016c3f38799008e013c55780b715da219c270850f15ee0dfc31d8148816f4af4a0e82bb26aa2a82023c05b0fce1e640038a6d008e00741af8051036a02dc0bd8867028e2bb455792bd283a0aec550929b098102de0038af500b61f8441b8a6d008e2b6c00e835f001e23d402884e125e602dc57b8e830d262abc1ba812b142902de0038adb14da18e400e837b0a1e097408f842b192d016e0038159000e29b456d801d0d4a18ec02d84e1016e013c557837f02d62bb40a4c14902da12f4003804f15b629b431d8047003a0d7c0078ae502de3514a459359158206942c1416f955e29b45508bcb057a19ec7528783000a302a0b6c007009e2abc00e816f14da011c56d816d15422f2c15e8ac129160e94357416d809e01440da810f291628ec13f838b29850526003804f14da011c56d8051036a06ac0a4805305ae150495b816d2152501c1fc416b907212f4572414980a206ac003804f155e29b40238adb02922a8415e85412572080c4ad4149809e01440da810f21522ecca0392b7113d02de02d800715b629b431d86a5008e00741af800f11ea01440da8af50ca206ac05b812b142a0dd45578781154242a4a038149113e3aec8c084cb0735052602881ab000e29b456d805305ae150495b83f8825718ec04a85d71d7628b402981ff107d02de0038af5003a016c2708a6d008e2b6c1af8aed0d223a0c41e882b016e2abc0958ae50cb60622095c007003a0dd450a86a50ca22bd456d8a6d0c76011c18f8aa125360d2412a40b78d223a0c41b87910f0220e495e8aa1185a2b9202dc00715b629b431d86a5008e01440da817b10ce06640a38aed0cd226d4557883915ca12f457a8651065e467a023c00715b600741af8051036a29b40008af70c76016c0bd8867028e2bb43348269155e02dc0d5812b06722bd40238841106e1edc3c884c7257a11941708728825704ac53640b795ee0c9c3288339016e2a8202dc007000200740da816f00b6194467d8339067626d41c48616816f0524576405b800e2b6c536800115ee18ec00e800f11ea016c19d833515ea2a843c08aaf06ea2854079820680b7001c5368adb00022bdc31d801d02de1384193835f036a26d40b581a10672043c57a81c50412016c5578693008e) (ReplayFast.packedGroup 6 0x254a0a6c159018502de56e8443150d02be05780b682530b3402f822a81fb3804061814d1bea35840948dbf050a0564066947128fe102c6fc808d083e37f43f280fc829b358420e8e00825338040948dfa829318244db413b85c20d52094c4171ac103f629c877c817b05b489f913707a2374a04ec09312bd026608780550389025604c88eb013a02540038128812b182468f81490ca22aec04e8ab914fe298c563809911d6021c2818095157e04ec4a68887012603f405e413b8a1a447204ac149013a10ac386936514822ae40a68ac7013223ac0438a1307ca04ec4a6898f012a08d48578a0a813b02640a488eb158206cc68f8a7f158e2b1404e80871576194497890d5066a2a5a0a6cd1f02922b1c562809911d60274876814d1582241c55d414d82922b1c68f8aa905ea43b404e8087066a001c36f41498bd602640438a4111d605240008a63129a04a455c8cdf157602f404985050e5604ec9688abf23a210f455441499416026447585eb1482021c0a480df129a22b40948abb0276141455f850b1d3905262f58a411a3e02644758ac104d62b1207ec72b01e251e207cc007070903de007818281ab1b3403e86368187471c76080c3238e019407e87e50eca46f2061c41d235501a69ac822a80ab337c01dd4070e1a2c4c041886b0c0d00c630480311d6604dc01d80311d6602fc1d194a5025e03da018c0bf1cde15fc1d1803100aa07ec01d8ef105de0c9c5aa833280ab003c02a80688077053412880c300aa39bc05f83a31dda3bbc91183fb01f21afc75e82830a2217144958ee9007639443d082f301aa052201dc03b0b0903e605f83a307f6053407c8eb319fe0a1207cc0bf07460fec91180c31dda39bc10c812d1ca20bb407c8ee90c3a2dec26584bb0a25053636b82ad142d030e05f83a30185052e04f802880ab00a402a80bf0746027a02ac14b00aa02fc1d194a5010d052e05f8e6f074607ec0438d7b09563ba40a58eb3294a04b43e58e50829702fc1d18db91dde021c77694a5041a056207bcef11cde02fc72886d70a99030ea5280f6817f02fc7378ef11dda03dc11382a51ca21fa46da87570e720be46238ee90296053425580c2829b12045ad8ea88187030c765414b844e0a9472887e90e9e3b2c6da87570e720be42be8c471dd2070424b8eeb0fca3b7c77783970b6a052c061d4070185052e2d884ab1cf212042c593dd1d5102fea458eca817b024c13e409d971e0c9c38d809d148250349b2409d856e053404e81410e1e2e3c0878327010e2b040d985370fe21cb405f80bd00c207140a54141829a050438693651481053604c88ea82830c9c5c7871b000e021c094809d000e06f40878609028210aca38807324824ea42ed81db051a1dcc39780bf00c2161409c414b929a026404988ea82772ae404382c518ca4de413e4129835e2532082c80b054a09cc6c3400385da056c24b800281ef021c01440e382960e52067c5731345027e0178086807f04a4012c025025e12fc0078463004a0cec07b84bf001e0b3c0b786891501009625f800f08c603dc9aa8033097e003c1d5800d004a00fc01e863d027212f423c948b168e047c1f6822701c6041453b88dd14f229f453d8a5d14ea250c06781af2826027c0cc829507c60b42082c227051e00cc33882990d46070c2be81d70eaa20440be8aef043e18442ab86a70731038e11780e3019e265a07bd371006612fc08a810502760ce409b868b024a12b40a6815301ee158c02e41538d822c44364414d867600cc25f800f02de1cec0c58a088277501c019932d1e9200cc25e84810c7a4cb4854813b020a045425f800f029a08cc14b84ed1411053625f89648277136ca348627027504160fb861f187e0c6409c40ef843a07ba019c033067203bc082804f0405041625f80e581ca03bc019851b0d061a2419c81fd002e0e7c1a5837705720b2416581530036158426e40ef82c600cc077814d28fe04120a6c6810d0e160403c81eb1a5e33ec2b441098afa0532082c0330676003c25f812f022a05bc1678a8081df00cc19d8339001e1b7437280e501de12fc09781370756002419881a502de2a041028a0881df1a2401940e5801600ca070c98b04fe09046484033897e12f43388d8508b200cc0708105280e0422070c4bf08b20e8c01982a51b62089c25e8d850ce2038482690350ada212ca038da481c315cc25f8459097a36141d18671044e0a946d880e12306501c4258de881c312fc22c83a3054a36c41138573097a361433880e51ca23b54176884b1f9635a461f80e081cb12fc22c83a3054a36c41138573097a361433894070212039407741098fca1d9413c40efa412212c71440e59b6209d40c282ed0526102c7e591f881c312fc22c9407097a36145a38242810f003c04383070f1203842f5927d025e03944d5833d14c6332c1c140e5826e0386043830701c2185c4d540e1810e1e2466e80870f1249f43c48087060e17ac260811115761c6c32880e1010e1e2418381e100a207140f7855d17aa0a1413f829108e103865318a491589021e0438ac504522a5c4758b410f12298c0708ac10d4206cc9589457158e1fb400080e525a2253455483a1157503860438789168208a45c78a6311d6001c4a680ef01ca29fc5638ac30896038455d86510a0e38da077c1af171e2a5c55482bd027a))) (q (q (ReplayFast.packedGroup 6 0x2140668169067608dc079805112620dcc065c329096e2a52058c03f025e03cc01f832703c20cec0428237019a05a427080cb06e6286c04c806d01fa0b1406980b11996060476240d384720d5c6268248819706d42708099007e07840428609085603340b4833b046e0cd419380f326c6042c50d89ef0842538c50c4099810a03340b480f3143600fc0f080850c1210ac19d80cd02d203cc4f783850bde0cd450c832d14022bfc00e408583c200fc03680f305ee001c498833b063a27c41b4812f0976021c6bd826b01e218e40f98bd280db04dc01fc1e1010a026411581e70022033406c80010e0a0724371803f06be01b44b8824506b500fe04c80cd03c208ac04281e701b207940a2947f13e203cc50b8087097e032c06984cd24de00bc01f80d481b30264066947f01e6285c2a380d906e6045462740d98132151c066947f13e203cc50b804f000e0dbc069c4cd189d026604c805506c502660798a1701b202640428001058a034a06cc0d901320c744f8800101e6285c04281e10e1209ac31c80870456168c0f180c30de206248d180f910bd036604c831d13e200040798a17010a07841be869d01b21c24135885f0c72021c11585a303c61bc48d180f9897619ba06cc09901e600041628a17010a034e18d80f3055e0c7404380d3267a0732069c1e101e6021c11585a303c61bc461c409993e203cc50b8099063a034c003882d015a030a069c099058e0c7431a831b01a6014432882ea81a70b1c0798931105a0b140a68b00813303e418d82c709fa03cc50b870306be021c065852f0fda207c04c818106be28dc2ef40998e0614bc3f7882b0c6a168c04c86d319f902b62d1808681334c7c84a4085815a03340f080f306d251fc3048237190610ac18d80d300a2015404c931d265a08c408381db02f6138484a87ef0f0a0214a288a0081a70da4066816903ba03cc0f080cd06d251fc0b48931070a035c30389f105d6093c06940ada9660782055c3a5051502860d881af06ad027e1c682930c6a0952044c0890061021643e86f080b7114c817404580a636cc1788f0c806b078414d802b80560e3c1af805d03c200d4022800106ea016c15382b7045e063c31a8693065e021c00e85a904f219e441484f080b70114000803506be01740038193043e02ac15b832f120e2912022c1a9006a017402282a700b624e40558093010e018c2d481690c2e23646b6405b806a01141538939006a0114153805d149e00d41978045054e0adc31a86f9242a064c25d8a43010e0a5403184390b520ecc1ef9444808b087c0f08085008a0ddc0c5404580ba00d40c7805b06be08bc09e82790fee064c25d821d008a021c05685e1014210b42d48164810b01740c780850df218d401a832f008a511441887df0f8a087404385e1085a0632042c03500b60cbc25d809e80b7082c1144035847600d448f805d13720d7c00089bb03c20dd44d38693000e064c44b8278806b06a40ab805d1372078413c863901e2021401a8377134e04f402d8279015a127c1b087d50e8e054201ac27900ba26ec07d81bd006a0362042c27901e201744dc863902ae0d7c0f081930e021fdc27d924f027e04f43f789a713661f441bb80850939027e90a819280bb057c0d481c7013e1a240af81ff0672049425e8195026a021c6bd805d261d071e04f815f038e247c0ff812f013e04dc0ef815f097a10bc0438d7b27c1071e04f813705ea077c65d815f085e04bc24c81c685eb1a242f841df813e057c0e5c1350049027e0af84bf097a072c0438d7b099a00640da8133013e0414405849b006602fc14c815b123d06560ca81cb897e12f40128d7b099a027a0afc1cb0e1649f4a38815f0d1a0ce425f84bd131a26b44d089cb010d057e0f0927d0e16181c2f181df0c12072c93e842b26aa12f44c689ad134226c40af808683bf251400d8a2e8397072c19c861707d249f49cd81de83970fa493e81ca844303f411080c2825707d409584171c1907d60958411258100e601c81f520220ba480e41f585e60bb48b540399efe3c5c0fa81ee806f112c014402d805a00e401b42ef8896083213ec27d15e50b8600380f685a31f344b641eb888a110c0f542cd83aa0b3414542cf8bf24aba0b6cd791e3e12cc79d41638f4e14cc4dd891f068e269a05bc16302d9003e00780b684a7003c129420b801e082a011c16300450b3600789088597003c19142c9801e0c4212cc00f04b103fe00780fe8327003c0c942c5801e1892160c00f0c850af60078934856f003c1e942ad82c60b02152c00f05f90a860078cc0815b003c056427b801e09ea14bc00f09e50a5600783808527003c6be428f801e2dca06cc00f01b10a360078a828507003c661427d801e2eea13cc00f0c9d0116007804484e7003c5f8426b801e41ca133c00f253d095600792ba8487003c46d4241801e238211dc00f117108e600788d0845f003c4744229801e22a210fc00f11a5087600788ec841b003c47f4205801e23aa101c00f11dd07f600788f683d7003c47141d7801e22fa0e1c00f1209070600788aa834b003c457419d801e24620c8c00f11e9063e00788f88317003c47d40bd97a60b8405e41858486211c28e41838bea10520bed31b149905be5e48267047105b6385888882a7253c4a4808702a6255c36884bd12a5054e4a784b920b2) (ReplayFast.packedGroup 6 0x48047c386730b860eac1d489b923f600342a9870b25d64c52057c0550c1202bc2c482c31dad02be3ce87510e2a17bc07680cf0b5e055476e4027a8e201cc02a8027172a02bc6d5402780e60154063803b1d0a522c4c189b90ce635c4710802680e701cca388cdf0e1a109c76d40738162337c02a803b15920d4c03940b1816200ec06d827f020a041c1a9861712f5041e7fc803b03c205a41c2811906520c54749410581b62b2a07fc92703ae27841b589a8815f17346ac4095a1a63a4420590ca8077337c05780950e1a3fe425d803b039e0762057c00b015d007600e895681cb007449c40bf8586182205bc2c3137900861618020815f00ec11940838156024486380af021a45f4804821522fe17dc0578609136e0a2c043802f17e601a404184b11882134420940af810e0b3401d84588157501c04840a985f207ba048cdf11ab6378c6af80910816379c20f8ded0fca081a048cd5b0756378a032c233009a0522010c065028e27042049230801f04bc25f800f26e200840a084d4804304b425d800f26e22b249ac81d8801f07541319371097e04b425d8021001e02440548ac3051e112c31c81c2815307ac22184450c720672048c07f1a5a0ec459b407f958600ce2258204804300c4003825326e204b4054401f94c6299c0108941048600cc5378a65087e075400f40338066337c03f8cdd005501fe25f82368067337c0038941006629cc12186090126142403f40338066090c000894114c6299c04984450a0a00c403fc2c31d3900ce121803314c5008600e852d14c629b403f8085036a014403090a914b604e40888a690cbe008414682970a6e1fbc3ed810709520f2c5bf876508b20a2a03fca6514da008414682970a6e1fac3de87ef0f66090c66f8a6f099a066439383e305a636e41d183e10b4612f4538403382d200442f3807e8043090c38086fd14e229cc008c4bf0021007e1d28093017d004601084bd15ca004402e833b015e099c73681051541004600f80ab00422b6c07884bd15ca000400c835f002e1c1401989d9142a004427080911542059c3a087db275e2b3a019c01f0156008456d84bd15ca00041648019002e0ddc55787c715da1a6c92c8033074a024c74a40218156006422780b700420ddc27f8aab00320d7c43b402181ca008422780b70156000416480170e0a276427085310fe21cb44d78a0f00c6252a072c44f01560004164801f002e039427d85310fda4b448e880ff03f200fa072c0ab19be00fc56e801906ee0d7c38186a91555008666f8020816f02ac00082c9003e00641af80b68043113c05580010592007c00c835f00422b7405bc4fb01e214c43f692d101c9008600b802124221fb496880ab0002007c00c835f002e138430280b701fe07e450780f10506059a07fc01906be2aac07880e58126059a05bc4e124221fb496880ab00320d7c08540ab8002005c05b894d0382113c0728cdf12b2484407f891f067605e40198951099a02aa07fc7f1102e1cb43f787b300c6169c2ff80bb083a0f82072ccdf0002256415281c100ba39b40a940b78002255a00fc001003e250438280ff002e094400089d909c20b2400c835f14da03cc29887f104861cb404892c90ff9007e00f89ef0002005c38280b7128e03fc07284e10d821a6c54784ef1511039600080b7128e00641bb8a61027a266c531824100c601741af8742816f0064531837706be005c35281a7016e49642708243051a21dc52f40b78d3629ac274813f04860a343bb401f94c6005c00f8021867605e200fc01f19be000400c86b7073e1314331822b26b21334072802e803f005c19d888e8033007c19d8018803f005c0104019897e017400b8b4b1ff203da00bc0170d1208cc02e80b7097e03da00bc055003219fc2948285002d006608a864b0c920d9c03e801f187e1a2433f84bf002e4d540968b3b003213341bb834d005e298a08ac0330c92192c08a801f097e2cec2f684cd0295045635982fa816f192432580b6821704f4a3b4105959e2bcc82c81908207160432a40ed843203b2011c1230045004e00981ec81f301741894027804e38f203fc07f005503b62b7829e81d70b9439e40d984420cda06ac447062d02d610b80b4812f025c15040d3843603b2058c06d010a021c170408580020212054cbe105160f5c0fa4085826e01b404280a90162194400384cd0bda2e9407581d10d46041414c82f909cd02c6042806d02e102a60368327036a0ce419d802500ba032c0548ab4810b01b40da80850676009402e825f010a01b408a4085816203540698085044e032a06ac00700da17b2058c0b103d20e4c57e40b194e202c453940d380da0e42042c33b00da0cd4193808509c20d7c00e8fd50a5e1fbc3f6882b103e034c57c8afd057e177a069c0c505122a8a042c33b0ca201b400381b500a20214069801c810b01b4142808481a70c9c8728fd506be4d8c0bf90ed022e1384069852f02061fbc2d1825702e620ac14b86d51f7d034e57d819b0315032e0368327000e26dc06589b908620004069808703fe26d41398187047620c43f9945e81a726e44db801d1356095c0d9823a8197017403682e0816318cc533409981860f5c07e406d800e337a01fc1e1007e0cec0428237013201b405880d302fe03340b4837301e6032c49840d3816201b404c803f03c2)) (q (ReplayFast.packedGroup 6 0x40198227013a02842d383e10f721ecc3988815014e174428485ff000e0152053c0970066002c000818b04e602ec20f85fe8143002c5638503157500ce2218032813b14e471984bf01b5025e25f800b012e0414083809d017e000403180b501b61be431994730f6a20bca3a84bb015d027622280be8127185c000408197c214e44de4001810219c411d80ff1356036c22880931376002c4da82ab28ae26343f787eb003620ac3c8897b013a26c4000891f0142171c06286d3064e1c7c94d82bb014e030c1a28377134d029e1af93f1014d028600f80810c7226ba04ec0ff1356024c4dd800b136a08ec3ae89ac8127024c11d80ff13561144040867101b602942e885e8812708ec07f89ab08a2020433880db0ba211649224081937208ec4d5801113760204049891f01a2007c023823a812708ec00889bb01fe114c027801f134e289c4d74081937212fc4da404b8096332a021c0530085003e338800e80eb020403a404b80164a3c2c0804b055a156c00483c30ef901e61768354801b003480a80a9234901ce005836c8083047c00f403787f2099416e40318c6a007a014c371122a17444208a46801701cc005400f8b5201e2005c031097e010438480df09764ecc007800b14e200a41d28185174a0bfc14580f1088a110c05c4029820e021c01b81c280171c249d9850b001e12ec018804101be024c043800b0051024e1d28093030a2e9414582ff088a044407880b881270e9422185a30516522c0748260806312fc020870901be041404e8443006212ec9d98203012625a42d18be1174a061204ec10505de037c018809d041901063849407276612ec646802f026e003c6dc8b2115c601040298a6280873c64178905c804f169433640238ace3e0200dc0a1004e03cc00d802310ae008407b402381421944013888d0142006c13b86bf035a1254a45825a80372b2c066827704a209bc1a4802701e6038c00d80430762165c2ca80250656431c0f790b5156a0fba00dc02704a208cc011801b280a1e7c4468c6900d6215a021c0f3004e09dc128826f0692038c1a8834f0b5a010c09981b5009a0e143cf888d132e023c44e40e384564d0c30b82010b82265a066c27704a209bc1a78349020a009c0798135024a04dc15c8003111a31a492d85cf019a03ac42b9405020208b4071402781e6009a03fccff00fd03ae08285d301d5028625f80a082030a4418240cd81e6033207bc88d0932096a066cfdd04ea3a3a050c0f300d9023e16b82e905da3f8403e8fdc81130b0c080407f80422d2203ccb8b01fd010603f80170d721afc963808f058613843168115008201e432c927304e200c404480f712620b2c15e85a301424d02020c0cd0082287401441158d7e0a1203fc08f0411002e005807e8223002c0f5410d8016072a04fc00b013d042e005817c820f002c561410580162b7207fc00b136d03e6005815881ef002c50b40f580164bfa076c00b04f9039e005827a81c7002c07340db80160a72069c00b085d034600580f8819f002c12a40c78016293205fc00b03f902e600581a4816b002c57c40b380162bca058c00b127902be0058ae6812f002c57d408f81be1afc28580170586025ca028ccd011d025e15a8280811f002c15a82c10c62002c4988a17000600a42fa80971d3d02362bb8617074e370402490668043000c005808d0042002c04684150ada02cc5d294071cc205840148e971aba16340c1825904b9008620b8020811b522c0588e9d080e3a640468e9711960c8473080af004a04dc6ae816107a2009c7218497011d02c620b802900e7002c0ea406585f201ca00dc01b0496093414880e2804b501c026823300ca000c74f8025001602cc052911880cb002c0268233136e02c401480b3016a000c0328673024101960058065009a08cc4db80b1005202d4059802701723a4474e81971c8502e60058065009a08cc4db80b1005202cc13a841f174a368205ac00b0466013405980a5223902c62fa800280cb002c05880291fda000c2fa8ff100ca04b45618f051fae0ebc7f4849115b902c600580b31cc23fac20f8002815f3a8c20f911c812b0a1401f82a9025e164a03bc41d1c8501ce005807303aa00a2039c00b194e000c89085f515860f6409b8dce80db002c07b40558016256415981c0807705d41074027a6e200ea012c417005100860108028800700948799371000500961d1803a800700ec00180251fde373488f80d3174a43f2001cfef00063cf417c811d03ee448a001c00b004e3cf40128dcd21a63fbc1768217223e074c06983d921fa00a40598ea1223602d4001815b222a448c06880f4804f3cf40128dcd21a63fbc17682170c0100960058027001601dc09b90d3187e04cc0d18025063e26e201dc00b004f2d345a480218a7203da006c05303e2417a005c0550042002c0064021807600840f08073094d0086006800b1ff251c4036827f046a01cc01d8b59094e02e4015805d137217ac11e847b02c603fa006c073001a00eca388ff9012a00ac23d8cde801b01cc00680bf1069003630480730042009c30480730076088c052800d058609a2006c03b004e088c052948b0db201549b8925b174a18242f780530f3a1d4438a800d0c820b0c909400d974a522c02a937124b6009c11186d90076029402980af00e617bc13a840b08d2) (q (ReplayFast.packedGroup 6 0x9c009804b004900b600f82470552002400980310459004e09b8009803e004c6538009011e1944013c00100aa0cec013402b80520a14116803100be52a2013c233280e12f4034802e800b0f240024003800609b2012c003019100860018728802325ac008401d80062c8200dc287128900660018bb8802b000c6d1401380063c12007c0031fc100260018fde800b3c3c001c029000a0024027804d01fe007c0018019002900260048005001e029407f801f00ba000c00d812f00264bcc089401b8052001400780ff003e00240018070801f007c097800e80130024014800f003d002600f801b000a25ec14280210011006600e85f702dd00560018046801f00541098215001d0056001804f004a0a8c10d81768027000c02b8015002617dc0134005809e08cc00f8019000a009e001812f11090096001887e804708b400bc689199600ec00b4019803e001414280290006015c00a80f90025005616d813a8027000c89982f31ea1001600f80050012013c1168029003e017c0098086801300a403f8008800b00a400f948b00060012009c003009e02f2007c003009e4ee2004c00300a604c40d5846b05c6107472240038012000c016800e80070024016801f0006002400a802503c200ac13f94bf047e009ca0d80130235005600f8003003600240278029002a496c1c1803301fe1d3c946801900a21164065802280330c0c027886307fe310c0ae40038006002401a8581003100d6001800f812a007a001c009005200b400d804f046607ec92d80330e9e1d8c00f822d061e00c4137800f067e00fc00180651e4a40dc7214031861e0d2c070838704fd00b630f80178206005c0334015821a0cf2007c34908090026000800f001200c400a804f17d22f2c9f8812f003e00fc01a8054802b003c00f80150052013c13282a901b2030c30685f701fd005600d8009001e013c0fd8be90052007c01c801f00c60e9c0dc4009803e00b40158031000615e40078015001200a400d804f006a00dc179816d1e6500de00d804f01fa012483240158052006c016802b003e00c4007804f055200d40469101002a022a01ac04f0f7e0bcc02c402d8062003c027802d045a002600f85ab061e067c00c803701ba068400482d0803350cc00c8c8e805b00a4027802d003607ec00f8031001e08b42bb8a9324be213c3a883a70e2a00d41798f33029e3ddc7c181271f0100e60278265013206da01ac01b009e03f40618c9d235a049c8d34031801e006c014804f003e00c404881ef05e6458406183d7166230042478495061645a401c91650e9a458a007c029001e00d467f861f195201f41588142806b003c00f861f00fa013c119804d0632071401a89ab00b20bb454f4055810e041c036800300160152007c00f003e016c043800300ca01da02dc00f003e016c1eb83d5016e06ea02dc04f00b5008e0058142801f007c22b8087004601bc043804f001e017c116400f801e0342037c04f0145016e044812b2581013e014804f187e016a027c137003e013c01881ef05e643140438343174e459c161812880b700a4027801f04ca501c0dc860d0832372c1aa82f9081e0b0c8dd40058262014c0d582e31c8a007c171800480a70be432e4051859e0be47d2404fa80e04dc014804f003e05bc028801d0bee014c0288087074a0412029c01f00c201ec041404f8052013a017c0c1005d013e029807d0ca2187c654831900fa050c2a3804f036a09fc5e5838b0caa01d416c4053803e0184029800d03de020c17c830080a3007c023c5c105aa0bb4796403185ce01e200ec1bf17b5004600e8a4f0022002c0858a510a5a007c520803101ca14245234031803a293c008800b14a218d408580c70df6011c10f401d897e0046525805b06be087c06380850e060044018837b06ee24e43548a3e8023087c00e8a510022290200eca4b010a016c352805106ea24e400f806f1496087c0638453010a016c352805106ea24e400f801d0d8901be0788a4480b70a14042405194a2087c06381b3147e1a4ca2780d4808f20fc40b883d1056168c22888588063294410f8a4f008e00c40d98051018e114c040805b000201bc51e92b1003d021600d89ea80df01440da810f00de42a2040c0851481016e04d863d00c2016a023c0c701021fbc41580ad008d020622981b30bf5011e22986fd0d4a515c3f88817013e1a9433a86d5021617f2018c1b3008e24fc05884531276168c0188d050daa0faa023c1b3089217ec3f6881f008e031c06785d10a02291c00f4047808e007a031c01f05be4ae401b40558ba22b1a019c10924bd00a606b8000804f014c07740018002017402a401d9bfe087a000c027000200a400f8033065e020407680b3003a2b0422880630126076c11287610e5e34a2040c029004e020422980f4810300a400f800100660cbc06d80550566515c3f7912d02090156013806c806700a4013800115ea2b142278459044d00a60c780db003e00041978027040a00a404280e68053000419780bf004e064416481c104ae314406940278002002c04b8055000e00a4031818b0406070425f818f003e01cc19780f1004e04bc07d4029897e002c5638abb000e25342838087040a025c56280330052007a02ac4bf00aa0e8c06d808080ab000402a8137097e020c06d9407205a08448784055812e) (ReplayFast.packedGroup 3 0x30016001c00f800900020014007400180020e12004c001007d0016000882c8007000401f806c800300040148003000a0024142800d187e008a006c005003e0024043802b026e00161198003007a4a3c1198003007a09fc115804100ea04cc0088e5d0035000e00e800d003e0a140018009010e00141168017005500360048087000a08b402f8014800b04dc001c01f04fe0a141198061000602ac00482c302d6003402080430bb217dc01081048007000c03984588007007c1158009004e021c02f80190006010c022806b0009002602a802d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32262 : (runProg 6 (evenMask 217) (s32262,get4 s32262 0) p32262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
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
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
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
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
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
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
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
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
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
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h70 h76 h82 h88 h90 h96 h100 h102 h103 h106 h108 h116 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32262 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3774,(R (R Z7224 u82 82) u116 116),(R u1 Z4 1)⟩,⟨Z973,(R (R Z5341 u32 32) u96 96),Z7775,Z973⟩,⟨(R u38 Z1929 38),(R Z6186 u82 82),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2883,(R Z6837 u118 118),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4472 u32 32) u96 96),(R Z7381 u118 118),(R u65 Z232 65)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R Z5561 u90 90) u103 103),(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨(R Z2133 u106 106),(R (R Z6394 u88 88) u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3101,(R Z6934 u70 70),Z3101,Z3101⟩⟩,⟨⟨(R u76 Z486 76),(R Z4864 u100 100),(R Z7542 u88 88),(R u76 Z486 76)⟩,⟨Z1314,(R (R Z5762 u100 100) u103 103),Z1314,Z1314⟩,⟨Z2364,(R Z6595 u118 118),Z2364,Z2364⟩,⟨(R u63 Z3270 63),(R (R Z7036 u70 70) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z723 u70 70),(R Z5201 u106 106),Z7651,(R Z723 u70 70)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z6046 u70 70) u88 88),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2575 113),Z6738,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3572,(R Z7134 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3848,(R (R Z7246 u82 82) u118 118),(R u65 Z32 65)⟩,⟨Z989,(R Z5379 u100 100),(R Z7800 u116 116),Z989⟩,⟨(R u38 Z1950 38),(R Z6220 u82 82),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u113 Z2952 113),Z6862,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4552 u32 32) u96 96),(R Z7459 u118 118),(R u15 Z320 15)⟩,⟨Z1183,(R (R Z5604 u32 32) u96 96),Z1183,Z1183⟩,⟨Z2189,Z6452,Z2189,Z2189⟩,⟨(R u127 Z3166 127),(R (R (R Z6957 u70 70) u88 88) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z5063 u100 100),(R (R Z7565 u88 88) u116 116),(R u76 Z599 76)⟩,⟨Z1390,Z5872,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6632,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3357,(R Z7065 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5236 u32 32) u96 96),(R (R Z7685 u116 116) u118 118),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6071 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2657,(R Z6755 u82 82),Z2657,Z2657⟩,⟨Z3633,Z7154,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3878,(R (R Z7269 u82 82) u116 116),(R (R Z87 u70 70) u82 82)⟩,⟨Z1057,(R (R (R Z5454 u32 32) u96 96) u100 100),(R Z7828 u118 118),Z1057⟩,⟨(R u38 Z2041 38),Z6272,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2988,(R Z6886 u70 70),Z2988,Z2988⟩⟩,⟨⟨Z379,Z4781,(R (R Z7499 u88 88) u118 118),Z379⟩,⟨Z1260,(R (R (R Z5713 u32 32) u96 96) u100 100),Z1260,Z1260⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),Z6535,(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨(R Z3224 u118 118),(R (R Z6989 u70 70) u116 116),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5104 u32 32) u90 90) u96 96),(R Z7595 u118 118),(R u15 Z634 15)⟩,⟨Z1452,Z5990,Z1452,Z1452⟩,⟨(R u108 Z2498 108),(R Z6696 u118 118),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3454,Z7095,Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5272 u100 100),(R Z7727 u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6098 u70 70),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2743 113),(R Z6796 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3683,(R Z7176 u82 82),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4212 u32 32) u96 96),(R Z7307 u88 88),Z141⟩,⟨Z1085,(R Z5528 u90 90),Z1085,Z1085⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z6344 u118 118),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u127 Z3049 127),(R (R (R Z6903 u70 70) u82 82) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4822 u90 90),(R (R Z7519 u88 88) u116 116),(R u65 Z446 65)⟩,⟨Z1296,(R (R (R Z5737 u32 32) u96 96) u106 106),Z1296,Z1296⟩,⟨Z2348,(R Z6563 u118 118),Z2348,Z2348⟩,⟨(R u127 Z3252 127),(R Z7012 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z693,(R Z5154 u100 100),Z7633,Z693⟩,⟨Z1505,(R Z6019 u116 116),Z1505,Z1505⟩,⟨(R u113 Z2534 113),(R Z6720 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3514,(R Z7115 u116 116),Z3514,Z3514⟩⟩,⟨⟨Z941,Z5309,Z7750,Z941⟩,⟨(R Z1844 u44 44),Z6140,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u63 Z2826 63),Z6818,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3733,(R (R Z7204 u82 82) u88 88),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R Z7228 u82 82),(R u65 Z19 65)⟩,⟨Z977,Z5359,(R Z7780 u118 118),Z977⟩,⟨(R u38 Z1933 38),(R Z6195 u82 82),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z6844,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4528 u32 32) u96 96) u106 106),(R Z7399 u88 88),(R u65 Z239 65)⟩,⟨Z1130,(R (R Z5568 u90 90) u106 106),Z1130,Z1130⟩,⟨Z2142,Z6404,Z2142,Z2142⟩,⟨(R u108 Z3113 108),(R (R Z6943 u70 70) u116 116),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4880 u103 103),(R Z7546 u88 88),(R u15 Z531 15)⟩,⟨Z1364,(R (R Z5772 u100 100) u106 106),Z1364,Z1364⟩,⟨(R u38 Z2368 38),Z6600,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3293 127),(R Z7041 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z731 15),Z5205,Z7660,(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6052 u70 70),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),Z6742,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3579,Z7138,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R Z7250 u82 82),(R u1 Z37 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5399 u106 106),(R Z7805 u116 116),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2002,(R (R Z6228 u82 82) u118 118),Z2002,Z2002⟩,⟨(R u113 Z2958 113),(R Z6867 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4753,(R Z7472 u118 118),(R u79 Z340 79)⟩,⟨Z1189,(R (R (R Z5653 u32 32) u96 96) u100 100),Z1189,Z1189⟩,⟨(R Z2214 u44 44),Z6460,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3195,(R Z6964 u70 70),Z3195,Z3195⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z5070,(R Z7575 u116 116),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1396,(R Z5954 u70 70),Z1396,Z1396⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6648 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3392,(R Z7079 u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z754 79),Z5254,Z7691,(R u79 Z754 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z6078 u70 70),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨Z2667,(R (R Z6761 u82 82) u116 116),Z2667,Z2667⟩,⟨Z3642,Z7159,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,(R Z7274 u82 82),(R u1 Z91 1)⟩,⟨Z1071,(R (R Z5459 u32 32) u96 96),(R Z7832 u118 118),Z1071⟩,⟨(R u38 Z2045 38),(R Z6288 u118 118),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2992,(R Z6890 u70 70),Z2992,Z2992⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4791 u103 103),(R Z7503 u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R Z1282 u90 90),(R (R (R (R Z5725 u32 32) u96 96) u103 103) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2319,Z6540,Z2319,Z2319⟩,⟨(R Z3228 u118 118),(R Z6993 u70 70),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5116 u32 32) u96 96),Z7601,(R u79 Z648 79)⟩,⟨Z1478,Z5995,Z1478,Z1478⟩,⟨(R u49 Z2515 49),(R (R Z6703 u116 116) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3460,Z7099,Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5285 u103 103) u106 106),(R Z7731 u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1821,(R Z6104 u82 82),Z1821,Z1821⟩,⟨(R u38 Z2756 38),(R Z6802 u88 88),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3697,(R (R Z7185 u82 82) u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4270 u32 32) u96 96),(R Z7313 u88 88),(R Z165 u12 12)⟩,⟨Z1089,(R (R (R Z5536 u32 32) u90 90) u96 96),Z1089,Z1089⟩,⟨Z2086,(R Z6356 u88 88),Z2086,Z2086⟩,⟨(R u127 Z3057 127),(R (R Z6907 u70 70) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4838 u32 32) u96 96),(R Z7523 u88 88),(R u65 Z452 65)⟩,⟨Z1300,(R (R Z5741 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2352,Z6568,Z2352,Z2352⟩,⟨(R u127 Z3256 127),(R Z7016 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z697,(R Z5176 u106 106),Z7637,Z697⟩,⟨Z1509,Z6027,Z1509,Z1509⟩,⟨(R u113 Z2540 113),(R Z6724 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3524,Z7119,Z3524,Z3524⟩⟩,⟨⟨Z951,(R Z5313 u90 90),Z7755,Z951⟩,⟨(R u38 Z1875 38),Z6156,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u127 Z2847 127),Z6822,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3756,(R (R Z7209 u82 82) u88 88),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R Z7234 u82 82),(R u65 Z23 65)⟩,⟨Z981,(R (R Z5367 u32 32) u96 96),(R Z7791 u116 116),Z981⟩,⟨(R u38 Z1937 38),(R Z6202 u82 82),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2912,Z6849,Z2912,Z2912⟩⟩,⟨⟨Z261,(R (R Z4540 u32 32) u96 96),(R (R Z7409 u88 88) u118 118),Z261⟩,⟨Z1167,(R Z5580 u90 90),Z1167,Z1167⟩,⟨Z2146,Z6414,Z2146,Z2146⟩,⟨(R u63 Z3127 63),(R (R Z6947 u70 70) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4887 u106 106),(R Z7551 u88 88),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1371,(R Z5788 u100 100),Z1371,Z1371⟩,⟨Z2390,Z6616,Z2390,Z2390⟩,⟨Z3318,(R Z7045 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z742 79),Z5218,Z7669,(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6059 u70 70),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2633 113),Z6747,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3589,(R Z7143 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R Z7256 u82 82),(R u1 Z41 1)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5412,(R (R Z7815 u116 116) u118 118),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u38 Z2033 38),Z6242,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2969,Z6873,Z2969,Z2969⟩⟩,⟨⟨Z365,Z4766,(R Z7487 u116 116),Z365⟩,⟨Z1198,(R (R Z5660 u32 32) u96 96),Z1198,Z1198⟩,⟨(R u108 Z2223 108),(R Z6488 u118 118),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3203,(R Z6974 u70 70),Z3203,Z3203⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z5077 u32 32) u96 96),(R Z7585 u116 116),(R u76 Z608 76)⟩,⟨(R Z1418 u12 12),(R Z5962 u82 82),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R Z2476 u44 44),(R Z6663 u116 116),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3399,(R Z7084 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5262 u32 32) u96 96),(R Z7702 u116 116),(R u15 Z762 15)⟩,⟨Z1765,(R Z6087 u70 70),Z1765,Z1765⟩,⟨Z2671,Z6767,Z2671,Z2671⟩,⟨Z3652,(R Z7168 u118 118),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4018 u103 103),(R Z7279 u82 82),(R u65 Z116 65)⟩,⟨Z1076,(R (R Z5463 u32 32) u96 96),(R Z7842 u118 118),Z1076⟩,⟨Z2049,(R Z6296 u88 88),Z2049,Z2049⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6894 u70 70),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z406,Z4797,(R (R Z7509 u88 88) u116 116),Z406⟩,⟨Z1287,(R (R (R Z5729 u32 32) u96 96) u103 103),Z1287,Z1287⟩,⟨Z2329,Z6547,Z2329,Z2329⟩,⟨(R u63 Z3234 63),(R (R Z6999 u70 70) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5141 u32 32) u96 96) u106 106),(R Z7609 u116 116),(R u79 Z659 79)⟩,⟨Z1482,Z6000,Z1482,Z1482⟩,⟨(R u113 Z2526 113),(R Z6710 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3489,(R Z7105 u118 118),Z3489,Z3489⟩⟩,⟨⟨Z885,(R Z5294 u106 106),(R Z7738 u116 116),Z885⟩,⟨Z1828,(R Z6116 u88 88),Z1828,Z1828⟩,⟨(R u38 Z2767 38),Z6806,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3710,(R Z7190 u82 82),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4328 u32 32) u96 96),(R Z7340 u116 116),(R u76 Z178 76)⟩,⟨Z1093,(R (R (R Z5540 u32 32) u90 90) u96 96),Z1093,Z1093⟩,⟨Z2107,(R Z6366 u88 88),Z2107,Z2107⟩,⟨Z3071,(R (R Z6913 u70 70) u82 82),Z3071,Z3071⟩⟩,⟨⟨Z478,(R (R Z4853 u32 32) u96 96),(R (R Z7528 u88 88) u116 116),Z478⟩,⟨Z1304,(R (R Z5746 u32 32) u96 96),Z1304,Z1304⟩,⟨(R u38 Z2356 38),Z6576,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3260 127),(R Z7021 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z709,Z5189,Z7642,Z709⟩,⟨Z1519,(R Z6032 u70 70),Z1519,Z1519⟩,⟨(R u49 Z2544 49),(R Z6730 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3538,(R Z7125 u116 116),Z3538,Z3538⟩⟩,⟨⟨Z964,(R (R Z5330 u90 90) u100 100),Z7765,Z964⟩,⟨(R (R Z1918 u102 102) u103 103),(R Z6170 u82 82),(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨Z2865,(R Z6827 u118 118),Z2865,Z2865⟩,⟨Z3761,(R (R Z7214 u82 82) u88 88),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R Z7238 u82 82),(R u65 Z27 65)⟩,⟨Z985,(R (R Z5371 u32 32) u96 96),(R Z7795 u116 116),Z985⟩,⟨(R u38 Z1941 38),(R Z6210 u82 82),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2940 113),Z6855,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z268,(R (R Z4548 u32 32) u96 96),Z7443,Z268⟩,⟨(R Z1176 u88 88),(R (R (R Z5600 u32 32) u96 96) u103 103),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2156,(R Z6438 u116 116),Z2156,Z2156⟩,⟨(R u127 Z3152 127),(R (R Z6951 u70 70) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4901,(R (R Z7561 u88 88) u116 116),(R u79 Z557 79)⟩,⟨Z1382,(R Z5851 u106 106),Z1382,Z1382⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6624 u118 118),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3325,(R (R Z7050 u82 82) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z746 79),(R Z5229 u90 90),Z7677,(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6064 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2645 u116 116),(R Z6751 u82 82),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3596,(R Z7149 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R (R Z7262 u82 82) u116 116),(R u1 Z45 1)⟩,⟨Z1046,Z5417,(R Z7820 u116 116),Z1046⟩,⟨Z2037,Z6256,Z2037,Z2037⟩,⟨Z2981,(R (R Z6881 u116 116) u118 118),Z2981,Z2981⟩⟩,⟨⟨Z375,(R (R Z4773 u32 32) u96 96),(R Z7491 u88 88),Z375⟩,⟨(R Z1208 u32 32),(R (R (R (R Z5709 u32 32) u96 96) u100 100) u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u108 Z2274 108),Z6504,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3215,(R (R Z6980 u70 70) u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z5091 u32 32) u96 96),Z7589,(R u76 Z612 76)⟩,⟨(R u76 Z1430 76),Z5970,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u108 Z2491 108),Z6672,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3418,(R Z7091 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5266 u32 32) u96 96),(R Z7716 u118 118),(R u79 Z788 79)⟩,⟨Z1786,(R (R Z6092 u70 70) u116 116),Z1786,Z1786⟩,⟨(R u49 Z2717 49),(R Z6791 u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3660,(R Z7172 u118 118),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4148 u32 32) u96 96),(R Z7289 u82 82),(R u65 Z127 65)⟩,⟨Z1080,(R Z5486 u103 103),Z1080,Z1080⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),Z6312,(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨Z3018,(R (R Z6899 u70 70) u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),Z4811,(R Z7513 u88 88),(R u65 Z434 65)⟩,⟨Z1292,(R (R (R Z5733 u32 32) u96 96) u106 106),Z1292,Z1292⟩,⟨Z2343,(R Z6558 u116 116),Z2343,Z2343⟩,⟨(R u127 Z3248 127),(R (R Z7006 u70 70) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z688,(R (R Z5145 u32 32) u96 96),(R Z7627 u116 116),Z688⟩,⟨Z1496,Z6008,Z1496,Z1496⟩,⟨(R u113 Z2530 113),(R (R Z6714 u70 70) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3496,Z7110,Z3496,Z3496⟩⟩,⟨⟨Z889,Z5299,Z7744,Z889⟩,⟨Z1837,Z6131,Z1837,Z1837⟩,⟨Z2775,Z6812,Z2775,Z2775⟩,⟨Z3718,(R (R Z7199 u82 82) u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4426 u32 32) u96 96),(R Z7367 u116 116),Z194⟩,⟨Z1102,(R (R Z5545 u90 90) u100 100),Z1102,Z1102⟩,⟨Z2125,(R Z6380 u88 88),Z2125,Z2125⟩,⟨(R Z3095 u44 44),(R Z6925 u70 70),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4857 u32 32) u96 96),(R Z7535 u88 88),(R Z482 u12 12)⟩,⟨Z1308,(R (R Z5750 u32 32) u96 96),Z1308,Z1308⟩,⟨Z2360,Z6587,Z2360,Z2360⟩,⟨(R u63 Z3265 63),(R (R Z7032 u70 70) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z718 u70 70),Z5195,Z7646,(R Z718 u70 70)⟩,⟨Z1536,(R Z6040 u70 70),Z1536,Z1536⟩,⟨(R u49 Z2548 49),(R Z6734 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3553,Z7129,Z3553,Z3553⟩⟩,⟨⟨Z969,(R Z5335 u90 90),Z7769,Z969⟩,⟨(R u38 Z1925 38),(R (R Z6178 u82 82) u88 88),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2875,Z6831,Z2875,Z2875⟩,⟨Z3765,(R Z7218 u82 82),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3793,(R (R Z7225 u82 82) u118 118),(R u1 Z5 1)⟩,⟨Z974,Z5348,Z7776,Z974⟩,⟨(R u38 Z1930 38),(R Z6188 u82 82),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2884,Z6839,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4514 u32 32) u96 96) u100 100),Z7387,(R u65 Z233 65)⟩,⟨(R (R (R Z1127 u70 70) u82 82) u118 118),(R (R Z5562 u90 90) u103 103),(R (R (R Z1127 u70 70) u82 82) u118 118),(R (R (R Z1127 u70 70) u82 82) u118 118)⟩,⟨(R Z2134 u106 106),(R (R Z6395 u88 88) u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u108 Z3107 108),(R Z6935 u70 70),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4865 u100 100),(R (R Z7543 u88 88) u116 116),(R u76 Z496 76)⟩,⟨Z1341,(R (R Z5764 u100 100) u103 103),Z1341,Z1341⟩,⟨(R u38 Z2365 38),(R Z6596 u118 118),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3272 63),(R Z7037 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z726 15),Z5202,Z7653,(R u15 Z726 15)⟩,⟨(R Z1550 u96 96),(R (R Z6048 u70 70) u88 88),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),Z6739,(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3574,(R Z7135 u118 118),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3849,(R Z7247 u82 82),(R u65 Z34 65)⟩,⟨Z990,(R Z5380 u100 100),(R Z7801 u118 118),Z990⟩,⟨Z1978,(R (R Z6222 u82 82) u116 116),Z1978,Z1978⟩,⟨(R u113 Z2953 113),Z6863,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4561 u100 100) u106 106),Z7460,(R u79 Z328 79)⟩,⟨Z1185,(R (R Z5605 u32 32) u96 96),Z1185,Z1185⟩,⟨Z2203,Z6454,Z2203,Z2203⟩,⟨Z3175,(R (R Z6958 u70 70) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z5066 u106 106),(R (R Z7566 u88 88) u118 118),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1392,(R Z5886 u82 82),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6639,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3359,(R Z7066 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z751 79),Z5243,(R Z7686 u116 116),(R u79 Z751 79)⟩,⟨Z1712,(R Z6072 u70 70),Z1712,Z1712⟩,⟨Z2664,(R Z6756 u82 82),Z2664,Z2664⟩,⟨Z3637,(R Z7155 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z88,Z3879,(R (R Z7270 u82 82) u118 118),Z88⟩,⟨Z1063,(R (R (R Z5456 u32 32) u96 96) u103 103),Z7829,Z1063⟩,⟨(R u38 Z2042 38),Z6280,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2989,(R (R Z6887 u70 70) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z386,(R Z4785 u90 90),(R Z7500 u88 88),Z386⟩,⟨Z1273,(R (R (R Z5714 u32 32) u96 96) u100 100),Z1273,Z1273⟩,⟨Z2295,Z6536,Z2295,Z2295⟩,⟨(R Z3225 u118 118),(R (R Z6990 u70 70) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5105 u90 90) u100 100),Z7596,(R u79 Z645 79)⟩,⟨Z1468,Z5991,Z1468,Z1468⟩,⟨Z2504,Z6699,Z2504,Z2504⟩,⟨Z3455,Z7096,Z3455,Z3455⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5273 u100 100),(R Z7728 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6099 u70 70),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2744 113),(R Z6797 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3684,(R Z7177 u82 82),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z160,(R Z4226 u106 106),(R Z7308 u88 88),Z160⟩,⟨Z1086,(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100),Z1086,Z1086⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6350 u88 88),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u127 Z3050 127),(R (R Z6904 u70 70) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4823 u90 90),(R (R Z7520 u88 88) u118 118),(R u65 Z447 65)⟩,⟨Z1297,(R (R Z5738 u32 32) u96 96),Z1297,Z1297⟩,⟨Z2349,(R Z6564 u118 118),Z2349,Z2349⟩,⟨(R u127 Z3253 127),(R (R Z7013 u70 70) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z694,(R Z5155 u100 100),Z7634,Z694⟩,⟨Z1506,(R Z6022 u118 118),Z1506,Z1506⟩,⟨(R u113 Z2535 113),(R Z6721 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3517,(R Z7116 u118 118),Z3517,Z3517⟩⟩,⟨⟨Z948,Z5310,(R Z7751 u116 116),Z948⟩,⟨Z1871,Z6147,Z1871,Z1871⟩,⟨(R u127 Z2834 127),Z6819,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3735,(R (R Z7205 u82 82) u88 88),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R Z7229 u82 82),(R u65 Z20 65)⟩,⟨Z978,(R (R (R Z5363 u32 32) u96 96) u100 100),Z7781,Z978⟩,⟨(R u38 Z1934 38),(R Z6196 u82 82),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6845 u116 116),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z250,(R (R Z4532 u32 32) u96 96),(R Z7400 u88 88),Z250⟩,⟨Z1153,(R (R Z5569 u90 90) u106 106),Z1153,Z1153⟩,⟨Z2143,Z6408,Z2143,Z2143⟩,⟨(R u108 Z3116 108),(R (R Z6944 u70 70) u118 118),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4881 u103 103),(R Z7548 u88 88),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1366,(R (R Z5773 u100 100) u106 106),Z1366,Z1366⟩,⟨Z2377,Z6603,Z2377,Z2377⟩,⟨(R u127 Z3295 127),(R Z7042 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z732 15),Z5206,Z7663,(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6054 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),Z6744,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3582,Z7139,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R Z7251 u82 82),(R u1 Z38 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5401 u106 106),(R Z7812 u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2030,(R Z6231 u82 82),Z2030,Z2030⟩,⟨Z2961,Z6868,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4757 u32 32) u96 96),(R Z7477 u118 118),(R u79 Z343 79)⟩,⟨Z1192,(R (R (R Z5656 u32 32) u96 96) u106 106),Z1192,Z1192⟩,⟨(R u108 Z2217 108),Z6464,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3200,(R Z6970 u70 70),Z3200,Z3200⟩⟩,⟨⟨(R u76 Z605 76),Z5071,(R Z7576 u118 118),(R u76 Z605 76)⟩,⟨Z1398,(R Z5955 u70 70),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6651,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3393,(R Z7080 u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5258 u32 32) u96 96) u100 100),(R Z7694 u116 116),(R u79 Z755 79)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z6079 u70 70),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨Z2668,(R (R Z6762 u82 82) u118 118),Z2668,Z2668⟩,⟨Z3644,(R Z7160 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3884,(R (R Z7275 u82 82) u116 116),(R u1 Z92 1)⟩,⟨Z1072,(R (R Z5460 u32 32) u96 96),(R Z7837 u116 116),Z1072⟩,⟨(R u38 Z2046 38),Z6290,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z3002,(R Z6891 u70 70),Z3002,Z3002⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4793,(R Z7504 u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R Z1283 u90 90),(R (R (R Z5726 u32 32) u96 96) u103 103),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2326,Z6542,Z2326,Z2326⟩,⟨(R Z3229 u118 118),(R Z6994 u70 70),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5127 u32 32) u96 96),(R Z7602 u116 116),(R u79 Z656 79)⟩,⟨Z1479,Z5996,Z1479,Z1479⟩,⟨(R u49 Z2518 49),(R (R Z6704 u116 116) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3463,Z7100,Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5288 u103 103),(R Z7732 u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1822,Z6106,Z1822,Z1822⟩,⟨(R u38 Z2761 38),(R (R Z6803 u88 88) u116 116),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3703,(R (R Z7186 u82 82) u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4271 u32 32) u96 96),(R (R Z7317 u88 88) u116 116),(R Z167 u12 12)⟩,⟨Z1090,(R (R (R Z5537 u32 32) u90 90) u96 96),Z1090,Z1090⟩,⟨Z2087,(R Z6360 u88 88),Z2087,Z2087⟩,⟨(R u127 Z3062 127),(R (R Z6908 u70 70) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z455,(R (R (R Z4849 u32 32) u96 96) u100 100),(R Z7524 u88 88),Z455⟩,⟨Z1301,(R (R Z5742 u32 32) u96 96),Z1301,Z1301⟩,⟨(R u38 Z2353 38),Z6570,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3257 127),(R Z7018 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z703,(R Z5177 u106 106),Z7639,Z703⟩,⟨Z1510,Z6028,Z1510,Z1510⟩,⟨Z2541,(R Z6727 u70 70),Z2541,Z2541⟩,⟨Z3525,Z7120,Z3525,Z3525⟩⟩,⟨⟨Z953,(R (R Z5316 u32 32) u96 96),Z7758,Z953⟩,⟨(R u38 Z1879 38),(R Z6163 u118 118),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2850 127),Z6823,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3758,(R (R Z7211 u82 82) u88 88),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,(R (R Z7235 u82 82) u116 116),(R u65 Z24 65)⟩,⟨Z982,(R (R Z5368 u32 32) u96 96),(R Z7792 u118 118),Z982⟩,⟨(R u38 Z1938 38),(R Z6203 u82 82),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u49 Z2920 49),Z6850,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4542 u32 32) u96 96),(R Z7410 u88 88),(R u38 Z262 38)⟩,⟨Z1168,(R Z5581 u90 90),Z1168,Z1168⟩,⟨Z2153,Z6416,Z2153,Z2153⟩,⟨(R u63 Z3128 63),(R (R Z6948 u70 70) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4888 u106 106),(R Z7553 u88 88),(R u79 Z550 79)⟩,⟨Z1375,(R Z5823 u103 103),Z1375,Z1375⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6619 u116 116),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3319,(R Z7046 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5224 u32 32) u90 90) u96 96),(R Z7670 u116 116),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6060 u70 70),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6748 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3591,Z7144,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R Z7257 u82 82),(R u1 Z42 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5413,(R Z7816 u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R u38 Z2034 38),Z6244,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2977,(R Z6878 u116 116),Z2977,Z2977⟩⟩,⟨⟨Z366,Z4768,(R Z7488 u118 118),Z366⟩,⟨Z1201,(R (R Z5661 u32 32) u96 96),Z1201,Z1201⟩,⟨(R u108 Z2224 108),Z6492,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3209,(R Z6975 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z5078 u100 100),(R Z7586 u118 118),(R u108 (R u76 Z609 76) 108)⟩,⟨(R (R Z1420 u12 12) u32 32),(R Z5964 u82 82),(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨(R Z2477 u44 44),(R Z6666 u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3412,(R Z7085 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5263 u32 32) u96 96),Z7704,(R u15 Z767 15)⟩,⟨Z1770,(R Z6088 u70 70),Z1770,Z1770⟩,⟨Z2700,(R Z6776 u116 116),Z2700,Z2700⟩,⟨Z3654,Z7169,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4034,(R Z7282 u82 82),(R u65 Z117 65)⟩,⟨Z1077,(R (R Z5465 u100 100) u103 103),(R (R Z7849 u116 116) u118 118),Z1077⟩,⟨Z2050,Z6298,Z2050,Z2050⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6895 u70 70),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4802 u32 32) u96 96),(R (R Z7510 u88 88) u118 118),(R u1 Z414 1)⟩,⟨Z1289,(R (R (R Z5730 u32 32) u96 96) u103 103),Z1289,Z1289⟩,⟨Z2330,Z6548,Z2330,Z2330⟩,⟨(R u63 Z3237 63),(R Z7000 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5142 u32 32) u96 96),Z7611,(R u79 Z660 79)⟩,⟨Z1490,Z6004,Z1490,Z1490⟩,⟨(R u113 Z2527 113),(R Z6711 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3491,Z7106,Z3491,Z3491⟩⟩,⟨⟨Z886,(R Z5295 u106 106),(R Z7739 u118 118),Z886⟩,⟨Z1830,Z6120,Z1830,Z1830⟩,⟨Z2768,Z6808,Z2768,Z2768⟩,⟨Z3713,(R Z7191 u82 82),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R (R Z4378 u32 32) u90 90) u96 96),(R Z7341 u118 118),(R u76 Z181 76)⟩,⟨Z1094,(R (R (R Z5541 u32 32) u90 90) u96 96),Z1094,Z1094⟩,⟨Z2108,(R Z6368 u88 88),Z2108,Z2108⟩,⟨Z3086,(R (R (R Z6914 u70 70) u82 82) u116 116),Z3086,Z3086⟩⟩,⟨⟨Z479,(R (R Z4854 u32 32) u96 96),(R (R Z7529 u88 88) u118 118),Z479⟩,⟨Z1305,(R (R Z5747 u32 32) u96 96),Z1305,Z1305⟩,⟨(R u38 Z2357 38),Z6578,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3261 127),(R Z7023 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z710,Z5190,Z7643,Z710⟩,⟨Z1520,(R (R Z6034 u70 70) u82 82),Z1520,Z1520⟩,⟨(R u49 Z2545 49),(R Z6731 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3542,(R Z7126 u118 118),Z3542,Z3542⟩⟩,⟨⟨Z965,(R (R Z5332 u90 90) u103 103),(R (R Z7766 u116 116) u118 118),Z965⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z6172 u82 82),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2866,Z6828,Z2866,Z2866⟩,⟨Z3762,(R Z7215 u82 82),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3831,(R Z7241 u82 82),(R u65 Z28 65)⟩,⟨Z986,(R (R Z5372 u32 32) u96 96),(R Z7796 u118 118),Z986⟩,⟨(R u38 Z1942 38),(R Z6211 u82 82),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2943 113),Z6856,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z300,(R (R Z4549 u32 32) u96 96),Z7446,Z300⟩,⟨(R Z1177 u88 88),(R (R (R Z5601 u32 32) u96 96) u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2157 u44 44),(R Z6442 u118 118),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3153 127),(R (R Z6952 u70 70) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4902,(R (R Z7562 u88 88) u118 118),(R u76 Z593 76)⟩,⟨Z1387,Z5862,Z1387,Z1387⟩,⟨(R (R Z2400 u102 102) u106 106),Z6627,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3328,(R (R Z7051 u82 82) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z747 79),(R Z5231 u90 90),(R Z7682 u116 116),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6067 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2653,(R Z6752 u82 82),Z2653,Z2653⟩,⟨Z3613,(R Z7150 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R (R Z7263 u82 82) u118 118),(R u65 Z63 65)⟩,⟨Z1048,(R (R (R Z5420 u32 32) u90 90) u96 96),(R Z7821 u118 118),Z1048⟩,⟨Z2038,Z6260,Z2038,Z2038⟩,⟨Z2984,(R Z6882 u116 116),Z2984,Z2984⟩⟩,⟨⟨Z376,(R Z4774 u100 100),(R Z7494 u88 88),Z376⟩,⟨Z1235,(R (R (R (R Z5710 u32 32) u96 96) u100 100) u106 106),Z1235,Z1235⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6512,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3216,(R Z6981 u70 70),Z3216,Z3216⟩⟩,⟨⟨Z618,(R Z5092 u100 100),Z7590,Z618⟩,⟨(R u76 Z1440 76),(R Z5976 u88 88),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u108 Z2492 108),(R Z6691 u116 116),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3420,(R (R Z7092 u88 88) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5267 u32 32) u96 96),Z7717,(R u79 (R u76 Z789 76) 79)⟩,⟨Z1788,(R (R Z6094 u70 70) u118 118),Z1788,Z1788⟩,⟨(R u49 Z2719 49),(R Z6793 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3672,(R Z7173 u82 82),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4190,(R (R (R Z7290 u82 82) u116 116) u118 118),(R u65 Z128 65)⟩,⟨Z1081,(R (R (R Z5510 u32 32) u90 90) u96 96),Z1081,Z1081⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),Z6314,(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R u63 Z3024 63),(R Z6900 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4815 u32 32) u90 90) u96 96),(R Z7515 u88 88),(R u65 Z437 65)⟩,⟨Z1293,(R (R (R Z5734 u32 32) u96 96) u106 106),Z1293,Z1293⟩,⟨Z2344,(R Z6559 u116 116),Z2344,Z2344⟩,⟨(R u127 Z3249 127),(R (R Z7007 u70 70) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z689,(R (R Z5146 u32 32) u96 96),(R Z7628 u118 118),Z689⟩,⟨Z1497,Z6014,Z1497,Z1497⟩,⟨(R u113 Z2531 113),(R Z6716 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3498,Z7111,Z3498,Z3498⟩⟩,⟨⟨Z917,Z5301,(R Z7745 u116 116),Z917⟩,⟨(R Z1839 u44 44),Z6132,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2806,Z6814,Z2806,Z2806⟩,⟨Z3719,(R (R Z7200 u82 82) u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4427 u32 32) u96 96),Z7369,(R u1 Z200 1)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R Z5547 u90 90) u100 100),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2128,(R Z6386 u88 88),Z2128,Z2128⟩,⟨(R Z3096 u44 44),(R (R Z6930 u70 70) u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4858 u32 32) u96 96),(R (R Z7536 u88 88) u116 116),(R Z483 u12 12)⟩,⟨Z1310,(R (R Z5751 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2361,Z6588,Z2361,Z2361⟩,⟨(R u63 Z3266 63),(R Z7033 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z5197 u32 32) u96 96),Z7648,(R Z719 u70 70)⟩,⟨Z1546,(R Z6042 u70 70),Z1546,Z1546⟩,⟨(R u49 Z2549 49),Z6735,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3557,Z7130,Z3557,Z3557⟩⟩,⟨⟨Z970,(R Z5336 u90 90),Z7770,Z970⟩,⟨(R u38 Z1926 38),(R (R Z6180 u82 82) u88 88),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2878,Z6832,Z2878,Z2878⟩,⟨Z3767,(R Z7219 u82 82),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3794,(R Z7226 u82 82),(R u1 Z9 1)⟩,⟨Z975,Z5350,Z7778,Z975⟩,⟨(R u38 Z1931 38),(R Z6192 u82 82),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2885,Z6840,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4516 u32 32) u96 96) u100 100),(R Z7396 u116 116),(R u65 Z237 65)⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R (R Z5563 u90 90) u103 103),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118)⟩,⟨Z2135,(R Z6398 u88 88),Z2135,Z2135⟩,⟨(R u108 Z3109 108),(R Z6937 u70 70),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4866 u100 100),(R (R Z7544 u88 88) u118 118),(R (R Z510 u90 90) u106 106)⟩,⟨Z1343,(R (R Z5765 u100 100) u103 103),Z1343,Z1343⟩,⟨(R u38 Z2366 38),Z6598,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3291 127),(R (R Z7039 u82 82) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z727 15),Z5203,(R Z7657 u116 116),(R u15 Z727 15)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z6050 u70 70),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2594,Z6740,Z2594,Z2594⟩,⟨Z3575,Z7136,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,Z3854,(R Z7248 u82 82),Z35⟩,⟨Z995,(R Z5392 u103 103),Z7802,Z995⟩,⟨Z1998,(R (R Z6226 u82 82) u118 118),Z1998,Z1998⟩,⟨(R u113 Z2955 113),Z6865,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4634 u103 103),Z7467,(R u79 Z331 79)⟩,⟨Z1186,(R (R Z5606 u32 32) u96 96),Z1186,Z1186⟩,⟨(R Z2210 u44 44),Z6455,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3177,(R Z6959 u70 70),Z3177,Z3177⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z5068,Z7567,(R u108 (R u76 Z601 76) 108)⟩,⟨Z1393,Z5890,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6640,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3372,(R Z7068 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z752 79),Z5245,(R Z7687 u118 118),(R u79 Z752 79)⟩,⟨(R u38 Z1723 38),(R Z6075 u70 70),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2665,(R Z6757 u82 82),Z2665,Z2665⟩,⟨Z3639,(R Z7156 u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3880,(R Z7271 u82 82),(R u1 Z89 1)⟩,⟨Z1064,(R (R (R Z5457 u32 32) u96 96) u106 106),(R (R Z7830 u116 116) u118 118),Z1064⟩,⟨(R u38 Z2043 38),(R Z6282 u116 116),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2990,(R Z6888 u70 70),Z2990,Z2990⟩⟩,⟨⟨Z397,(R (R Z4788 u32 32) u96 96),(R Z7501 u88 88),Z397⟩,⟨Z1274,(R (R (R Z5715 u32 32) u96 96) u100 100),Z1274,Z1274⟩,⟨Z2300,Z6538,Z2300,Z2300⟩,⟨Z3226,(R Z6991 u70 70),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5107 u90 90) u103 103),Z7597,(R u79 Z646 79)⟩,⟨Z1470,Z5992,Z1470,Z1470⟩,⟨(R u49 Z2509 49),Z6700,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3456,Z7097,Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5274 u100 100),Z7729,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1817 u103 103),(R Z6100 u70 70),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2745 113),(R Z6798 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3686,(R Z7180 u82 82),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4254,(R Z7309 u88 88),(R Z162 u12 12)⟩,⟨Z1087,(R (R (R (R Z5534 u32 32) u90 90) u96 96) u103 103),Z1087,Z1087⟩,⟨Z2083,(R Z6352 u88 88),Z2083,Z2083⟩,⟨(R u127 Z3051 127),(R (R Z6905 u70 70) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4827 u32 32) u96 96),(R Z7521 u88 88),(R u65 Z449 65)⟩,⟨Z1298,(R (R Z5739 u32 32) u96 96),Z1298,Z1298⟩,⟨(R u38 Z2350 38),Z6566,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3254 127),(R (R Z7014 u70 70) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z695,(R Z5173 u106 106),Z7635,Z695⟩,⟨Z1507,(R Z6023 u118 118),Z1507,Z1507⟩,⟨(R u113 Z2537 113),(R Z6722 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3519,Z7117,Z3519,Z3519⟩⟩,⟨⟨Z949,Z5311,(R Z7752 u118 118),Z949⟩,⟨(R u38 Z1873 38),Z6148,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2837 127),Z6820,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3739,(R (R Z7206 u82 82) u88 88),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,(R Z7230 u82 82),(R u65 Z21 65)⟩,⟨Z979,(R (R (R Z5365 u32 32) u96 96) u103 103),Z7783,Z979⟩,⟨(R u38 Z1935 38),(R Z6198 u82 82),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6846 u118 118),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u38 Z251 38),(R (R Z4536 u32 32) u96 96),(R Z7407 u88 88),(R u38 Z251 38)⟩,⟨Z1154,(R (R Z5571 u90 90) u106 106),Z1154,Z1154⟩,⟨Z2144,Z6410,Z2144,Z2144⟩,⟨(R Z3119 u116 116),(R Z6945 u70 70),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4884 u106 106),(R (R Z7549 u88 88) u116 116),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1367,(R Z5783 u100 100),Z1367,Z1367⟩,⟨Z2378,Z6607,Z2378,Z2378⟩,⟨(R u127 Z3298 127),(R Z7043 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5211 u32 32) u96 96),(R Z7665 u118 118),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6055 u70 70),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),(R Z6745 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3585,Z7141,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R (R Z7254 u82 82) u116 116),(R u1 Z39 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z5402 u106 106),(R Z7813 u118 118),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R u38 Z2031 38),(R Z6232 u82 82),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2965,Z6870,Z2965,Z2965⟩⟩,⟨⟨(R Z349 u103 103),(R Z4758 u100 100),(R Z7484 u118 118),(R Z349 u103 103)⟩,⟨Z1194,(R (R Z5658 u32 32) u96 96),Z1194,Z1194⟩,⟨(R u108 Z2218 108),Z6472,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3201,(R Z6971 u70 70),Z3201,Z3201⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z5072,Z7577,(R u108 (R u76 Z606 76) 108)⟩,⟨Z1403,(R Z5956 u70 70),Z1403,Z1403⟩,⟨Z2454,Z6652,Z2454,Z2454⟩,⟨Z3395,(R Z7082 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5260 u32 32) u96 96) u103 103),(R Z7695 u118 118),(R u79 Z757 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6080 u70 70),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2669,(R Z6763 u82 82),Z2669,Z2669⟩,⟨Z3647,Z7162,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,(R (R Z7276 u82 82) u118 118),(R u1 Z104 1)⟩,⟨Z1074,(R (R Z5461 u32 32) u96 96),(R Z7838 u118 118),Z1074⟩,⟨Z2047,Z6292,Z2047,Z2047⟩,⟨(R Z3012 u106 106),(R Z6892 u70 70),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z404 u88 88),Z4795,(R Z7505 u88 88),(R Z404 u88 88)⟩,⟨(R Z1285 u90 90),(R (R (R Z5727 u32 32) u96 96) u103 103),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2327,Z6543,Z2327,Z2327⟩,⟨(R u63 Z3232 63),(R Z6997 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5138 u32 32) u96 96) u100 100),Z7604,(R u79 Z657 79)⟩,⟨Z1480,Z5998,Z1480,Z1480⟩,⟨(R u49 Z2524 49),(R Z6706 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,Z7103,Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5290 u103 103),Z7734,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1824,Z6108,Z1824,Z1824⟩,⟨Z2762,(R (R Z6804 u88 88) u118 118),Z2762,Z2762⟩,⟨Z3704,(R Z7187 u82 82),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4272 u32 32) u96 96),(R Z7319 u88 88),(R u76 Z172 76)⟩,⟨Z1091,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1091,Z1091⟩,⟨Z2104,(R Z6362 u88 88),Z2104,Z2104⟩,⟨(R u127 Z3063 127),(R (R Z6909 u70 70) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z459,(R (R (R Z4851 u32 32) u96 96) u103 103),(R Z7525 u88 88),Z459⟩,⟨Z1302,(R (R Z5743 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2354,Z6571,Z2354,Z2354⟩,⟨(R u127 Z3258 127),(R (R Z7019 u70 70) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z704,Z5183,(R Z7640 u116 116),Z704⟩,⟨Z1517,(R Z6030 u70 70),Z1517,Z1517⟩,⟨(R u49 Z2542 49),(R (R Z6728 u70 70) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3531,Z7121,Z3531,Z3531⟩⟩,⟨⟨Z960,(R Z5328 u90 90),(R Z7763 u116 116),Z960⟩,⟨(R u38 Z1880 38),(R Z6164 u118 118),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R Z2855 u103 103),Z6825,(R Z2855 u103 103),(R Z2855 u103 103)⟩,⟨Z3759,(R (R (R Z7212 u82 82) u88 88) u116 116),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R (R Z7236 u82 82) u118 118),(R u65 Z25 65)⟩,⟨Z983,(R (R Z5369 u32 32) u96 96),Z7793,Z983⟩,⟨(R u38 Z1939 38),(R Z6204 u82 82),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u49 Z2921 49),(R Z6853 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z4544 u32 32) u96 96),Z7413,(R u38 Z263 38)⟩,⟨Z1171,(R Z5583 u90 90),Z1171,Z1171⟩,⟨Z2154,Z6424,Z2154,Z2154⟩,⟨(R u63 Z3140 63),(R (R Z6949 u70 70) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4892,(R (R Z7555 u88 88) u118 118),(R u79 Z551 79)⟩,⟨Z1376,(R Z5843 u106 106),Z1376,Z1376⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6620 u116 116),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3320,(R Z7047 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5225 u90 90) u100 100),(R Z7671 u118 118),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6062 u70 70),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6749 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3593,Z7145,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R Z7258 u82 82),(R u1 Z43 1)⟩,⟨Z1023,Z5414,(R Z7817 u118 118),Z1023⟩,⟨Z2035,Z6246,Z2035,Z2035⟩,⟨Z2978,(R Z6879 u118 118),Z2978,Z2978⟩⟩,⟨⟨Z369,Z4771,(R Z7489 u88 88),Z369⟩,⟨Z1205,(R (R Z5662 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2230,Z6496,Z2230,Z2230⟩,⟨Z3210,(R Z6978 u70 70),Z3210,Z3210⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z5084,Z7587,(R u108 (R u76 Z610 76) 108)⟩,⟨(R u76 Z1428 76),Z5966,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2478,(R Z6667 u118 118),Z2478,Z2478⟩,⟨Z3413,(R Z7088 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5264 u32 32) u96 96),(R Z7710 u118 118),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1771,(R (R Z6090 u70 70) u116 116),Z1771,Z1771⟩,⟨(R u49 Z2706 49),(R Z6777 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3656,(R (R Z7170 u116 116) u118 118),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4038,(R (R Z7287 u82 82) u116 116),(R u65 Z118 65)⟩,⟨Z1078,(R Z5469 u100 100),(R Z7851 u118 118),Z1078⟩,⟨Z2055,Z6302,Z2055,Z2055⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6897 u70 70),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4803 u100 100),(R Z7511 u88 88),(R u1 Z415 1)⟩,⟨Z1290,(R (R (R Z5731 u32 32) u96 96) u103 103),Z1290,Z1290⟩,⟨Z2338,Z6555,Z2338,Z2338⟩,⟨(R u63 Z3241 63),(R Z7002 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z669,(R (R Z5143 u32 32) u96 96),(R Z7615 u116 116),Z669⟩,⟨Z1494,Z6006,Z1494,Z1494⟩,⟨(R u113 Z2528 113),(R Z6712 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3493,Z7107,Z3493,Z3493⟩⟩,⟨⟨Z887,(R Z5296 u106 106),Z7740,Z887⟩,⟨Z1831,Z6124,Z1831,Z1831⟩,⟨(R u38 Z2769 38),Z6809,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3715,(R Z7193 u82 82),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R (R Z4380 u32 32) u90 90) u96 96),Z7355,(R u76 Z184 76)⟩,⟨Z1095,(R (R (R Z5543 u90 90) u100 100) u103 103),Z1095,Z1095⟩,⟨Z2109,(R Z6370 u88 88),Z2109,Z2109⟩,⟨(R Z3092 u44 44),(R (R (R Z6915 u70 70) u82 82) u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4855 u32 32) u96 96),(R Z7530 u88 88),(R Z480 u12 12)⟩,⟨Z1306,(R (R Z5748 u32 32) u96 96),Z1306,Z1306⟩,⟨Z2358,Z6579,Z2358,Z2358⟩,⟨(R u127 Z3262 127),(R Z7026 u70 70),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z713,Z5193,Z7644,Z713⟩,⟨Z1534,(R (R Z6035 u70 70) u82 82),Z1534,Z1534⟩,⟨(R u49 Z2546 49),Z6732,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3545,Z7127,Z3545,Z3545⟩⟩,⟨⟨Z966,(R (R Z5333 u90 90) u106 106),(R Z7767 u116 116),Z966⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z6174 u82 82),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2871,Z6829,Z2871,Z2871⟩,⟨Z3763,(R Z7216 u82 82),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3842,(R Z7244 u82 82),(R u65 Z29 65)⟩,⟨Z987,(R (R Z5374 u100 100) u103 103),Z7797,Z987⟩,⟨(R u38 Z1943 38),(R Z6212 u82 82),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2946 113),(R Z6860 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4550 u32 32) u96 96),(R Z7451 u118 118),(R u15 Z308 15)⟩,⟨(R Z1179 u88 88),(R (R Z5602 u32 32) u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2159 u44 44),(R Z6444 u118 118),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3154 127),(R (R Z6955 u70 70) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z594 76),(R Z5059 u90 90),(R Z7563 u88 88),(R u76 Z594 76)⟩,⟨Z1388,Z5865,Z1388,Z1388⟩,⟨Z2401,Z6628,Z2401,Z2401⟩,⟨Z3351,(R Z7052 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z748 79),(R Z5232 u90 90),(R Z7683 u118 118),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6068 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2655,(R Z6753 u82 82),Z2655,Z2655⟩,⟨Z3620,Z7151,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R Z7264 u82 82),(R u65 Z65 65)⟩,⟨Z1051,(R (R Z5432 u32 32) u96 96),Z7822,Z1051⟩,⟨Z2039,Z6268,Z2039,Z2039⟩,⟨Z2986,(R Z6883 u118 118),Z2986,Z2986⟩⟩,⟨⟨Z377,Z4779,(R Z7497 u88 88),Z377⟩,⟨Z1236,(R (R (R Z5711 u32 32) u96 96) u100 100),Z1236,Z1236⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6532,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3219,(R Z6985 u70 70),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z621 15),Z5099,Z7593,(R u15 Z621 15)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5978,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2494,(R Z6694 u118 118),Z2494,Z2494⟩,⟨Z3451,(R (R Z7093 u88 88) u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5269 u100 100) u103 103),(R Z7720 u116 116),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1789,(R (R Z6095 u70 70) u118 118),Z1789,Z1789⟩,⟨(R u113 Z2738 113),(R Z6794 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3680,(R (R Z7174 u82 82) u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4202,(R (R Z7291 u82 82) u116 116),(R u65 Z129 65)⟩,⟨Z1082,(R (R Z5511 u90 90) u100 100),Z1082,Z1082⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),(R Z6338 u116 116),(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨(R u63 Z3025 63),(R (R Z6901 u70 70) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4816 u90 90) u100 100),(R Z7516 u88 88),(R u65 Z440 65)⟩,⟨Z1294,(R (R (R Z5735 u32 32) u96 96) u106 106),Z1294,Z1294⟩,⟨Z2345,(R Z6560 u116 116),Z2345,Z2345⟩,⟨(R u127 Z3250 127),(R Z7008 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z690,(R (R Z5147 u32 32) u96 96),(R Z7631 u116 116),Z690⟩,⟨Z1499,Z6015,Z1499,Z1499⟩,⟨(R u113 Z2532 113),(R (R Z6717 u70 70) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3500,Z7112,Z3500,Z3500⟩⟩,⟨⟨Z922,Z5307,(R Z7746 u118 118),Z922⟩,⟨(R Z1840 u44 44),Z6136,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u63 Z2814 63),(R Z6815 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3721,(R (R Z7202 u82 82) u88 88),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4428 u32 32) u96 96),Z7376,(R u1 Z201 1)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R Z5548 u90 90) u100 100),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R Z2130 u106 106),(R Z6388 u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3097 u44 44),(R Z6931 u70 70),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z484,(R (R Z4860 u100 100) u103 103),(R (R Z7537 u88 88) u118 118),Z484⟩,⟨Z1311,(R (R Z5752 u32 32) u96 96),Z1311,Z1311⟩,⟨(R u38 Z2362 38),(R Z6591 u116 116),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3267 63),(R (R (R Z7034 u70 70) u116 116) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z721 u70 70),(R Z5198 u100 100),(R Z7649 u116 116),(R Z721 u70 70)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6043 u70 70),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2550 49),Z6736,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3559,Z7131,Z3559,Z3559⟩⟩,⟨⟨Z971,(R Z5337 u90 90),(R Z7773 u116 116),Z971⟩,⟨(R u38 Z1927 38),(R Z6182 u82 82),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2880,Z6835,Z2880,Z2880⟩,⟨Z3771,(R Z7220 u82 82),Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3797,(R Z7227 u82 82),(R u1 Z18 1)⟩,⟨Z976,(R (R Z5352 u32 32) u96 96),(R Z7779 u116 116),Z976⟩,⟨(R u38 Z1932 38),(R Z6194 u82 82),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z6841,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4524 u32 32) u96 96) u103 103),(R Z7397 u118 118),(R u65 Z238 65)⟩,⟨Z1129,(R (R Z5567 u90 90) u106 106),Z1129,Z1129⟩,⟨Z2141,(R Z6400 u88 88),Z2141,Z2141⟩,⟨Z3110,(R Z6939 u70 70),Z3110,Z3110⟩⟩,⟨⟨Z512,(R Z4879 u103 103),(R Z7545 u88 88),Z512⟩,⟨Z1355,(R (R Z5771 u100 100) u106 106),Z1355,Z1355⟩,⟨Z2367,Z6599,Z2367,Z2367⟩,⟨(R u127 Z3292 127),(R Z7040 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z728 15),Z5204,Z7659,(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6051 u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2596 49),Z6741,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3578,Z7137,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R Z7249 u82 82),(R u1 Z36 1)⟩,⟨Z1004,(R Z5393 u103 103),Z7804,Z1004⟩,⟨Z2001,(R (R Z6227 u82 82) u118 118),Z2001,Z2001⟩,⟨(R u113 Z2956 113),(R Z6866 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4638 u103 103),(R Z7471 u116 116),(R u79 Z334 79)⟩,⟨Z1188,(R (R Z5607 u32 32) u96 96),Z1188,Z1188⟩,⟨(R Z2212 u44 44),Z6456,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3194,(R Z6961 u70 70),Z3194,Z3194⟩⟩,⟨⟨(R u76 Z602 76),Z5069,Z7571,(R u76 Z602 76)⟩,⟨Z1394,Z5918,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6647 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3378,Z7078,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5247 u32 32) u96 96),Z7688,(R u79 Z753 79)⟩,⟨Z1736,(R Z6076 u70 70),Z1736,Z1736⟩,⟨Z2666,(R Z6760 u82 82),Z2666,Z2666⟩,⟨Z3641,Z7157,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3881,(R Z7272 u82 82),(R u1 Z90 1)⟩,⟨Z1070,(R (R Z5458 u32 32) u96 96),(R Z7831 u116 116),Z1070⟩,⟨(R u38 Z2044 38),(R Z6286 u118 118),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2991,(R Z6889 u70 70),Z2991,Z2991⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4789 u100 100),(R Z7502 u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1277,(R (R (R Z5716 u32 32) u96 96) u100 100),Z1277,Z1277⟩,⟨Z2318,Z6539,Z2318,Z2318⟩,⟨(R Z3227 u118 118),(R Z6992 u70 70),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z647 79),(R Z5111 u90 90),Z7598,(R u79 Z647 79)⟩,⟨Z1471,Z5994,Z1471,Z1471⟩,⟨(R u49 Z2511 49),(R (R Z6702 u116 116) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3458,Z7098,Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5276 u100 100),(R (R Z7730 u116 116) u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1819,(R Z6102 u82 82),Z1819,Z1819⟩,⟨(R Z2750 u118 118),(R Z6799 u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3691,(R Z7181 u82 82),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4269 u32 32) u96 96),(R Z7310 u88 88),Z164⟩,⟨Z1088,(R (R (R (R Z5535 u32 32) u90 90) u96 96) u106 106),Z1088,Z1088⟩,⟨Z2084,(R Z6354 u88 88),Z2084,Z2084⟩,⟨(R u127 Z3056 127),(R (R Z6906 u70 70) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4836,(R Z7522 u88 88),(R u65 Z450 65)⟩,⟨Z1299,(R (R Z5740 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2351,Z6567,Z2351,Z2351⟩,⟨(R u127 Z3255 127),(R Z7015 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z696,(R Z5174 u106 106),Z7636,Z696⟩,⟨Z1508,(R Z6024 u118 118),Z1508,Z1508⟩,⟨(R u113 Z2538 113),(R Z6723 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3521,Z7118,Z3521,Z3521⟩⟩,⟨⟨Z950,Z5312,Z7753,Z950⟩,⟨(R u38 Z1874 38),Z6155,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2841 127),Z6821,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3741,(R (R Z7208 u82 82) u88 88),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,(R Z7231 u82 82),(R u65 Z22 65)⟩,⟨Z980,(R (R (R Z5366 u32 32) u96 96) u106 106),(R Z7784 u116 116),Z980⟩,⟨(R u38 Z1936 38),(R Z6200 u82 82),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z6847,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4538 u32 32) u96 96),(R (R Z7408 u88 88) u116 116),(R u38 Z256 38)⟩,⟨Z1155,(R Z5577 u90 90),Z1155,Z1155⟩,⟨Z2145,Z6412,Z2145,Z2145⟩,⟨(R u63 Z3125 63),(R (R Z6946 u70 70) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4886 u106 106),(R (R Z7550 u88 88) u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1369,(R Z5786 u100 100),Z1369,Z1369⟩,⟨Z2384,Z6615,Z2384,Z2384⟩,⟨Z3317,(R Z7044 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z741 15),(R Z5212 u100 100),Z7666,(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6056 u70 70),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2632 113),(R Z6746 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3587,(R Z7142 u116 116),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R (R Z7255 u82 82) u118 118),(R u1 Z40 1)⟩,⟨(R (R Z1020 u82 82) u116 116),Z5406,Z7814,(R (R Z1020 u82 82) u116 116)⟩,⟨(R u38 Z2032 38),(R Z6238 u88 88),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2968,(R Z6871 u116 116),Z2968,Z2968⟩⟩,⟨⟨Z353,Z4765,(R (R Z7486 u116 116) u118 118),Z353⟩,⟨Z1195,(R (R Z5659 u32 32) u96 96),Z1195,Z1195⟩,⟨(R u108 Z2219 108),(R Z6486 u118 118),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3202,(R Z6972 u70 70),Z3202,Z3202⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z5074 u90 90),Z7581,(R u108 (R u76 Z607 76) 108)⟩,⟨Z1409,Z5960,Z1409,Z1409⟩,⟨(R Z2475 u44 44),Z6660,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3397,(R Z7083 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5261 u32 32) u96 96) u106 106),Z7696,(R u15 Z760 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6086 u70 70),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2670,(R Z6765 u88 88),Z2670,Z2670⟩,⟨Z3651,(R Z7167 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4008 u32 32) u96 96),(R Z7277 u82 82),(R u65 Z115 65)⟩,⟨Z1075,(R (R Z5462 u32 32) u96 96),Z7839,Z1075⟩,⟨Z2048,(R Z6294 u88 88),Z2048,Z2048⟩,⟨(R Z3013 u90 90),(R Z6893 u70 70),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4796,(R Z7508 u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R Z1286 u90 90),(R (R (R Z5728 u32 32) u96 96) u103 103),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2328,Z6544,Z2328,Z2328⟩,⟨(R u63 Z3233 63),(R (R Z6998 u70 70) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5140 u32 32) u96 96) u103 103),Z7606,(R u79 Z658 79)⟩,⟨Z1481,Z5999,Z1481,Z1481⟩,⟨(R u113 Z2525 113),(R Z6707 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3488,(R Z7104 u116 116),Z3488,Z3488⟩⟩,⟨⟨Z875,(R Z5292 u106 106),Z7737,Z875⟩,⟨Z1825,(R Z6114 u88 88),Z1825,Z1825⟩,⟨Z2766,(R Z6805 u88 88),Z2766,Z2766⟩,⟨Z3706,(R (R Z7188 u82 82) u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4302,Z7322,(R u76 Z175 76)⟩,⟨Z1092,(R (R (R Z5539 u32 32) u90 90) u96 96),Z1092,Z1092⟩,⟨Z2105,(R Z6364 u88 88),Z2105,Z2105⟩,⟨Z3068,(R (R Z6910 u70 70) u82 82),Z3068,Z3068⟩⟩,⟨⟨Z469,(R (R (R Z4852 u32 32) u96 96) u106 106),(R Z7527 u88 88),Z469⟩,⟨Z1303,(R (R Z5745 u32 32) u96 96),Z1303,Z1303⟩,⟨Z2355,Z6572,Z2355,Z2355⟩,⟨(R u127 Z3259 127),(R (R Z7020 u70 70) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z707,Z5186,(R Z7641 u118 118),Z707⟩,⟨Z1518,(R Z6031 u70 70),Z1518,Z1518⟩,⟨(R u49 Z2543 49),(R (R Z6729 u70 70) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3536,Z7124,Z3536,Z3536⟩⟩,⟨⟨Z961,(R (R (R Z5329 u32 32) u90 90) u96 96),(R Z7764 u118 118),Z961⟩,⟨Z1887,Z6168,Z1887,Z1887⟩,⟨Z2859,(R Z6826 u116 116),Z2859,Z2859⟩,⟨Z3760,(R (R (R Z7213 u82 82) u88 88) u118 118),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R Z7237 u82 82),(R u65 Z26 65)⟩,⟨Z984,(R (R Z5370 u32 32) u96 96),(R (R Z7794 u116 116) u118 118),Z984⟩,⟨(R u38 Z1940 38),(R Z6208 u82 82),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u49 Z2932 49),(R Z6854 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4546 u32 32) u96 96),(R Z7442 u118 118),(R u38 Z267 38)⟩,⟨Z1174,(R (R (R Z5598 u32 32) u96 96) u100 100),Z1174,Z1174⟩,⟨Z2155,Z6436,Z2155,Z2155⟩,⟨(R u127 Z3151 127),(R (R Z6950 u70 70) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4898,(R Z7556 u88 88),(R u79 Z555 79)⟩,⟨Z1381,(R Z5850 u106 106),Z1381,Z1381⟩,⟨(R Z2398 u102 102),(R Z6622 u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3324,(R Z7049 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5228 u90 90) u106 106),Z7672,(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6063 u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),(R (R Z6750 u82 82) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3595,Z7148,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R Z7261 u82 82),(R u1 Z44 1)⟩,⟨Z1025,Z5415,Z7819,Z1025⟩,⟨Z2036,Z6248,Z2036,Z2036⟩,⟨Z2980,Z6880,Z2980,Z2980⟩⟩,⟨⟨Z372,Z4772,(R Z7490 u88 88),Z372⟩,⟨(R Z1207 u32 32),Z5698,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2241,Z6500,Z2241,Z2241⟩,⟨Z3213,(R (R Z6979 u70 70) u116 116),Z3213,Z3213⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z5088 u90 90),Z7588,(R u108 (R u76 Z611 76) 108)⟩,⟨Z1429,Z5968,Z1429,Z1429⟩,⟨(R Z2479 u44 44),(R Z6668 u118 118),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3417,(R Z7089 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5265 u32 32) u96 96),(R Z7715 u116 116),(R u79 Z786 79)⟩,⟨Z1772,(R (R Z6091 u70 70) u116 116),Z1772,Z1772⟩,⟨(R u49 Z2707 49),Z6778,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3658,(R Z7171 u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4146 u32 32) u96 96),(R (R Z7288 u82 82) u118 118),(R u65 Z126 65)⟩,⟨Z1079,(R Z5484 u103 103),(R (R Z7852 u116 116) u118 118),Z1079⟩,⟨Z2076,Z6310,Z2076,Z2076⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z6898 u70 70) u116 116),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z426 1),Z4807,(R Z7512 u88 88),(R u1 Z426 1)⟩,⟨Z1291,(R (R (R Z5732 u32 32) u96 96) u106 106),Z1291,Z1291⟩,⟨Z2342,Z6556,Z2342,Z2342⟩,⟨(R u63 Z3247 63),(R Z7005 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z671,(R (R Z5144 u32 32) u96 96),Z7617,Z671⟩,⟨Z1495,Z6007,Z1495,Z1495⟩,⟨(R u113 Z2529 113),(R Z6713 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3495,Z7108,Z3495,Z3495⟩⟩,⟨⟨Z888,(R Z5297 u106 106),Z7741,Z888⟩,⟨Z1834,Z6128,Z1834,Z1834⟩,⟨(R u38 Z2773 38),Z6810,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3716,(R Z7195 u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4425 u32 32) u96 96),(R Z7359 u116 116),(R Z190 u100 100)⟩,⟨Z1096,(R (R (R Z5544 u90 90) u100 100) u106 106),Z1096,Z1096⟩,⟨Z2121,(R Z6378 u88 88),Z2121,Z2121⟩,⟨(R Z3094 u44 44),(R (R Z6916 u70 70) u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4856 u32 32) u96 96),(R Z7532 u88 88),(R Z481 u12 12)⟩,⟨Z1307,(R (R Z5749 u32 32) u96 96),Z1307,Z1307⟩,⟨(R u38 Z2359 38),Z6580,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3263 127),(R (R Z7031 u70 70) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z716,(R Z5194 u90 90),Z7645,Z716⟩,⟨Z1535,(R (R Z6036 u70 70) u82 82),Z1535,Z1535⟩,⟨(R u49 Z2547 49),Z6733,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3547,Z7128,Z3547,Z3547⟩⟩,⟨⟨Z967,(R Z5334 u90 90),(R Z7768 u118 118),Z967⟩,⟨(R Z1922 u102 102),(R Z6176 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2872,Z6830,Z2872,Z2872⟩,⟨Z3764,(R Z7217 u82 82),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3847,(R (R Z7245 u82 82) u116 116),(R u65 Z30 65)⟩,⟨Z988,(R Z5378 u100 100),Z7799,Z988⟩,⟨(R u38 Z1944 38),(R Z6219 u82 82),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2947 113),(R Z6861 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4551 u32 32) u96 96),Z7454,(R u15 Z309 15)⟩,⟨(R Z1180 u88 88),(R (R Z5603 u32 32) u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2162 u44 44),Z6448,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3162 127),(R (R (R Z6956 u70 70) u88 88) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z5062 u32 32) u96 96),(R (R (R Z7564 u88 88) u116 116) u118 118),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1389,Z5868,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6631,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3352,(R Z7054 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z749 79),(R Z5234 u90 90),Z7684,(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6070 u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2656,(R Z6754 u82 82),Z2656,Z2656⟩,⟨Z3632,Z7152,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R Z7268 u82 82),(R u65 Z70 65)⟩,⟨Z1052,(R (R Z5443 u32 32) u96 96),(R Z7827 u116 116),Z1052⟩,⟨Z2040,Z6270,Z2040,Z2040⟩,⟨Z2987,(R (R Z6884 u70 70) u82 82),Z2987,Z2987⟩⟩,⟨⟨Z378,Z4780,(R (R Z7498 u88 88) u116 116),Z378⟩,⟨Z1259,(R (R (R Z5712 u32 32) u96 96) u100 100),Z1259,Z1259⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6534,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3222,(R Z6988 u70 70),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z622 15),Z5100,(R Z7594 u116 116),(R u15 Z622 15)⟩,⟨Z1447,Z5982,Z1447,Z1447⟩,⟨(R u108 Z2497 108),(R Z6695 u118 118),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3452,(R Z7094 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5270 u100 100) u106 106),Z7722,(R u79 Z793 79)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z6096 u70 70) u118 118),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2739 113),(R Z6795 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3682,(R Z7175 u82 82),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4210 u32 32) u96 96),(R (R Z7292 u82 82) u118 118),(R u65 Z130 65)⟩,⟨Z1083,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1083,Z1083⟩,⟨(R (R Z2080 u102 102) u103 103),(R Z6342 u118 118),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u63 Z3037 63),(R (R Z6902 u70 70) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4819 u90 90) u106 106),(R Z7518 u88 88),(R u65 Z441 65)⟩,⟨Z1295,(R (R (R Z5736 u32 32) u96 96) u106 106),Z1295,Z1295⟩,⟨Z2347,(R Z6562 u118 118),Z2347,Z2347⟩,⟨(R u127 Z3251 127),(R Z7009 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z691,(R (R Z5150 u100 100) u106 106),(R Z7632 u118 118),Z691⟩,⟨Z1500,Z6016,Z1500,Z1500⟩,⟨(R u113 Z2533 113),(R Z6719 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3506,Z7114,Z3506,Z3506⟩⟩,⟨⟨Z940,Z5308,Z7747,Z940⟩,⟨(R Z1843 u44 44),Z6139,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u63 Z2815 63),Z6817,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3722,(R (R Z7203 u82 82) u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4470 u32 32) u96 96),(R Z7380 u116 116),(R u1 Z213 1)⟩,⟨(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R Z5550 u90 90) u100 100),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118)⟩,⟨(R Z2131 u106 106),(R (R Z6390 u88 88) u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u108 Z3100 108),(R (R Z6932 u70 70) u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4861 u100 100) u106 106),(R Z7539 u88 88),(R Z485 u12 12)⟩,⟨Z1312,(R (R (R Z5761 u100 100) u103 103) u106 106),Z1312,Z1312⟩,⟨(R u38 Z2363 38),(R Z6594 u118 118),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3269 63),(R (R Z7035 u70 70) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z722 u70 70),(R Z5200 u103 103),(R Z7650 u118 118),(R Z722 u70 70)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6044 u70 70),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2551 49),Z6737,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3566,Z7133,Z3566,Z3566⟩⟩,⟨⟨Z972,(R Z5339 u90 90),(R Z7774 u118 118),Z972⟩,⟨(R u38 Z1928 38),(R Z6184 u82 82),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2882,(R Z6836 u116 116),Z2882,Z2882⟩,⟨Z3773,(R Z7223 u82 82),Z3773,Z3773⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32262 ok32262)
