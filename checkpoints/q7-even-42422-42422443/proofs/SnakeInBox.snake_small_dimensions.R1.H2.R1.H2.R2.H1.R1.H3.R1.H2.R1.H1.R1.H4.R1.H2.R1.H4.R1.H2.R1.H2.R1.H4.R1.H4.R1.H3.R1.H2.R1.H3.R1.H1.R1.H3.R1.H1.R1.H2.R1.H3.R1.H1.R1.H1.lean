import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s30151 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981863889643962384) (lf 134153572581444) (lf 57349)) (node (lf 1974447) (lf 112163608395816) (lf 1974447) (lf 1974447)) (node (lf 15034163414) (lf 14497079308) (lf 15034163414) (lf 15034163414)) (node (lf 3187075) (lf 107764488110092) (lf 3187075) (lf 3187075))) (node (node (lf 1812045835) (lf 1135019265948090384) (lf 1812045835) (lf 1812045835)) (node (lf 104466155454618) (lf 1080977172346814516) (lf 104466155454618) (lf 104466155454618)) (node (lf 141302345441441) (lf 118759201955890) (lf 141302345441441) (lf 141302345441441)) (node (lf 3375425) (lf 882786898073387028) (lf 3375425) (lf 3375425))) (node (node (lf 85771907383428) (lf 1135012667535654936) (lf 85771907383428) (lf 85771907383428)) (node (lf 8486466157489772093634) (lf 131955087114304) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8255283307) (lf 134155385520202) (lf 8255283307) (lf 8255283307)) (node (lf 3178861) (lf 909834881834975274) (lf 3178861) (lf 3178861))) (node (node (lf 1564833) (lf 837755300651417628) (lf 1564833) (lf 1564833)) (node (lf 100949364644900102929465358) (lf 981897976518230094) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056315) (lf 801715505831755784) (lf 2056315) (lf 2056315)) (node (lf 107214464286772) (lf 118760544862278) (lf 107214464286772) (lf 107214464286772)))) (node (node (node (lf 872488965) (lf 9297861653864642740240) (lf 1098999268645765190) (lf 872488965)) (node (lf 133603213631667) (lf 1008926169741606952) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191345281055680184474) (lf 1004411578487455764) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293453) (lf 118760409694220) (lf 3293453) (lf 3293453))) (node (node (lf 5301739535) (lf 1134986279257047056) (lf 5301739535) (lf 5301739535)) (node (lf 532543) (lf 918844287360761910) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 12818448444) (lf 1990887) (lf 1990887)) (node (lf 3293511) (lf 972892978165727252) (lf 3293511) (lf 3293511))) (node (node (lf 10330320810210796666888) (lf 981897974504865816) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12101532530700077023240) (lf 1135039060378615872) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16175194319) (lf 1044950569250971730) (lf 16175194319) (lf 16175194319)) (node (lf 3375485) (lf 16375218218) (lf 3375485) (lf 3375485))) (node (node (lf 6509830173) (lf 900805695434719260) (lf 6509830173) (lf 6509830173)) (node (lf 12396644407632502259728) (lf 1008926171352268890) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 68726792364093) (lf 990866690986704904) (lf 68726792364093) (lf 68726792364093)) (node (lf 1135014320964337722) (lf 1044950574619754578) (lf 1135014320964337722) (lf 1135014320964337722)))) (node (node (node (lf 9597689991) (lf 1080962876279521296) (lf 16376332368) (lf 9597689991)) (node (lf 16443187381) (lf 7600959373956556062766) (lf 16443187381) (lf 16443187381)) (node (lf 123709890977997) (lf 1004410480183771174) (lf 123709890977997) (lf 123709890977997)) (node (lf 3440925) (lf 120953527566348) (lf 3440925) (lf 3440925))) (node (node (lf 10035389081661512728584) (lf 13690535960) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1153027620231119008) (lf 1080969476167958586) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892455) (lf 107758515519556) (lf 1892455) (lf 1892455)) (node (lf 3227987) (lf 945857087958302758) (lf 3227987) (lf 3227987))) (node (node (lf 12550627467) (lf 16107110424) (lf 12550627467) (lf 12550627467)) (node (lf 1044953874296242312) (lf 9298140907827865796680) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16443662515) (lf 127556167499880) (lf 16443662515) (lf 16443662515)) (node (lf 107214866432024) (lf 882803390747803698) (lf 107214866432024) (lf 107214866432024))) (node (node (lf 417827) (lf 8265105201110486532124) (lf 417827) (lf 417827)) (node (lf 1089990970954113218) (lf 1004384089891045384) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 974943) (lf 118756383260680) (lf 974943) (lf 974943)) (node (lf 13691805816) (lf 107759387836476) (lf 13691805816) (lf 13691805816)))) (node (node (node (lf 40133852274697) (lf 1080969473349386256) (lf 40133852274697) (lf 40133852274697)) (node (lf 9076653869361651925142) (lf 9297996781644673400884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794719) (lf 14497079338) (lf 794719) (lf 794719)) (node (lf 3260715) (lf 891813891221798932) (lf 3260715) (lf 3260715))) (node (node (lf 12013756563) (lf 98964099989528) (lf 12013756563) (lf 12013756563)) (node (lf 8412634141899923931268) (lf 1080987068354265146) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500754985) (lf 1004418178912763974) (lf 66527500754985) (lf 66527500754985)) (node (lf 3318163) (lf 134152364376106) (lf 3318163) (lf 3318163))) (node (node (lf 87971467575444) (lf 6862999529118679597084) (lf 87971467575444) (lf 87971467575444)) (node (lf 8634058124478226456770) (lf 1135024767532761174) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8121147507) (lf 7748299118475156291592) (lf 8121147507) (lf 8121147507)) (node (lf 112163273539612) (lf 14497022012) (lf 112163273539612) (lf 112163273539612))) (node (node (lf 162730472685576) (lf 131953475354664) (lf 162730472685576) (lf 162730472685576)) (node (lf 12618104422856248573974) (lf 1004423672310235144) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9445859000902036996286) (lf 81367887151116) (lf 9445859000902036996286) (lf 9445859000902036996286)) (node (lf 119854821228579) (lf 14496399420) (lf 119854821228579) (lf 119854821228579))))) (node (node (node (node (lf 1106053) (lf 1134986279256260624) (lf 1044953873959944260) (lf 1106053)) (node (lf 16174817425) (lf 109959216431144) (lf 16174817425) (lf 16174817425)) (node (lf 51133398278219) (lf 16376127500) (lf 51133398278219) (lf 51133398278219)) (node (lf 3252619) (lf 14497021964) (lf 3252619) (lf 3252619))) (node (node (lf 13624270987) (lf 1080977169930895376) (lf 13624270987) (lf 13624270987)) (node (lf 35738222026805) (lf 8265123228703135580212) (lf 35738222026805) (lf 35738222026805)) (node (lf 1153045214564941984) (lf 134155385323570) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3506497) (lf 891794097328144404) (lf 3506497) (lf 3506497))) (node (node (lf 98966516703364) (lf 1008916274136809496) (lf 98966516703364) (lf 98966516703364)) (node (lf 8486466157489704943750) (lf 1080977173152120896) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 14967046224) (lf 16040943819) (lf 16040943819)) (node (lf 3342701) (lf 107759387836458) (lf 3342701) (lf 3342701))) (node (node (lf 1564827) (lf 7600923335263932383260) (lf 1564827) (lf 1564827)) (node (lf 131405532717199) (lf 131955220742222) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980599027) (lf 882806691161735176) (lf 16980599027) (lf 16980599027)) (node (lf 927848737836482614) (lf 134153707651142) (lf 927848737836482614) (lf 927848737836482614)))) (node (node (node (lf 4630618117) (lf 900799095143464976) (lf 118760812445770) (lf 4630618117)) (node (lf 1089973376486105234) (lf 123153356161064) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1810525) (lf 1004418175557320724) (lf 1810525) (lf 1810525)) (node (lf 3490065) (lf 118760812396556) (lf 3490065) (lf 3490065))) (node (node (lf 11745239183) (lf 864776894657298456) (lf 11745239183) (lf 11745239183)) (node (lf 1581247) (lf 131955087032374) (lf 1581247) (lf 1581247)) (node (lf 1990851) (lf 14497079356) (lf 1990851) (lf 1990851)) (node (lf 3244363) (lf 134154915315732) (lf 3244363) (lf 3244363))) (node (node (lf 1261025489527668744) (lf 1135020364117164056) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 128107668906183) (lf 981896882375311432) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911055) (lf 122610312216668) (lf 16040911055) (lf 16040911055)) (node (lf 3359103) (lf 134155988697130) (lf 3359103) (lf 3359103))) (node (node (lf 4362346513) (lf 981896879422521372) (lf 4362346513) (lf 4362346513)) (node (lf 1728595) (lf 131956428701792) (lf 1728595) (lf 1728595)) (node (lf 141304224719069) (lf 7305793433487435923464) (lf 141304224719069) (lf 141304224719069)) (node (lf 112163609403464) (lf 127557845844072) (lf 112163609403464) (lf 112163609403464)))) (node (node (node (lf 11208351879) (lf 8264961079325340647440) (lf 16375447632) (lf 11208351879)) (node (lf 1499191) (lf 1080981569990737966) (lf 1499191) (lf 1499191)) (node (lf 121510733389981) (lf 134153237741606) (lf 121510733389981) (lf 121510733389981)) (node (lf 3440927) (lf 1098969578475929620) (lf 3440927) (lf 3440927))) (node (node (lf 1204243) (lf 123151745089560) (lf 1204243) (lf 1204243)) (node (lf 614467) (lf 1080973874214535226) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 122610043617348) (lf 16040927463) (lf 16040927463)) (node (lf 3424597) (lf 101166210711590) (lf 3424597) (lf 3424597))) (node (node (lf 1286173) (lf 837755296490520604) (lf 1286173) (lf 1286173)) (node (lf 12175328513094792527882) (lf 131954818089032) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846315699) (lf 16375447647) (lf 16846315699) (lf 16846315699)) (node (lf 117660831105048) (lf 118759201833010) (lf 117660831105048) (lf 117660831105048))) (node (node (lf 15302295684) (lf 1080983767806066716) (lf 15302295684) (lf 15302295684)) (node (lf 8929206034056095482002) (lf 1004410478170505224) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2105583) (lf 134149546049544) (lf 2105583) (lf 2105583)) (node (lf 1008919579315667022) (lf 134153706717244) (lf 1008919579315667022) (lf 1008919579315667022)))) (node (node (node (lf 79791760605864921497911300) (lf 7896107262643771342864) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105565532897460) (lf 8265006135112823734324) (lf 105565532897460) (lf 105565532897460)) (node (lf 1843423) (lf 127556167467050) (lf 1843423) (lf 1843423)) (node (lf 3162419) (lf 1044936278552674324) (lf 3162419) (lf 3162419))) (node (node (lf 1220629) (lf 864793387331960856) (lf 1220629) (lf 1220629)) (node (lf 47834058006599) (lf 1135039059975962682) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196222757368004680) (lf 122608834936902) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3473761) (lf 111063023042602) (lf 3473761) (lf 3473761))) (node (node (lf 120956816408724) (lf 8264952078723155656732) (lf 120956816408724) (lf 120956816408724)) (node (lf 8634058124478159274122) (lf 1135026966556016730) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880279) (lf 666607518889443336) (lf 16577880279) (lf 16577880279)) (node (lf 1008913529384468508) (lf 16376070204) (lf 1008913529384468508) (lf 1008913529384468508))) (node (node (lf 32438747488267) (lf 864793387331960872) (lf 32438747488267) (lf 32438747488267)) (node (lf 135804250415303) (lf 74774039224328) (lf 135804250415303) (lf 135804250415303)) (node (lf 8658067521) (lf 134150350864396) (lf 8658067521) (lf 8658067521)) (node (lf 1135030264486920288) (lf 127550597431356) (lf 1135030264486920288) (lf 1135030264486920288))))) (node (node (node (node (lf 1138823) (lf 7084252365015470014480) (lf 1044942872938086468) (lf 1138823)) (node (lf 92484965266054652776169490) (lf 123158993305640) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 138003542139091) (lf 122605478952980) (lf 138003542139091) (lf 138003542139091)) (node (lf 3318163) (lf 16376070156) (lf 3318163) (lf 3318163))) (node (node (lf 15944059559941) (lf 1080983767000760336) (lf 15944059559941) (lf 15944059559941)) (node (lf 68723570860085) (lf 131953475911732) (lf 68723570860085) (lf 68723570860085)) (node (lf 876647) (lf 14497079480) (lf 876647) (lf 876647)) (node (lf 3195205) (lf 972888580119150612) (lf 3195205) (lf 3195205))) (node (node (lf 3691192343) (lf 113263388508184) (lf 3691192343) (lf 3691192343)) (node (lf 40136939708425) (lf 1080981571198697536) (lf 40136939708425) (lf 40136939708425)) (node (lf 200118431989860) (lf 7248535632) (lf 200118431989860) (lf 200118431989860)) (node (lf 3375481) (lf 1044946171204288554) (lf 3375481) (lf 3375481))) (node (node (lf 1826967) (lf 1080969474154692636) (lf 1826967) (lf 1826967)) (node (lf 1071978770998050958) (lf 1080983771698380886) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315739) (lf 118759604944904) (lf 16846315739) (lf 16846315739)) (node (lf 1135014320695902262) (lf 134153976086602) (lf 1135014320695902262) (lf 1135014320695902262)))) (node (node (node (lf 13221568645) (lf 131951059337232) (lf 1098993771355979850) (lf 13221568645)) (node (lf 169328817643570) (lf 138546787581992) (lf 169328817643570) (lf 169328817643570)) (node (lf 8389369947) (lf 1004423673115541524) (lf 8389369947) (lf 8389369947)) (node (lf 3326229) (lf 120952453726220) (lf 3326229) (lf 3326229))) (node (node (lf 11745222791) (lf 981870486713761816) (lf 11745222791) (lf 11745222791)) (node (lf 1581121) (lf 8265123229802647207990) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 127556167467068) (lf 7047258181) (lf 7047258181)) (node (lf 3359055) (lf 134150351585300) (lf 3359055) (lf 3359055))) (node (node (lf 6107127819) (lf 117655797940248) (lf 6107127819) (lf 6107127819)) (node (lf 119310502109321) (lf 1135019269706186824) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175194345) (lf 14967046252) (lf 16175194345) (lf 16175194345)) (node (lf 3539327) (lf 118759605289010) (lf 3539327) (lf 3539327))) (node (node (lf 12953329821) (lf 1135019266753396764) (lf 12953329821) (lf 12953329821)) (node (lf 7718199315) (lf 12818571306) (lf 7718199315) (lf 7718199315)) (node (lf 140754468946140) (lf 8117450172732132589576) (lf 140754468946140) (lf 140754468946140)) (node (lf 109964249989192) (lf 120958627971164) (lf 109964249989192) (lf 109964249989192)))) (node (node (node (lf 13356032135) (lf 8043618164838932889616) (lf 1098999269451071570) (lf 13356032135)) (node (lf 101717107957911) (lf 1135039059170656302) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218653) (lf 12819300394) (lf 139103322218653) (lf 139103322218653)) (node (lf 3309863) (lf 81369229508628) (lf 3309863) (lf 3309863))) (node (node (lf 5570207763) (lf 112161863352344) (lf 5570207763) (lf 5570207763)) (node (lf 1663171) (lf 131955087065146) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 107759388057668) (lf 16040911047) (lf 16040911047)) (node (lf 3490135) (lf 91266713354278) (lf 3490135) (lf 3490135))) (node (node (lf 51129237020685) (lf 927827290380107804) (lf 51129237020685) (lf 51129237020685)) (node (lf 129206509478091) (lf 1008919579919646798) (lf 129206509478091) (lf 129206509478091)) (node (lf 139104664461493) (lf 74772159496200) (lf 139104664461493) (lf 139104664461493)) (node (lf 107212853018652) (lf 134154915561522) (lf 107212853018652) (lf 107212853018652))) (node (node (lf 88859811120682653817520134) (lf 9298167905236374257692) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241689621) (lf 909801897895477256) (lf 6241689621) (lf 6241689621)) (node (lf 2056431) (lf 990910674404868104) (lf 2056431) (lf 2056431)) (node (lf 981902379597906006) (lf 14496170044) (lf 981902379597906006) (lf 981902379597906006)))) (node (node (node (lf 79174032212100) (lf 900799098364952592) (lf 79174032212100) (lf 79174032212100)) (node (lf 12886417590) (lf 1080973873811882036) (lf 12886417590) (lf 12886417590)) (node (lf 1843297) (lf 122607492366386) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 81369229656084) (lf 3359031) (lf 3359031))) (node (node (lf 1946361877) (lf 900825483422728216) (lf 1946361877) (lf 1946361877)) (node (lf 98531217821732469624815622) (lf 8043681241621995257920) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110461640) (lf 122609103142986) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3162467) (lf 127555697705002) (lf 3162467) (lf 3162467))) (node (node (lf 221207) (lf 7379517370382741323804) (lf 221207) (lf 221207)) (node (lf 13758972100) (lf 16107798648) (lf 13758972100) (lf 13758972100)) (node (lf 16577650871) (lf 74770817564680) (lf 16577650871) (lf 16577650871)) (node (lf 16106455075) (lf 945863686236028996) (lf 16106455075) (lf 16106455075))) (node (node (lf 1433647) (lf 1135009369000722472) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571270) (lf 134155384979464) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249050865) (lf 111055640805388) (lf 17249050865) (lf 17249050865)) (node (lf 79167521751056) (lf 972886384317087812) (lf 79167521751056) (lf 79167521751056))))) (node (node (node (node (lf 1597579) (lf 8043483056850111528976) (lf 118760544010310) (lf 1597579)) (node (lf 100617462112403) (lf 981897974504865832) (lf 100617462112403) (lf 100617462112403)) (node (lf 138003407855819) (lf 122605479100436) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293449) (lf 127550328635404) (lf 3293449) (lf 3293449))) (node (node (lf 1206980094170578948) (lf 1008885489422041104) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 68723839311901) (lf 918839889314185270) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925349) (lf 16376389816) (lf 1925349) (lf 1925349)) (node (lf 3162439) (lf 990873288056635412) (lf 3162439) (lf 3162439))) (node (node (lf 12282159239) (lf 16107798552) (lf 12282159239) (lf 12282159239)) (node (lf 57729796874309) (lf 981890279936835648) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 16376389712) (lf 1957999) (lf 1957999)) (node (lf 3506553) (lf 14496170026) (lf 3506553) (lf 3506553))) (node (node (lf 1318945) (lf 7600959364060951412764) (lf 1318945) (lf 1318945)) (node (lf 44535523123217) (lf 1008923972329013334) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846119099) (lf 134152767733768) (lf 16846119099) (lf 16846119099)) (node (lf 963877535123947578) (lf 12348915792) (lf 963877535123947578) (lf 963877535123947578)))) (node (node (node (lf 1105927) (lf 1080959577744588816) (lf 115455969345616) (lf 1105927)) (node (lf 12148170901) (lf 8265006131814288850990) (lf 12148170901) (lf 12148170901)) (node (lf 6510321693) (lf 122605479493652) (lf 6510321693) (lf 6510321693)) (node (lf 3473689) (lf 118761349333004) (lf 3473689) (lf 3473689))) (node (node (lf 1187857) (lf 1134992876326060056) (lf 1187857) (lf 1187857)) (node (lf 11806492703664705601568) (lf 7379562422871689527354) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1908965) (lf 891820484734795844) (lf 1908965) (lf 1908965)) (node (lf 3244369) (lf 91264834158630) (lf 3244369) (lf 3244369))) (node (node (lf 12550643867) (lf 1135026961187029016) (lf 12550643867) (lf 12550643867)) (node (lf 972888033719779464) (lf 1080981571735568456) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7718199347) (lf 1044956066809110620) (lf 7718199347) (lf 7718199347)) (node (lf 112163273441296) (lf 134152364458034) (lf 112163273441296) (lf 112163273441296))) (node (node (lf 15101075617) (lf 1080977170736201756) (lf 15101075617) (lf 15101075617)) (node (lf 102158438020456222074355730) (lf 107764958093380) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1056863) (lf 891787498379329544) (lf 1056863) (lf 1056863)) (node (lf 123158993305635) (lf 16376070252) (lf 123158993305635) (lf 123158993305635)))) (node (node (node (lf 22541666164743) (lf 7379562399781945344016) (lf 134155184308316) (lf 22541666164743)) (node (lf 135801968418983) (lf 7379535397975390371892) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135030266232520860) (lf 111057050353706) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3506473) (lf 801722104780570644) (lf 3506473) (lf 3506473))) (node (node (lf 12013707411) (lf 112162266054680) (lf 12013707411) (lf 12013707411)) (node (lf 125907840344261) (lf 8043744288718243676218) (lf 125907840344261) (lf 125907840344261)) (node (lf 15503777959) (lf 134155385471044) (lf 15503777959) (lf 15503777959)) (node (lf 3440987) (lf 891803992932794406) (lf 3440987) (lf 3440987))) (node (node (lf 85837127663781805736280084) (lf 131951864643612) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 129206375243915) (lf 981902380201885782) (lf 129206375243915) (lf 129206375243915)) (node (lf 134706416615604) (lf 666607515668217864) (lf 134706416615604) (lf 134706416615604)) (node (lf 878301993364799516) (lf 107764488110140) (lf 878301993364799516) (lf 878301993364799516))) (node (node (lf 126455515504774) (lf 131953072652328) (lf 126455515504774) (lf 126455515504774)) (node (lf 1761367) (lf 122604673957896) (lf 1761367) (lf 1761367)) (node (lf 2023647) (lf 1098999264485015560) (lf 2023647) (lf 2023647)) (node (lf 1008926176385433690) (lf 16375218236) (lf 1008926176385433690) (lf 1008926176385433690)))) (node (node (node (lf 109960827576454) (lf 981896878617214992) (lf 109960827576454) (lf 109960827576454)) (node (lf 67624059232307) (lf 981896881033134132) (lf 67624059232307) (lf 67624059232307)) (node (lf 106390194929471084095471648) (lf 97862910869554) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3178813) (lf 134150351192084) (lf 3178813) (lf 3178813))) (node (node (lf 83417800140907063963435012) (lf 981890277923356696) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 127008023060679) (lf 927853686309896256) (lf 127008023060679) (lf 127008023060679)) (node (lf 131957033582792) (lf 1004423676739420234) (lf 131957033582792) (lf 131957033582792)) (node (lf 3342691) (lf 5369200682) (lf 3342691) (lf 3342691))) (node (node (lf 86441664369572614215221262) (lf 7379535384781250838556) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1695823) (lf 1080981572138221646) (lf 1695823) (lf 1695823)) (node (lf 206716776947830) (lf 1044909887320309768) (lf 206716776947830) (lf 206716776947830)) (node (lf 1008913530592428078) (lf 107764488437828) (lf 1008913530592428078) (lf 1008913530592428078))) (node (node (lf 16040452263) (lf 1008911876090232872) (lf 16040452263) (lf 16040452263)) (node (lf 9076798001593970114710) (lf 107764957872140) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248952513) (lf 101167015542796) (lf 17248952513) (lf 17248952513)) (node (lf 864770297587499024) (lf 1098989372906750020) (lf 864770297587499024) (lf 864770297587499024)))))) (node (node (node (node (node (lf 90117) (lf 1008885487810838544) (lf 972892981386952772) (lf 90117)) (node (lf 1581201) (lf 981894675969933352) (lf 1581201) (lf 1581201)) (node (lf 14564376776) (lf 14967046156) (lf 14564376776) (lf 14564376776)) (node (lf 3195139) (lf 108863999754252) (lf 3195139) (lf 3195139))) (node (node (lf 2885787659) (lf 7896134284241535614992) (lf 2885787659) (lf 2885787659)) (node (lf 137451705688242) (lf 927840487338524724) (lf 137451705688242) (lf 137451705688242)) (node (lf 1153045214564942040) (lf 1044940128856637490) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408193) (lf 1098986071150592020) (lf 3408193) (lf 3408193))) (node (node (lf 98966516703378) (lf 112163608395800) (lf 98966516703378) (lf 98966516703378)) (node (lf 7896134315035445444742) (lf 112163071918144) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742795) (lf 115455096930384) (lf 7315742795) (lf 7315742795)) (node (lf 3195245) (lf 107757508788266) (lf 3195245) (lf 3195245))) (node (node (lf 1826977) (lf 9297996768450533867548) (lf 1826977) (lf 1826977)) (node (lf 100949364644900102929432590) (lf 9298140911126400680014) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389615707) (lf 8560090965708674318344) (lf 8389615707) (lf 8389615707)) (node (lf 1135014320561684532) (lf 990900782021443654) (lf 1135014320561684532) (lf 1135014320561684532)))) (node (node (node (lf 1409359877) (lf 810727101253877776) (lf 1099005865715630150) (lf 1409359877)) (node (lf 837769598330101906) (lf 131956025802792) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 9224371956933029675162) (lf 1004413777510744084) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326221) (lf 107759387836428) (lf 3326221) (lf 3326221))) (node (node (lf 5301985295) (lf 85764591550488) (lf 5301985295) (lf 5301985295)) (node (lf 516155) (lf 8265042165009354391606) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 6375997500) (lf 1892547) (lf 1892547)) (node (lf 3457353) (lf 1098993767732101140) (lf 3457353) (lf 3457353))) (node (node (lf 1261025489527685140) (lf 1008919572671741976) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 119310502125765) (lf 1135012667536113728) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175194287) (lf 122609640243282) (lf 16175194287) (lf 16175194287)) (node (lf 3391869) (lf 120960775323690) (lf 3391869) (lf 3391869))) (node (node (lf 2214797329) (lf 9298059818845317169180) (lf 2214797329) (lf 2214797329)) (node (lf 1513254010252492816) (lf 9298167939321234718810) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 14020102025499227553884) (lf 1044909887320457224) (lf 14020102025499227553884) (lf 14020102025499227553884)) (node (lf 112163273834560) (lf 115461069832274) (lf 112163273834560) (lf 112163273834560)))) (node (node (node (lf 10134560903) (lf 810727105817378832) (lf 134155183292496) (lf 10134560903)) (node (lf 134702591025301) (lf 1080973873409228846) (lf 134702591025301) (lf 134702591025301)) (node (lf 139103322218715) (lf 122610043371558) (lf 139103322218715) (lf 139103322218715)) (node (lf 3490077) (lf 134155183292428) (lf 3490077) (lf 3490077))) (node (node (lf 9731956873) (lf 113254932480024) (lf 9731956873) (lf 9731956873)) (node (lf 1597507) (lf 864793391090106426) (lf 1597507) (lf 1597507)) (node (lf 7047274567) (lf 945863680263340100) (lf 7047274567) (lf 7047274567)) (node (lf 3277139) (lf 118759605190694) (lf 3277139) (lf 3277139))) (node (node (lf 14698111115) (lf 138554572242968) (lf 14698111115) (lf 14698111115)) (node (lf 1663051) (lf 1080987069293789256) (lf 1663051) (lf 1663051)) (node (lf 16577880275) (lf 127550597431391) (lf 16577880275) (lf 16577880275)) (node (lf 109964249595928) (lf 1098986073163857970) (lf 109964249595928) (lf 109964249595928))) (node (node (lf 1482885) (lf 1080981568782778396) (lf 1482885) (lf 1482885)) (node (lf 981902380672499858) (lf 1004400582565707784) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 115457138689183988937637950) (lf 990866690986868744) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (node (lf 138552156905596) (lf 134153572483132) (lf 138552156905596) (lf 138552156905596)))) (node (node (node (lf 40134926016521) (lf 864770301345923088) (lf 40134926016521) (lf 40134926016521)) (node (lf 9076653869361651826838) (lf 7379562419573154644020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778331) (lf 14496292906) (lf 778331) (lf 778331)) (node (lf 3309867) (lf 101165002522644) (lf 3309867) (lf 3309867))) (node (node (lf 14161240211) (lf 900819985864507416) (lf 14161240211) (lf 14161240211)) (node (lf 1026930679425286276) (lf 1008908579166224442) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500738633) (lf 122610043633734) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375457) (lf 12348522538) (lf 3375457) (lf 3375457))) (node (node (lf 990879889489084564) (lf 7084360458003596869660) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8043708269824413548682) (lf 1008926176989413466) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121147495) (lf 972858892499451912) (lf 8121147495) (lf 8121147495)) (node (lf 927848736091652124) (lf 120958627840060) (lf 927848736091652124) (lf 927848736091652124))) (node (node (lf 162734700568614) (lf 98964099989544) (lf 162734700568614) (lf 162734700568614)) (node (lf 119311441748167) (lf 1044940126038065160) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105473) (lf 81369229328396) (lf 2105473) (lf 2105473)) (node (lf 119854821228611) (lf 16376332348) (lf 119854821228611) (lf 119854821228611))))) (node (node (node (node (lf 1138821) (lf 702640709391581200) (lf 118760410021956) (lf 1138821)) (node (lf 131954281660560) (lf 1135017065582231592) (lf 131954281660560) (lf 131954281660560)) (node (lf 104576584825608357357961242) (lf 16375341068) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260675) (lf 120958627840012) (lf 3260675) (lf 3260675))) (node (node (lf 13624369291) (lf 1080981567977472016) (lf 13624369291) (lf 13624369291)) (node (lf 35738222026781) (lf 981883682867068980) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564909216) (lf 107764958822468) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3522881) (lf 1098987170662236180) (lf 3522881) (lf 3522881))) (node (node (lf 1237015) (lf 131954817695768) (lf 1237015) (lf 1237015)) (node (lf 1646665) (lf 927847084408291392) (lf 1646665) (lf 1646665)) (node (lf 16846250187) (lf 120952655151184) (lf 16846250187) (lf 16846250187)) (node (lf 3285391) (lf 134153572483114) (lf 3285391) (lf 3285391))) (node (node (lf 1826971) (lf 7896071240443822080028) (lf 1826971) (lf 1826971)) (node (lf 131405532684431) (lf 1135039061318139982) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980599019) (lf 891813890416492552) (lf 16980599019) (lf 16980599019)) (node (lf 981891933365026870) (lf 945866984770912330) (lf 981891933365026870) (lf 981891933365026870)))) (node (node (node (lf 4630683653) (lf 112159850037264) (lf 990902974870585418) (lf 4630683653)) (node (lf 1089973376620322962) (lf 1135030259721961512) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 6510321755) (lf 118760074805268) (lf 6510321755) (lf 6510321755)) (node (lf 3522833) (lf 134153975185420) (lf 3522833) (lf 3522833))) (node (node (lf 13892722831) (lf 900805692213133336) (lf 13892722831) (lf 13892722831)) (node (lf 1564859) (lf 1080977172481032246) (lf 1564859) (lf 1564859)) (node (lf 1089999768121016514) (lf 14967046204) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3260747) (lf 990873289130475540) (lf 3260747) (lf 3260747))) (node (node (lf 1269787) (lf 981902372551442456) (lf 1269787) (lf 1269787)) (node (lf 119310502125705) (lf 1008918480139583560) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911023) (lf 127557845188703) (lf 16040911023) (lf 16040911023)) (node (lf 3383707) (lf 16375447594) (lf 3383707) (lf 3383707))) (node (node (lf 6509830161) (lf 1008918477186793500) (lf 6509830161) (lf 6509830161)) (node (lf 6107619411) (lf 1135039062526099552) (lf 6107619411) (lf 6107619411)) (node (lf 1153060609606975708) (lf 882780299124572168) (lf 1153060609606975708) (lf 1153060609606975708)) (node (lf 963880284506996808) (lf 14497022060) (lf 963880284506996808) (lf 963880284506996808)))) (node (node (node (lf 13355835527) (lf 1080963975791165456) (lf 990910679370924114) (lf 13355835527)) (node (lf 11437512784544503578646) (lf 981880384332185646) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 139103053766813) (lf 134155385225254) (lf 139103053766813) (lf 139103053766813)) (node (lf 3490079) (lf 101165002211348) (lf 3490079) (lf 3490079))) (node (node (lf 1543675923) (lf 16106455064) (lf 1543675923) (lf 1543675923)) (node (lf 680003) (lf 9298059835337991585850) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 990899676537126980) (lf 16577798375) (lf 16577798375)) (node (lf 3539285) (lf 134152767979558) (lf 3539285) (lf 3539285))) (node (node (lf 15944730714125) (lf 864776894657396764) (lf 15944730714125) (lf 15944730714125)) (node (lf 12175328519691862294538) (lf 1135039060915486792) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16309182643) (lf 16376389740) (lf 16309182643) (lf 16309182643)) (node (lf 119859854393368) (lf 1044932977064804402) (lf 119859854393368) (lf 119859854393368))) (node (node (lf 1368103) (lf 9298140883638609985564) (lf 1368103) (lf 1368103)) (node (lf 6241804357) (lf 891817738707189768) (lf 6241804357) (lf 6241804357)) (node (lf 2105567) (lf 972892977360420872) (lf 2105567) (lf 2105567)) (node (lf 131955220398115) (lf 118760812396604) (lf 131955220398115) (lf 131955220398115)))) (node (node (node (lf 79791760605869319544422404) (lf 8043681215233716191248) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 105565532897460) (lf 1080969475765305396) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827035) (lf 16376127530) (lf 1827035) (lf 1827035)) (node (lf 3227955) (lf 101165002752020) (lf 3227955) (lf 3227955))) (node (node (lf 15944596496403) (lf 112162668757016) (lf 15944596496403) (lf 15944596496403)) (node (lf 98531217821735768226848834) (lf 1135009369001230394) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282128667113555558440) (lf 134153706922054) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3490145) (lf 12348686378) (lf 3490145) (lf 3490145))) (node (node (lf 120957017759892) (lf 1080962877084827676) (lf 120957017759892) (lf 120957017759892)) (node (lf 121509793849541) (lf 131956429389920) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577880247) (lf 1098959682065825800) (lf 16577880247) (lf 16577880247)) (node (lf 131954482839580) (lf 891820490707484740) (lf 131954482839580) (lf 131954482839580))) (node (node (lf 10994736881380318601250) (lf 112162668757032) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 119311441649815) (lf 122604674187272) (lf 119311441649815) (lf 119311441649815)) (node (lf 8658034785) (lf 101166210138124) (lf 8658034785) (lf 8658034785)) (node (lf 16107724920) (lf 134155988697148) (lf 16107724920) (lf 16107724920))))) (node (node (node (node (lf 1204359) (lf 7379400270195359711248) (lf 1099005865581412420) (lf 1204359)) (node (lf 92487031301390908245950482) (lf 16107798568) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510733439131) (lf 1004400583371014164) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326211) (lf 5369200652) (lf 3326211) (lf 3326211))) (node (node (lf 9887580933094851559428) (lf 981863891657768976) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 68723570860061) (lf 1135039059573309492) (lf 68723570860061) (lf 68723570860061)) (node (lf 942187) (lf 14967046328) (lf 942187) (lf 942187)) (node (lf 3227973) (lf 1098989369685524500) (lf 3227973) (lf 3227973))) (node (node (lf 5838675991) (lf 117661435084824) (lf 5838675991) (lf 5838675991)) (node (lf 57729796874311) (lf 963875881427320896) (lf 57729796874311) (lf 57729796874311)) (node (lf 200119438647402) (lf 16375218239) (lf 200119438647402) (lf 200119438647402)) (node (lf 3408249) (lf 111057922768938) (lf 3408249) (lf 3408249))) (node (node (lf 1564815) (lf 864776898415689756) (lf 1564815) (lf 1564815)) (node (lf 1071978770998018190) (lf 981902374564741206) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315707) (lf 990893082218823688) (lf 16846315707) (lf 16846315707)) (node (lf 900827140340645946) (lf 115461069619280) (lf 900827140340645946) (lf 900827140340645946)))) (node (node (node (lf 1220741) (lf 1134986279256391696) (lf 134154915758154) (lf 1220741)) (node (lf 12416622771) (lf 918833291707449390) (lf 12416622771) (lf 12416622771)) (node (lf 6241869853) (lf 1044940126843371540) (lf 6241869853) (lf 6241869853)) (node (lf 3375385) (lf 127550328799244) (lf 3375385) (lf 3375385))) (node (node (lf 13892706439) (lf 1008892084880637976) (lf 13892706439) (lf 13892706439)) (node (lf 1441187619047702560) (lf 1080983769550897206) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7315693637) (lf 12818677820) (lf 7315693637) (lf 7315693637)) (node (lf 3490127) (lf 101166210170918) (lf 3490127) (lf 3490127))) (node (node (lf 6107389979) (lf 1008926169741606936) (lf 6107389979) (lf 6107389979)) (node (lf 128106595131529) (lf 8043708267617806041160) (lf 128106595131529) (lf 128106595131529)) (node (lf 17248952553) (lf 16376332479) (lf 17248952553) (lf 17248952553)) (node (lf 109964249595939) (lf 990893085037396018) (lf 109964249595939) (lf 109964249595939))) (node (node (lf 15100813469) (lf 7896134290838605381660) (lf 15100813469) (lf 15100813469)) (node (lf 63228026216531) (lf 105015306608690) (lf 63228026216531) (lf 63228026216531)) (node (lf 139105000128732) (lf 8560172030501967134728) (lf 139105000128732) (lf 139105000128732)) (node (lf 113263389466702) (lf 134155184046172) (lf 113263389466702) (lf 113263389466702)))) (node (node (node (lf 7305658333200028598407) (lf 8264979093723850162192) (lf 1099005866520936530) (lf 7305658333200028598407)) (node (lf 135802102669491) (lf 1080963978207084596) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053652125) (lf 107764957872170) (lf 139103053652125) (lf 139103053652125)) (node (lf 3375401) (lf 81371108556820) (lf 3375401) (lf 3375401))) (node (node (lf 5570453523) (lf 131953072652312) (lf 5570453523) (lf 5570453523)) (node (lf 1728707) (lf 112162669264954) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 122608700719172) (lf 16040911015) (lf 16040911015)) (node (lf 3539287) (lf 134151559151654) (lf 3539287) (lf 3539287))) (node (node (lf 51131384569877) (lf 963856087935942684) (lf 51131384569877) (lf 51131384569877)) (node (lf 113813212455051) (lf 131955221430350) (lf 113813212455051) (lf 113813212455051)) (node (lf 138554908754148) (lf 118756382703624) (lf 138554908754148) (lf 138554908754148)) (node (lf 878297595318222876) (lf 1098999267303587890) (lf 878297595318222876) (lf 878297595318222876))) (node (node (lf 127005875298439) (lf 131951865298972) (lf 127005875298439) (lf 127005875298439)) (node (lf 186923151409220) (lf 1004413776705437704) (lf 186923151409220) (lf 186923151409220)) (node (lf 2056415) (lf 1044953869933412360) (lf 2056415) (lf 2056415)) (node (lf 1008923977362178134) (lf 120952453726268) (lf 1008923977362178134) (lf 1008923977362178134)))) (node (node (node (lf 900799099506311300) (lf 9298059812248247402512) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12886417588) (lf 900818889574252596) (lf 12886417588) (lf 12886417588)) (node (lf 12987084341976450695248) (lf 882810542271004722) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3424567) (lf 118757188403220) (lf 3424567) (lf 3424567))) (node (node (lf 1677893637) (lf 112163071459352) (lf 1677893637) (lf 1677893637)) (node (lf 118211393167559) (lf 1080973874617188416) (lf 118211393167559) (lf 118211393167559)) (node (lf 131957033582820) (lf 1004418179181199434) (lf 131957033582820) (lf 131957033582820)) (node (lf 3195235) (lf 12348915754) (lf 3195235) (lf 3195235))) (node (node (lf 778267) (lf 918834390011133980) (lf 778267) (lf 778267)) (node (lf 14765629642) (lf 138554572898428) (lf 14765629642) (lf 14765629642)) (node (lf 1112522164304265398) (lf 882780298319052808) (lf 1112522164304265398) (lf 1112522164304265398)) (node (lf 16106676264) (lf 118760410644548) (lf 16106676264) (lf 16106676264))) (node (node (lf 11142328850567594852366) (lf 900825483422728232) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8191327264458147414166) (lf 122605478772748) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249050849) (lf 5369053196) (lf 17249050849) (lf 17249050849)) (node (lf 810727101253746704) (lf 8560181070686570725444) (lf 810727101253746704) (lf 810727101253746704))))) (node (node (node (node (lf 1597587) (lf 8264843985735028801552) (lf 1044943972181082182) (lf 1597587)) (node (lf 133602945179827) (lf 131955220398120) (lf 133602945179827) (lf 133602945179827)) (node (lf 120410684874907) (lf 882810540257738772) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326217) (lf 7248248844) (lf 3326217) (lf 3326217))) (node (node (lf 1206980094371930116) (lf 9298167898639304491024) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 68723570810909) (lf 8265006136212335362102) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990885) (lf 107764957872188) (lf 1990885) (lf 1990885)) (node (lf 3211591) (lf 1044916484390387732) (lf 3211591) (lf 3211591))) (node (node (lf 14429642887) (lf 13691191320) (lf 14429642887) (lf 14429642887)) (node (lf 44535120437257) (lf 1080987068756918336) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449731119) (lf 118761349439570) (lf 7449731119) (lf 7449731119)) (node (lf 3539321) (lf 120952453726250) (lf 3539321) (lf 3539321))) (node (node (lf 2214830105) (lf 8043681221830785957916) (lf 2214830105) (lf 2214830105)) (node (lf 53331750412305) (lf 9298167937122211463254) (lf 53331750412305) (lf 53331750412305)) (node (lf 9298289549712696230074) (lf 882780298319200264) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 981891933633462330) (lf 16376070224) (lf 981891933633462330) (lf 981891933633462330)))) (node (node (node (lf 2617319431) (lf 7084360451406527102992) (lf 134154512121936) (lf 2617319431)) (node (lf 16443154611) (lf 1080969475362652206) (lf 16443154611) (lf 16443154611)) (node (lf 68725987057693) (lf 134150351478804) (lf 68725987057693) (lf 68725987057693)) (node (lf 3490073) (lf 134154512121868) (lf 3490073) (lf 3490073))) (node (node (lf 44531361882121) (lf 98959536488472) (lf 44531361882121) (lf 44531361882121)) (node (lf 1441222253865320480) (lf 918839889582620730) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16443547845) (lf 1004411581708681284) (lf 16443547845) (lf 16443547845)) (node (lf 3260753) (lf 101166210318374) (lf 3260753) (lf 3260753))) (node (node (lf 14698127515) (lf 131956428505112) (lf 14698127515) (lf 14698127515)) (node (lf 1044945627757707400) (lf 8265123239698251857992) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577896691) (lf 122610311331932) (lf 16577896691) (lf 16577896691)) (node (lf 981891930814890000) (lf 882803388868755506) (lf 981891930814890000) (lf 981891930814890000))) (node (node (lf 1008911880453062800) (lf 927827293198991388) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 133605361377491) (lf 115461539487826) (lf 133605361377491) (lf 133605361377491)) (node (lf 1007735) (lf 972886380290555912) (lf 1007735) (lf 1007735)) (node (lf 123158994116704) (lf 107757508788284) (lf 123158994116704) (lf 123158994116704)))) (node (node (node (lf 13745036271621) (lf 918839886764048400) (lf 134155989614696) (lf 13745036271621)) (node (lf 135801968320663) (lf 918836590645035060) (lf 135801968320663) (lf 135801968320663)) (node (lf 1135028616763637916) (lf 6375997482) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3522857) (lf 1098976175545794580) (lf 3522857) (lf 3522857))) (node (node (lf 14161191059) (lf 981883680853491736) (lf 14161191059) (lf 14161191059)) (node (lf 112713432342661) (lf 8265105217603160948794) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076870068535266164902) (lf 108864469598278) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490139) (lf 91266713518118) (lf 3490139) (lf 3490139))) (node (node (lf 85837127663781805736280076) (lf 85769960357916) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 129207314800843) (lf 1008923977966157910) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135041812513980596) (lf 7231790284410349322248) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 878304192388087836) (lf 108863999754300) (lf 878304192388087836) (lf 878304192388087836))) (node (node (lf 126456052375686) (lf 837768490630152232) (lf 126456052375686) (lf 126456052375686)) (node (lf 47834326425623) (lf 1004418174752014344) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023615) (lf 1099005861554880520) (lf 2023615) (lf 2023615)) (node (lf 131956025802787) (lf 134154512121916) (lf 131956025802787) (lf 131956025802787)))) (node (node (node (lf 109960827576452) (lf 1008918476381487120) (lf 109960827576452) (lf 109960827576452)) (node (lf 67624059232299) (lf 131955087015988) (lf 67624059232299) (lf 67624059232299)) (node (lf 12987084341976450596896) (lf 122607492530226) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3244349) (lf 882786896194338836) (lf 3244349) (lf 3244349))) (node (node (lf 99516339626131) (lf 1008911876090232856) (lf 99516339626131) (lf 99516339626131)) (node (lf 118210990497927) (lf 963882483328925760) (lf 118210990497927) (lf 118210990497927)) (node (lf 131957033566408) (lf 1044946171204460618) (lf 131957033566408) (lf 131957033566408)) (node (lf 3178857) (lf 14496006186) (lf 3178857) (lf 3178857))) (node (node (lf 1319067) (lf 918836589034422300) (lf 1319067) (lf 1319067)) (node (lf 44535523139655) (lf 963883578008715342) (lf 44535523139655) (lf 44535523139655)) (node (lf 206716307161192) (lf 134149545738248) (lf 206716307161192) (lf 206716307161192)) (node (lf 131954482987054) (lf 134153573433412) (lf 131954482987054) (lf 131954482987054))) (node (node (lf 1071961176664227982) (lf 131954280759336) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123709622509769) (lf 122608700391436) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248821441) (lf 118759201587212) (lf 17248821441) (lf 17248821441)) (node (lf 900799095143333904) (lf 118760409792580) (lf 900799095143333904) (lf 900799095143333904)))))) (node (node (node (node (node (lf 548869) (lf 131951059206160) (lf 1098993770953326660) (lf 548869)) (node (lf 1974465) (lf 1008916274136809512) (lf 1974465) (lf 1974465)) (node (lf 123159866687688) (lf 122610311200780) (lf 123159866687688) (lf 123159866687688)) (node (lf 3219847) (lf 12348686348) (lf 3219847) (lf 3219847))) (node (node (lf 5033271307) (lf 8043708236831480463376) (lf 5033271307) (lf 5033271307)) (node (lf 1126004372998078618) (lf 1080981570393391156) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1013431976714764448) (lf 1044932977064927282) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3440961) (lf 891794095449096212) (lf 3440961) (lf 3440961))) (node (node (lf 98966046916740) (lf 927851479636181016) (lf 98966046916740) (lf 98966046916740)) (node (lf 8486430125394151096454) (lf 1135019269169315904) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742763) (lf 122609640030288) (lf 7315742763) (lf 7315742763)) (node (lf 3244397) (lf 118760409694250) (lf 3244397) (lf 3244397))) (node (node (lf 1269911) (lf 7379562406379015110684) (lf 1269911) (lf 1269911)) (node (lf 131405532717255) (lf 1080987069696442446) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389615675) (lf 1098976174740488200) (lf 8389615675) (lf 8389615675)) (node (lf 878304194132918326) (lf 1044943977549987910) (lf 878304194132918326) (lf 878304194132918326)))) (node (node (node (lf 4630585349) (lf 837748699420753936) (lf 134153707028550) (lf 4630585349)) (node (lf 1089973376620331187) (lf 119854821228584) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 9224371956933029609626) (lf 81370236452884) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3440913) (lf 134153572483084) (lf 3440913) (lf 3440913))) (node (node (lf 9731956875) (lf 810733698323546136) (lf 9731956875) (lf 9731956875)) (node (lf 516151) (lf 1080973873946099766) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 14965932092) (lf 1990891) (lf 1990891)) (node (lf 3162443) (lf 990910675210174484) (lf 3162443) (lf 3162443))) (node (node (lf 1261021641035644936) (lf 131955220398104) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 128106595147973) (lf 927853686846767176) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943823) (lf 134154512228434) (lf 16040943823) (lf 16040943823)) (node (lf 3416479) (lf 16376332330) (lf 3416479) (lf 3416479))) (node (node (lf 4362346521) (lf 927853683893977116) (lf 4362346521) (lf 4362346521)) (node (lf 1513262256791076880) (lf 131956026048602) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 14020102025499227422780) (lf 74774038937608) (lf 14020102025499227422780) (lf 14020102025499227422780)) (node (lf 963877535526600768) (lf 134154512957522) (lf 963877535526600768) (lf 963877535526600768)))) (node (node (node (lf 11208302727) (lf 7379517363785671557136) (lf 127550597431376) (lf 11208302727)) (node (lf 16443154581) (lf 131955086966830) (lf 16443154581) (lf 16443154581)) (node (lf 123709890977949) (lf 1004423674323501094) (lf 123709890977949) (lf 123709890977949)) (node (lf 3522845) (lf 134155988697100) (lf 3522845) (lf 3522845))) (node (node (lf 10805715081) (lf 117653515862040) (lf 10805715081) (lf 10805715081)) (node (lf 565315) (lf 9298023806540972556346) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 1004418178778546244) (lf 7047274535) (lf 7047274535)) (node (lf 3375445) (lf 990893084232089638) (lf 3375445) (lf 3375445))) (node (node (lf 14698373275) (lf 138546787581976) (lf 14698373275) (lf 14698373275)) (node (lf 12175328519692063694914) (lf 1008916275747618888) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577880243) (lf 134155989409896) (lf 16577880243) (lf 16577880243)) (node (lf 13691805720) (lf 1098987172675502130) (lf 13691805720) (lf 13691805720))) (node (node (lf 1876149) (lf 963856090218020892) (lf 1876149) (lf 1876149)) (node (lf 1089988771729391762) (lf 105015709597704) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2105595) (lf 1044909887320621064) (lf 2105595) (lf 2105595)) (node (lf 963883583041880142) (lf 108857020432444) (lf 963883583041880142) (lf 963883583041880142)))) (node (node (node (lf 40134926082057) (lf 9298023783451228373008) (lf 40134926082057) (lf 40134926082057)) (node (lf 9076653868811560468630) (lf 918839889179967540) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 14967046186) (lf 778327) (lf 778327)) (node (lf 3359023) (lf 118759605043220) (lf 3359023) (lf 3359023))) (node (node (lf 14161436819) (lf 112162400288792) (lf 14161436819) (lf 14161436819)) (node (lf 1026932878448541828) (lf 9298167921729048674362) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500738601) (lf 1004423676470984774) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408225) (lf 107764488110122) (lf 3408225) (lf 3408225))) (node (node (lf 990879889489084564) (lf 7379508363183486566428) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8634004080183119200394) (lf 131956026736730) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121147479) (lf 8117233999950018412552) (lf 8121147479) (lf 8121147479)) (node (lf 963877533110681628) (lf 127555697705020) (lf 963877533110681628) (lf 963877533110681628))) (node (node (lf 1333122667058085896) (lf 900819985864507432) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 135804250415315) (lf 1044909887320743944) (lf 135804250415315) (lf 135804250415315)) (node (lf 8658067577) (lf 118757188075532) (lf 8658067577) (lf 8658067577)) (node (lf 1135026965952036954) (lf 120953527566396) (lf 1135026965952036954) (lf 1135026965952036954))))) (node (node (node (node (lf 1204357) (lf 6641530507245635469328) (lf 134154915708996) (lf 1204357)) (node (lf 1466419) (lf 113263388508200) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 16376389644) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3285391) (lf 127555697704972) (lf 3285391) (lf 3285391))) (node (node (lf 111061010333835) (lf 963849493148254224) (lf 111061010333835) (lf 111061010333835)) (node (lf 68723839311931) (lf 1080987067951611956) (lf 68723839311931) (lf 68723839311931)) (node (lf 876645) (lf 12819300432) (lf 876645) (lf 876645)) (node (lf 3547567) (lf 909808493958610964) (lf 3547567) (lf 3547567))) (node (node (lf 1677910035) (lf 109959216431128) (lf 1677910035) (lf 1677910035)) (node (lf 44535120453701) (lf 9298086860234290741312) (lf 44535120453701) (lf 44535120453701)) (node (lf 137454927306954) (lf 122610311200848) (lf 137454927306954) (lf 137454927306954)) (node (lf 3482023) (lf 909835981346619434) (lf 3482023) (lf 3482023))) (node (node (lf 1237135) (lf 8043645193033766928412) (lf 1237135) (lf 1237135)) (node (lf 1071978770998051014) (lf 1135020364117508174) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980599003) (lf 909828288926007304) (lf 16980599003) (lf 16980599003)) (node (lf 1008913531129298998) (lf 118760813297738) (lf 1008913531129298998) (lf 1008913531129298998)))) (node (node (node (lf 10000343173) (lf 981863889644093456) (lf 134153975234634) (lf 10000343173)) (node (lf 1482805) (lf 16107110440) (lf 1482805) (lf 1482805)) (node (lf 68725987057755) (lf 118757188689940) (lf 68725987057755) (lf 68725987057755)) (node (lf 3178773) (lf 115454224498700) (lf 3178773) (lf 3178773))) (node (node (lf 11745222795) (lf 112160655245336) (lf 11745222795) (lf 11745222795)) (node (lf 1564855) (lf 8043744286519220420662) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 120952655151164) (lf 1876069) (lf 1876069)) (node (lf 3293515) (lf 1098999265290321940) (lf 3293515) (lf 3293515))) (node (node (lf 3959660571) (lf 1008923970718318616) (lf 3959660571) (lf 3959660571)) (node (lf 128106595147913) (lf 131955087179848) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040714415) (lf 127558315868264) (lf 16040714415) (lf 16040714415)) (node (lf 3441023) (lf 882806693980307506) (lf 3441023) (lf 3441023))) (node (node (lf 6510092321) (lf 131955086819356) (lf 6510092321) (lf 6510092321)) (node (lf 5839151123) (lf 138554572243064) (lf 5839151123) (lf 5839151123)) (node (lf 140754468946164) (lf 7748515291257270468616) (lf 140754468946164) (lf 140754468946164)) (node (lf 981894683016511560) (lf 16376332472) (lf 981894683016511560) (lf 981894683016511560)))) (node (node (node (lf 11208417415) (lf 7084387473004291375120) (lf 118761349546066) (lf 11208417415)) (node (lf 11437512784544503480342) (lf 1080987067548958766) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 139103322218701) (lf 122607492284458) (lf 139103322218701) (lf 139103322218701)) (node (lf 3522847) (lf 81367887331348) (lf 3522847) (lf 3522847))) (node (node (lf 1812111379) (lf 8053391384) (lf 1812111379) (lf 1812111379)) (node (lf 1614019) (lf 963882482926272570) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 1004423676336767044) (lf 15638257863) (lf 15638257863)) (node (lf 3359063) (lf 882796790993616934) (lf 3359063) (lf 3359063))) (node (node (lf 33537319477261) (lf 900805692213231644) (lf 33537319477261) (lf 33537319477261)) (node (lf 99740291233317385788735498) (lf 1135017065582624840) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224480056519836713138) (lf 101164196659208) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 16107724824) (lf 134152364621874) (lf 16107724824) (lf 16107724824))) (node (node (lf 30239724216359) (lf 1080987066340999196) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241804309) (lf 891787499385962504) (lf 6241804309) (lf 6241804309)) (node (lf 2105535) (lf 8117513223126915891208) (lf 2105535) (lf 2105535)) (node (lf 131955221356622) (lf 134153975185468) (lf 131955221356622) (lf 131955221356622)))) (node (node (node (lf 110510650499207) (lf 8265042144118633463824) (lf 110510650499207) (lf 110510650499207)) (node (lf 105565532897460) (lf 864790092555223092) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827031) (lf 16376389674) (lf 1827031) (lf 1827031)) (node (lf 3326259) (lf 134152767832084) (lf 3326259) (lf 3326259))) (node (node (lf 1677893651) (lf 1008908577555300376) (lf 1677893651) (lf 1677893651)) (node (lf 98530627489893313900199942) (lf 918844288031850560) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404873) (lf 134155385487430) (lf 132506789404873) (lf 132506789404873)) (node (lf 3514795) (lf 14497021994) (lf 3514795) (lf 3514795))) (node (node (lf 270359) (lf 810733702887145500) (lf 270359) (lf 270359)) (node (lf 120960038027460) (lf 123158993502304) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577781975) (lf 828753600028393480) (lf 16577781975) (lf 16577781975)) (node (lf 1135014318951071772) (lf 909834889216999492) (lf 1135014318951071772) (lf 1135014318951071772))) (node (node (lf 10994736874783047434250) (lf 1008908577555300392) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 135804116164807) (lf 134153237495816) (lf 135804116164807) (lf 135804116164807)) (node (lf 8658034753) (lf 134151558971404) (lf 8658034753) (lf 8658034753)) (node (lf 138554572824700) (lf 16375447612) (lf 138554572824700) (lf 138554572824700))))) (node (node (node (node (lf 1597575) (lf 918820095554453520) (lf 134153572810820) (lf 1597575)) (node (lf 92487031319405306755432466) (lf 13691191336) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003542139083) (lf 105015709696020) (lf 138003542139083) (lf 138003542139083)) (node (lf 3178761) (lf 14496006156) (lf 3178761) (lf 3178761))) (node (node (lf 1206973497100812292) (lf 9298140877041540218896) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 35738221977629) (lf 1135006070466347060) (lf 35738221977629) (lf 35738221977629)) (node (lf 106994141370981130044981282) (lf 12819300460) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293509) (lf 945837291111841812) (lf 3293509) (lf 3293509))) (node (node (lf 12282159251) (lf 119860458373144) (lf 12282159251) (lf 12282159251)) (node (lf 44535120453641) (lf 8265123235300205346880) (lf 44535120453641) (lf 44535120453641)) (node (lf 1639378441399517284) (lf 16376127568) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3424633) (lf 134153975185450) (lf 3424633) (lf 3424633))) (node (node (lf 1826959) (lf 9298023790048298139676) (lf 1826959) (lf 1826959)) (node (lf 8781650092016033906830) (lf 9298140915524447191126) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250203) (lf 1044936277747367944) (lf 16846250203) (lf 16846250203)) (node (lf 112163273785402) (lf 14497022032) (lf 112163273785402) (lf 112163273785402)))) (node (node (node (lf 13221666949) (lf 918829991159250960) (lf 1098999268914200650) (lf 13221666949)) (node (lf 101716973740181) (lf 810743598491795502) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725718605853) (lf 1044916484390510612) (lf 68725718605853) (lf 68725718605853)) (node (lf 3408153) (lf 7248412684) (lf 3408153) (lf 3408153))) (node (node (lf 13892968591) (lf 131951864545304) (lf 13892968591) (lf 13892968591)) (node (lf 1441222253865320508) (lf 981884782378696758) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 16443580645) (lf 16375341116) (lf 16443580645) (lf 16443580645)) (node (lf 3178833) (lf 91263491981350) (lf 3178833) (lf 3178833))) (node (node (lf 10537361555) (lf 131956025802776) (lf 10537361555) (lf 10537361555)) (node (lf 128107668906121) (lf 1080977173688991816) (lf 128107668906121) (lf 128107668906121)) (node (lf 140753663541480) (lf 16376332383) (lf 140753663541480) (lf 140753663541480)) (node (lf 878287698908119056) (lf 101167016017970) (lf 878287698908119056) (lf 878287698908119056))) (node (node (lf 12953329809) (lf 8043708243428550230044) (lf 12953329809) (lf 12953329809)) (node (lf 63227757748243) (lf 12819300447) (lf 63227757748243) (lf 63227757748243)) (node (lf 140754468896988) (lf 882780301003620360) (lf 140754468896988) (lf 140754468896988)) (node (lf 117661435977814) (lf 127555697737832) (lf 117661435977814) (lf 117661435977814)))) (node (node (node (lf 1122313) (lf 1080966174814453776) (lf 134154512334930) (lf 1122313)) (node (lf 135802102669479) (lf 819754096281436212) (lf 135802102669479) (lf 135802102669479)) (node (lf 1135030266232520908) (lf 122608700391466) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3424553) (lf 134150351044628) (lf 3424553) (lf 3424553))) (node (node (lf 10134659219) (lf 864790088797028376) (lf 10134659219) (lf 10134659219)) (node (lf 1613893) (lf 1135019268766662714) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 134153573490756) (lf 16577781959) (lf 16577781959)) (node (lf 3359067) (lf 882796793678037030) (lf 3359067) (lf 3359067))) (node (node (lf 51131384569869) (lf 981870486713860124) (lf 51131384569869) (lf 51131384569869)) (node (lf 129207314784459) (lf 113263388852302) (lf 129207314784459) (lf 129207314784459)) (node (lf 1135041812513980596) (lf 134149545492488) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 810733699330375708) (lf 1099005864373452850) (lf 810733699330375708) (lf 810733699330375708))) (node (node (lf 100067236438150) (lf 1135039057962696732) (lf 100067236438150) (lf 100067236438150)) (node (lf 186923151409172) (lf 105012487913480) (lf 186923151409172) (lf 186923151409172)) (node (lf 2056383) (lf 134154915217416) (lf 2056383) (lf 2056383)) (node (lf 131955758227542) (lf 127550328799292) (lf 131955758227542) (lf 131955758227542)))) (node (node (node (lf 900799099506311300) (lf 927853683088670736) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1531963) (lf 9298059832039456702516) (lf 1531963) (lf 1531963)) (node (lf 12986944728738600452128) (lf 1004410480989077554) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3506487) (lf 1044916484390223892) (lf 3506487) (lf 3506487))) (node (node (lf 3556974613) (lf 927847081589604376) (lf 3556974613) (lf 3556974613)) (node (lf 127007486189767) (lf 900825486644019264) (lf 127007486189767) (lf 127007486189767)) (node (lf 1080992019110461640) (lf 118760812568650) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3228003) (lf 16376070186) (lf 3228003) (lf 3228003))) (node (node (lf 188431) (lf 1080963976596471836) (lf 188431) (lf 188431)) (node (lf 120960038027460) (lf 138552156323960) (lf 120960038027460) (lf 120960038027460)) (node (lf 1693423836756623464) (lf 909801896485928968) (lf 1693423836756623464) (lf 1693423836756623464)) (node (lf 138551552344104) (lf 990899682509815876) (lf 138551552344104) (lf 138551552344104))) (node (node (lf 11142328850567594819598) (lf 112163071459368) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798002144061571222) (lf 122607492284428) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249050817) (lf 14495858700) (lf 17249050817) (lf 17249050817)) (node (lf 819734300642705424) (lf 1098987173883461700) (lf 819734300642705424) (lf 819734300642705424))))) (node (node (node (node (lf 873778601320824964) (lf 1080949682139791376) (lf 134153706799174) (lf 873778601320824964)) (node (lf 102816485367955) (lf 131955757334568) (lf 102816485367955) (lf 102816485367955)) (node (lf 138003407855771) (lf 882786897200971796) (lf 138003407855771) (lf 138003407855771)) (node (lf 3178765) (lf 16375054348) (lf 3178765) (lf 3178765))) (node (node (lf 1171471) (lf 131951059992592) (lf 1171471) (lf 1171471)) (node (lf 11658630518499585720348) (lf 1080969475899523126) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1876163) (lf 107758515421244) (lf 1876163) (lf 1876163)) (node (lf 3227975) (lf 81371108868116) (lf 3227975) (lf 3227975))) (node (node (lf 14429905047) (lf 138552156323864) (lf 14429905047) (lf 14429905047)) (node (lf 57729259970569) (lf 9298167925027583557696) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194347) (lf 122610043732050) (lf 16175194347) (lf 16175194347)) (node (lf 3187075) (lf 127550328799274) (lf 3187075) (lf 3187075))) (node (node (lf 2214830097) (lf 8265042150715703230492) (lf 2214830097) (lf 2214830097)) (node (lf 53331750363153) (lf 1135039061855010902) (lf 53331750363153) (lf 53331750363153)) (node (lf 2072701) (lf 74772159889416) (lf 2072701) (lf 2072701)) (node (lf 1008913531397734458) (lf 118761350168658) (lf 1008913531397734458) (lf 1008913531397734458)))) (node (node (node (lf 4764803079) (lf 7379508356586416799760) (lf 127557845188688) (lf 4764803079)) (node (lf 134702322573461) (lf 864786794020339758) (lf 134702322573461) (lf 134702322573461)) (node (lf 8389369885) (lf 134155385077780) (lf 8389369885) (lf 8389369885)) (node (lf 3522841) (lf 120960775323660) (lf 3522841) (lf 3522841))) (node (node (lf 10035172900632860393480) (lf 105557411561496) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12953526433) (lf 7600923351756606799930) (lf 12953526433) (lf 12953526433)) (node (lf 2007269) (lf 909834883244310596) (lf 2007269) (lf 2007269)) (node (lf 3293521) (lf 882806693175001126) (lf 3293521) (lf 3293521))) (node (node (lf 12550627475) (lf 123153356161048) (lf 12550627475) (lf 12550627475)) (node (lf 8560262138234951729288) (lf 1080983770758856776) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846332147) (lf 134155183317084) (lf 16846332147) (lf 16846332147)) (node (lf 1008913528579162128) (lf 972885283597484082) (lf 1008913528579162128) (lf 1008913528579162128))) (node (node (lf 319523) (lf 9298086840443081441308) (lf 319523) (lf 319523)) (node (lf 120410953375891) (lf 127556167467103) (lf 120410953375891) (lf 120410953375891)) (node (lf 1007711) (lf 8560181037701221892104) (lf 1007711) (lf 1007711)) (node (lf 16107798595) (lf 118760409694268) (lf 16107798595) (lf 16107798595)))) (node (node (node (lf 22541666164741) (lf 8043645186436697161744) (lf 16376332396) (lf 22541666164741)) (node (lf 7010591510958326464662) (lf 1080966177230372916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1135030266232406172) (lf 14965932074) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3162411) (lf 101165002358804) (lf 3162411) (lf 3162411))) (node (node (lf 12013723795) (lf 1008905279020367896) (lf 12013723795) (lf 12013723795)) (node (lf 1026932878649893058) (lf 8265123232001670463546) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1908841) (lf 108858027147334) (lf 1908841) (lf 1908841)) (node (lf 3539291) (lf 134151559315494) (lf 3539291) (lf 3539291))) (node (node (lf 121506572230805) (lf 1134992876326158364) (lf 121506572230805) (lf 121506572230805)) (node (lf 120410416439435) (lf 131955758301270) (lf 120410416439435) (lf 120410416439435)) (node (lf 138554908639412) (lf 7305577260705321746440) (lf 138554908639412) (lf 138554908639412)) (node (lf 900805692213452828) (lf 111063023042620) (lf 900805692213452828) (lf 900805692213452828))) (node (node (lf 1035927981531652230) (lf 864790088797028392) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12617996332616565440534) (lf 118756383383560) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1958111) (lf 134149546278920) (lf 1958111) (lf 1958111)) (node (lf 131956025802819) (lf 120960775323708) (lf 131956025802819) (lf 131956025802819)))) (node (node (node (lf 1138699) (lf 131955086721040) (lf 1138699) (lf 1138699)) (node (lf 94905178124558541550665754) (lf 112162266611764) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345474265) (lf 1004418177570586674) (lf 141302345474265) (lf 141302345474265)) (node (lf 3277117) (lf 972885281584218132) (lf 3277117) (lf 3277117))) (node (node (lf 99516339626117) (lf 131954280759320) (lf 99516339626117) (lf 99516339626117)) (node (lf 127008023109831) (lf 981896881838440512) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 122609103372362) (lf 1925227) (lf 1925227)) (node (lf 3211625) (lf 127550328635434) (lf 3211625) (lf 3211625))) (node (node (lf 1319063) (lf 8264979100320919928860) (lf 1319063) (lf 1319063)) (node (lf 61028331806795) (lf 8265123242996786741326) (lf 61028331806795) (lf 61028331806795)) (node (lf 1693423836756623464) (lf 828760197098258440) (lf 1693423836756623464) (lf 1693423836756623464)) (node (lf 1135014320159031342) (lf 108863999836230) (lf 1135014320159031342) (lf 1135014320159031342))) (node (node (lf 1581231) (lf 105561169854504) (lf 1581231) (lf 1581231)) (node (lf 123159866687688) (lf 6375997452) (lf 123159866687688) (lf 123159866687688)) (node (lf 1157563658807279808) (lf 134152364376076) (lf 1157563658807279808) (lf 1157563658807279808)) (node (lf 112159849906192) (lf 1044942872669454404) (lf 112159849906192) (lf 112159849906192)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 79172890460176) (lf 990910678431400004) (lf 77978150488493595035746308)) (node (lf 1974417) (lf 131954817695784) (lf 1974417) (lf 1974417)) (node (lf 15034163400) (lf 127556167467020) (lf 15034163400) (lf 15034163400)) (node (lf 3227907) (lf 115461069619212) (lf 3227907) (lf 3227907))) (node (node (lf 5033517067) (lf 8265069165716397735952) (lf 5033517067) (lf 5033517067)) (node (lf 137451705688218) (lf 963869284357554228) (lf 137451705688218) (lf 137451705688218)) (node (lf 9445746397716005191840) (lf 122607492759602) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3473729) (lf 7748524305053594992660) (lf 3473729) (lf 3473729))) (node (node (lf 810733704834072708) (lf 981894675969933336) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8486466154191170060422) (lf 8043708263219759530048) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7181262891) (lf 14496292944) (lf 7181262891) (lf 7181262891)) (node (lf 3309933) (lf 1044942872669356074) (lf 3309933) (lf 3309933))) (node (node (lf 1269903) (lf 918839887569354780) (lf 1269903) (lf 1269903)) (node (lf 113813078204559) (lf 1008919574282502222) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255135803) (lf 101164197052424) (lf 8255135803) (lf 8255135803)) (node (lf 112163273752630) (lf 108864000065606) (lf 112163273752630) (lf 112163273752630)))) (node (node (node (lf 1409392645) (lf 864770297587630096) (lf 945866977925791818) (lf 1409392645)) (node (lf 1089971177462849682) (lf 131956428505128) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 9224371956382669815962) (lf 122605479264276) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3457297) (lf 134153706717196) (lf 3457297) (lf 3457297))) (node (node (lf 9731956871) (lf 837755296490422296) (lf 9731956871) (lf 9731956871)) (node (lf 516143) (lf 1008918478931623990) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 122609640030268) (lf 1925315) (lf 1925315)) (node (lf 3195211) (lf 118757188796436) (lf 3195211) (lf 3195211))) (node (node (lf 1261025489527685128) (lf 113257751363608) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 110514274869385) (lf 963882483865796680) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943791) (lf 134155385585746) (lf 16040943791) (lf 16040943791)) (node (lf 3539325) (lf 134155183292458) (lf 3539325) (lf 3539325))) (node (node (lf 6509830169) (lf 963882480913006620) (lf 6509830169) (lf 6509830169)) (node (lf 1513262256791027728) (lf 1135039062123446362) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 139105067245789) (lf 134149545885704) (lf 139105067245789) (lf 139105067245789)) (node (lf 131954483134528) (lf 120960776077404) (lf 131954483134528) (lf 131954483134528)))) (node (node (node (lf 13355786375) (lf 918834389205827600) (lf 134155988697168) (lf 13355786375)) (node (lf 1098979476296319124) (lf 1080977171944161326) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139103053766861) (lf 122606687453222) (lf 139103053766861) (lf 139103053766861)) (node (lf 3359007) (lf 16375447564) (lf 3359007) (lf 3359007))) (node (node (lf 87970662170760) (lf 119852807553048) (lf 87970662170760) (lf 87970662170760)) (node (lf 581699) (lf 918844287629197370) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 118760409915460) (lf 6912794663) (lf 6912794663)) (node (lf 3391829) (lf 1044936279760633894) (lf 3391829) (lf 3391829))) (node (node (lf 8043618171440365453450) (lf 810733698323644444) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12175256455500754599946) (lf 9298167929425630068808) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846315731) (lf 134155988697183) (lf 16846315731) (lf 16846315731)) (node (lf 113262784528408) (lf 1098989371698790450) (lf 113262784528408) (lf 113262784528408))) (node (node (lf 1876101) (lf 8265123215508996046876) (lf 1876101) (lf 1876101)) (node (lf 1089990970752647314) (lf 882780300131205128) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2105591) (lf 74774039101448) (lf 2105591) (lf 2105591)) (node (lf 981897981551394894) (lf 118760543928380) (lf 981897981551394894) (lf 981897981551394894)))) (node (node (node (lf 79791760533807327459983364) (lf 918844284810625040) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 106115288719541) (lf 7600923348458071916596) (lf 106115288719541) (lf 106115288719541)) (node (lf 778319) (lf 122610311200810) (lf 778319) (lf 778319)) (node (lf 3506479) (lf 990893083024130068) (lf 3506479) (lf 3506479))) (node (node (lf 7748434236364146507923) (lf 131953609588760) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1630279) (lf 131953878564922) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 1044943972181205062) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440993) (lf 108863999754282) (lf 3440993) (lf 3440993))) (node (node (lf 120957017759898) (lf 918833290499489820) (lf 120957017759898) (lf 120957017759898)) (node (lf 8634058123378647646346) (lf 119860458618970) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121147447) (lf 8559955857719852957704) (lf 8121147447) (lf 8121147447)) (node (lf 981891931620196380) (lf 12348915772) (lf 981891931620196380) (lf 981891931620196380))) (node (node (lf 162734700568584) (lf 131953609588776) (lf 162734700568584) (lf 162734700568584)) (node (lf 119311441748119) (lf 105012488142856) (lf 119311441748119) (lf 119311441748119)) (node (lf 8658067553) (lf 81371108376588) (lf 8658067553) (lf 8658067553)) (node (lf 131956429316192) (lf 134155183292476) (lf 131956429316192) (lf 131956429316192))))) (node (node (node (node (lf 1597573) (lf 6862891436130552741904) (lf 1098999268511547460) (lf 1597573)) (node (lf 32439284441139) (lf 117661435084840) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510733439179) (lf 1004393986301149204) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293443) (lf 12348915724) (lf 3293443) (lf 3293443))) (node (node (lf 15944059559947) (lf 8265123208911926280208) (lf 15944059559947) (lf 15944059559947)) (node (lf 33539064504349) (lf 1008905280631341108) (lf 33539064504349) (lf 33539064504349)) (node (lf 827459) (lf 12348809296) (lf 827459) (lf 827459)) (node (lf 3178821) (lf 7748542319452104507412) (lf 3178821) (lf 3178821))) (node (node (lf 1677910023) (lf 1135017065582231576) (lf 1677910023) (lf 1677910023)) (node (lf 57729259987013) (lf 8043744292016778559552) (lf 57729259987013) (lf 57729259987013)) (node (lf 1639378441399517284) (lf 127550328922192) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3252619) (lf 134153706717226) (lf 3252619) (lf 3252619))) (node (node (lf 1564823) (lf 8265006121918684200988) (lf 1564823) (lf 1564823)) (node (lf 999912930287337614) (lf 8265123247394833252438) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980598971) (lf 101164197216264) (lf 16980598971) (lf 16980598971)) (node (lf 131954483052598) (lf 111063023321162) (lf 131954483052598) (lf 131954483052598)))) (node (node (node (lf 1122437) (lf 1008885487810969616) (lf 972892981789605962) (lf 1122437)) (node (lf 33538661834773) (lf 138554572242984) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332555816989) (lf 122610043224084) (lf 53332555816989) (lf 53332555816989)) (node (lf 3293461) (lf 14496169996) (lf 3293461) (lf 3293461))) (node (node (lf 13892706443) (lf 927827290380009496) (lf 13892706443) (lf 13892706443)) (node (lf 1564847) (lf 1080981570527608886) (lf 1564847) (lf 1564847)) (node (lf 7315726437) (lf 122610311200828) (lf 7315726437) (lf 7315726437)) (node (lf 3342667) (lf 1099005862360186900) (lf 3342667) (lf 3342667))) (node (node (lf 6107144219) (lf 131955757334552) (lf 6107144219) (lf 6107144219)) (node (lf 128107668906181) (lf 112163608789064) (lf 128107668906181) (lf 128107668906181)) (node (lf 8855513644349823500462) (lf 14497079404) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3506559) (lf 101167015788594) (lf 3506559) (lf 3506559))) (node (node (lf 10805813393) (lf 112160655999004) (lf 10805813393) (lf 10805813393)) (node (lf 7718264915) (lf 105013293342740) (lf 7718264915) (lf 7718264915)) (node (lf 1153060609606975708) (lf 972885280778911752) (lf 1153060609606975708) (lf 1153060609606975708)) (node (lf 131954818703432) (lf 1044956072177893468) (lf 131954818703432) (lf 131954818703432)))) (node (node (node (lf 13355901063) (lf 918836588229115920) (lf 134154915823698) (lf 13355901063)) (node (lf 101717107957927) (lf 131953073258542) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890863261) (lf 12348547114) (lf 123709890863261) (lf 123709890863261)) (node (lf 3162407) (lf 909808493555695636) (lf 3162407) (lf 3162407))) (node (node (lf 3422724115) (lf 138546786926616) (lf 3422724115) (lf 3422724115)) (node (lf 1630403) (lf 981896881435787322) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 1044942872669577284) (lf 15638257831) (lf 15638257831)) (node (lf 3408215) (lf 118758396362790) (lf 3408215) (lf 3408215))) (node (node (lf 33537050976269) (lf 112160655343644) (lf 33537050976269) (lf 33537050976269)) (node (lf 120410416455883) (lf 981897982155374670) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104664576181) (lf 74770817318920) (lf 139104664576181) (lf 139104664576181)) (node (lf 138551552344088) (lf 990910677223440434) (lf 138551552344088) (lf 138551552344088))) (node (node (lf 30239724199943) (lf 1008892086491807772) (lf 30239724199943) (lf 30239724199943)) (node (lf 5570600981) (lf 1004411577682149384) (lf 5570600981) (lf 5570600981)) (node (lf 2056439) (lf 1098993766926794760) (lf 2056439) (lf 2056439)) (node (lf 1135020368882270286) (lf 115454224498748) (lf 1135020368882270286) (lf 1135020368882270286)))) (node (node (node (lf 110510650499205) (lf 1080973871395962896) (lf 110510650499205) (lf 110510650499205)) (node (lf 12416630964) (lf 9298023803242437673012) (lf 12416630964) (lf 12416630964)) (node (lf 1827023) (lf 105015709941810) (lf 1827023) (lf 1827023)) (node (lf 3375413) (lf 882786895388966932) (lf 3375413) (lf 3375413))) (node (node (lf 29139004497941) (lf 1135009369000722456) (lf 29139004497941) (lf 29139004497941)) (node (lf 98531217785703672605851654) (lf 7600959383852160712768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789388489) (lf 111057050402890) (lf 132506789388489) (lf 132506789388489)) (node (lf 3539297) (lf 120958627840042) (lf 3539297) (lf 3539297))) (node (node (lf 778273) (lf 9297969746852769595420) (lf 778273) (lf 778273)) (node (lf 120960038027460) (lf 1135030265090900064) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577781943) (lf 101164196904968) (lf 16577781943) (lf 16577781943)) (node (lf 109964249595944) (lf 107764488208452) (lf 109964249595944) (lf 109964249595944))) (node (node (lf 10994736881380117200906) (lf 131953878057000) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 135804116066455) (lf 134149546172424) (lf 135804116066455) (lf 135804116066455)) (node (lf 8657838145) (lf 12348375052) (lf 8657838145) (lf 8657838145)) (node (lf 702640708586242064) (lf 891820483728162884) (lf 702640708586242064) (lf 702640708586242064))))) (node (node (node (node (lf 1204363) (lf 7895909104260166680592) (lf 1098989373040967750) (lf 1204363)) (node (lf 102816619602099) (lf 138552156323880) (lf 102816619602099) (lf 102816619602099)) (node (lf 121510733373595) (lf 122607895740436) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211529) (lf 120952453562380) (lf 3211529) (lf 3211529))) (node (node (lf 1206980094371930122) (lf 1080987065535692816) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 68723839311925) (lf 918836590779252790) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892581) (lf 14966784108) (lf 1892581) (lf 1892581)) (node (lf 3342661) (lf 118757188567060) (lf 3342661) (lf 3342661))) (node (node (lf 14429642899) (lf 123158993305624) (lf 14429642899) (lf 14429642899)) (node (lf 57729259986953) (lf 1080983770221985856) (lf 57729259986953) (lf 57729259986953)) (node (lf 200119438647396) (lf 16375341136) (lf 200119438647396) (lf 200119438647396)) (node (lf 3449251) (lf 115454224498730) (lf 3449251) (lf 3449251))) (node (node (lf 8191210140627507527822) (lf 918844285615931420) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 53331750412361) (lf 1080987070233313366) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846250171) (lf 101164197445640) (lf 16846250171) (lf 16846250171)) (node (lf 927848738104918074) (lf 127555697705040) (lf 927848738104918074) (lf 927848738104918074)))) (node (node (node (lf 1613957) (lf 8264925050528321617936) (lf 118761349333072) (lf 1613957)) (node (lf 134702591025331) (lf 1080963977804431406) (lf 134702591025331) (lf 134702591025331)) (node (lf 8389402717) (lf 105013293449236) (lf 8389402717) (lf 8389402717)) (node (lf 3424537) (lf 16375218188) (lf 3424537) (lf 3424537))) (node (node (lf 7600842263877932630150) (lf 85769960259608) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11806492703664705601568) (lf 1080987068085829686) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638241477) (lf 16376389692) (lf 15638241477) (lf 15638241477)) (node (lf 3211601) (lf 909818389160345638) (lf 3211601) (lf 3211601))) (node (node (lf 10537361547) (lf 119854821228568) (lf 10537361547) (lf 10537361547)) (node (lf 1044953874296258756) (lf 9298086864632337252424) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1990771) (lf 16376389848) (lf 1990771) (lf 1990771)) (node (lf 900827137522073616) (lf 134152768077874) (lf 900827137522073616) (lf 900827137522073616))) (node (node (lf 15100813457) (lf 8265069172313467502620) (lf 15100813457) (lf 15100813457)) (node (lf 63228026183699) (lf 12818571324) (lf 63228026183699) (lf 63228026183699)) (node (lf 1056887) (lf 1098986070345285640) (lf 1056887) (lf 1056887)) (node (lf 119860459233370) (lf 134155989352552) (lf 119860459233370) (lf 119860459233370)))) (node (node (node (lf 13745036271623) (lf 9297996761853464100880) (lf 120960775454812) (lf 13745036271623)) (node (lf 100617327796375) (lf 7084387492795500675124) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008927827197264028) (lf 111055640977450) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3457321) (lf 828760197903564820) (lf 3457321) (lf 3457321))) (node (node (lf 10403094675) (lf 900818886352863256) (lf 10403094675) (lf 10403094675)) (node (lf 11953940559313576148996) (lf 1080977172749467706) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781927) (lf 134153572704324) (lf 16577781927) (lf 16577781927)) (node (lf 3391835) (lf 1098986072358551590) (lf 3391835) (lf 3391835))) (node (node (lf 85837127537679366701088780) (lf 1008892084880736284) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 120410282221707) (lf 1135020369486250062) (lf 120410282221707) (lf 120410282221707)) (node (lf 138554908754100) (lf 828743704423596040) (lf 138554908754100) (lf 138554908754100)) (node (lf 878300893853155356) (lf 134152364851250) (lf 878300893853155356) (lf 878300893853155356))) (node (node (lf 126456052433063) (lf 1134992876326813724) (lf 126456052433063) (lf 126456052433063)) (node (lf 186923151294484) (lf 74773166686216) (lf 186923151294484) (lf 186923151294484)) (node (lf 2023663) (lf 990866692060708872) (lf 2023663) (lf 2023663)) (node (lf 1135024766928781398) (lf 7248412732) (lf 1135024766928781398) (lf 1135024766928781398)))) (node (node (node (lf 109960357789828) (lf 963882480107700240) (lf 109960357789828) (lf 109960357789828)) (node (lf 33539064487979) (lf 963882482523619380) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450695200) (lf 1004411580500721714) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3359035) (lf 81371108704276) (lf 3359035) (lf 3359035))) (node (node (lf 3557007381) (lf 963875879145439256) (lf 3557007381) (lf 3557007381)) (node (lf 113812943986823) (lf 9298059838636526469184) (lf 113812943986823) (lf 113812943986823)) (node (lf 128108541542600) (lf 122610043666506) (lf 128108541542600) (lf 128108541542600)) (node (lf 3309923) (lf 111055640952874) (lf 3309923) (lf 3309923))) (node (node (lf 778263) (lf 7084387479601361141788) (lf 778263) (lf 778263)) (node (lf 14765629636) (lf 8043744299713359953998) (lf 14765629636) (lf 14765629636)) (node (lf 1693423836756623464) (lf 74772159741960) (lf 1693423836756623464) (lf 1693423836756623464)) (node (lf 112163273687086) (lf 1044942878038360132) (lf 112163273687086) (lf 112163273687086))) (node (node (lf 11745419407) (lf 927847081589604392) (lf 11745419407) (lf 11745419407)) (node (lf 9076798002144061472918) (lf 12819300364) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248952545) (lf 16374906892) (lf 17248952545) (lf 17248952545)) (node (lf 837748699420622864) (lf 972888583340376132) (lf 837748699420622864) (lf 837748699420622864))))) (node (node (node (node (lf 1089541) (lf 702640714760290320) (lf 1098993771087544390) (lf 1089541)) (node (lf 133603213615283) (lf 1135024762163740712) (lf 133603213615283) (lf 133603213615283)) (node (lf 9224371956933029675210) (lf 1004410478975811604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244301) (lf 107757508788236) (lf 3244301) (lf 3244301))) (node (node (lf 3154255887) (lf 1135039057157390352) (lf 3154255887) (lf 3154255887)) (node (lf 11658900734477227950108) (lf 864791192066850870) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1925351) (lf 122608700391484) (lf 1925351) (lf 1925351)) (node (lf 3260743) (lf 134150351355924) (lf 3260743) (lf 3260743))) (node (node (lf 10330320810210796666888) (lf 963883575726948376) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 57729796874249) (lf 131954281218112) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175194343) (lf 1004423677276291154) (lf 16175194343) (lf 16175194343)) (node (lf 3219847) (lf 7248412714) (lf 3219847) (lf 3219847))) (node (node (lf 4362346525) (lf 1080973872201269276) (lf 4362346525) (lf 4362346525)) (node (lf 1513262256791076936) (lf 1080987070501748826) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 70926889492541) (lf 118756383096840) (lf 70926889492541) (lf 70926889492541)) (node (lf 131954483085370) (lf 990907379091210322) (lf 131954483085370) (lf 131954483085370)))) (node (node (node (lf 4765048839) (lf 918833289694183440) (lf 14496399440) (lf 4765048839)) (node (lf 12416622741) (lf 918844286823890990) (lf 12416622741) (lf 12416622741)) (node (lf 12839492374438441861148) (lf 105015709843494) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3391773) (lf 16376332300) (lf 3391773) (lf 3391773))) (node (node (lf 10035389081661512728588) (lf 109955994943512) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 17248559289) (lf 8265006138411358617658) (lf 17248559289) (lf 17248559289)) (node (lf 1876165) (lf 1004413780731969604) (lf 1876165) (lf 1876165)) (node (lf 3342673) (lf 101166210482214) (lf 3342673) (lf 3342673))) (node (node (lf 14698111123) (lf 1135030259721961496) (lf 14698111123) (lf 14698111123)) (node (lf 1044953874296258696) (lf 981894677983346760) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16443662547) (lf 134155385667676) (lf 16443662547) (lf 16443662547)) (node (lf 107212852920344) (lf 8560172053591711318066) (lf 107212852920344) (lf 107212852920344))) (node (node (lf 352291) (lf 8043744272225569259548) (lf 352291) (lf 352291)) (node (lf 133605092909203) (lf 16376127583) (lf 133605092909203) (lf 133605092909203)) (node (lf 974959) (lf 1098987169856929800) (lf 974959) (lf 974959)) (node (lf 16107798723) (lf 1044942872669356092) (lf 16107798723) (lf 16107798723)))) (node (node (node (lf 22541666230281) (lf 8265006115321614434320) (lf 134155988729960) (lf 22541666230281)) (node (lf 9076653869361651925158) (lf 837768494790950964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 122609640030250) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 882806691967041556) (lf 3244331) (lf 3244331))) (node (node (lf 14161207443) (lf 131953475354648) (lf 14161207443) (lf 14161207443)) (node (lf 918844288368394372) (lf 981886981401952314) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500755017) (lf 122608834707526) (lf 66527500755017) (lf 66527500755017)) (node (lf 3277149) (lf 1098993768940060710) (lf 3277149) (lf 3277149))) (node (node (lf 121506840682645) (lf 7379481341585722294300) (lf 121506840682645) (lf 121506840682645)) (node (lf 129206509461643) (lf 117661435363414) (lf 129206509461643) (lf 129206509461643)) (node (lf 2023543) (lf 666607517010395144) (lf 2023543) (lf 2023543)) (node (lf 900827138327379996) (lf 12348686396) (lf 900827138327379996) (lf 900827138327379996))) (node (node (lf 57727112241161) (lf 900818886352863272) (lf 57727112241161) (lf 57727112241161)) (node (lf 12618104422856248672278) (lf 122610043125768) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1958079) (lf 101165002031116) (lf 1958079) (lf 1958079)) (node (lf 131956026663002) (lf 127557845188668) (lf 131956026663002) (lf 131956026663002)))) (node (node (node (lf 1006739467) (lf 112159850692624) (lf 1006739467) (lf 1006739467)) (node (lf 138001260109979) (lf 1135019268364009524) (lf 138001260109979) (lf 138001260109979)) (node (lf 123709890961569) (lf 118760075051058) (lf 123709890961569) (lf 123709890961569)) (node (lf 3350935) (lf 8560172037099036901396) (lf 3350935) (lf 3350935))) (node (node (lf 810733704834072708) (lf 105561169854488) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 118211393151111) (lf 1008918479602712640) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449976939) (lf 134153975357514) (lf 7449976939) (lf 7449976939)) (node (lf 3309929) (lf 16375054378) (lf 3309929) (lf 3309929))) (node (node (lf 1319055) (lf 1080966175619760156) (lf 1319055) (lf 1319055)) (node (lf 61028197556295) (lf 1080983771161509966) (lf 61028197556295) (lf 61028197556295)) (node (lf 206716776947816) (lf 7231925392399170682888) (lf 206716776947816) (lf 206716776947816)) (node (lf 837768491234181172) (lf 945864785747656774) (lf 837768491234181172) (lf 837768491234181172))) (node (node (lf 1433745) (lf 1135012667535654952) (lf 1433745) (lf 1433745)) (node (lf 123159866687688) (lf 122609640030220) (lf 123159866687688) (lf 123159866687688)) (node (lf 3162371) (lf 12348522508) (lf 3162371) (lf 3162371)) (node (lf 963849490866044944) (lf 107759387934788) (lf 963849490866044944) (lf 963849490866044944)))))))
set_option maxRecDepth 524288 in
private def p30151 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x424e25b9092a1230aac8485079889641e20fdc2af03f50e56237839485c30b34170441f88d6107a16ec2cd05b90da6168836886c70b441b1436185a20d821c7c46f071d0e36237838c872711bc1c9425f855a097a131c2ad04c50996156826487830b4c1e0428385560a0a140c2ab05010f2616983c887870b4c1e14307859e0c1a1fcc46d07f10fde23683f687eb11b41fa425d855a0972130c2ad04c10c261678308860b0b3c1824301859e0c02181c2cf06050d96168836486cf0b441b343c785a60f1a1f8c46d07e10fce23683f2890f11a4243455d8a421572213c46b084d108e2358422884311ac210442588d61092838c2d120e112162348484890711a4241448988d21222058c2cf016145161699144a21312f488450ad88da42b285bc2ad216d420e01a9082a31300b48a580fea30f048c8c2c6e70c6f1c5c31b4555896a13cc25085548cab1c5c32a46d18dda1b42339c7170ce5460e09c8160a30307540eb8009092e07228bfc6650ca502c602884d9061102b605880ad003945f623085ef08ed439e2f7843901e2459c873917c878b0b4c1e2517d833e0a2c8bdc12d02b145e60a180a5032d45de2f5846522ea0eac36a86d70e561c9437186cf08ee05b41ef46458d1a191249ec1ad127945d609985870756102a8b9c58f050511ee230847a85c700c4171517188da11a41fe516f899e13da8b6c51f0a3a12aa8b5c4610bd611dc2ba91698dce1c5638b8714a2cf11840d0843908ed459658883ab162d458e26784f2a2c300b4038515f9d5a403c1e79050878b152c1e2515d826e05828adc5f10b593b7e236856d05f20fda724ce491dbe0f3c76b5159987a349c1e78cd89fb739e47ed83cf1f850f1607283c490e3243402f8870927b11842f7847721ae0ae244cc93d1452017c44c5157894600540ed428585560a128aac02f008a01c2172c36b05c9454e01b82e4a2a3036c1e3514f801e00540385147a286451a8a6c02d0202452e0098070a29311b42348400a28f01140ed514588d611b41e0514389ae134c2f042138382084a8a0c2d301b60f1289fc58f050944f658189af05162b4a868c5f121a10b062fa82c08dff0b4c1e246198dfe1b8430c513b805a01da89ccff51ff20dec8005137899e075a89ac09f03e944ce0d78453225d0a1e1558286a2630aac2c78286a25f04e40b3512d8bca1692895c0830a0a024c894d123224d14ae29585270955449e0df808303dd122e2fb848aa24b14140df8083220a07bc891c6fd0c39448601980fea23f0aac29e8541050544760df808703dd1a563708694a23712fc01b81c8a23312f42aa462f8dc218ba88bc5330a621782318c67f0c6144562e885c5097214d2889c49f0942166a83bc4d920ed444607b8158a21f0aa42fd81b9058144362fd8488a21717d42d842b78bd20ada884c24521f9441e16284b305ad441604190b4a2070b3c237846d061143ee2fd90faa20307ec04480b506c919a638e8668a1ff08fc87ec033039143ee23481b9091543e605580c6a1ef412487ac4b32001185e07283c884970a941254067804a0b5c03386170d21435615090d4a1e7009416b50f183f20762877c13b026e0d8a876c46d20fa007409a8196a1d71a04332c72b0cc943a60c08193018d439e372863f8e4a18fa872c58b0b1212aa871c5090a5d438615482c0a1bf12d427950dd8b1a112c2d8439188de02d41c850db889616ca86cc461035a435423c90d78d121bae37686eaa1ab06b415d50d38556165c868c51d0bc1433e23582ab0b321782866c54b01ca089a0b5c53b0ab105a60b4817b02d5430624a90c10a29432e263803f05e1185e38f8616a193163c2f050c78be216aa862c6cd0e5618ca85ac02101760252858c6010d1d1c167d584ad097e3dcc85a90b10c131a4c3048705217a3bb2861c49521831c0438e86f0a17f140c28850bd8a0a144285dc2d70a2a42e634990b38e1e1c1232ed0b30cb942de2b8811d04c142d625c8f9506323ea2352c6a521671c7434750b1858a0b5c857c0291c1142b62b8811d07e942ae0d0817908ee191c39586e2a1531a9438e861ca14f054404d50a582261594851c127214315f484fc63b0dda1c6284ec33500f1042615281110ace09342be86710e561c42081c58d084501ee084800d020501e603d800900f1426e234848a8a2f01340ed45138a2e12342895099a10e03fa84bc5030a29425673c82411cb9424e166832f05c542462cb8282a10f035c06a8196872314b41c845b588de14b41ca42df859a0b7a2d9c5b30b8a16d2002c0050006421a847c46f07211a8637086a0a11b1c743524699859a0b92300c6010d31422e16684bf05c9420e16690828dfb1c7432e46c38d361a9a306c60d0d850006002800109860bba302c6050df9422601080251c3d1a6e302869aa10f140c1a45085859a0b8a841c4bb05c91ab606c81068c231844356464f8e3a193a335c66b0cbf1c3c32f508181b6041a83fc6e90c4f1c34313507d822e046c00e507b8232045400e50798b1a04ec211507780a2076a2aec46b069e0e4215cc2a10571155e2ae849b0aad41d62a08226a0e705f40c28166a0e304dc09d8366a0df172c2e482cf05a20e52836c5cd0b9605740af8196a0d705fc0c38166a0d30f2c7d250678b9a171414350658f6e418e1d587b4a0c317342e281390509) (ReplayFast.packedGroup 6 0x210c9138a7d08f21134547839d07362a445398a830be2148438b8535055e0ab42768a3514aa09ac0eb89e3039a30fa4b6ca9514fa47249168a8f12da489c5368299152217dc241843d108611e470b80bb1b4201e41988376a39348b4547896d244e29b40cf91f50d061c2c2f48299239229f2916c96d244e29b490ac19f23ea1a24375843b22f946d617b838ea2f30684078921522cd1c5e23c8781073a0e6c5398a8308de148429a84ed09de43948da85ac88f311e491f81af0f02080c5369179245a46845478717085205a40b38a7d005a04d409b8377003a16cc25d806d210948b654a922d14f949060169087020948ce09d844502cd48b69198a8f08f2080c536922d247d48ce23c820314da48fc0d791010e2d45e623c820314da48fc0d780c720d610a49198479247e06bc063917920d548fe23c820312da2384139807b01e2398a91ec499094a156291dc20314d948e617b8392a46f16c42d985d10b1214d491ac4b50ab1435e226848888f311e486b9231a46229f2919ca8f0e2f17bc38b523188a616cc1bb84bb0ab216242d885f11521435e86b8a94a45f06cc22791eea1af489c536847921ae2a3c53e922d8366113c0b3912f0276297c545828d08623f4a86bd22714da17a442181a908f2435c1468a5f02720a1c2cc8a8b085a1c5a915c05f0181056e15c815b2453190c34440bf814202fa23cca7d08f22a549138a6d24522a3c2f7911b06ee10a438b52298be611342d983770b6212ec2c4855888f3489c536896d108606748fa86890dd611e454786830e1617a414c8a7d239210f47e95227840a2a428d0c5f323414896022801ca44712e427b5221826a04dc00e521f8222049a90ec13b02cd486e29f9140a433072c131521788f648568c28128a427171c2e785b0a4231454907c6230e1148360b4920ba21216ca904c5f30b1e16c2903c5690bc10e0628d8380a40b164c14285458a8a1782901c51b03e5480634491ff8dd611ea8fec6110c9547ee0148098a3f3011c0395101885210b48808166a3ef163422185b0a3eb0a6415b51d78526475a8f9c5d703f511e621d85e708f147c622685b0a3df17dc24451ed8e161a0a351c6a30dd147ae03080c0a3d3163409d91c2a3cf11ec8f2d185024d478e3028702a3c317cc22691a6a0ff41fc23d51df857247768cf8126a3b741ec131438381460e0a8ecc599084d475e2c2843b0bce4756372870b0b4919163228726a3a7133c8e8c04503b1473e2918534a39b133c0ec51cb8226049a8e4c42908822a2c2c185a4a347468c09051c780c603028e2c187018d10362c1840ca3870d3c21250d7886e435a8e0c1b3089e12228dfc34f028a166421251bd85e60e3a8ddc0f102b146e62eb83f6a36f111424451b582d617828d9c6290d11468622891a0a36317bc15c51af805e072286bc5ef0572435c23c51ad8c4e03028d5c4b509ed46a62ff868ea34f06dc24451a5805e45d28d1c63f0c6946860d98488a33f18ec344519d840e210a8cdc12f0b060eac2055199840601e28cbc51b03e946562c1840aa32706cc84d5179889e29f28bbc03322eb12e40e4513586ee0dc41a78458a21b1bd4371510182762a2a879c6130dc543660208043032d43460bc86f8a17714841c950ab89720d02853c5210a691cc617983f68e5f0284060472d8bce10ec8c6472b81ca152c114472988c242aa392c2c521751c8e2b2917680cf0b14033471f85a2440223bc5eb08ed1c7601390a68e2f0a8486c470f88d645e2386c46322e91bb62c590d085cb0b4417246e1854e44d236dc46922190ade15082b68d1b0b1487942118382084215dc2a1057507ce15381f283d706fc0f541ef837e07ba0f6c1bf03d90d36164834c88f3118423c42eb858e0baa178c2c705e10936152824c83a306f40e841f5854e07d21a4c2c9069108560e08214856b0a8415a42b385420aca16bc2c505ad0bb616382ec85df0b1c17743b985960ee2206c46308190e0623383808c931a34324468b8d1a1a2a32dc68d0cb518f6346863c8c571a3431541798dda05e2321c6ed0c851ace37686b28cff1bb436d46298dda18a231dc6ed0c75001e33f80068c4719fc311461b8cfe186a336c67f0cd9183e370860e8d7b1b8435e46218dc21882351c70d0d45195e38686568d931c5c364470b8e4a1c8a36bc7250dad1b1e39286c68deb1cac37a46138e56184a36ac72b0da91b3639586cc8d631cac35846778e5619da338c72b0ce11b7e38586de8cfb1c2c33e46b98e1e1ae2354c70f0d5119ee387867a8c3f1c3c30f46b78e3e1ada378c71d0de117fe38e85fe8b871cc42e146f98e5e170a37bc72d0b851bd639485c2892b1bd424a46f38de61252378c6f10929193637c84948c971bdc24a41798c9605e2324c64d02f1191e32481788c27191c0bc40078c26001a307c60f000d182e30580068c0f181c00346038c06001a2ffc5ff000d46462c285a4a31f00d434c427d854609f2205c46308150f7e23283de87bb11941ee43e188ca0f821c1c46707050d1e164834686970b241a5434585920d128c6c46108ed11ce230847288eb118423a517d835a45f28b9c2ab22e50b8e16682e2820711ac081448b88d2122a160c2a90581454e1669152a27f0aac89f515185a645428c5c5ef21a94476283911ca1df0b4487746178a96185a865c2c72195)) (q (ReplayFast.packedGroup 6 0x16c2999c5410ab54cc60c1818b02cd480e0519202a65f0cac992532d88da11ac993512181b24482995c3cf181a2ffc994c53f22894c9e06d83c28c2f0b4c30b5325808e0c0a991c599028a0a1a474c299052623a2990c461086e11dc98fd1690af143262f890c8881b103427551c582f6471296dc08525b54c7610a866b25314c6e2668304a633175c29a5317a186144298ac58d083d4c4e05d9048a623015c049530f8176026a986c08501294c2e22a813b08b94c1e0429306a613052495453078a060d22002c4c3062e0012982c24f03b54c0e2c785ac83a313140e85301863e13aa97fc24f044d4bf61ec8402a5f715442d6524d8ae2493297cc141050113ee11e84faa5ef090c94252f5881e4542979c5ed25e30ae4336857882b7067c0ad52ef8a0a1452336c68b0e35193610a866d0c9919e610a86690cf14bb62f692eb8af24ba638d868b05754b9e2f682baa5cb12642528552952f0aac15682a912e62a641458a96a5c70aac156854104760892970c4a1093613da96fc20709e94b7615782a904154b6e204834a800b00f4002461980d2186427546d38c921b4c92c46c3867e4212002c37b05dd00061bd80050d86000296cc7070c424ae296bc6c306914b5615782a921d24b4e29a820aa5a34a6c958c6630c424a7261fd2b10bbe173429a8c3f24f24b3e15782a921d2082a966c53f0dfd314e13b8c5299b70c4418d8cda8d431a8432552cb8cba0b5a95bc601256d4b2618e868ca58f427c09152c5881e0f02035c03d00d54b0e30e8092a58300a416b847925394afe00492bd8026041295dc2250446128400981dca573020c04a52b78d1e0b5a95ac5050de14ac69588c3ea567141c1a451ffa3fe19d2301c69b0c054ac615682af226d4abe19382e2a31f12dc8c752ad8c420262175c4c305d54aae0238306a553021404c52a7865e13e2952c53f0aa54a8e19792a1896e0b72941c2ad055209c2849c0e50a9608aa170c33300620b82624c035212530fe9418c3f0482312294fc23b0b5929861458a60a53b020c04c529b84ee4a66282912692df258c4b0828d12dd4a5e18b84c3007a0bc294ac4bb05c54a4e1f1832925231334183528f81b60412946c4bb25170cc41715289866612dc17152878a7e4542942c2ad055209a2941c2ad055209a461f5281805e49fe25e81c8a4fb0aac15682250446126c93dc00d039149e615682af24ef01140ea52758546161437a527382fe061c0b05271a4e2298c1468a58a4e30a4414b8ab8a4df21bc59a839b168549b61df83f88a8b15242a2526b8bee469a934c185084d0e060518380a4cf06bc0b3526589ba0cea931c1450b32108a545c5e71515485e0d38061073a485a930c0a5014e007286bc5f321ad46ce8d982baa4bf113492f46db83721b6a92fc5f30b6149762b78264a4b706dc84d40bf83560e6c05f5259822615941ef5257a0f6007410c8260a4ab0444929c567049949460a981551bc9493e0b683dea49b04741fc524b834e049a924c5650af1491e08891e6a48b04d40b040df81c6037c0cb51e78bd6069c8f35243834a1b5614b82b68d8b0f5436286cb0daa18f42058171024148fe1558139032d48e60598521247148ee09c8286a46304ec1aa8424a44f018490f5205886e24f28f4cba9113a0e6c5c451b18a5a02d41c9519d835a46c2880c44723d143ce09c913e89f715042ac44f989f2125c27d507f835641fc060506788c2044c879847a83a300ec0e84e1780c2049a6d0c02d00e52a5608a825c952310dc0d38a8a951f04741fb4a8ba3aa4632543c2d305a21082541c3570286109253ec34f14e717142e48a6d884a297e0c3908e92db18dc32348e18c8a16923c0c18708491c5e01482d70abb025423cc6230d2d1036302869084132a448ce847912da419c548922d151e06ac1ce839b14fa29cc54185210aba2a54104840d14be05fc0d891bf072629b44708a8b05e610b4543811322fa05a41bb86e701d20c8c31b8121017638f22aed23112d910364b69067244e08265488209051a0814536420992da419c54887170f022a0c1048a9514fa17c40558521072606bc87c81690b6614d41bb802d096a0cb4842420994fa1c5c3c08a8301562a44290908f068625b4833922d151e082453681ad23621a2433f81af0aba059c8808a8b025610323c0c96d035e11e48338a91245a2a3c3c0839714e6210e0b4906b02ce4814063471792da419c548922d151e210c6d08a950be21c5c2ea85b09b43210c4b68da102fe06c4536847912da419c548922d151e06ac8d886890dd60e6c5418a7d0aba2a2c216917c9b43210c548847912da419c9168a8f07362a0c290839d14e61e040b4906b02ce440470b8393026a04dc05d82f7003a00b46d0522d836647ba913d12f14bd4816016806d2441419e8338a7ca1ab477415d5067885225b42278453151e2a5483385e711c2069c8c686ef0d16435491d5067a45a25b42298a95089e2a3c23c878110860e741cd8a9114e62a0c2378521244e29b41468a5f0272419c29a84ed09de481425585978b2e0a1a902c2ab2409419e2298a9514da0a3452f813920cd48de01690d9003948b64b6844f151e10a4913893d14d9472686c8070a38700c416f4a558c6e1a1415d49e3a31a1bbc34590d492db2a44103896d13c62a442f89236946b16348e149e392da) (ReplayFast.packedGroup 6 0x306612092809823093c113801326092fce120911a97d7130c2628bd3a292310a5e0c4bd047646ba441c00111062fca4f1d1491805221e19190849107442460647cb837e12bc95a464d81b208e4114849b039112565f589d481ff034c29c864c800300046968c2101fe1f2c60884af266e307c0148887092a0b5a3e5c0ff187a34b461080ff182230bc61885dd032a172c0c1932918521f2c60f928d0a6a309c5e080c701762f4a3e5c505095e00a44438c190e4903fe69680011842308c07f888313c644243e58c6c93c74cb42e9818b198a14e466c8c75050e4d3a441d32d095e220c62a8c41198a06fc28282cb262d220e3e5914918c91f2e01484af0f96125628280830052220a07fcc2301fe319c62a932d0796317a07fcc2313c634b49968c390a0a12bc162802901fe125429b8c450796349a622c4bd048a4cd42ad4c399a5a131426191091895125601482c50a0a06fc24a90c10c3e10f494e40ff837e00cc696846b08de311469f84bd048a4cd42ad8537094a12541b4861f002e03fa611d109265a446c116823918da349c65b8c890a72034c5e74c21987244246a54887910e0c3c6104c0f8d2e188c95c40ffa53a052407f4beb974e10bc5d54bdf845a01ea5e9c46d08d62f4a5ecc37b2699221623c8098910711a42358bd88a1f12bc68c8c4b217e0ebe1bd87010697423498342c9805a452c0824001875e44244428883075e0b2428180850696278c0008d2d095e11a4235850f17b31a5c34986232166026428a814926712f3e13b931c910b4424680434b80660004164932d1a5a17740ca85cb08da060c23588850a6a031c1a58bcf19e633c405d8bd391220eac4454bcf895e174c2e5846908d602142818bcf17a6145438386210132052422c911b048a16b25e9c4bf08d211ac2ce84590292329468c82450ab6150462e92d118f52f3e04284af217e483c85a434b895e11a42368bd317b62f640428503217e1c04383908d0c424c1c1a5930d07360eac5cb4001803e00a40108001197e22145e94001804200a4164800113c7442466c4001803e34b425f9085110a2f640008bcf06462f7a442c4bf059a4cb42ee85d3032a172c234818b0bb211ac9a19109039208e42d6854d011a143422c84ab01f6489426d42c993c60b24014911b19a50b266078beb110a33f44f180850592308c34786970c4600cc623933f020d311e06480d90bfe07046434c2393c600cc88481c9223612b42878cd2981f33f401689e3257a34b4016808500e201dc05c80950c461a5c6078cd309621f2a607c3311a61278e11f8c96910b11b4237803d007633a40588c4680030c4c00047cb85ae1bee18e830f0632337c5ec932f1a11143e16b92db1a6d0ede0d685ef13c50ece23c82d6875f34b461183af0766307c2588029061e0b5c347908d184e0dec9838c3887670b246968ce10bba172c236846b08de309c1bd8313076e30e429a84af0a064c1c59a87cb16fe2de4846861105b21c04325850f0a6e0ecc2ce91450aa63a8a1dbcc2708de2c941db8bc1066230ba1dbc195030611bc02a80bb018e21d21d7cc231a5a308444283af183e30e4237846d0162303c9a18bc10076077c0109103185206f404282c919c212bc28183b70df64c0461343b78bfe0edc37843af98462214237846d184202c460781bd059234b467084b10052221c16b86951872140c3258537228a0ebc6144ceda29230ba443c46d08de0c2c18e8303008e2f02442cd2d185e3084042932f178200844428c1f063a12c416b868f211a221c1a5488399f2220c61e4ce188da11bc26284c3181e02c461048878a0630e2442c195030611ac6138885110e30849a18bc1018e0c7c9ac488788d611bc189837b166522166138195030611ac2378323066230845e080c72681220e67c819508d2060c235846f1a3e4d4c99693571a6e45c41918331018e220c6828ce117b60dec05d888708562212441ccf926a64d5c69b91711a3206540c18323066233b40638bf106f602ec441535b97b64d0c6705359817621aa9abc46908da100467b535399f24cb49a98d26a6ab18cc09353539a3e33e41e58cd8a65f11b4237932e99770e6c050907e988311b423784c5098631040588cba988711b42378c430162338a9a8c04500ed312e236846f189602c467652db88d211b418584049a3f0dcc9968d1f0bba172c236846b0a6a2d941d58b5c988b11b423784c5098631140588ce499f334b496d935119f24d4c666836f1a5a4ca468f80850bba172c2368d3b26aa0eac29a8b5ca6ab140c258834b211a1c04288535399f20214994836f26a612c401483cb1a0a0c6416b86970c460264234846b086610e45b15353a65211a40c1818b08d633142048b630872059c4d44cf9a65233cc67c83cb197d4d461b99082a5b74ca46188c23185230e4257850325b6423438090971833168460c534f8a82036411e82288def1c5437b534d807e131c177534b88d211b419883fe8c171834305510388da11ac1e191450026128488153498d524c1a441c46d08d611bc44183ab11094d1e0d3916aa68b03640198104a68711b42378047064e0c0a9a0c0bb06f6221299fc14901314cf625283c8a6771504114533786d64cda99cc59d08b14cde235846f06c60d8400584990d3134b6234846d080234b230bc46d08d6185a99ac5d30b96))) (q (q (ReplayFast.packedGroup 6 0x40660d681a1034e22a26e0cd1f1b823fec1889018a07b37047fd831d2079502625a93c6a80f134418053fd892e4ff2a02c22f1e6d500e590899105262b02a00c54f22b54ed69dd93b493070a2414a829713054ffe47d819b131d4ff624c852ea7bf128c9ef53fb8a120d9288cc54122312836506882aa7f3002400580b6a7ef012c18248dd916603dc46e53f5830a09829f5c01702014f3e9f58632a21b0eac9e74ca588c24434652526385a6498c3f253f38da21a229dfc1130aca4efa9f8c5e5033603c49f2526f9b7219c493743bb877615329f7c1ab073611ea9f6c19f05320adc336932ca7d704bc30953e988a216c2321c19b0c860ae29f3c1a50bda4f929b1c0f1034a0a6421e82b70c871a1434486370c864d8a9f2c1110ace4b1a9f1c26104be04640ec53d18bce03bc21d93d0a6c34d843234645887a19129f0c111230d4f7e253852ea7bb070407f5111825a0a3c88853dba30a46329ecc1a724d94f5e07892c6a7ab04e410b8284a7a745a42bd53d18336463437386e50c6e18fc9b1d36302454f3e92c93cd87aa1b1c36753cb899213ca9e4c5df0bba057407e9261032d4f1e26484f0990f14a464353c5843e0a129e1c5df0bba421c08053c1a13e32fa9dfc0f5258d4ef612085aca7770b4c16783f0a773086c1305187834e03c48c39166a76f03d409453b5a0fa0fda9d9c53f0ab115ee2bf85b70af546461469190a7130fdc9c483f09a7f044469f50c5a18a492a322c5a50c8a05628efc11323bd4ec608e870ea75f3e5c7be830f1edd4eb60788128a75712fc25e9014a7530eac81d5383a70615e2963d2c70af14e9e2f5847aa74b1b9c36483d4a7470fec24553a1842e42da9cfcf1d063a3c0a9cec11d04c94e6e2f28128a73306e486b4a0d88e228329cbc0f101ea25aa9cac5eb145938ce6a88e33063a387a9c9c047071d4e462f3843723194e3e0bd8422a71b0eac1ef4cc5835e33129c5c3fb151d4e2608b83c6a70f085c89f5385884a107c09f86fea3ff17ac8ff43e18aca0f829c1c70b0e2547fe0d391fea7030444091536ba6d618ca9bfc443084947fe8ff9254a6fb0bcc297496d92da048a9bdc5670222428a9bcd09f024d4dde2d08fb2a6eb051409e83c6a6e7049c84f8578a6e30474131536f82fa0fda9b6c17d21354dae338824ca6d31b5c341536781be0f1a9b2c3ab209d4bee2e885c925f504a62bf87190c760496094816d02494d8e0b88158a6c319cc6dc4a81950221041cd8a8ca6bf17b48ef535d88520dda8efc1a523bd4d6602183f88b57111c2d5535780a207629a9cb09072e2c6a913c66d057142862b390a1244d4d36584839b16354d060d282b9267f19b42be533981ea3aa299bc56724d936fe6df8ddb061e36da997cb1708622c82996c5e50af14c86005801100ed4c5e2b3811121a14c3e022804304c94c062f581a708f51a8e351847a85d30ba41f0510d8b0e443204dc5670af9025e04d8003012d4b6e196804726354b268b4847aa57b06bc0b0440d881a0b5a95ac6f524df1c442bc40ff859603fa833c1a720cd1c962598724a4db1794990525f80424c3a919c4af0a212a462f38a90a44f068c9135147a4f2451a38fc2af0e3d32960d08ca4a1930aac86450978966425a918c4af217d466e219919a88ef118423b41098bd60422912c23f250907460ef81d0a3eb15a493651b78b1e497a8bec1b3236d45c62249230a28b067c8fa513b836648ca51ac447146941e62359078a20712c49644a0d941a0e6c50850c1810614140f6501b885645f2421c1af10853ff61a980af071d3fce01684bb064e42127f8c047065644ea547c571151d3fbe26484cb0bc136f62a082370ab10b8625b82e09b73159c1254db3888a48b267eccfd24dd36ae09d84229b5306cc2424d3f80ca492a68ec5911a390c0e02783029a3f347c18d83151fe1347e6dd830d1b5d347609d83bb0892108a67eccfd1a3a0e645c24d1d99fa225a68cc50906d133f61ce8397111133e622483c699e313441824ce98096065a43ac87510f60e645a84875873a0e5c43a4ce196d60e7443e4cdf835e029c0cb4cd999d23364670831719bd33666748cd91b560c4c6d94ce999e233846748cde99e333646d44ce999c20c7c7f74cdf99be3ff2670c31b063a0c4480d4cdf863e0c547f94cd999b237141878db899b30c641868dbc99a708d40b24cc98a8a08a2662c46f0156065a65fc1a502453296217918c8e931d242554c97833e06a40d287ee973311842328b9892c703d445b48d592c603dc07888d492c722a407a8962990f14942554c7b88820d3c53e848902f605fc21285d1211d31962a0855298bb022c20b836698ab06bc87c4c4b83624382623c5eb249131161bd8b52988712fc8a94c41805e01da61cc6cd0e21308e25e8c2298531374441850f8a1e11a42368c28979f11a423684011991143e287932922923472287c50f17a60f3c0688cd919922f3c173846908da137419d83fe986312f41208558979f2f049408c9f18ea08b429c8c5517f62f3c669450f897e30e4945850f17e6324a287cc39251630c499b8d01181a143c6a54c3198624ca469b4c3997a60b9c26e8037210a452419f4c319a520f3468e4c2f8b5a1162614c4011a6d309e00b83688d8712fc01b86c2984709040e44887897e00dc4434c2181d2220a60fc30b2109) (ReplayFast.packedGroup 6 0xe0a8b8c57126e142be26c9356968b045c8fa4aa38b2a45c22eec453241902a697d85dd015217442e482e30b6210a457190af277a06d42eb925b005e4a7c03b930f002a011ca1e945f1f2a50ac9a98b45076e2a8a571c5d10b92132457185aca15f02a42ee94910ba217242eb85ad0b62153c203844308060f1c620804726b12b8e2a884f68bbb02a457185d10b9216b42ee8333277a167405c82451f5639947048eed1f52009c257921095c72b8c103947e95c74ef42e885c90b5a09142a792fb0bba0c2c2ce80b9066e0b3c26884ab09fa3eac9be84af15c642bc39246a389a212aa2eec0a9018a030c195833506624ef418581b50b3a02e42e885c90bae081c97d81ff0b5a16c4a0a854f08521a8c8f0944506e2111c20093fd0a1217741fc810b09561304876937d095e523ca3150ed9cd63e8c1e78f788d4717442e485ad040e07fca0a80a900da031487880c3277a01bc0da80550bbe175c94f824504be1a8c9f3915d21da1002351d1730d454df67bb84b326f9518e7028eeb28c63dba9bece0d1de2518c7bb4ae39c023b949be8e5e8d471a8c5b849cf95c6273a607cc0f05ad5246006801300ed523e28987070e061af430283a709d20edc2f58991230e23f2a46c1e50caa1a12568cb0115a20a2c4d6548b929e27ac14589f4a9131f541d587dea90f2dac1cb8b52a8f7195c31c546b85e62a3aa05c1a5122d4ff601693c28567049c8cf82b2a7c30114a3953678ba2175c1fc8185084543e6045841b028d414e82983cf1d5d40660a082868153081c0544cf18c461c2428940a98152406405491a1277a02a40db81ff1e0e4ff487c93c70406175c9f0840326e2478416e8cf126cd43e605481b703fe3c1c9fe91e107f64f2c06380a72836310c19d50198b92496a783c1b721f102a680c85d10b9202a497d85ad278e101c9de8f06a7c317442e485ad03fe51cc269804d28153c1ea2b81ff2816134c78340a9a5f617442e485ad279602a410185d728ae07fc19f84d126ae51aca3d4ae385162b8a054d4870ba217242d68401040602a49de948927c22c6aa44c11d2815521e2e885c90b5a16c4214820328ae02a445983b7277a502ca4344d389a6075aa43cba928b22adaa05c5d7047609829f0d3e111f940662e885c9277a40642d6929f048a36447048f611f563cc47768e65281652160a792d0a033101c9de901928f74a7c6c88e091ec23eac7988eed1f2a09dc89250198ba21724a3f85b10852515c0ff80a90802175c509901905aa0c8c1fc83a907a61b24373947aa9074934200546b846e51aaa36d46d13f5520628185051dd133c606390f919b2029c678464381e2190aa3fc4b927954a7e2e885c9253d4ef62e885c9277951f68829123218151ee5168959144e4f7e2f59166a7933e546c8831f1f5102a60d79457238a031c87c92bd02ce02a49ef93c8a8f302a406354779a9a0c747005023863a0c4481152b3810e4acaa3ac11d080106d60da82c0a8e7134c0ec50f189a643c27d2cf7b079e3e92a38c447028d373e6b58db7079e373aa37c3f9080151b64f7828b12b151ae1328270a8d327e44ab828b13d9519e7cb8ebf03be363a9b3caf3133e242c5a4936715494e7e7b78d8f063a3e5a783cec31f52077c6c84e7f89ce2dc26bcce7f0636359a6b9cf071ae635e418c8d769e0f4e7c18f8f06a8cb51946d18d9b06323672a32d465063e0c747dd54659f7e0c6c7ea50e3870a438a76cc03d00763b62a31c029242103962a580e4a6fb009c908c5050106484404a5019a6fa14241b848b391664062a2fc5d10b9216b497d945ea8c317442e485b0a8bf153c64353c981f64f22351c6a312314ffe9d7831906263daa80cd01927fd19b62f6866d05754fa606f83c2a7cf17442e493e8a6cf03c49f34b45835a06944844aa3954651645a245dd8bbe17749b35353a6a62bcaa2ec0d902013c1e18d8f06a7c32c7c2f58a9d27c22642a2dc34f071d51662f6856725d54df619d834126fa1002a2bc17d031a031a575c33b28320d024ebc2cf059a0ce2459d019034a067c459497d93ae0a3414c897c93af2b9414589d08a5717442e485ad25f6153c295498193ae0a3414c898093af275c1458aeaa6fb13449be52c98bd64b246235455909a2192a29cdb902e209f2545c437151551461488abaa89f19b4921544d889a0dda336c66d0af5512e395924ca6f3044c9bc9248a8830a5ca2054458ba2172422985b0a37710f48dd484da88a2044149884c9dbf3b7c255544985e60fe2a23c28f05222652a22c28d0532203aa21c1a503362042a20c291158150fe179924ca87b1744a0092fb22d9039607283c6a87736641888f7aa87321d443353f5842e4fd4142536fa6de426a8f8c5d10b9247c2a1bc399131150d60bd8488a8670bfc02954318ba217242d6542f85ee014aa16c0fb02c150ae7c08fa9061e3dcaa14c30d1f012ae61478ab88d472c044d68ad115520a2c351535f842e4be2351c11126bd0c863518320a84f17b415c5415859e5052a12c98f157e0a4c58e5421a84226c4a11c28d12f5508690a828b15a9507e06d8100a83b0f8c19d541b89a20c22a0cc2f30801505e2e885c9186216b2a0ac2d127be504e055838ea8233d746228f5aa81f17ac2f68b1a92c703dc4b1540d814e014aa05c021004637929a0c5ed26812abe2b28567155d)) (q (ReplayFast.packedGroup 6 0x11345a753eb85ea14a41c9538f88ce118c5a752b786a212aa955c38d071e175c935c18d07f148360c38426a3b3111c1b651a38b1a109a88ac44716b51e061c6838f0ba21e0252fc41f0842174452f4c9d81e232720a2c14523b132760b9816f02ee0a4c0ac91a306363272854c5f3088650d490645918b2216542554ce799ce0c346674d4980ca3522851c0ab0725423601a908485db4adc1764ff188ca3b7e2308b5a9a9317040b781770b72428a6a3c5d7070a0fe26a1c3eb070e065a69ec31b17c934d600593ea9a4b132c2b484aa99ff0cac1a54ceb83fe42ba352c029068e1a9416b4cd78d720b5a1a6c46708c6021c283834c996b119c231846508c22e3c1798b7c987717cc92d4c1f8be6120a16fc03705bd1a9e35b86a69177011c45d4c0b802604025f7c46708c252f25c4c46308c211242278b3a8e3b08d403d46b5801601c21d2c3fb21f50d1e2338463068d0e7e1a28d4281af0c2c6204075874a335c06b8c3b08ce118c03a8bef073e1ad435f908d0c46302c05d8c430e3a0d1c67f471d86d61c7469e434588ce118c281834480eb0e9466b80752512351a03ac075073e1ad430094b5074a335c01882eb19d622ee193807685d7119c23282ea873f01d42308467073d1aee0178070874b01d4233846129660e921a3c085068d0e9606b8c3b00ea00aca574075861601d466b831b061a2fbc675834b808e310203ac30b01ae30ec233807517de0c7c18a80231a8e33ac69a84b7099a4214004830718160f8c05d8d25079a4a8469e836b1a9242a467f40759816035c61d830b00623524233846308ca4a2484282df1a8e125c1898ceb1a6a011c95583e31a4a034403a860d07720f342498d3d24660dac380834b19fd01d623384610d760e9405c807481af35247f88cd71176351c25b80d719fe00d4233846308ca140c1a286a70d362e2494494b921092e267f88cd71176351c25b8035183d22ee06b8cff08ce118c6a48503068a4234380923081af3fc466b80d706d6310a06bcff119ae00d4233846101ae445434c830b096e351c1cf86b50c0234d4232833106462fbc94b8cea81af22ec1a780d7171234d25dfc2cd05b23b7a5c4cff119ae119c23284611892351c203830b06620c8c1cf8bef19d61ad4300929681af34f47f88cd7006a2efc62480e90b82119c0b781770b72035c9168925258e2e2206bd41f0202035c21181030b8a174429a89b9087a2e2a5dfc4831b5212142e2941f271d22ee69a8cb51fe2335c01a846708c6119445d8b7716fe0fec91793eb282922ee7f88cd7189232d4231846506a622eca5d8b9091773fc466b8c491a8e302c01a82cd177e117c1fd926b17de22ec1c382ff003a01cc06290869177118c67588bb06262cf265acd491a7a3fc466b846708c611845be8d3518922e7c29085350be22e8c2d08cb4a95b17dc241526b88c61184a5680bb16762cf4935886aa97b2cb45928b2b297717dc85354b9864a2fbc67594b7807a0bb2a5ac46708ca00e402382ed19d552c629c83b89fe3302ca588bef296a0c3469a8ff119d552d6014846708c2352488394b38d221adc1cf54b18052119c23094ad01760e8435b8691295f441c6a454ad863e0c6c6a38cd7189234d2a55c53904254d8622985b28703028c1c040cda35e125c8e840cb819a032c0679360a87350e4595839b1649429622186da905b0734416809a91af068c02f90a489b3014426c48bb8bee1484244817f0725208e4118061117520f646b805f1079136626c8304a953019403187f2a94f15b41fb54a5893e126427b54a3929a017c45554a18a8e150c2f0549f8ad217842a383f8a93b133c0ed549b833606743fe48679206219c02f8a008d731ae434954998a7a14ec2f05497835251122d1c5830862168a8e3c1a90732471a8eac0fb01fa02b28cbc5e7086e16148ea84729927028c8cb4c91992632440cb54958a3607343705493835a5112a47c2bb02ea1a1431b8e16a8bf06a4a2f54638aca15f2398c2f30e6206341c950a9a61a42a4983545fa3660302a22c56525d90f8608983e09c2f068c70b45b78b6e0aeaa21c2f3236150ee289920f012d50ae25b9084a80f0c04a03942589aa1782a0ac37306d212648428376a80312641b44611a4e218429ffd43b1f114f9e25f9084a3e747cc1324acb889e36a2308caf705122b2a1c0c51b070218440fa53bd88620eac82853b9835219b29d7c53f07814dfe26684f0a0a7414c809537d860e012c847533fa67e0aea900c17f030e4af4a1680fd24c1445601a82de90a317442e28534833306644284c2989da13bc87241998b1a0664102885c90a31634448482d8e36196c0f146b3845a09ba0ccc1990562082a333c1ad2402462a0ccc58d0ba2171429a84dd1126199c3368199035a122444746678b1a17442e285350e76445487284ed10d6224c2f6882d09ba163c428866710320a2c15a86850caa079c03288008ccf114c43c46118d66199a27acc291a590ec6266832d09e90d2616583490d5e184400383b10c95252614689488d470b3c3514abd93122af41498b0c93d3252c4ff829313d14dc614689d492fb25f4a125359973e2eac21a89cca6af10e421589c8a5f74ebc9ff8f77061a3e12391c42b0e454a7e0d19442a23308ec88c512184724482906c58d26fd16262c49400a3eb15ac9dc43838a36) (ReplayFast.packedGroup 6 0xe341ad82d10ada064c22f80752932182c25580750b8205bc0bb85b908c212ec25a853506762dc402a9373122d182e03a846105ba12ac25a84e316550fb62e783ed29690ee60558193031a117c2f083b9059e0bf4179807508c2164425a853509bf338459543b987f210641c64389869a04840c38a350326182a1a6c5d7024206341c583f900ea14fc1c48187069a28d42a984bb06e10d362eb8121031a0e2c1fc80750a7e0b4c1fb85210a4a14a405585c102de05dc2dc834d22fa0feca0484df09c6240c59793d7132d0d3629085250a5201d42e0816f02ee16e42308ce116e20bfe59583b9122d048603a85c102de05dc2dc84610fba048417f834d05e60e3c1c982d1069e0d6c48b8b6d0d8214fc1dcc3b909551b062eb924d26ce0fe4553841702fa4f9407480f102c226aa1a6c34d05fe101a1cfc319063e2f1a17fc2ff024245f463d85c102de05dc2dc839f211e1484351c91927ae26b21cfc34d0d460bfc0908c7b07f645f42e085bd08be05cc0b785b9073e0e4c1f486c10fc622c446d891d115a4fb447948db8b8205bc0bb85b927ae26c44bd8987051a4dcc18f934091630aa436d84150bc11f6e21e87da8fc72cc44cb8903158e10f414987db91c246ea1cfc07518f60b742e0816f02ee16e41cf46a385fe01d40908c7b069a0fec16e917d0b8205bc0bb85b9088642a4244817b02060f8c1c9839f8fb6265c9eb890285ff01d40908c7b069a0fec16e917d05fe0e7c221848902f6040c1f186a2873f0d34090917d05fe01d463d83fb05ba0e7c36086a38d460e4a360c3e9070a433a1cfc34d024245f417f8c7b07f61b041cf860b80ea117ca4c860a8d8301d416e86a38fb62cba1cfc2a9227a2eda17fc07518f60fec16e838f21520f8c52f81450852073a16ec4bb05b9073e48d8b2f135e2dd464e8ad282431f741a6807508c6073c1cf908f071e149429082cf07c60bcc17f86a309be04841b88b6689bf12ec255412180ea5024090846309bd0486231812106320c7c6618bc7126a2d9436091c127fa27240788c1c82431704231816f02ee16e466785751a420c6c38c83cf07962f9431d8c351a720484016847f122a47049e146a38a4a01d423184610d4612ec1b88b62873f073c1a680750b82118c0b781770b721184168839f07f60bcc5d089330726321c1dcc4bb096a0cec02a9372873f0b440e787dd069a01d4231846124d20e7c1f18393190e12d427184df16750e7e03a81cf0fba49a4231839f0772137e26f89068fc312d42a944df88c62cfc2e0816f02ee16e426f47dd8a520bf41c943b98fb60e4c17e83b88fb701d429083852812138e6738319062632e21dcc34d073e01d422f839307720ab43ed91ab199e348418d84e28fb70d341c983e908be0ab42f082ff073e073c03a8319063e330c5e386c10912169c305c4bd0aa50ee61c982ff069a0e7c1dc8319063e330c5e3860b0d8311fc0db8ccb00e60f340168c1c8c170d341c983e908be0c645dc85e10a1613741f581cf00ea118c24485a70a6a166c91f8935174a272455993f1174d0ee603a83b92356333a1dcc34d07260e7c03a845f06360ee48d58d2109c72f941e783cb186a34e4016847f1a86421c0ae8100877346ac5de439f880e0d320e7c34d08c611841cf86c108c601d429f85410a6e117c23284e30fc21f8c49b87dd29320abc15682ab187e2eec5d98bb10fb6292c55a8adf039e034c1dc80f303d2182a3eec4630a422e92271c5b902ee05bc23185c100ea117c27187db2932148496389348fb72ebc97b8bb489c711842dc817702de118c2e084e3094a101c3ed8915093601d425085c108c6117c8e088b101ee236c2a7893927da23e415486db29320dac27b88c7070a139c67347db81d203c42e0846302de05dc2dc85790e3218ec0938e1700aa1f6c78388188fb706cc8e0907102c11b061fd82f321762e7a1cfc34d0b82118c0b781770b721184847838f0a420bcc1cf84e39676241c59f84dfa58e03c44cd91c116510e7e03a849b278e0e7c29b84630fb61f745d28319063e138c26f86c117a22fa465e4bd18a6e4a345e88be98a0647f41a246c180ea126c9e386c1073f01d429f85410a6e0e7a360c319063e33449468be8873f118c2328cfb190a348406983b90d821aa41cf434d80ea118c2328bef296614dc2a0853f295e0e1467a8d1b1902034c1dc86c10d520d3463154b38bae4eec95bc075097a321a5f7cbef00ea118c22f8461211e0e4ca6582f305fa49a495b84b50a6a34ac59d848323262d9422694b29a5734ac66354b3a1f6118c4838af113364d8c5a052b785a2118c255835129662d92934c2d109764adc16e4befa4d2423c1c9834f05e62fbca5c54cba93214fca6654b987260bf4847835b05a201d422f94cb095652e4a66c53b031e0fd2a65c2d10a7e12aa5f7c0750976331c03a84b51a562fba934d4c900ea49a429f85d72776321aa64c4bd00e934ae18c8d2aa4d3175c93494aea97316442f0908f0ad252e2398c5c90b8e1cc2a5fc4a105fa52faa63cc7b16bd53160b9816f08ca2bec4d389130532451491491baa98704fc00e54c188922d428ecc35523b152fe643838d07260d6c0c694a7095552f61a78b5aa4d317441c2926907e952e61ad84aaa96b061c1c38426a96713dc29a54af87e60fc40c685d7072550d62268b58a82b)))) (q (q (q (ReplayFast.packedGroup 6 0x2e1c0b480e9258d048617f83ed0a7604842408731069a073c23084df069e2caa26fc2ff07da14ec1a6812109021cc4230807509760dc459543ed85fe04842e3848127761cc41a681cf07da172423094bf0daa13c4255835b211e02ac26f44f182420fb427880748dab04840e783ed0fb601d2240c1cf07da048403a84810daa1f6e53e85a90aa51b56232834d1dbd13c62f8855289030d34232846100ea12ec3f181ce85ff0d340e781210b92171417f834f071a28841f1840085ff01d4090834d07da118417f85530be22daa17fc1210b921194230834d16b612041f181cf071a0d6c03a8b6d0f760fb42e0816f02ee16e424b84bb096a138c17f4481869a04842e385c90717101c20082f30f490d360e7812118f617ec2f985f7069a2dcc58089ad26c624621a6c34d00ea04842e285cd07da073c2f985fb08fa1204539838b07f6154c25a84bb18f6170422f816f0b7204ec6a184e3165e4bac576438b98f60e2c3ed813b1b56486c0b2438b88ca22c21a6c1cf18f604842fb846516ba01d41f681210be6073c2a9853b18f61cc42fd85bd02e605bc2dc838b1b520d321c5c53b0b7a05cc0b785b9088a0d364cb8aed16620e1c48141cf869a04842318461039e2e8c2f88b9e839f073c278871b0d161c44338834d02421714231816f02ee118436a8b150716509a36ac12108c611842fc8b9e89e317042dc857887171b5414c828d1512271c56e906127aa08346dc8ab0869b119409085f708c62e4409085f708c60d3459e83fb0e610d3609085f30bee073c1f680750aa601d42e0846302de05dc2dc84bb096a0d3402a93731269073e0e7838b07da048403a84630be613c43988b3f0a76154a360c1b7090913c609084630be60fb403a847d0aa612ec1bb8b6687db048423183ed09e217dc5d2812109e217cc03a854107da17ec46d85c70b9214fc3d282f30b82118c0b781770b7215e438c863b0d8223e457892c726e6385c078805510ba31544c648db8b82118c0b785b908ca2e545878b9325e2118c2328299051a26fc8308ad8911f16948f694268d83170449644f187da01d429f84a9093604842e685c90b8e118c2328461171e1e941798b3b09e21b041fa818502fa063408b8933211e0d4c447845f1a362f7495792371271223e231846100aa0184a2b888e8d8311841f684630242171c2e480750a7e11945c786c10f4913c623083ed08c62d8a1f6c4f1024217142e480750a7e28841a783ed084606140c383930b8e11942308b5b0d820fd2278c1210b8a172403a853f14420d3c1f68dab0846061c1c985f70be617ec27882f3135a236c525891b26c62c0a525c9190b8205bc0bb85b927ad236e48e8b7516620ee450b43ed824201d42e285c90a7e28841a783ed11b63fc2510c38d296a423a46dcc7b024201d42d485fb07da1114278c465298a2d821f6c12100ea16a429f84a9093612842e485c50b8e1e9417994b5211e0d741a788db215a0fd483e8a210bee1114278807505ba34ac1f64a2180ea0b742d4845d0a7e155c07e8d1b1273331c1e78c2c91b711f436047a5a4d60e4a360c2f3080d14ee03a84bb096a34aa1dcc4e71a91048609086c111b646843ed812107721b0403a853b0ba21e94244817b12722a1c211853f256d24e62e0846302de05dc2dc846527ae24aa3d2c6c111b604842318465088650d229dd4c911b61b04090846308ca14ec36d90a5286914ee46d86c1024201d4231845f08ca24e458787a5088642a41cf835b091214ec255817f09aa0e4a49cc5c1077224b62dc85790e361a2c0b782ba922b1c5499648db8d820484231846511b647048be8b5891b71b0409087db0d82236c63d83b9024217040b781770b7211949eb891291b701d41dc85570d8204842318465172a236c587892b27e22ab4470c267221d236e9b1892a91632bec5b0936312251f6e2318465137e31ec4d346c1824201d436087db116114f629e853f1b5522c6232846108c62e3c5ad834f14be14fc2a984bb06dd1f6e090846508c2118c5c780750fb612ec3f1cb5b069e0dc23edc0750d82048423284611736118c5c785bd02e605bc2dc85530a7e2d6c1a78449028a270456d82930fb624b2360c46308c211940908b8f00ea445436047dd8fba2702360c46308c211945c7858d0d811f76078892c8d8352f49c2853f14bd1a8e393860b8d160ae21dcc121173204842318465298e2e4a1cfc58d088617840c08488870f0a643ed41cf88c611945c9412180ea118c22f812102fe064c0e78387071612245b3844d174a1484a4c83890aa50e2e231846117410e1e23084630242073c1c380ab111e1704231816f02ee16e4230893326e6017c5104389896a14d21c3c12102fe01d484d83fb09120e1c1c484bb05ba0dac22692a525550e261c3812102fe426c1fd81cf01560e241c5839f061a01e45e6439f80f22f1a1c5c31b062a32e21c4c5c108c605bc0bb85b9120e21ac9b9805f14050e1e090817f213612240e7819300ea118c22f838b070e0fa4a4c85e10b4e154c25d84b50a6a0dc45b2434d873e34f466741cf8242064c0bf80750b82117c0b781770b720d34a4c83890772426c8be83fb0912110c16e84290aa612d429a860b071a0fa486786a3039d182e03a82dd070e103c271924d07db2cc45508903132e4fc459743b9869a04841c483b907da) (ReplayFast.packedGroup 6 0xb441b84c1d9e2e0f3c72847a3859a0b441b887a28f5b0b3c1688bba8e97110c5e34375859a0b4422983748e831d2c0a287408f270b441698793028a1eb260dc2cf05a60444089878d8f1a49343e94c058f6a2954600d24d0f0d2fe60bd90e08fd71fac2f587e697df06c416047a783fa1e9a5f4c759249a1d925e3c2d105a64c523afcbc70ebd1e9e10087a697cb0b34168836c8c8b03dc3224be1888a2ef25eec52d059e0b4405a839497a30b34169904b200e0f3c7524bc78e7e0c2c00a82cd001e1cd40398061178e2f346d883cf1ac92f361e683cb1ab52f1e16682d31ac237341e88dac977b04ec5434bbb8a420e325dcc5f503622ee22dac0b50b692ee66698c4a976f159492c8c390af12ebe5d78a1094c30a644b7498392de260c5304bb5887a26aa5d9c5e108322aca35cc6b907452ec67348f77079e3e825d7c94f242a285a5d0c21704e52e7e74f83cf20750c8627383209737022c1b44b998222492a5cad21510152e4e14d93d097234e5c45a80f711bd2e1e2e2854c9707103c22c4ae9a8062e0c4bf829915d12e0e14593709703286c1cd8a2686bf02bc1af4ac585362b125bfc57104dd2dee2fa930296ef12f4122855a96c300a416b4b57892608525a7c14f012d2cfe82d82411f512cee01582d6966700a4595c4b1098a1032587c5f3089a120a583cfe3048a39ca578c1f1215d0d7e1af908e95df0e6c4924adf822643141f04add8a42506a56dc45306ed2b660d593a6958f15c49ce46f3881e039234dd2b12531192e17990a28c1f090411d90b68bff00f416586010bfe0ed494b43ad807a130c1658021095e06fc04185050de6192c34d860f075a4a5a55ac4b921fd2acea5083c6956314fc20783c68297028423386850d1218dc3148179023e052c05e4977a89642da4b7c96f1306511c4bb419383262ac488d84f0832734cc0c08189031e064c1208c90956334bc6998ab125c631fa558cc01005231846998ab11952053c8848c2a95634b446544aad897208b40e44a89894a0f1a539c46d240d297e0fb81d887df0fbc1844a55854a04443244a4ba31a0f5c36386e482b717a4097843502b528862b5826304ca086c1394a1983be15f24d9c593278926362c7910a93130bcca094177852205da49cc26722e124ce20883c0925b3e94736492981ca4932491c33123851d163a2801c923f0494482c1a514a9236e2f485ed16e922c62b8840290bb034ca554803834a511236bc3190dad11e623c80968fc712cc258905e8fb739fc50946fb8052441a36bc3b3012d1b560148cd7074d1b3e24f849909e51ad654790af22e119be15785f70a46178210cc21904b9170625b84cd064a13da2dec5ed02264f04a31455da4420582278cc8b09e2090466a44f1a44a306c2788c73055606040c4855d193605845fc822f029e25822aecc53193514ee013814f013113c69718cd489c70a4c55d44df9d4e402c1e7904c890b06940d48802841f083c4418d2d1a7632bc6338c0508bf053c282802724660d36907929c841f34ec602845f199a083c01491070d2642cc259834d18cd117e69483ed865e0e7a107c30b041e0e7c66643b9837e020c2ff439f806e4f9a17fc2ff0d250e1e00886b4869b42f469d42ffa16642f2118c55d0d19083e2378d0d0df60c3418d8d2d19ca4b6c5f041cf865e45ba0bbc20f0b0a05dc337823082ef19c433b945282e704ec0d9844502c905be218870c82431b5c3674103a79e048a03ac46700ea048423182ff039e11945bb83fb16662e0449083b9143101d617f81cf02421704233816f02ee16e4232834d088201d41fd8b7b123e4f5c96389b301d206cc09d816480eb073c1a684410db604842e0846702de05dc2dc810311ea2c2c03a93d7131101d62338121039e0d3422086db02062bbc17f848500ea46848be813b0a7a1714211855307c612ec25a84e28207073c1a6844100ea040c8d0853d0aa612ec1bb4103824217042de846702e605bc0bb85b902060e7c1f689bb070e249a1f6c1cf069a110409085c108ce05bc0bb85b907da22bc9b9831f0cd90fb609085c10b7a119c0b9816f02ee16e41c38929053210f46564387870e0fb21cfcb370daa2662081c1cf05fe121422f85f3069a435c0bd810307ca47c41cf448588060bfa240c4cd06010d360e7913b02421704233816f02ee16e41a689a487db4f5c5c6434d92224f5c5aa42ff839e01d41a684f105fe110424042ff87da12ec242817b254a0bfa240c1cf09e2137c1f690fb024216f4233817302de16e424044f1839e04842de846708c605cc0b785b909e22d3c87d8b07089a113c3f18b82869b073c87d81210b7a119c231817302de16e41a68b0709e214ec5c187db089e1f8e4da838712411f6e090938e8a77073c090846708c65052278c4670242118c0e784830bee2dfa1a6c1cf21f604842de846702e605bc2dc83ed09e214ec1bb834c8dab4d8c482453b839e04842de846702e605bc2dc8441069913c60e784df0242119c2788441134913c60908467039e137c1bb89a489bf11146d44481869a26921f6c5f30886120a1a6caf916ae0e1c48842ff8846171424141038886040a0e7c46108ce04840e782ff136d050e0a194c285ff118423385c102de05dc2dc8b8727ae248a0e7c12108ce118c2308b7d2982048423384610b8205bc0bb85b91246)) (q (ReplayFast.packedGroup 6 0xf2c2e182cd06e2115233fc56727b1182e254849d0aa6006c00782d105a640c41e781011d25170e16890348b7317ac239457585a240b21bad00120760f3c64d42798ace15e20b7c2cf05a61e64926878482b304048af40d78f8209e42f28585095212741ba855305460b3c16980d702b22f842dc87b708c6170c92687b50aca4ef41d5816f209e1b6433f847d0e2a1be42ba87bf0a32137429a45c38b7209e406b81590f822f843db87870ace10c42f2932d0e261c2c8c8860a8b73035c15c81598f8209e42f2815917a216e43d1828d0e7e0694913932c8b73006c007810102b20ac43d38753095212741ba8553002a0b3425182d30b721d640ee8e49039a1d422dcc4a9093a0dd42a985b9059a0b4c133892c8b7309e40ac84a9093a0dd42a9801b059a003c16981070eae0a447ed40d784f21f0416782d318561eec06b924d195a006c00a8019001e4f643a24587859e0b4c92680d78802035a13cc3750f860dd40ac876d04f21fa415cc44f17c909e61ba87c105721f942158279083f1b9c38a8c7e85730dd40ac876d177a11243e1427b86de1f0a13cc477034e1d3a0acc4a9093a0dd42a982750f82006c00a82cd09460b4c09687430e9a107c3f485eb0342463437186e50dde18fc34582b90b721e9c3be858704561e440ee827902b203a472481cd0ee909e613d82791dc1161e3a183750b721e9c3be87a30f82107c3f481a10bd61d348c686e30dde1a2c15c858105a20b4c2c387e5084e061c0bd86e50c7e44443c1866504ce1c9c13d90e120de480c3e745b98f820dd43a1841f0fd206842f5874d231a1bbc345828b23390ae60d085eb08c22fa415186f50b721df43d3828b057116e628d870c883f1f0415183750dba1d0c096841f0b8616e42f687ed0f4e1eb43be87cf01461d3c629819b01e225b220fc2d105a616042c387e50882107a2e1c3750e86170c386c7cf0f5a1fb22e1c7c106ea1b743a1874d17d21fb45f284410fca170c100877c8b87119c09682a3059e0b4c28d80a30b861be433f870d0fae49343c8874f033629523a6c2d105a610a421984390fca1fa4543841f02f61714244474385261c9e0a484a9093a0dd42a9801b059a003c16981011fb51b761ba86dd0b0a1f0a36ec3750dba10f43e146dd86ea1f043e185e505261694393868b228a182e3d182050f7d0dd61ba874b178e10a430586dd040e080c3d1828b127a1f9a36ec37505a641e461c87608c170dd4169907918721d8400c83751872003c616818702561d2c15187c1003600543dd87390bd606848b389830dde182c3a28461059e0b4c8338c048c170b3c168839b071e1eca1bac74d06ea468439d860b0db61b743d146438bda190a36ec7c10bda006c00a8019001e1d843a284330516190a305c37523421cec3a687c108521efc3b087ad0f6608043bb851b01461d0c099858708c60a8c00d80150032003c16782d30bda067c145860b0f6a49343c393170e89182e2f6870d0c161b723bdcc010f691d361ba87b70e770b34168844d06d90dd61ba874d040e1f643e087430bd61cec3d687c727de1dae377868b23151d363a683750e8610ac1db474d98561eea1bac7c10fd61efc3f387df0e461f543c782cf05a20b4c95587cd0a361dec1ba87a70e9a439c3b5478f859e0b4c39187d5249a1e3c2b382a3194a0dd43b547cb8f962f92656c5670f0d32a61868e9e993b0b3c16882d31d1e3a541bd8e869937040474f47c198561f02645d18508ed1cd60cd81a30e692fa616782d30aca2fa2642c2972339298616882d30dea49d42c18a6093af17e4625478d859e0b4c2b285670f191f4623284630fa11f16050809f13ad1d0616882d30e811e2616782d30f1249343e24c53859e0b4c089811118a531fe2f582cf05a615e46238be98ace314a5e8c2cf05a615942b38be88a73462c3d1415b8532056a069c53901a52cfe15082a70f4e1de2530c7d9028a1e724ebc7c917ba1de24c1c0a1013e31fa3e5c76908a61eea3d8d36d07e51eae2c185e90b4919ae0c585e087b70b3416983db17a20f341e8900287b70b341698e7d1d420f2c75240d785a60b3406b900305a23fdc24e800f039208b41ed823b1f7a3cf429c80d31e090f6e166900d01af0b4406b903322120f6a26fce6504723cc2069c0d304ee0854335911c81af0b3416980d70966417488484de81af1eac161801501ae021401482d70d2e188c04a80b9229d1ebe09c82808f570b4c3d58e391c7e44241e78de48f570b34710476f828a116a3a1c2050f451cde53089828e6743ec22c45ff88120dbc3db43db85a20b4c81783cf1d210ece01492b909660eca161c2cd059e370464289d70586455c1ed85ff093a275c25183db19161dba2ffcb3f0ede077c3d78ec287b71ebc6c842c385860b3c6dd89d705a649343d58dcb07b632146c882670f461d0c3d881a50bda4352161c9d70e6e3214012876f0e660b0c16782d319362cfc3d78f9d1f0238247d58eed0986020c881868f0bfe1f2a3d7c49d21fe0904633473793ae0b346d7876f0e86017c39b82070f5d326e24e84a319174b7c39b805f0e85321624e800f03913206259868c98ff1ddc5ee87b298e712cc28890b90d19319e16682d318c7403475483cf209d31862e785ac98a71e4492687d69873111c5e34c35859e0b44a094c2d85a20b4c8d14c2b859a) (ReplayFast.packedGroup 6 0x27498f8476801f035c07f90f3041a163c16982d1028a00540ac81a70f8205bc00793d504f61e2c344842b0dd611da007c0730952006c24e800f059e0b4c2ac8105044e520c633427b81ae04e407f90f30b1e05649ea878708a62ee429c416f8bd6159c088926e81af059400a8159034e1f042f5807301fe035c3ca875b04f630e4229879b085611dc37386370e2a048c07483db08020f6413c816e84f7005406b8111022605ba0b2c7c102b217ac00a8073059a0b3c16991670dce1c548c3917902160154161840708020fe42af92650af9056600a807301fe1eec59f8c1b18721f640ac873d03461f1408180730f761f2c07f410388c6040a0acc07301fe1eec61c87d908c6005460d8b3f01ae1e7461a91330f921da40cd80f1025e25b405181ff0ef1027604e842b08721d9a04ec76908661f6200cc5f50b59005600d80150032003c615874480e703fc00d80150032003c039873b0e8901ce16782d3013a03fc2f9815900e60fec3d84159859e0b4c04e924d01fe035c3e0849d23c21e543c381650ace04443b0819b01e2048c3198671049608348b94073859e0b4c04e924d01fe01cc226845106fa1e1c39c87350ec2118c15281111306040e078810280e703fc039873b0f5101ce00a800f00e6056407f80d7003612741668be50f2a1ce40b28061020209ec5e680f11ac9056607f873b02b109ee00d800f02021d7a0b2c58f0be6114487981b3027216bc27d816482b3027407f82cf05a20b4c8d092ab04f5027607f873b2342056404e827b8f661d8400d80150032003c3a2810101e2327204ec0ff0e760df48d08761025e05643da874b0fa21f0400d80150032003c16782d117ba504c1c787770e720274153819d0e8a044c3694159a0c60df207fc0ff04f61db40ac84a9093a154c00d800f0e9e04040788e9e84f7102407f87e905721f0a07fc0d7094609ec21e845501fe0df4251827b087a0ae43b3427b81fe128c0ac84a9093a154c13d40ff81fe1f042f2836d08ce0564254849d0aa60b3c16985830b4615d420f8d130e420dfc37a85650ace1dec254849d0aa605642189043095212742a981590946006c166800f05a6113c1ba44a381fe1f042f2840906da119c0ac84a9093a154c06b82cf05a20b4c3ce8b3f0f1a05143ec85a3203a1c84530837f2059115616882d3028a2f843ad427b84f611541fd904088ab0df40ac84a9093a154c06b8793083e006c166800f05a6410c800903b089e0f3c0808ca8883f0b3c80e40ff8f821794204836d08ce0564254849d0aa60b3c16880ff167e1e349968711205a40741bf8a6081ff107c00a84a308aa1e9c3d181dd221e12a424e855302b215d428180d700360b3400782cf05a6400480e903b21ea3b741e781bd098e3a7c0828235045a03fc7a64455883e0564254849d0aa60ac41388f9a883f107c16782d3249a09ea20fc2cf05a649342048159095212742a980d705a21e743e9814527521f62204c40908e2161a204c7c102b2102421b85b90dce1c5420f85672659107e16882cd06e21e1a204c7c102b20b4c16880d70f4205143f2842b083e16e21bec0d705a20b4c3ca81450f6d0db61b682cd05a20dc40ac84a9093a154c06b82d105a61e543e187bb028a10dc22a904286db1f0416782d105a609ec955860b0f6606cc227836c84f70564254849d0aa6006c166800f05a6400481d83cf07963a7c8218101094e113c832415984f6056461580d705a20b4c36e415984f61024254849d0aa6006c166800f05a60df41e5815886fb006c00782d320a20f440808ea284f710242e184a9093a154c16782d105a60df413d81b3091217241c6836d06f6407c1e5902086db035c897879684f70df416682d104f60db43dd427b86fa09ec5de85c3095212742a987c1059e0b441698437204241441bd870d0e4e0eac3e3427b859a0b4413d437d894e30ac2e18075095212742a987c1059e0b4416987c30f6e17942c185ff07561ed492692ab0f0e1ecc152856706fa4ad22ffc2cf05a6407c1bd87b30f5a1efa253c0d705a20b4c37c440981ae0b441698409094e1be4254849d0aa60b3416782d105a644e48028713075617fc3d992ab0f6917fe254849d0aa60b3416990050812129c16882cf22721c4c1d587c1089e17fc3d687268bff1f042ff87278f9e1e243e4867f0e8d17fe16782d105a617fa389c2cf05a20b4c3e3870d8f5a17fe9559488894f10242e184a9093a154c16682d105a62ef480785ff200910262e184a9093a154c253870d0e260b34169900f200a10243b3843d24c51c4e254849d0aa6035c16687a10f3610c4807470d895212742a980d7059a0b3c16882d3028a1e0489c8796894f035c16882d3094e1b763b78794894f12a424e8553059a0b4c80284a9093a154c06b82cd059e0b441699139094e11640a287970f5a1e7a253c2cd095212742a982d1059e44e406b87c10036003c220860b094e0eac3b381010dba1d02253c2cd0952006c24e84a70946003c3b281010e921b760788e828c170b3c16882d307b24aac3c487cf0ec64fc43a345c3895212742a982cd05a23fe4254849d0aa6035c16882d30c1640c41e585c30dba1be622481450f291b76254849d0aa60b4c16890310796170c1679017061a40cc30586dd089e1edc3d483ab07f61ed236ec4a9093a154c16882d32062))) (q (q (ReplayFast.packedGroup 6 0x4f400e47eb873a01ca3f4c753018d1dae3b593008fcf4c8c07247e59b4e02ec7ec4595940e289c41883972146286a1cac35b0b2a48341ca401b842e006a3efc0ad03f51f66026804903151f5e0c390ef20e214941c947b3804a1eca3eac22d22351f4e8b883c48fa3005c08247cf9d5a3a8c1e58e82813717ac04d909f17311f360d891828f170d941b1850b08450006000878a8f9700048e4476f80021dba0b1c00102c51f260008bb28f8f000455947c5800249023e1c00127d11f06000949e8f7f000466447bb800252823dbc00129311ec600094068f53000484c479d8002337a3a7c0011fdd1cf600091168ddb00048644545800215122f0c001247d037e00080de8a8700043a7446f80024362236c0010dd90b2e0009142841f00048a341978002434a0cac001210d064600085e0831700040cb41838942150c8e882648003278c1078001032a06440c1818b0596452455a8c90859733b4107c20f079e083c01582cb08da441c34b862308de31b460680830a7632da237c20f00560b2c23691070d2e188c9948c5f17fe020c29d8ca688db352c9948d228597083c39e82cb08da11bc185830d264a4524671473da29234222eccb5510fe0e6c5b6420f841e2f3c9a582ca841f083c69b44f5840e1cf21a4d1e508ed083e5e787a9041e4ca4165928d268600c425d908505ca4a241858d2d09ea2fac0de8c030002009c2ec8ce31a6233dc684803f0a0612bc042837b06911766165805526b633cc6828d230ba72f641bd93490d39172e19c850f899a13ca235c49b09e511a61cd89f685971f04234846b0b96220c69687b70596060c0c5824117e613d40b08bfb193e17645e4446b8b96220c23583cf17b64ca45f8446b8f6e143c2e9846b08de308c618800b094a0da2287c5cb110634b43db82cb0306062c1e7850f04824ca427a8bff02c2329c2ecc1df029e251a287c5cb1a5a1e74441802b058a143c99581bd1a021ec48818085235111a60c187b708d1174e0c184698316058423445cb8bb2060c3db818b02c20904234c7a9041e174c2e5846908d630ba2ecc4b90f6e174c0c581c90012003414385d90eeb473410091628bb3060c0c581610f52083c2e985cb08d211ac61781910bb24cec13287c28c2f12842ac42cb8f7e0b2c994861719110b2e3e087bf0eea322463e8c71183212f45e182cb09ea17640c881cb04ca1acc3e042cb8f821edc3df8c1300460344165822d2236072463a80090f762fd463b814f007a31341dc861d083d1dd62e9818b050e08b488d87c10f6e456411684bd0ee91f060ca81910306062c8a48c908f7f08b43df822f0f821f148848c168f8330f43e08c208f8b220c25a820d03221764137827304ca08148b147c38ab21284135820521bd1f0655a8c988f7f452465547bb88da11bc26683088f6f2ad461047b5a67a0da23d9c0bb04611eb610081d68f531ea43d6846908d605143d9842b086227423d9c46b08d205144e58437138d1ec6236846b019203441e18d268f5b10a499847a7886e22523d0c7a10f4e2d8a3d4c42926691e9e2188b6e8f4710ac5b247a1886e10ac5b4479f887210ac4d4479d807600f45e9479b8886469a3ccc8e9114e0a3445442cd851a24f200dc267059a4fd413085c500351e5e0d285ed26f51e568578a8e8f27036411e81048f2312d499945ab8b1a16aa3bec61d253910d621a877c8f1f03c46b5478d889204ec3c3478b809e33a20b1c74f02c51e263b381628f0f06bc0b14785816600723c1c1ab15151df6097919526d24512350c6a105dd1dee2c685ac8ef325dc26c91708eef00d49474775a4f64cea3b7c4d128491db62b2842b0756493c23b43218bd6069c03283208a570eac5db400f801e14aa2c8c00f0b211da60078d248287003c0a1455d801e15723b3c00f24411d9600792008ec7003c8ea4761801e476a3afc00f18511d6e007943c8eb3003c6434757801e210a3a9c00f24c11d4600792568e9f003c91b474d801e45b23a5c00f21c91d26007907a8e8f003c83e401d801e0072255c00f09551d16882920f0a210ace08982b28e870c645b04741858a2d8401491a88567069415945878b0e0dc2335c1890cd51cfe200833e8e6f0ac439b473d90ea50e239dc0a1238d0fbe26a83ee8e73151c4994485835a1212337c4690cdd086608a821886bf14941af407580ea309239ac07519811c9e03a8bd68e4301d4687471380ea342a386c075191d1be603a8bfc8deb01d468846dd80ea33ba369c0751a05199e03a8d168c1701d466e45ff80ea341a056c00f0159170e0cd91ba8b7317a48c8457f8bca15fa2d7c289288d04d609a942c8b4702cca17458786ee11241b445758156423a29cc44b24cd149e02f80bc89f717cc8fb44c780ea316a254c07518f1129e2c6910a894701d4651449d8d524aca22ac13b0892499a228c32909ed107e014929c881306c490e43db88821b6a1bfc5f10a690df6563840286eb11041b4436d80be0492169c05f1b0d0b4629381fa859f099c62542cd8b9e171c5fc8284858714b49fd42b987a20f3c7cf427b852e26c20b7c1df1c9105962828159804a1c920a2c433087a10e45d140ff852629ba06bce131fa60544738409da38a0582039c5ef0ccd006e0be90e0802b179c8c6400f85a60b4406b814502ca00540ac81a70f8217ac039800f17a2) (ReplayFast.packedGroup 6 0x25044a18b198aca4cb24c9cb0b147a2c644c988ff01460a9c69b4dcd96f2324c5244dcb8bda247a6ddc0f701ea22b26dccadd0a6909ee13d8a6512ce0a6453f427b84f62c1414d898684f70a5413d4db19302264a6d6cb01123e2462653cca706e1359617a835109551ece0c287b295df2bbc4024d618bae304a66fc92908012eae44f8bab07362e2a1fac74707ea0cac1fc40dd81ba337a6a5d0ad06564932681cb71160224646818b5c97f32fe43a54bfd8a3e136a3e7d15f17fa1f3a697cd2f13f535262eb93b499af142c1b04c7f883a335a112d0750a82038607080dd18fe08923edc7db1659350e2858366999717d4665450b8a12142a544ca8906d134ce6998b6a9a7b242c4928397127534ee20783c29a7314145594d378226040a699c87d07362d4a698d4871659049609281a727b532268dc8c889a5f139c58f4bff855a2ffa696cfd31c62053c74c4d2b9c7a053c7524d298dfe318a693c44b02d1349620086f3a16e1bcc9264d238b420554a1d4d21a6424d443b04d1b88d61f822b7c56f0ae22f5c1a883089a2f10e421b89a29a273f847e38e150d4e3f2a688cbe106ed0dd61ba837688d712842354d0f8796413a686c18102c1342e4e984e712b126e64dc881d073627325c0cb81106134263ac8392981f00a46074d07883210441b74d05935a2c045b5921516e5340e2f691de9a0300348a547b382fa058224ac47109291e6e18d87b28e5b12bc85e452b8bda14aa326c5e527c9060e2a5818284f317b413c45938066193210fc593043d14960d0872c872b14941ca47918be61e6a1f7c2370f21013e02783ee8597072c165414b8346052a081c19b020508c601282308c8b0a6c3224c738a0a31ca065c2a501951b5e25886d699f70a448cb4cf7872242ba67ac85b17ea2bfa506ca0d142133ce1388387005e45546338c7486eb0dd41b84c5b98b60dc264cd30f193133be3a4826099a727e466a83b719a5306e60d84f697fb0f345fe900499db0d841b1849f19d300440ec488f8bca223a673c7bb07e9337e070818a93d327a44be4b699eb23d7c1868f5a843f087c1414ac5a61a483c85f49f196d207224f4d42119bd25264a489e905320a2c4f8494992ba25244a54a57843a0a024fcc91714ae2bfa464ca2b119227e49b1895694af2dbc9b189aa8ef716cc3bd845681ff03fc52b45af8b5e2b12612c74d1849339621b8b0499c7069c4794cdf9576261c1498b0499bb2594531829914e9335e06f87c699ab10dc21c89b099a72c1447989870bce45e2539ca730321334629184d2999f022c1b14ccd8f6e48d2665c58d032133262f8837f0ba216c2663c0e503060f1a661c0fb01fa0072660c11321a932f63328c92997306bc0634cb790a216b2657d2d921791b5e01486d6995b17b415a4c178b9e305a655c1cb03ae0b2e61f82ca99532b1c857924c860f1dbc1834ca78a6a429c68c47958f2a2b1a652cebd03be3622545c1d900222a2a651c1b7018d109617c82fb0849327e9178400993b06140468748993725dc2004c99855a1d2400e818b01c20992648c1950201323e0e68c9296c710e421b895c8f3f1e7c5b184331355287e51888cf13fe200c50f4c3d940230f451f4c898f82529c255485d9c0e21746fc48bb806222ea643c56d09b52fe62b68bf8975f2ebc4fa4c7f8556062a63ec5cd0bbe14d24e5c42b139531e69cf8c7198e20c7c18d8f7698ef171c98c4c7584c60994119827298e3362418c8d949743098c5d0826498db08b42ab4c678e9209c230cc1df0c312e6e24f8b9a98bf125c250855298b70da420b837698a7022c0a183688d731ae48834c4d8e8e1d244834bd99d923e1c7c785078a0e021c1bd92d717b130f60e68aa08d4f0dec98386a7074530e64f98073140930d62b8811d04c608cc5634c2f9da236940ef8fe8985b23045088a150ed627d2483c4cb0ae522e63cc88b882b7243c47888ab02b6241a615cbd704c130a65eb8264984b14342554c218e9e437a60dd16f24b927262f585e51755125624a843b085a27225e7cbcf1b2d2fee26694a6832f0aac0c8819717f5063e2ed818f07ed305e28687689827173c2868bd6981b0dc41bb835508b130163dd86fe98070d4c847430780020c1a600c7d903a92ffe5eb819097fb0f443e74bfb8b2612aa539ca730ada12aa5fcc2f909b52fd61cd8af88f0706ac3c185bb24d91e9e21587a697e3069c3fc43bb8b220eea5f5c3cf1c752fa63dd8be581be1bfa5f0c45d17060dc25eecfb307a23dea5edcd8f1f2e0c5c7be4bd78ade15ac25544258b22050c2124bd387d202c2285c50b03212f4607a8124979f3de418d8f98979b353470083111c052f267af8d8706363d625e3cd6f1dd60c6c7724bc3a8ee38325dec33b07d60d025dcc5f1176f1d7c2d64bb38b9e175c2864ba3843a00725b6c7b709551036258840c96d300344d446198076131430c4b55873a29a20eec2cb03b92cfe02093928fe72cfc3f980f70fdd2cfe07880f510192ace89492b89557061c0c680e6951716444994a878116062a530c143084529561cb8aaa943742cc34e435986b200724f1d2b9077218724d4c545044d260e1cb8baa9267142c1b4441d883a19aa474c5a10a25229e81b8f491e323f440699028912b523415d48838b22109243ac753003a0f24421c14306ae02320a0c1410fdb)) (q (ReplayFast.packedGroup 6 0x2a7e6ca80bb1c192a6e2628e0d081a380251ed4671f2e3dbc75f8b331c09013e11d804e947317ac65d49cfa2e21002169c30b040a0fcc20084dd0a6214cc277832914722b0c16982070686273c2ce875f21ba1cf48ad83e5182e44243eb816102fe43b485d851306c63a44383807d1cc63814310853a94730b4c4f4c30b06ee114c4e7c5330a62263e56183958c120e067dc8ef51d1e3dea1a1cd871eb23d9c6398ee285a708141f98401131e0b4c03d85330a620c2c5618ccd176e3334606827b17ba3972169c20507e610048b8898f1166080419484ef09da14cc29884dd0616081c0e18ac3032e0b4c2ce875f0b1216c439e8a73184a10a422b855f07ca13f41a183951d2630b489e83810cda2bfa169c3f30802081c6068baf13d20b4c66a8f62931f0fcc200898f0a6614c4185837718762b0c666915b1819263e10288b307e610048b88201065213bc299853109ba0c2c10381c306ee0dc4561842918760d0c39e8a73181a08742af84fd23b20d442ce8e93131e0edc1c088bd268e27f24c7c8b3131e19b44e7498f94722a6c47d8b15131e217c153809f0222040a1c0c3b722d628f44318b0b153e07341cd83809d27361c6ff80211d25065e0cb85cf04393a560d581a10fdd30362778c3b08ba30345394e939eb21c947b34e9199ea1764242866c974710a49a348b9a0322e8c141421da0320a0c10e8287003a06140c3805287e70fcc10090af1171334e10090ae87e70fcc6694e8f98e63662743cd971d92077c7da4ce7840207625fdcee31eba3aec7af85071eb51da65fd84ab0ed2339a477c7bb078118263db87e087e723bc30483f3097213dc26688b99b8222e2304c60911de0e7a73ec4cd244518267b98d911f563e5473284b30636182459d4481a6fa12026d8d109177130ee27684ef0ebe164422c42d392fa245c169887a91df23bc62188ef064a0c2c6c88fab1f2a3e0461d8fa71c1202ec6918f608e8b14143a24c3b86d6382461d8f8c91df0c2c45ccf731b223eac6398eec832b02dc0ca47998f3222e4480828b11dd2b0e2788c51192a31cc5e2498193022b0a591c013164536be0db9478860313641804d138bee473a681c4bb254933de17d80528a4b475c2924c7f98fe062a5ebc39301664732181c74f0955098e5eb8262860345c4180830309aa098a027c25f009e0972663c52d198d33ce81e8cf31ba60c646d74cf3863e0c6c8044cd39b223ea47b9831d1b223b0c7d48e091ee6077c5994cc7816a07ea64cc05f10f530ee05d86a6982732947bb4c0b83221dbc2b94b238022051c3ec4a218012302a4c9cbd704bd242625884b31f6921d6012802b1aad21b63e990928f2b3bc46b781df1d651b067068d4d03be37aa2b7c0dd0455145e857833887e700d4a1543f199ee02c21e1d0ad20ee0fc41f984d70a2d0d4e484805f10d90b8e06e8228856b1d641c642b39cfa30646798207018603140ff83c304e209cc119823f0f2a0acc944846b05690ace1388cf303fe0f0c13982330f2a071411f80c50186306401782b326425244620935118ce011c237930f1442175c5eb8c131a120b8c16f82b485c70d5417142b399e60f0c1a986c124b6171c1598273047e09c411981ff0f2a030c60c8c43005e0cdc8578c75022a327469d8c6286a70acc6798273047e09c411983c31832310c01780c500da15740ff87950186015419b835319a616cc0548c6308ae103c2ba43538612128415acbe518c50ace0178cf3018a09cc11f806d0aba09c41198e7f061607fc1e18795038a030c1038c1906a622ec15a87c310ea15bc92d86c11876178c2e3836b193a31d40e58ae9056521d6138802f1ffa428c3ac8c6727c2288215ac14310860ad22b7c8bb038a07fc0618207017200bc2b785b3015210a41b58c9d182631d40e588751a263f4243ac8b300aa21d41db899308ee1b9c32a81e128d921d6a3481e10cae1a1c58d87b58576503c5d4456f95d23f8a1a9c02f018a01b40ff879501860cdc1b890af0ade31d464c811506a60c24250887518c50b8e60c87b5097e0b8a3dacc5b06e212643da90ff18c5272e0a2843713952c4ea288b0491630a2414b8ad4878722c419883c2916309cc1198271188222c498743c384e608fc119827119e60314103802f00aa01b42ae8cc707f639fc1e191e115a2340a1e1c02f04e209cc1198cf300da39fc062823f0aba030c1038c190786037c58943c3805e09c4139823319e601b473f8cc707f6031411f855d0186081c60c8055003a0f0c4218ae91a052b0e6d88ac305262c8a1e1c3c316272ba47ed499393262c4a73fd35f0fda0a02663ccf3018a09c40618cc701be352c2004cc780da0314017801d198e51d43874cc783fe100408e8cc71a952afe55f8af705362612679cc19005e45540388043008209c41398cf3186a08cc11f85c70bae47cc1058e7f1d0e4a2463b4e879a0230146314e7fa13a31da73ec2ad04e10dbe08e924d03160f1c209841b06dd24ce1bb8371082a24ca58ecad5160a0a2c4d84abf852e0a544d14a75957e0a4458e4611a4e2184453a4e3b875610d2718c21f028d30b65068c2c9c43226c14688529c0f14d485393fa9bcb3c2c7fc8ed70a0e3fd26e6c75b0a6934de016815f02ba1f2a15acc6703150ace02a82b322ca264447e80f11d410ace15a86850d021c543328dcd0566) (ReplayFast.packedGroup 6 0x12144e8485f890a23ec0d1885ea043063407387848a2f474c28b4b138ebe2142458c5bb111d21264588b12906f14cc285482f909220dc41748fb890a274447d501f90b60edc43d50199d2a45aa80bc1a3201f017c0f3900ba8f6049a804ce351d3a053c7eb50079e12020c7115003a4e642ea751c2f3056933969a6886097e3339457f49d183562fc24d4cea3135111a61db8468937b26f44e8839b1041341e68383c882df373c0b790529ee3004c17b4b63992e22a2515c3cd1ee120a65b1882914552b3e2c28583159d3fe60e987509fef17949bc40bd835246cc05e47ed85024be43f64c87990e38527fac271032d27e666a89f889b7064426d85909f4304149478fa09c731e6402f884c828b05144e54885910a2d82555c1fb15561f7a714c201199537ee17a8d089beb02246844ccb867642bc0cb4c879bf637d471c80d31c51065669a819502012e9e2158437174d14e609d8538816702cc8da45298a52321a4e4c47113912b761548cca8d430b1c35049f1a4fa27c24e5c9cb15b93fc617b8c029b7f36fc24d914085ef0bdc7684bf9830a06345fc4fef9f4e05540a98dde9fa7020c94e912303d93ef63b381669a5b0bcc19d40d781ae34b27d3ce5d1ec605446ff4fa181aa0fe264dc9cf215e326a7cfd0691ef53e7685b84009f1f113c0b44f8d957a098274ac1a71d2915ae250856b27c53d2600881da9e7b2ea40398b1e94ff29fc532828d14b5176e2e385da910b00a44424857866e0d0402391608b97172c1a047a980661ea2426d455109a215c14588209e2f250c45a829911f904de09b808c8fcb1f9470e4ead9d5a29c26e4c391215e3722749c759211d035e74980d69b7f4c9c09d8dbe9e0b10dc5254edf801a3b7697f84a1260931fe1f383e518fd3b5e0c3839318a53b463c283929d87159c08893729d5b21041ce8a8c9d470aac1114c03803a1e146014ea182fe426a66dc5f3234d2f5659181d8979713c45ea830d06362f2a5eac4f119b62f52687cfc31f920c446d347379a1e1cdc18c831b1bb53a6e73d8e9b063a357a2dec85b10fe16f443b404b809602da749c15302aa378a748c76324e52b5e1cd8ad695bf017c56f4db78362157256acdb71fb126c656a89b09d1f0f046314e87801607222bcc5eb0af138c60d9844f225d319e1388c6704c937ae64e8a209b9b30a41384a59849e4aea4b2ca5914c60a2c4b24dc9871e0e3405994729b7f450499384a1110536de7a6822f1d3d25be99192f906cd09fe128825304fe19ac0c548d78bca235a39bcdb7063e404a2d7c085046103fe07f896f0e6e16ba07fc73701fe25ba4d8c9b1052225ea6b6c39d106120de0e688369abb0e1419d4ad585360a3c56a49c99392179c5d6452f8a5e06423c2c0af0f0934765328987051e2aea4bcc28912f133866708b2c9a1f411c800831d1b9133761018272999349741384c8785fa321a64ec15f02ba062a3e8c00b0fa131362008c3b958e1cac926452f859614ba063c1af0eca031a5fcc08d0e8d2fae0418230979f02ec36b437d86fa09c25e6cbff04e115262a4923a84ff062c13f82e297931d241324bc78ba22fe25dac7df04152ebe3dd914095cb4fcc1f048e395ca4162422c8e300be2112572cd0f201929d653a829705122b925b7d32301ca0a0c140854726e9108609d842095bb274421889c69587017c48f472b81ca4c8c3954aa381c643e2550d1990565283e71883c88bb7173c2eb85db14e503860708226940346c483b8cc6931f099c15945b5998e41dc2da47e78fce424a4abc42b08ed241e08e857118fe493242ecbaf0a210c5e6df90231fea0c5c80944278b22109a41fcde917d63892414c43d12ad1e5666a8bb516dd16665518d1d09550fce849859901c90e563a585ac85a710e41db4197832e31e41ca819705a608141f987950f2f27d45008a1511820fec4018a0e872b065c63c83950f2a20a21cac19705a617dc29a851d214e0d0419d83fb15ba0e060088374868711346644197840a1374169820707e612e40cb92e1080613dc8b884cd06861e5c5e78bc9178e2f3404183810b3a144c38087070dfa188494d853b27fe48d4122823b1cad0e0662f93fe86871334a268c5f27fe0e020cbc531040a137416985f7040e0c2c5618395032e20fc6668bb8832f081426e82d307e60fec1ca830b06862b0c19484ed097214c42fb822d0386065c4c7859d23422ee42c4875f09f636c489e948b04764ebc255873d21da15ec27e89070a261c6c124825d0e021c1c32d8c4d0cd218840f3807d10ba008485a87251edd0e561858ac305a614c42fb944d072920fe2ab883f1c223e6c05d8d988f2f240c4338aed165e1e5c55047c987ca1f22616c30d1ab9305e09d9112981b017c6cc4b5596aa20ea4ffc9ff00e628aa5eed3771f712afe08d8abe904b388442f42cd905e209c41982cd10492e56413882f172a20ca41fc85b0ffa21fc41f944f11012cce2b39346957f02cca194a9b957e337251ecbdd1cd90b4e169840707e520a61038c7910522a6c51e42d3840a0b4c1858b32976f42f45d7d0b905ad2cce3ca8b3326ba2eba3cace870d82304c3ca82ff89660bfc5b04baf840e28f454d882a9667081c51e8a9b104e0edc4174b158be2373255ec18d19392a7e1cd8abc95372a7c54d80bb1b122ccc6b64a9b9a9a38040128a9b1bd5))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd9a13fc1811b620bd47d590131b623dcc704859d029209fc776444b810a425c90791fa85eb468420384971d1e46849b0844b05ea17c42f185b308522fbc07481ad16022dc448c83b727ca2a9a24bd1a10302100420382f50be250c49b08db10b12125a2dad4051cd9125e19d8f9b005e34cc7b8807088974684203840105ea17c486d936122e224a41798ceb08950bd610791a10b5a163c17a849703fe326c7d64497a3420bd42d6858f26c2083c24b8fad080e10044bb858985e6112a24bc181196d0bd62d682f523422fbc9b082071b62083c0d783950302143c7d68407080207fc05c814923022f1c0e38497251e0fd47cd8a1318261b0436b8fb6892f31843b243958fa2457217ad0db26c22fbc6d88181234216b42c594311f5a101c20082f5092e4b4c10083950b6a112e6998f9a872b1c7c7a4836685eb16b41ca8bc705f2455419d420f841e0bd42258db102923cc47d58e651ec23dcc0158e0925a23bb2107c58905ea112c12385a70b5206046d891a1080e100485b8b87155641dc107833a970f0bd46864aaba342162420082f50896091c2d385a903862e1c007819107ca2aaa5c3c18117de4684200840705ea070c6d8876518c22c541054765832e082c0d7915d1e7a1572225c5890896039411d82f51b6224b22c4c16905eb0bd412285b285eb03f417a815f08a603ec0c08bef1b62468458a8765080e10045c387e9177a091410587630b112e1e02a8499093e03a412283950bc636b23b2c2451f590bd60af815d08a603ec07e81811b6246840a48b1520da2fe417a81932642150a17acbf90896114c6d88181066e1d941b082f305ea07141228239264e12ac5c383948ecb05248d081811b6203f407d845302be2c548368bf9066e011c3b2815d20051d963b286baa00703f407d900297f305248d081811b6203f407d845302be2c54836840706562fe4225845306ce0d840448393048a50c25fcc1811b62114c8d08401080e052407e80fb02be2c548368785211a1d945fc508d9a6642323c2c785237942366468d36a0db1fa4836840708020c2c19d82fb05e60074699807d1ede38144848884a0db0d046708f9497f303f41228bf90b11400e0c98001026e0072747c09d18c306bc037806d0ab9175681184008b1316cc64e906d0ba9121624282ba8a1f171c63043b184e64e1c1384181897236c42c4900302d2349c6868181210e0ec427c84f308d60cd42658e8e83031624846850f03014236801858922ea0034287908c9a1b0624686508d8f66349c6d88589234213e4279846b09960f1c1fc84010b95060680187b31a4e16248d081c3030208ec072823309e6132c1fc84011f5906062c4916302d21ecc939858900a636dc2ae8181210e091c66484f2a10f16a42d3874f09e541f613b912aa00744242c49177156a50c45f780fb0066458c5da904d221245dc2d9815f01f600cc3f44db18bba310a181c5a90b4e1edc18145898bba310c6d885dd20fa1d7c8ad84ef09da081480184ab0b1215048ba91af00121ecc1398c2b03b6065a801d0030be2177483e875f09de13b486e8207094a421c612838706c5421e2ee907d0ebe456c2f8923d0482129480184ef09da43740cb820119da3092801cdb10bba41f43af915b040a48e410091cd211a400c8438196a0071704801508d865a400a6d8c5dd1b6241f6950907ca10f0904139507da10e081c03c907ca10f17c426791ab09720e5283ec19725c241f41209234a0fb17c486e92e1234241f48ad9087099a12e43a550878b9e101c747d3891d1d41f68c784b9156a41f2842c20504e541f6103916f20f701e40cb482b80c220aa5b6c617097a2db21f3c3e7031541d6180924c84ff09fc20f5071a53a09fe90792ee81c309fc0704c118936125c608506f805e47e2832c31910b91cc6832873085c717841715069840e01e2750c6e902ea46b2398c3fb05e61cc47508392a0cf068c03085ed291e517a832c2f30b92175c1fd936ea0c72d0c1db8af2a0b74e545134c8b834e322c091504d840e13e4185904d251202e410182b31f5638247b984b300522d8434b862325723bb2828c50503dd4136103833509f1338e10182b2835b06b4a058afe835b06b4671504ba7a64e423e9c7d30fcd40f62298168a06f010405b42fd85fa0fda810c1872041095612a81d6a06b159c80c4dd3880e374a55ecabd1b0140c60888aa4970f171c5c341dd832209540ee4f4b835e059c07d80fd0ea536066b082649aff35fc6c08f4b063a3cea695d03124a234aa818ce731c2a05447ee4f3d85f63cf25bcc49f06e902760d7809c860b0c141fd8308872f0e5c5bc44d189a2438a79ec74728190b8e17182649a5f1004a0e840687cf0f9c5f24c39829e388a55cc46b24691d4e3a98c9c93a33cf44e88c3892f3163c2f985ac92cb2a6c89f896515720a544bc49d19a5e3cf44e84d0b9a16267a494c929216d40be9918b7b08b140b62d9917328e140a625d908c9eeb3dd415c8e66a0271f8c25790128c2f125c30b50238bb60fe279fc7e3202612bc80a4ab995722612742d0912051360e1888e8499e733cc9488dc09aff3cfc6c183191afd3cfe18f831b1e7d15ce24f84a50ae6142a667c417199d2fae2598bea9e7b3cf40399022a053087c25550239a5e2bca79ecf3d09ce2d0a4e8c073144d17562ea85ac91f7) (ReplayFast.packedGroup 6 0x3eca0f0c1e105010e8e8b186cf13250aae5ee8f6883db446c5f982330cc10786155817b030e04e43d4413784724d12082c3151f1103865098ff117010346068860281bb00ac6fb8e4503da38da04acc391d0102065228b53155207340f0917f1925000e671800280ff0aa406280c30f8900fe2a280e08007000c198803f1f5501be0418027019e053c1dc92c2807f000c198803f209a3cc470480b900de3bc47b2850504ee4a6c69c86fd004e1c0473491090f2101be776872d0e021bf494d8f608007413418580031c1a383c70084b100de44246ef8def00562eda037c0031c2101b628290c32179000e01f8137018a030c036806f209a0c2c05c8003012a3de47968ee51eee1cb438086fd25363d62001c70d040e02e4001807d010a020403f808318a23bac7788eb3189e019c7728ef30962131416b86d720ca1a4436a86b909fa140427f860503420de4629801d09d2062c54a85eb02161d1c55790d0807f0314061806d00de413405c830b007e0cac45d810500fa007406e8bf701063142082ce091ee602564848716807f413401f8bc11f6d00fe18580c3018a01b4037803f17ee37bc70780dd095e007485e807d0e021c1c37e869520a209d42c98e091bbe0cc459d8e00807f0c2c05c904d0186031409b83b500de00fc6288ef31dce3b8c06e86a71a463ba47778095020a392a04acee3040e02e4074814f18c21b5c4d6836b1dc900fe18580b90186031409b806f01061af47c38c951d920b1c01f80dd074602544f1861d0c02432c1ec81051cd603441e28fa2820b08e408243a38052009c7bc83a31cd51af6041830b095e1cb438087070dfa188434a9299012a2d8413a80270b26397c1988e64876b3e6475f8f7d191a38147cb8eeb095e06f426282c7007e020c28286bd012a278c30e86010de2432c29b83b507b22f947c946bd8052009c7b78e63074708e488d41ed8a0a419209bc1ff019a04dc1988f9500de01b40ff9277026e0cc48e884d70ea201f426081cb06163eac82680551f5202e4776872d0a0a0bd4380870703c21bf435e865303da32f41d14791a4663eda09bc0c503fe49dc03791d109ae01b43a8935f21e2030c8578393040649e41038791150e04dc1b882f128223d7a3c8d04d018a07fc857833724ee01bc8e884d700da1d4493c8a9721e2030c1c98f8d154e091c2008c5f0be61e448f08cd6954f03140ff91d1209a42bc19b806d21e201bc93b84d71f1a1d4493c8a9701860e4c2008c911f7a11142278cec950f037412b8a87003905060a09130952f4ec449449a9843615aa32fd0f71c6e2214800464f83e2076212ac5cf0b8e0b2c12a4639a4e636dc3d980528aef171c12989a885e30a242bb828b05e223ca2bbc2f111d5138e2f6933e85e344f42bb84e30c720bc434246398512066c15d42f1a916138c144828b0c6e0bc4427861581e20db22bbc5ed09c7138c568428985122054178c20715a10a264c381a905120bc458e8ad1162a1374a45913d0bda0aec34286550e2a15dc589899700c6079a2bbc4dd0aee157c2b38a970e790a2668e861512f60a244b3461585160a5452d44e3930e2aec1478a6505e22c74103885b01e22c5426e948b00be0db431c865703cd0bc61789423130d0bc614c84e2829b43ec13840698f76108a033c0671aea338c77440678172019c75b803b029a0bc488d8f01004a197c78881df00d2185432781d1049209bc774465f829a446c78082f11dee02e48bb8df11c9e053c78984b308f22cea178c30b029a081c88d8f01063a0c44788865f1e19053677482411e29019e77b8df115563c0405c8c5918ae3c4c2598aa703fe3c44857831d22063c34118868f0d2e00f4261807f01021804311806705e2025c089814d029e25b2555cee917e63c52553c20713bb12e48b1497789f245bc0cb4765a09a0cb48fc471fa09a0cb403c467d85ae0264349466188be3cda32fc4b926fd187e826909c8c3302ec30c45159886065a22fc45f1b0a145430f865f1eaa446c7a183111e8a11447a8465f8c3e145422f8d85063a197a30fc5150cbe3d5c30f8ab51eaa12bc22f8d85004a1a343498f391bfa0264770461f8c3e3ce232fd11b1e85187e72d8f571bfa053c30f8f43096622140418ee08c3f446c28ac45f1b0a14547a185891ea23ce46fe8f57073e310c1918f451e9a02ec3538d231e8e0dac7a9458986160e7a28ac23f1cb63ce46fe814f1eae117c6c28f510a2a0c741888f5508a23d1228ac4b30d1a1a5c311925f1e99114625c84cd08a1125e259831b10b9117e7ab84971eaa12bc22f8f431dc237f4282802920ca3d32275c7cd0565117e24b8f551e72446c11f8e5b1bfa117c7704497a09a42747a840998106197c30f90b32532026414992ee85eb12bc27591e321790a7e14f829b0532277214fc947052e252a13fc4b506061f82107d29b04ee198433e829e830300ac0148de882cb36c40b28f791c1e00a40a481810d2e188c20f8ef2830306046d881651ef224247da82d706323e620b2c1651b6206047bb84af04fe083c2ce81491c023b949409071004236220b2c181121216740a481651c1a00a48388ef082cb0604484827f041e36c42ce928105ea35345e181651bdd0bd62ce814900520bd428a87250e0e0c74310841f1add0bd60a484fd290214146b7831d110a01f48848d27207a)) (q (ReplayFast.packedGroup 6 0x48bca26837708820eec1fd8205031e256c378894b12aa14ac4a9418f891e22dc4e2881f253e063a247c48f0fde204440b852b1031123e9dc898b132a235c45443bb840e13744d0894d0af61c6c32d8a7f03cd0d4e08a823f048208cc25c80d303ba101c5dc84ed08020ddc1b8835308b234341768271249a15c41dd85470e790eee25c86d709550d4e1aa83bb0955045611f82410466286401c84b901a6077410384dd0672045413382ed1b8243ec1a98971134222ac4ce8a7f01350d4e17682070a2234ac2478429108a21c42b3901906a5144645f89e51412281469585671745123e6cf814f1aa5045619c92e104e22a3c60d81151a5106062598180883707ec10542ed836205820eec03906ee10a40ee82ed04ce12e48b184dd143208fc0e182030c72106c078897513a62ccc4e6441b91ce24ec81a894085db13e425c9163007209c461a8401141d077606984b904660bb415481b90bf613cc86b874f06ee11040ee42ed81a612e401c82330d9e13cca3f84f906720ddca26847d088209c45ff81dd8502444a069c0d301160dc20c7c113201d034e0c384b901a612842528c5b0726148427940d3807212e40c4837706e2105c0c38d091a3224cc62d849f09ee0ce4367824122b608cc84884fd238a05ec26e8a19047e034c138818f0192004c92280e308b211f410086d703ba157c6e78e49107e008c01d82ed06df053c7ed42ed85da3c8405d87ef103e2044426934085db4a7430e862307721c24162848f0a2240520c7c18702f6051c1b78c9e81a7316c10286ce81032a1c19b4039847e090411980810566071410183871a0200bc15482bd0f962aac0388041007201e41859155150e0afc158898f143208b4069861f06620ddc1b88417031e11640a38573043e34220c7c37106ee3cfc0a491c108020f640c78a8919f20de429b86610382033c20d856904ee3c2c787802b05d915a633c829c88373fac7e48fed1dfe130c28286a0831f3cfc01786a71c9220fc82984fd098a009c3308fdb031e401481d906520a9063e1e793dd04ee3c2a069c1c504060e1c680802f05521f2c0388041150e0814116818f114605a420d8c6306d63f8c330904f1e4a034c819441b8f8633e42b493b4831f0e1c6808aab005e01c40218a87045a063c5578373156e106c45e4ab7a0b20f348274aafa1f60dac3998b3f08263f8c54bcc87152e229a555d03d205922f60a388bd294e3a12553ce1f029e3eea551c153029e390a283cecf1fa23f2c77d85071f8d2a5e0a789b88103310c040418f9fc64034015905d1c7e3c94a4286608103338c15981c5010200bc120823f040a0afc03c8a8700e2340419b804308d61b3c0c78d288103263c01780550466090411f8cff05660aa40fe8aa1040a080c15e833100e20e1c68087cb152a02cc0408a12952b1f5c45d81471546105c3e74a87805e011c1a5800300e129fea51881294bf07c40eb479b81061e6c74e47659d3635e474d831f0ec901de03b80030d75295652f8a551b05297e6168d5e94af0c2c27c4a5586361a3250cc241047e07b2396c69321661cb47264a0fa156172a4c9c46f188115ce1b882a921f60dd41fd8572930742bc8e6833a92df4c0437387150bd647fc2b38a19248d23ee0e681e4919f446c19d42ad855a15c42364015886e00522bbc5d70aed15b60248a5e85fb15b417e413d827a295a42fc85f118f11c447d48c5a09a01e21b7c2ad06dd22f60718a0e8f6b462c3da47c98f92301242ec4b310b9210e0088842831f063c64442f780120bda45dd09112dd0eee25083ba890313342404849909229fa451c4490811102e22685b28243102c09092588c9312ac1aa8c2483eb1b8c33286ef054e19240fa810b243100560d38014906f3a848f347c5806a42023d4c3671bea0d823c8c19b033a067c3fc431386263e1418a8d9486270c4c18f8d8a8b6f3fbc7d38e0b029e399a2cac00300ed0e5e001840685d31e445a54183840e000c69882e91542031406181ff29220e5c156811d22e20c0483a9351030600c41b743978006081c10193531a7a0e5c0d280550b2a16dc55b811123ba081c3da45b7a316295434286371a7d1656001820704064d4c69e81a500aa1ea434286372062049a1cbc0031542081c1748a070696000c990904d040e02e42ca92fb0bae00c420393b485d3000c10383971a7a01541019353034a472c31b86852316015410380031a7a0e5c10193530f8a06948e586370d0a18cc3668113170a16dc17447c58006081c101935300aa34f40d28397239618dc34287a9a3162d0a1cbcb39072e2e5a3c8c98317151d966b383191ab51bc646288c7119e228c71d88bc8d7b17dc6dc46b99ada281a0f6ceb103da3a0c74f84b30d7a1ae46b5868d0d2e188c6f491051ca907b60f686b91ad507b67588de91cda446c0f690951caa09dc3784747896632ba386c20505651bc68928e9e8daf20dc36746d5845a09ca35ec31b063235ac35e8eae8303060433e46b98d7a3abc75884af0daa0c2c35c8e8306623aa236ac6bd1d5e3ac425786d70d721b5236bc02f00ee011c74586bd1d5e0c3c36ac39f1d051af69448e831d6212cc74f802f0eca3a2c18686b99bd2060473c867d1ca90eee2b483ba8d4f1d1c8114603a39a065a24ac49526b1097e058825e84bb3e645ec8ef28233046412e43b59f3e) (ReplayFast.packedGroup 6 0x50c41bf4325806e001c845429384660904330414d81762b12003ca1904660904330821500460dbc0038fc3202a01a6712814f0525001e1208a1900d208541b78f3f029a0c2c59d86970c46001c70e81c1864a3f62003c22d0482286403482330cc20704067821506de3cfc0a6830b16761a5c1dd8623058a008c109814f000e020c795925f0599084e3338b3b0d2642cc34886050d1e19a40118661019e391c1098e368777188c7f58e45029e497c823436f84820dbc723824106de412450c824106de3fb410a82330cc2053405d905d06464094163803d00de3caa1b7ca19048201a41b783bb029e2a8c722836b048238ac119866124621c0437e80871bed0eee03482411fd612bc1b78a19042a008c01c8e1d02a23f9c1b587e5158a3f321b7c24106de387450c8215004608cc33080cf029a00e43f28fe306463f24163803d13c63bfa1b7c36f143208540118233048219841dd836b1c864b4479343bb86de286410a8023046609043308069059a0eec05d92d11e523c542578ac4877739146fb8e43095e42f41b587011c561bf4043436f9432085411982410cc2033c11f822d085216842d9816912ba008c4ea8513040e1c1c410862f00be03e2166ce3725a23c8210ac241007237746d382330cc228646aa8027029e0b320a6c0390482053410a8d55048200e46ee8da7143208cc3308027059b4b446bd4215873e085412090151f86286401182330cc205347128293a5a23c2a12accf124bd085603482410fc6286416a80390e6e2cec34b8623042a3f646d38eff220a387210aca19048201a43f182d500721cdc59d86970c461a3c30083cf04aa08546ee905d20aa0a4c81292fd252d0a4e1f18402842b0b5450c824100d21f8c01c873716761a5c3118255143208cc1208661019e00ac1168b3b0d2642cc34886050d1e19a437e8667042638dc94d8f20842741942898491092613fc280859f09d208541098567265a0a8c37b4255829a01a401c82411bb6411c92f8e44810f09dc043905083bb0c7412a414d873e053411682410466286401c806903b909560ef8b2a83bb00ac79f81dd04aa0c6459d868f0d2619a485982cd06de053c3308e47019e144c1498b5720c90dbe79f8e1d06322cec34b8623064b441477f42cd9b4e053c6aa42559fb2053c71b41dd9fd6053c722418f831e054c0a78e40831f386c0a88fe4829b090471282411432053c7e140078c62188c07c9311000d050e0478057000d01a603484b9099a13dc034824108a23f8c0a1820500d20c941208143099a114425c8039143208cc7428bb9061605340a49041201a00ac71f905d220e37540c4c0bb08f1053610389491c7237520a1c069099a045625c84f281a72b5c570406981a60fb408a80d3040a00dc25c8233031201a40e58143157a09c20a1c4ed04822ee411982050a6614c425c8039143208fc1b594ad04aa16441aa8bcc80d3034c0c4811509da09045dc8233028614cc29884b90072286411f8c3f029a0daca5682550b2201a4324414d987e062408a84ed04822ee40ee8233028608142998531040e12e401c822d06e60b340c7814d151e23bc1dd418f885230fc119828109ba00e4120822d10be09c454788ef031d0b3621385910f7619220eec0d3073e08cc0a180d30502045410285330a62081c25c84dd0072090411f822d17720b343d981691a1a3e3c224885f04e210a41b58a8f1b0223bc0ee42cd822a09045dc823302860a041028207109a3f8a08ac143022a034c25c8039143208cc120823f045a4a9c166850f0b6640f42058447227e0dac367846b22c64e241e083fd06a60dbc283814f190d0ff69c483c1007208cc120822d0777375445380bb190d0dbe4078819103e206c3918816859b12e401c82330d9e458c166835384060d4a166c4b909e6132c06983bb06d611ac15a916328fe00e496792a70286045401b8a19046608fc1b7822d21f60bb415f87330e9e104416643bb8466050c069828100724b3c95384b9143209041b983bb057e13cc3a7911308322ada1ddc4b922c6034c01c86cf006e12e411984f328fe132c1a9836f976a005c6334353a8ae373212ac1691baa34ac01189cb1fba415c71e8f4f25a23c8a0c4c39f01a5050e069839f0072034c0a192a7030a045425c8a19046608b412a91c50312061c0c2817b006e12e4367846b28fe458c5df8d0917ca014c3b38ed7059b2a5c2834255a54e43ec27991631991050e0c48187030a05ec06980370972137401c8a190466090411f822d040e08141cf8bb909da0cbc245827110be2a3c7428531028605a409d855d08520dac3e1805303bb072c0c7c8a7190e375405d82cd1fc6078c4128659076e1bac23b8862828705ec1028271151e06240c385330402050c22c87c3156d050e0c381850286164402982550cd504562c480d3897200e411980d303ba045418594a525c213dc1a9944d0bee0ddc5e584410e9e0a042cd4115831e045411f8241143207741dd83fd06ee08fc1208a1906de05245f08bb9080d0ff608a8233097207741fd916f040a0df21ddc36f02920ff41dd837706e24b8496243fd87fa2ee4688436f86de20fa1ddc377177203c410384dd088208141dd894511fe24c471d893687771e441dd88f911ee24048cd8565122a1b621ddc4e30aca4ee43ff418f822a077410384dd06a6))) (q (q (ReplayFast.packedGroup 6 0x2fa2249c34f08920dca189c31317b512463e78da10e6d0f9e01d83e6891f00ec2f8858d0e9d12368ba911b0012180a240c82713e60e644fb4479a5c21f8211ec23d0d59109e1e881ec87fb068c8f543ef8d72289a1f6c1a5243d0f2626b8ff8877708bc0f643b991e6017c4fa437989ea34c21a9c19b2701067e0cf88f28667153c2a884aa864b052403d82cd05df155c0f642cd829203c46dd88d8855f0ee43be42a9a486467c5e842939aca3a4a134c53f1861093e0038c110391092600382468483001c8d7423f8a4246c45eb42159932284204ac0951cde397450c911a812b39dc10a8e751ce202546f04215842a356430f8e72812b1cb404a4215842a39dc2598de10d1a1a5c3118e71220a3932119c00704dd085618d8e70842700a43a342118a4212045dd41eb806a0dda0c9c905197d00ee0c9839f0075064e2ef803b0b9a07ac0c9832f25a907ae01d833318fa000c96e41d18f224a7c5b140f98ace15e204ac4b10e8500ee04a84f1058a30fc0de80f903d607446588d4117c612cc012803b25c6301c6348c8301064b4404c8149029e181c61980c90066091408341d183d613c49418bf703a22f120f5c0f9012a13c488492e3183207ac6348c07196235046198c83005252120f5c4b117ee00a462881eb196614148328ca083d731bc64a9485182903e6604809509e21f8c0f5821101f23252108cd4518d600a428290651a2907ae278809517da35140e8c02903ba30fa0e0c149110902560c99283187e072c15782a9012a082c30f819681f30aa415940dd8a0a217204ad04d21d1024e2d385a9059501be3a685230ad63342035c3e325990166003911a807b01a4003901100d6024c02c87af1c46401c3e684eb04d236d4124824f007a3b5202cc0591e82034480a405983823c247e0800704ee1dfc4ed8fc11e1209dc049814900d63a04711809501ba36d402f805900dd02560678e230106009c07c862d0dfa19a45ab81ee8127024c0e0809481a3001c06841c180d63a047e08007045e40547a080d19846003499d409581ba36d404980071f823c240358069202202544b0894701a209dc0ef8f411daa07fc52c40dd98324052068c8a5128e017c4064093a02a447c618406b800e4eac87e403d829200840e886510c4200f2034c0072236024c80a80072236024c7848ab501a205a47e08e2309e246946da81eb00d645d400f800909721dd466e80691daa3d0401d80cf045e251c3aa880d0772017c31680f881a3024c003911b09e20374049800722364052049c007234a024c6ee8093000e46940f583d11bae2f9c06e4093812611440039175001200340e08edd1db249f416281eb003e12e40348cdd031e08140fe82bf057a295c279846b28fe27c43df8c3b098200fc99183c927f20de472390251e56415417781bf010603420e0c007038206242358c3109720624279800722ea09cc265947f08d607ac006821115ba0f1c1e79054842312e42798007234a4b3c8ba80090eea09cc15f874f08d63374035800b22362ad4108826f24ba06140c682811bf624cc4b3881513621f92108c2ed0f9a305a049c007250a41740498ab880d3001c8ba800d0aee12e4034933b07de3374a30898d22621bb40c3841a83d7001c55a8de7223601ac8ba801f001a46940f68e53010639dc0f5848d0422449c9568662842309d413b933b1cb107ae6f38d690f363a02035c007156a46940358d691bce07ac05d8e9c83d72ad40358e53156a01ac0038de71cee0554755911b234a35a48ba801f001a12e40f58e8908a23a9a0f5c0831cee3a0461b83110462123455981ed04ee01a472c41c1a10a13e20c7c00704e5062600390848303219c03180650ff901ae0358007031e4a1406ec4b901ba421c2aa40dd800e4a14049c5310a663332035cfed029e391a034c5770a820fbc2d485a703221d34610403d9ffe02ec0494039840e232a003c1c1143208540038241007200f4621905f1c8e053c80a8bcf209100f650c81c1048200e472381eb042a0a4c00392a308a2405481282c5007a3cac989806e80730c940e08a19042a008c149824100d209040e08a19042a008c1498039029e0b3418d8189220d00e601c8233000e090450c8293019e08540f58213045a008c0e084b3117638dc6fb831b220e09dc06e868f0d2e213c4f584510dfa19a430d805f00d500e612083250382286410a8023052608b41a9803907da389407892d080730c940f581c1042a0a4c01c8241047e060439b831b0622114480e4181830208421a9cdf71e423c2c78a80bb063612cc2d74213800e310c12083530172070450c8215052608cc11683bb07fa053c722831d1e7e084a1fec24114320a4c10a81c101720d4c1198039077608b479f83fd1c8a0c7410943fd8172025c31186970e6e1a321ddc0231c4a053c83e8f0a86a7081c01c823309721b3c8b18352842338ac640865d010d07ae00382410776310c806406b9bee389c13b850500d607ac10881f1039a092489b8dec87db033c712814f01f218b437e929b1e150eee120905d042a09041dd831b20810eee1208a19052608540e080231e4a0eec347910687771bf494d8e3e8383090470e8241064a3f0c10a83bb1fd6070488143bb84823fb41928fc3096608541dd8e1d0d1a070634b862303810eee12083250072343c2288fe286df) (ReplayFast.packedGroup 6 0x2e84106897b051209f221ac3ed115a265c4d689af086a17b4232c205130d10d64d78207102a4284273894e87db26bc21a881507da26ac21f8987115a1dac1db839b135a26941798bbb08ce11944b9446785e614842b8924d0f3e27e420c85f1031511961f689ab087e261c4d7918b08c71a1438a827888c3159c5cc8111039a4daa21fc20513590fb61d28435135e261c64b85ed115a0aec3428637087e11849c583ed12e511865438435130e26bc2f6843f192e0aec3428655129e118426e81e688c30fec6218340887f10d4456881500be253a21ac20713590ebe1d79230878b0f148b890cc884b01040218600883b43bc3c5441399a6065a1e8c81f114210d444943cd8b9a15a427a888307ca10721c6c5eb00be479c0ba907e868f03bc14a8094868b0fa42b942cb859607620fac4bd0a82156411b816480d701ac0fa430f80d625b2065c06b01950c1e035864682f301ac0bc42eb80d6184a11ec54f0aa21d620a8c557020f468420340e39a2e2d1c21e899c819318443d78a9a80eb12d425684aa80d701ac03a91090ccd01ae064806b07a21c4a035c5ff0dea0544390823d0c16199c08386d30df20324259853f05aa1194230806b07c6038c96287390dba0dc43528b5b061611f423f8306847b1be40648029061e104a0a8c667020e1b4c37c80c90dea12cc01484b5254a1674251814f20e2131a083c3cf01931cd42c480c90df21cd403a8107047a1be4389815105d6199c25d915285d7199c25d846708c6119423082eb05b60d144db89c713820d3c2128780868b1c4c33384bb00fe4a941e686d285d7119c23184611332267463d899a847b310c1cf807508ce118411e82eb136e053c25142eb86d6199c25d82eb05e60e34955853f0eb10bae03a846508c21f7211ec46308ca110411e8731137e03c4495423d88ce118c4da80f11241041e0b48c430cce12ec233846308ca11845c4836b0892113c16d8b7d171e32d43c28b451d45032637c8667020e1cd47f987270192199c122807b0cce40a41918da91b6232d429e8b7681930084333803509760b9437a86dd068a1abc35586230c1a091498480c8820f182c3338735210610fc390834705d5032601a866708c611943e2823d020e1b4c25480c9296110fe333908325121c9c27183478d3e1a7436f86a9068e1bd436e836b0e26128c231846102aa168421f44e388ce1194a5b44138cd2441a1f3c41307cd1046271860322a20f94208818a8cd342c41754663a94a4b843f084b5246a2b8c181406781060214033465d90a2431a32cc2df19b11946887820a8c9312848a8448395ba24a2205c06103461b9c37486370c4e049c0ba83fc86870ca4197823f066a065a03fc5f3089a01fc324839e80ff46dc20591e1234211349cc85f3068601fc122823b09064a34003859d0b6e082c0f8897f0ca2196413b8f5f1b0e37fca3e8f668cb33cbc6fc8d7d04aa3cd2328cdef1de635bc12a8eea80ff113420585f300fe1564a3084ac8c930cbc2414487899e30a4563817d0806121a171c12d04f902ce55b81ec80ff113425d85b2807f001c159820300fe0acc15f82bd00f234041c3832b066200fc171837709d2155c3e786bb0e5607a454a80b289d3484ca30838d15ba15121c7c7d705d90b8e15982bd05c600bc28042e385660af403c832b007e06140c383930bae07e41c7824109360b8c137438f807e01e41958187071e0acc15f83930bae0e1c20b8545057a187c853807f04de13a49cc8557172207b201dc03b132515be01d856e8c7300ec662463180763242317c03b16d90c0e01d830285c700ec171427f807609fa316c03b210d187601d8f4a8c3700ec3a941958076065226dc03b09b5182601d8c7e8c0b00ec5ea460380762eba300c03b1bd514be01d852e8bbf00ec64e45cd80761f222d7c03b0ed1167e01d88ee8aef00ec30445738076302a2b4c03b1809157601d8d368aab00ec59145458076350a285c03b0a15150e01d8a72860f00ec183451180763002283c03b0fb1000601d80008a0300ec3e544ff80761dba0b1c03b02c513d601d87c689e300ec3e144eb80761f02271c03b0f7512b601d87b688df00ec3d8446d80761e7222fc03b0e9d116e01d873c864b00ec2a240df8076037a110c03b0a8507ee01d870e83d300ec2374191807611b20c5c03b0321048601d818a807f00ec15982bd007e00bc3e5403f80760acc15e82bf00fe0e1c03c833109c60c2c6808185030e13ac2788ccf044200fc090915504de09942e7828303f6360460c84ad15aa3c8428790011c6e296c51981e9064a2212110c1f905660af40c2807900fe13ac13785d706620afc1c384e31a0213c413282210452126c12042218f9a4c8c110941708b5048601d82b300f201fc27582bd057e34041c383310c3e138c2788ccf0a6a061c1fd84c1007e09bc095842906560c2c60c86bb22aa4c3c2e7850f16e60a0c19289ad1fb6117c6f281ed02e608bc1e78b65159e082453b812111b113c601d81870882470462d893306e2051c284803f050513ae03c8331070e13ac62d8499048113ae15982bd057e01e419884e304de13ac20084570826352a275c187027613a601d832b0802337c4838ac703f307e49f044e380aa1b6c0b4837709c6035c40a89af134a28e44d5407f8566001c03f82c889c7081469944c18076)) (q (ReplayFast.packedGroup 6 0x1082350ca6b051a297234fcecb0d3e366218fcebb1eca361c7b3831f1ebd1a7e7dc8fb7063e3e6a002cf5f1b0e3d747718f65000a3d6a17bc5211805046e08d8cf683bb00940ee419f8016210a0cdc19b033d099625d93b28487004c17b41f5848601ec2ab91a108022dfc13981f504de047413285f521ba4a1c926863f83fa42ba31ccb6917f501b60df806c832b28840ca461d896241922a3c5471a0d182615887b48aeb085c73f4303896a0c0a24bc025092d138e30e92bc89830c2c67944258c121302038c003005a01c4212922d2299123e4e88f9687130d3c6e4435da21e1002110c3890c7e11c41bc848f02760884851857506ba06bc00084290c721a7c00680d509c5088623884290c7e0e24247813b0ba208846d5469f835e058c62a4221835e0de405580df085231541108786891f10e40f243898c7e11c41bc842919c2148434f858d0be229b41ad90c7095a0e24255848f06fd1a7e34f839d086e2cc234fc437110118fe31f82070f4518fe31f839d085621e231fc42b165105c65168171145218fc4ad922f142918fe0a48a150d3e05c6516820702e2256c10289fd090b17bc8b386ef0d1611c4242417182e228c42388a2d040a27f421b86a082e3177450a41578dce1b9431b863f024605c40ab469f8d3e28a2350c3b714511a7e4ad88cd0d3e04bc51284410db627f427d936314611a7e4ad88cd0d3e289422086db13fa0a6427d8a308d3f1a7c518807f80fe513234fc95b119a1a7410289fc8d3b04bc14c467d919620c40308a068b87019440242df85be20f44ef4299a28a0a6491485c283d307a403b46298c520792110d321044104e609c82170501078e0f189188c8f079403d867c8c5301ec32341e3840a23cc0f189170bde1a7c10387fd23161a2437593ef122214841bf81e3122e23cc1db84371239078e34f82070ffa23cc0d4891b11824b9c344862903c6240c39d869c8d3f23cc10387fd123613749dc469da9762442318c0350c61078e0f188f28cfb0b3418c4679852e183230cc1690c3119de579839d1635140e0d481a311f9056628181588cd70b6419b40758a6201d2334cdab14422982333d0a3030519765a383b715ed1966291851f0a4233a49fd4647859a0252186cd4d032e36246698d8f1b160c346b7802901ba365a279d1cd28e614d222fc4b908be13ca30cc0d703c90f7608983ab279a0f72202c4050629184e5968b53073221f2308c00d09e918362f486a30f55126e250849b03b230a22d2c5e527061692305d0af09a60e4a193c24904e500c619380e9073e0cc401884bf160e0722193c4bf073e0c9c198928900623f447e38fdf1fc2385430582e5075e3f2a305c0951c2a009c7ef8fe1095e34ac1a68efa8c0735847c6426b840a09aa2ffc9b901e215a215ac3510569165621280768b130f8c194929300264b8437f4581865e4a848d58c5f00fe101a022c02f22aa01142ca457da21e101a10dc21b049115ce203831489bf01ec46a83188827053c442431586223644382802f062a3ea47d58e0903923bb47b084af010642f438087070dfa188494d853b09bd0c561888d91062a4a247b943159f2a38240148fab0622364477685050e3e50a442e43119f563824010805506220c547768f6108fa3dca18fc021095e0c7c30c43159f2a364488d85731c110c466c8831127923e5418a85c11f010c461858d911ee60c442be84131f0115f63828311063a3e049bf8fa88ae73bb47b08fab224a09dc798823b1f5915a6577893a85733dd415c8a2a839f12dc0e74161a1de06cc0b0426d84da0c620c0c867030220ac460454980f6025229ec5ed0bd22eb216fd4a91045089e49192a305be0c2c32c42238446152411344e3835e1e2216fc32305bd131e4e4847a895300dc25141e383c6246a251c00722e912761b881e4869b0d3485e43199cc6377c18c8e5f093a355c25f928b1cc9127673583191cbe02ec010911b1c96397469c82771cae08ec0f643199bbe00a418c8d570636127218cc3191cd200a438f8e61061a127218cc319005212767358e5d1bbe392c23ec4b30cf9119e5ba865d16e10016002837b093a1a72232c22d0aae10fe03d81ec85d70bac9aa424d839a1b842df824c861316dc0f2425fa16e0c2426a825e886b081c27784b720f50fb6267922285c7044c9c642898b4e16a40c5427d8a460dfa0f1c5ed040e1ff40d492e70d0a1c540f181e503664e8c924891283c708044688289040e080446887fd03520ac497386810cca1a1438a86550bda10d41f688eb025a052415882f109ba081c3fe81a925ce1a0433b86850caa2304150809f05d6042c0f181cd11ca09f42af85bb04ca0834171427d840e1ff40d492e70d0a1c542f6827c886b23440e590af047e324c48843ed89ba23041f688e5039a078a1f6c4dd07da2e842af827c87db0474a3189128513081c3fe81a905624b9c3408665118217dc29a8c77214e146448886e1292a072c4728c75023a525c489427d89ba15f2098c13102f107964d781e5134e253c4d68207102a22b402f81a3239618dc34292e708c907961f6899703ca26ac21f89870fd626b4103881483cb26bc21f89870bda10d44b98571023a0fb44cb88ad034a0aec34286810c6e195433b89ad040e17dc40a806120ce385c1cc8171134a14840c58581129e139c0f281cb158e) (ReplayFast.packedGroup 6 0xc360c4834283eb0cd418781f5061a0b720fac18903ea16d430c430f80d23e62186c32f1ede0094775830b09661a343498e0501323d7a16ec30d1886362416e830b1b2e0c3c34984b32212361c6a68d6f10ea0262187c6fb1a990b7618684b505ba25da186c30f061a0e7a187c30f061b0c346c48311865e0c52186c2d506ee0b5418685b4861f12d44bb42ef802224ca174c4b5294a17c41398271046e121c20342e18c3e0b740cb42cf813e48aa15bc2e715bd0aa6224829c854f01ec5c88318854709cc18c429d85e60d3c3c04299813e149a0fdc20b239a51cc1bf41798b9a106461341578b3a0bba03ac53300e904c603d87f30631023e047874080930754024860a819741344628335019643ec02a84dd0036079c32b8687160221f40d492e716e1032e0f1904d019634cc670832d2362015426e8a1302622aa40888157148a23ec32986650ce209320abc1e3022221ec41a81a7201623ea099c63b024d04c682680cb19c20cd418a898f2349032e82680790616187c17080cb1ff5040e0c3817f0a01032e7e88e2f1e3240fc014847c80730444187401b8072006c46589e101ea055c2ce855703da0b2441881a302e217949df8a1d0206032c7f181fb1b4d040e06581570036278414d829112b227bc7188a128197055c00d89e1119603d401c88310346289c00a85e70dce3c1431b871502e24cb45e8857b242e158c02d840c80af16141488a908037055c465810312b2015c00d89e702e2159c33f80cb144e288c0bc85830b49006e02b81570262289c21b801b127a27ea00dc01b026627ba098c0570206256409889ef02f2055c47089fb007220c446581a3056e1a0c38585b882f3055c218913b144504c6081813912b1015e081895902ae015c4fd828d13de04e4081895900ae05c44f3815713f617a401c88311196068c99b80cb0d723b0c5138a230cfa14ac154405782ae00e441888cb034605c402b89ef054604c409989e70222159c996871903fa124c0bc41338262055c465810312b205c401c883103460b3c13388e10b8e07f451389d9002a027c373806b0e2a16fc9964131820625640998a231146284a065c157007220c446581a30c9a4cdc0748173144d015e465810312b205c40ab85e5056208b401c883103461dcc3b8827503fa006c14e89d913ce19ec153809f0c9a04442b3933701963b0c07480f3265a289c02b81730e32181c0988a228207055c46582990206289c29289ef0036279c9f881708533232c0ab89fb05d227bc14c812f2646288a174c157119614e44fd41fb87f619f20abc15713f628bc0fd89590072121451382e9161e284a174c8cb0072055c4fd8a2f03f625640b88485144e17b4078891f100619f4154c3fb1439055e4658a2f03f6256407880391062068c0818a2708720aa40bd82e902e2416c23b81570dce18dc1a989e7270e27bc151812d03fa276404f8729022628742b886b5127242dc03590af0a322b7466f42e9945e07ec03d88cb12b203c40b8815706310aa651785f521c205c40abca2f03f625640818a270872232c07880391062068c3b987710bd611dc645917902ae0444086805b0176279c0a182670e1201ec2898e9c83f717745094103807220c40fe89d9013e0a9c0b881fb13c223844f388cb02224fc40818a2f09f6288a0fdc22d119607ec9cc8a1283f72784077814908c900e601c820313f500e601c81a505620ba451381710bda19748d08a2f0d12279c0fd89e104e60aa49df831500aa284c50e83fb18aa38c43bc41fb8d12279c32e81fb027227ba0fdc68913ce0ba451381710cba46845178039036e06942c2828d25e6223c2b28431143a284c511811d0f1a04ec0fd83108d1305c401c81a528b119761748a2705621abc8f08a1285d30edc21b843908560ba229cc12d0531124e04f89d885d328bc4ac8539144508860d28ae525cd038e11080e30cb908861028b4a81c7038c1108873169a2d1c4878af723161a2437586d320362d02110cb47169a243c11086ef0d16462c1018af68443081c5a381a70bd64c048c6822105d210ac2498b408da717ac0d3918d260208849f78493166d1aa61858cd900f218b666c8ce325f500663a580188b6b12d43168d1a88271aa42bd42ff900a0e7449d4233805e080c543807904660bfc02c84a3066d0bfe18a8233840601e418581c10662104c1198f7b1c220bfc77a4413840607f4209803f0ca1104e2098a87008a001c6264413808a273a0e0c1c115423ee20e0c1c1202a0cc482e41c18006104c72386d31e56020c2da87e3061607048c446d3800e3ee22dac02f09463ee2209c1ed20ba0cc480a83350fc60c2c7958fed1c8e020c209424f800e093c0048ede85270a4c68445558b6a3da2165c55505951aee19182d917fa12aa35cc27106291abe103803913f625649b18a2e8d5b0c5400186a180b20d021d7d4410d410c462368cc2850f1b6c1be4255862201647b482551f1238447db8fb9075e3e4212ac4bf006e01641cf8c430622081c10081c910a231dc356928b050e0dac58a82050d5e052470882ab1f7209546cc46af8f3221346068948850f087c9fa932311720a1c10e874d03ae090c5cd46ad80b20c52188c31125120e7c1978dd4862300dc1cf832f09460c42355d2490d5345a423b46a583da19841178fea8d4717d486e44219b7e)))) (q (q (q (ReplayFast.packedGroup 6 0x642023c5f70a6a14741038387033a090402384632326215c18c8375092906762fb90a706860cb4245817f217503fe3e9892c8193007c24740698402145c8b7401f8266007c03480c901fe090406784b1033a1bec34990b3217a3baa0cec241040e0c2c0ce40ff8192080400f80691f2e3bac07f90af032e519c75f82d503ba0c2c19341dd898a0bd207fc069003e3bac6c78f9701920c4c7be8c730986035c17a40c99f3201a610282b3026601a400f8f1f01063f5c42880c922b608148228059019e12c40038dc7063a22140ee81491db603fc12782828193007c034904500b2033c2588133221230648048dc71e3e0c749604069803e016406784b1026600a4100820700d244246118c19040a00240648083217a1414383885d0c421d9429d94648193033c0038f1d1ae635dc77c81dd1d72093c4c181fb019101a60998059019e00a400f82051e42141442e82b30e6d007e25c83db045e007c1cf8976803f0f6c156813300d2016406784a3003e43d455a8f210106141485e885d0e0e41047ec86210d2a114429d8a54845f12e4156830b09da0c940348059156a128c067801f10ba13f42988533040a08ba1edc61f055a41020e6d23d0c5d04ce0998e04833b41bc35441339c6e09a40998e2d1c6e0f3c0ce402d805a16520ced1091bc504ce70280591c3d04be1ed8097812e2d2c9cc8b2c812f2d2459e8a07040621bc2ce8097133e07f4887890b2332290c02f812f154a099c2ab84311bb2113c596412f80be068c08881cd24aa04cc33a40979692281c101886f033a04bc2808a7111c2242c0fe8aa514860a9408881cd24aa027c04b4501833a160c2f2864487b70f6c596412f825a04bc5649323167913de2208372847f08fc27c44e99b9e02ec41f44d1813e028452044c9819e0f3c7e74307860e362a17fc2ff1215125e01a8d35283e1a9c1bdc40106290c1e1bd8d8c85032614a1b881084f721243d7827a8427005c00587de82ab141424b40978ce60c1a015c207005613e4015839f042602e406784b10502025c7098c0f1df1025e1098203005602e402a80cf09620a048449457238a0b5c34b86930c4642cc28080971be64bbc2ce8e372212027454d80071c09025e05c8c0f012e3bac0a4814f02aa001c7288f1b01b22592140d089019e015418e94651ae638cc8228d39242209dc2ce9047223235fa109c281042600ac550904d05aa02e454384b10d5238146078eea853f1f6c6e24213817235446bb82131b8d00ae0158281840e035c00d402b80560a0206cc0332242036430d428189620c2c05c84d122123c846078e368057000c2588203238a0c2c05c80e90056027459d84e90d2e188c28084f716761a4c85986970c4600ac05c84c925724bbc2ce829f1c6e252411d828089d312c4101818f09d1140605c8e3525723c7a258c2d521ee12cc25882ad208913a606b830b01722cec34b862309d213de77c8b4f1be513a606b830b16761a5c311802b01724ae470244d180060c2c05c8e9d1bc639445f58d5e899300ac59d86970c464ae470944b78fb63e5a1a5c6a9069631e2118ce0d1eee3654484823101063bc2112c251044912d607a831884ff01ec13f8318892b078c249c0f103c9121e37d868d1a9912165268b851636480c875860887cf12545748f62878f0f9c1e3447da342460c2cd446386520fec35e435d8202507c06a946e864f0e7c0674261896e13da06bc0d7019e016488d82451f35035e067826101ad0c961568f9a84c3016418c8f9900b23bac282826103e2009c0fa8fd284c30164702422f89560c94193420f896e45ba06bc22f019e118c7cd82ad28ce09840eb911b047608b425d84a10aa6167404980d71ebe3bac7cc8e05041e3cba130d11b047642bc01b82ad0c1e1b0c25d860313520b94130804d28ae154c1ae81fa84c30984615921325c9118e02c80ce845f0904067422988c632b2067d001019e3cec11d8541097a11f473d8aa71c3e009c7818fff0d3609d493d8228819f11f473d8aa71c3e3c0c7dd8fff045e09dc067820f20024c742ce84bd0a6e156c0038f6e88fb4424800446580be285a119c2050465090625f928b04820c5220cc437274a0052206cf7b055a3dda1a9c0f503d90ba60168a2100ed0b862e1801a85870b0c26842b98022002c03b42ad861e01d418a4287927e017c44d427f91ba03c407a8968846f14c49e541f59c0a053c7af41b58402145a0c8c2b9063101d62c08074815f40846844075815e06d40fa81890a6214cc2bb84ed00ea162c0578237055a10042268190846f187c0cb8201195507d630f84b5235613e44bb84790cc6081417441b58b6a0dda057c0af09f202bc8d5861709925294250827f099e06d411b8287015e101a0dac0af2356133c17041ad83ca03c418c40af88ca106418784dd015e081c5b881b5081902be2328353083207d40d680af0ebe442a057c5f50652437c69993eb015e13a20d6c30f066a0b7423284dd03c606b423e805f077219b40b8447d90fe19b442d446586a610641878335061613741fd8cdb0db611921a9c419061e07d419a830b09ba10a42da820706860d4c1fd910f08cb46840f1879703ca0b74078805f0b790d4e103820506a6176220ccd1b09da4b9403a440d835a19b45804353a03e4ee467a4191a426064214cc1a305310c3e00381891571) (ReplayFast.packedGroup 6 0xcec67584e30076116499180a481530014015800328ae4714271837106ee019c1038459082a17f422f4005814e0c4400240a5840e2ba2002c003238a029c0ff802b0d5a001405282db02fe0a54191945700ce08a40614005800632e40338207005617f405382d905b6100419180ab18ca02a417284592646000c1038ae9000902a60018cb9014e0b6416d81ff28ae02a41038373033e0d5499180b90bb6408c2e8852f10d9067e0158067025b05147d940b989d60d540cf85db0956408c2a184db07920fca055c0a70646019c16c82db00064714a2b802b040e08a4123835d092e173c2eb85970a1a0dac1aa83e6815300ac05380670006081c055806b0152515c8e280b905e6192c4c48d4728b617445c180e5050a0f9a05cc06706f502a6015806b0147019c1038d0480d7000c62a40398d9e2774131402b82ca029c0db802b09be019c1bd81650006019c13f9457062a0edc2148377064616cc909826507f100ae05381b7000607fc8e2945700ce05944598207015207140e19131062a100432581dd005602e44c88ac1163e2c2447e8a3b27be03c409680a30a3601ac01c8a9c8173081c30482d3076e1a144e984290e2a16cc13c860f12e900ae03388b30056081c05c893b139a2c6c5d483a715c21214078940f0d7e0a2c48f8623220a37fa0eec0a90006171c2e7850f07ca0fa42b885db1956091411d80e7281a0d6428641b780ce081c5b5816503ca081c1698b00814f15cc033c067073e06dc0338207014e0c0427c862d012d06de0018f06814f019c0158003040e029c73e8c711e0e328c6d784d927ee02945bc8312814f019c10384f90d52025a033c4710056000c103830b036e3c1c6518daf014e0294507898304320ca403a86cf06ea0d9412e806703ba12cc24340678056000c05c86970d22188c35b83a1060e384403390b48433000c65180a71b5e06dc4c18207141e0294783830b221e02e419d8305093e0dd41b282310f2e3294360890900ce1c5a0dbd10f223606dc00180370fd2328c6d791c5014a0a5410c86b9036e00dc88d8003194636bc8e280a5052a1fa409e945709c6443c1038c43065e4784574803a852b15b41e485108077000c01d42838162136417c8304849f076c2b88750845f42bc49440df862a28f449680df078d08a625d92a525ca175203cc00300f1060e0c1822900b2361a114cda5004a366c6ce8d4f005218742828d7083070ab46d341518a964bd20a3c571090504be02f812b906e4c02071c87303520aec34286371662038c09589a281c748bc071412b9416185448740c58aca4bca04bcb4902562bcc2f680c5133e025c48580f110060a9c0c983191672044455293a1216e2b249a7828b1ed104ae09780970ae503165a48097121603145a583150806101c8878af3034a4bb40958567051a0a5c5528ac9274229c2095c1b31216025c65681a525da08a434086830b762a94332870b225a04748b8843103962cb459e813b18f6048459a8c9303ee290a062d1a10ae5025e00380c50256267c4858151012e2bcc095899f028e29c204bc12b133e0314203913b012d0316095899f14e2242c0c180c515e6051e1178147169508be8d085b30852418a0a3c1a5052e48140a38b42818b060c538890b04064ce495f8da1040621bc0628dd4830704ac4cf85570bba2cb20a3d13b23422cf45a584310c1904ae538812b052a2bcc0a3812f080d051e538812b052a2bcc00d820310de03dc0a481470e3a242c8cc805f1ac5051e538812b05362d2c1479173159104ae53880f702921522062c05f003500e6152803881871a7c708403b863e37fa001c241209a000c543862c8007081c00d80032332015410380c30076072c3ed8b2f03c62bb42f681a5112900ee0a380c30006338c8cc81ff018a01548b8803b045e2c9c0f18aed147e04ac5928113034a0a8405182ea828f030c826800319c607fc10392770625030e0018ce30482060c1279491057203140618c4100760dc41bb8043082e113c300814706322dbc7d2424f8056000c15c8ce3072e10145438667005e35220c1c00306360a0ca4882b903060c9412782f506a2101c20191e10aae07140178a870d4d0c960018283209a081c54386a91659060e15c80030506338c015904d040e060c192834b16590c961ba91e125c90c6e6718314862730f43ed8ec685eb093c55883768507000c94a424fa52a0dc2117c003005e2a1c69085d72145088e0178076804b3d9470c8fe91faa3fac60c8da300b23efc18d8025220e1a5c31191051df90336066822e83f7469412740cda0d2081c1958d01019a14840178ed0819b081c83483871a020cd41008165040a31dc195833103f600bc06691af0ec2088c24c858706ca09ec31c41fb83f6081c8aa41fba0d208bc0fd8047080108be1179069049f2a1c1208336845f41a419a831483f745c44eb804700aa0cc419a832b10a231dc58a822f085248ec0fd80e922120aac1bb81e317e2372c233422fa2e20f64834830b066a0cac4288c77162a08bc91d81fa845f081c2ae91091d8a3ec47c182ab0a26286c86541fb8f660fe484981c5254a09220cec379003d011e834804700e3187c18a4047840e0e1c0ce830b0482007c2fb85350a3a07e4023807106320dd40f18e0701e60974a40885d03bb3af47008f6b0ba63db20c8ca3d259a)) (q (ReplayFast.packedGroup 6 0x2dc451c8b52823f081409491a11552079407881a300be044408f86330cca19c412681fd148904a61028b6b040a068c02f8aa9022204a40f286a3249618dc3738b7112ae2d92094c1a308720d245b8411383c602ae0958113015627d402f81a302522bec5818565239618cc36682e30771044e0948afb022602ac4fa805f03462c1458185650bca4dca094cb0102ea01e40f180ab15da27d4031812903ca04ac581835915f252ec16e8dd500de1e3a1acc4e703c6018c050839907fa18940cdc65503cd05d60f1812903ca02ac078819b0c8218dc0ba419b88660e6c09481e501e204ac1ac938b023a15c40cd8ba10b1e42bc3378b00886704ac1cd812903ca10cc1dcc4fb15f9066e0f2819b15760bc48bd439b82520794078835902560fec85683a901562c1421e83d50d9618f40bac36d13e904a6580817502560ee44fa81e31606468458285e503660d642b880ab0bee4e8c6d98aed09ce0e640948af901d21484a5d818b294a4b8423e4175825627d40f18b0323422c140d980ab16024e8c57684e702ea1c6c2bf4359953209c40f181110156068c1dc81270c6619c4095831507f601e458192531602072c28a412b83c602ac57f81ab07720d64576839d02562c0a1acc3b903c602ac57f81ab07360d6457c872f0c4e1ba49808b0287372fd41acc24316010b861708a6a82eb18ac31e83fd02ea385a170c2e114ca48bc03f807b11aa055c53742e194d20b84531801f06b20e6c533824314d50b8622a801e8517018c17040d3891e0f641db828b01a511a60c0818288cf0b340f244198bd61aaa208c0f50831084612182108507014414143ef803e082a16ec30f05b90ad624c82b4838307046ee41438616124202dc05b02850d161a2818a81c303841f743f5894a126a1dcc3b90155078609b81e0856b129415a432789ce4ee205bc201016d034e0698326876b28f48a083b487db28041ca43cd865646c21c5c9b30b2e12aa19ac7b307f10c368c0911b032d08768d2848c83f32e7c06740f38cee0a9a01dc257040a08044288c770486007c18a81bb03f200ec0cb86c1110e446c01b831f043a06543cc84c513020c6407880f31b2a365c6b784e5069900ee19882e9057200bc1fa8be1007507e6414846708d2232206fc2f704ae090c669833b03f20ba415c85350bf206ec10091d109c6128462f80de85ef095c0668e2884af13b418a832f066a065c3d68235865213bc27689290ae208d2121c189062a0c3429094bb18ee090c12b8323177646c4200838b18860d3c1a882db01ca0bdc5a286bb0092016485b4257a97631dc29082430716088c69742358b22116a037cab500dd036e262894880df14cc07184ed09de187c624819700de081411a82570652036c1f6406f80de1d3206dc0db08220f321f6d24d0f59095e185861f01d201d426e8401245e078c3cb8c0d090908d6071861f1892065c2768a2119cd038e10280e304e608d41388403080e0df408e84cf0ada095c2ef922c84af038c139823506fa14cc510820109e507664878a0b00be0c1a037ccd10a4601bc12b91f5257e0762071c61f18920fb40cb40038006038a140c00305010bfe00182fe8a2f000c2ff428780060a1a170c00305c1012e001804a85bf000c16f41038006040a098c0030261144e001865087a3000c1e8421580060852248c00309211206001848083a3000c0e8441b8006106a286c0030c2514060018a7e81c3000c07044eb80062ed2271c003206d137e001885e89b7000c46344d980064062262c0031c71128e00189bc892f000c417419580060652247c00319c9122e0018856890f000c7564485800616f2241c00319c111b6001856887df000c1f7446780062e52231c0031d2911560018b5488a3000c71044318006176220ac00314190606001818087e7000c42643e780062eaa1f2c0031a650f6e0018a8087b3000c4dc43c7800634021d9c00317010e8600187f2873f000c3d34199800606621cbc00329350b2600182c8872b000c67e4387800647a21bcc003113102de00180b68417000c10541bb800606ea1b9c00310090d66001883a8697000c40543438006209a196c00310a90c9e0018852864b000c3fb431b80062222189c00310110c260018858860f000c439430580061fea180c00310d50bd6001888c85d7000c43442d38006222a15dc003112d0a9e0018860854b000c4234295800621ea142c003108109ee00187f084f3000c43b426580061ffa131c0030fe908c600188068453000c419421980062282103c0031039080e00187ee83ff000c40f41dd8006204a0dbc003113906be001884a833f000c44f40d9800620e2063c00310f9030e00187f88173000c43140ab8006216a054c00310c9029e0018880814b000c44840a38006200204ec003112501ae001887880cf200c5ce93631385000e0018203031d00ee1bb830880574184625400380ce080c001830b0ae500167ac8f671dc60ecc6ff4003814e00ac002800328ae47140ff806b040e191c2368a7b123203d418c809d223603648bb898304f600ea04ec0a7000a01ac3ab864680d7001488d837100d600140518003035e027422a8395280243f2051c3770852001403384df076e09fa035c005005601ac033911b22690016002802b0146000c06340058056029c033800328ae471400283770152) (ReplayFast.packedGroup 6 0xc037801f048601642db82ab094501a61028068811f01bc06d4069831e023c0a9800500060dc427782430402011c0cb8983001201a40e4408f8622000a037c005245e023c0a9809d040a1ae40378003003e02841918254814300140018c7700de48bc050837f1a0602a4191840122120cd2054c205013a1ae2050c205013a1ae4002800318ee01bc16c874d0a7e0c8c917840107f205f416d851d0d4e44248ae409d90a2023c18a808f000a000c03782d905b648bc191840122e2493449484490b322a0c1de81d30039023e02c806f840a063c0018243019a065c037833b05ee02c2037c003000a03344f4400380de000c2b9406f800e062488d8079032e00141bb837100de000c669812a80df09ac037407180f20b7c01a406f80f208041864003840a000a032c18f0069000e03c85f70006429ca5282ad003e019404e806f01c6100c04784e880df027403c85f7000a000c85382ad245e52b484d806f02fe084485d836b00e24a4204ec5f7000a000c85394a518f614842cf84f50142045c25c85ae80cb17dc0028003214e31ec2908065013a13d408b80a105fa488a050c5f7000a000c8538c7b0a4213d4006942b01ca01e42c4823f06fa065a04ec065000a000c03c85f7214e5294156807f00de038c0478377042e24b2047c521039e170405087a480df52bc2e0806e80cb01e42fb80050006429c97082ad18f648bc03f821108060f0403294ad06d61304038ca2118c5018617a80b9013a0eac1e84003840a023c001807900c2007c2fb86b900e2173c265857108de098468f4071800a17dc84d817d295a110435c800300f2018497094a5003e01fc22d80710b36347c1078ba0811f100c0478061294a00142658571014209841c0949c811f0014030840300fe11e40018079003e116c0478071023a09c40828034814315c42ed82710869023e0308531294a00142fb845b00e20fe40bc837109ee1844a154071800a1704177931a8007018426e8005003e48bc03f8205000601c44868af526c62682038c5e500e223c418489850902017c9d6407183a219b2001cb4d15ee17b400140658612077418383011c760baa030c005003e48bc10281d100e20184140806503fe02841a540658732254419389ba80c301c4002922f040a074400f807f00ca0e64054806101e2023c5c68dcb1619023e07893630902023c58540a9873207bc47a83271185019603281ef04f6030c050c4e70cd9019607880a1043202a411480651b9502860789363090202e40ba808f89ce4e6a038c205000a48bc03f807106120c140ee9363060d01c6102800500f2344c00f922f00fe023c0c4803503b202ec21e8e0b088201c402f815a811f13440e88501130a22ac4d089990eba257c2f692e7123e02f43428681004e03b431b8665024e480c08782ae80e3120445f894d14161a74501406fa15a0f0c7fa40058312081403882430616007c0028c4302260a840378055008e033424e88b30212078c01b8909086217b4973819b16a20a543dc80a1029602f4087810d011d066e8bc81e2821301c403780550486011c00f841509ba044c06688b308624b9c0cd868480df310c03880050a2a06740da84ed00ea01bc08485f7125a28f4298856d08fe1092084c00500e2310c28a81b509ba067401a81e30396044c121801f082a0854218805f231617bc0848685054a1c5411a946304f106d60ce82430676332c14183f104fa037a0cec1b5068100160c48005048601c603c807082eb0d0c03280c28123102c56c4071830200d2002c189000a0d8c15c8005040233b428a40059886001403881970cb2334c19d8175033900169918004810f06ec0f440058482081403c830b019a021c0f282f1000a3b8c6ff8f6701220372038c0710402087425c8c4300d30ab41008197099e44dc545845b00d209640378246842f5294970830f04e609c4124821704a6116c2cd844108d236cc1784231a45e17dc8f78441059507be49383990461055675a81551d9906fe1dd866082eb17dc29a41538ae6095c1bd414d84be41da095c6f3080900de01b80879ef2380404384af081903ae2ed93b4810f3d647728505010642f438087070dfa18840f7929b0a7609d47968593063100de1208035830600dc6c980871b12365c0758319006a353447487010dfa36643c98d7d253635ba075c0eb1b2a0b746cc40eb830600dc6c981531b2e12bc6a68027069a35ba01bc183010e36246cc82dd1b2a353401b8d96810f365c16a8d4d1b1200a46b785051b320b746ca861d1b1d00de1208c4306d6363404292310e021c1c37e86210a760c6409b8d7d010e35ba018c4bf006e37fc01882e51eb900c62578031030600840a68f5e80b73d640c1831d058a3d9c6ff86fb0d2e188c7718005037e107c075805a825308140958128828f18fc19d412b93ba24e2094c12b0fb624e4133812903c6031c0d1812b028e047406b82d503c6017c2ce829f049a05d214fc45d261606c4090850703ee01144c1424d886e2daa0bac0451b85051e24183e505e637245b886f309ca13845b587bd086e49b47778fb10ac201b2095c0c703c6017c0948267127204ac24183e505e637243798faf1f6a1684012412b808a3712094c0c716e6078c02f8129025601e424184f9053d04ae2fa826717de0bcc3bd823d028d04a60f1805f16d6))) (q (q (ReplayFast.packedGroup 6 0x6448d881608323078c02a80e9221200b448f85b311b5058618c819101e20f3c23f81e502e63a440b084f11f16085c7bf41ad8bf61b6c625802d0359076e01f81db221200b42d982ab00dd076e0b18253079a0cac01f803103c60c641118b3f071e124a0dbc1e3059212d20b1c03f02c60fbc198830b019e04cc01484b105ae1a3c37e81f11f324304775416382c606dc9058618836f2fbc01681b6839b17d45f7910f0ef506de18c81f503c9058e19880cf096204cc014832b06160b5c34b8623221e058c016845d26160bb20b1c3c7057204cc0db81490362058c95484090fae1e8481541b783c60ba43ca81e501e23a62090c30f0915032620792c51a76129461340af80be06da047c44d08cd022e0f88030811301a404e80a11006023a02dc1e308ca029a027c0f5014100ee53b83dd14f10016027805b0b52169c002803b055a0dac045833309fe0222045c00706a208547ca857d0191013e2d485a70076016c156854f0aa20dac045833b068213fc6b283330a12142c1a28bd3000e013a045c03b00b6022c122800706660d4427e830b000a114c1b583c71562024c09980cf005212c442e8c1d20124b02049c2d30631022e2d485a7000a00ec156836b088e127c04984ff066e100429482b906d1016e156805b007648f422385a9097a07341c28e8706d1016e940803b06d61aa419d8096807716a402d82ad007648f41b28c43039a4a041618d5d01131aa404b405b8a9e154402d840f000a16741228c430476022412e8253047a0d6c14483030666135419d802f015d022662180cf026608ec0448e9d079e40e2044cc43019e00a425982ad183a141497780830e4a1c0418586fd00f241446bf827728c9016e002805b08ae001c0b2405ba47a12f462e836706c200142d484570ab212b43e8852d05da00c2002c443089a001491e83670077002c93f4005889a110c2d385a90aa2153c002833309fe1ea2002c5a90a16142424f854f0076443c2268443234200c41568c43000a08ec12281c300b60044044808b04260d7c0ed814d04b6048423f833705060b8a02dcc4306c646c46638051049e4b1454382f103c62ec402d90948077113422185a90075000e001828a81a7000c06942e3800612da16fc00307d9045600181148073000c01c40678006019a04bc003012d0b7600182fe85a7000c28b42c380060b0a165c00326ad032e00180ca8037000c00d42c780060eba162c0030a0503ce00180f28577000c22f42af800614f2153c0030a250a960018b908543000c263429f8006277214ac003141d0a16001841a8507000c28640e180060382140c003074509f600184ea84f7000c6854279800625fa13ac003091d09c60018ba684d7000c2e5426180063c5a12fc003090d0976001848284b3000c236425780061f6a12ac00307cd094e00183e4849b000c1ed424380060f6211fc00308d508d60018a128463000c1d9422980061b3a10fc00328fd0876001940e8433000c99742178006311210ac003072908460018386841f000c27c420b80060dca103c00312d508160018a528403000c19641ff80062b9a0f7c00311a507a6001892483bb000c52341d980060c6a0ebc0031281074e001893a839f000c52441bb80060b4a0dbc003057506d600182a6835f000c142419f8006081a0cec0031321066e00188de832f000c542419580062c7a0c4c0031519061e0018b1a82f3000c497416b8006239a0adc0031169054e0018b168297000c5274145800606da098c003035d04b6001819e81b3000c06c40c78006031a095c0031525045e0018a4c8213000c4ba4105800624d2076c003146d038e0018ba481bf000c5d440db800623f2066c003162102f600189d48173000c4e940b780062912058c00316e102a60018a7a814b000c5ae40a18006250a04ec0031641023e0018b9c80df000c5b9406d80062942034c0031759014e00180a4808f000c5b2403b897a001c611816b00161512018c0030415008e25e911f0aa6001625e8005047645ca00fc0cf1a5e2e7a002d11f0ab1000e0c480690006007c1bf80050be2473c665875b2235001600f8069000a17c41bf875b00aa1c3401b82d506ee111c653800b24fe0dba00fc205000a000c034885100de007c185802308e217dc68985350a3e14740c7804719960b5416c84ab0a6e00c401b80530076008405d818502fa04c41d3838b23de08c435f86b706d6188c381825d29024ae49198ef080a701a47078e0d1c0637bc25782c7098601b201dc005000601a401185f70a6a147c28e818f1a26011c66582d909562144037801f017604c48fa8cab043e023c18f4031831e01a400180231a26011c0508cca804701bc0dd80050006008c1bb837108b2105c034803105660cec000834106ae090c2008bbd016e0482018c02300de000c1bd80df0075008e037802308b24c8c0298069004a01640188f6680a7008c214800300de007c121897d07e60edc54f4023800a000c100809d05b231942a992a518be0b540378059048244242b581d700a6051401b83190b6e382c7d88eef1e663d8c01192d080a7001400182db00d221442118a61030a061c02980a186460c5204ec003000a0b6c034885100de0274050941f0cd204b2050c09d00de06ec001800505b601a463b806f048609c469a819528ba18c40fb8bc8813b) (ReplayFast.packedGroup 6 0x23c050404f84ca15942bc87190dd61b440f1876d07be023c0b6926d062500ae05f85eb00e200ac0d58081231a41e421581048057007c132802b2926030a015c01f04ca01c405f8471080200ac07485eb045a492438c86d10eda028c0548557009e02ca038c6e70e2a007c6238178803f01c40ad8099003d02fe038815a803f01c400f815a809f11240f1401f817e00ac1168557003e082c04086e70196039436483a9018a0f4c21b804e818b11c412c80e9084e078c2249042817f11c41168557018a02fc06840cb841608b42ab802b01d2032a068c20b003e08b42ab802b01d20394065c1bf0f06013a062c40705ba410205fc2a903c5007e1168557005603a40388471003e05ac07c87190dd60204189820302ee4cdc19287cd09bd02060d593910141007e92690ad080e010417983230652096400f402b8102028401580bf09b611dc377868b190a036a015c22d0102155c0f6807b08e20314015840104ca078c45180a3264e4d92015c081018a0c4c05f822d0aae07b403d85eb0196098c0bb856701f24cdc192871102da19c4125820d04de00aa065c22d00f606c43e88471023a032c2398cfb0dce0c9436485e107aa0ea4856924d03fa101c179804a819704742b892bf08e2096416e944305e651240f18fa10eee07ac1b892f502a20fd2062c0bf08e206ac23b86e70d921c541ea80f9075205ac062825905ba50fc06540c5817e06ac23b86e70e2a03e40b580810d920f541d4822d0aae07b43e8807b08e2410c06581fd0189032e0d580bf083205e2062d0ad0ae2047492684070bbe512402540bf810210dc050408180e2020421581e302b6023e05f80a9011d02fe238825922020412054c6a30209023e03980da810301c42f5822d010211cc37386e90d92189c1eb82d50152031416a859d08e2080c03d8e971d323a742038005011e3a34457844b017d02a60f6904300f6114c0f140818bd602a4525808105aa07b403d80c595b6078a054c463013317740f1408188e20b7412c85eb14960b54047809901023a9204cc121062901c62f58471045a052407b81a1087201ec0f68a4b0aae0b54038825905ba0204752808f8802010403a8d2c810300141b881e280e308b42ab80f7029201ec0ab8e971d323a742038041000a0c2c6af81591d19010e03882e101021b6c00780a9089e010a038c08100e2081c007812b26c6066a038c209011e020403881af035202a456583fb018a065a047c081001e04ac05482b1010238c4163408791624bca038c071056209ca040c081040a066c0888209031217ac33f91870256021c1034081841206bc0c4819b0102081c15293df0dce18dc1b6801a810306241048081049a097c0d781ab010e04ac21b939124da412c20c86e70abe13740cb86c905e651ac08e83f900820ea469782d507a5021e2ee80a88103062410481af03360e3400d404380f6010a03fc34f146a16ac2239315027e0a749664077805e00d2035c0450069010e1528157025500ee273801a801f01fc2f9803b213605ec00791a1183e10a487d80430762191a01dc00f0076468403d81e5059a06e4151405580d62d64a4b8b668077021c2f98489001e4684047808100aa0fec8d081e5072e003c2f98489011e078c0c2810b088610a402280750c52026488781230c6618d436686c707ae0b5419d82e700760a3c065913f00ee0f8456640cb831a089204cc07b030a010c136831904a244fa043c5f30912110c21491a103ca003c0f1808f00f601541fd808702260d1c53c8209221a29da043c00f010e185c2f984892342110c8878023247a09bc0fe8605097a03446144087801e46842f98489011e02068d0843e80ef08241478ad280ab003c8d0807b0be61224047805500ea07b202ac00f234201ec2f98489011e011404b82270ec901160178078808701540f1400f808601142d3807f234207942f9839700ee02c408992ed0abe062c007803080ef078c47080c7023e006a02ac05503c9011603f804323420794214897903c6011402ac11305e2190c0584045800e443a021c07f23421b6c90485b303c6079417880f1048a025201cc145041606ec40181b4805f00bc1208041055a0202017c02f00ee010c1e382b9150e011402a80410132040c1208119038a091c19b80cb046e00e411f8229010e0ddc1498587050a08ac153902e823301040fd40998082001c0fd4055826e09040178041008a2a1c01682e9059201dc839906b000e046435c8c4b081206c42e383f709e2238a020c331065605840b1837106ee00b40178045010e00c40c8816306620cac0b0802f008a021c153803100ee01041bb802d06e20ae44998055093212940e48099035a1f340d885531a4a15bc12341ad866205841b88377065600bc022808700620ae4499805501320d540b182a708b102662fa80050b5901560b082b90662058c195802f008a021c1538377005a0dc42c3831905a6033c25880550265021e03b8041057246c40fe82d10b0e316c1ba808680ab0c2c19880cf00520b5c349802d00aa06b404c83c71561026606783cf0052132460e8099207106b606780291fb2070404c8f208323443c0c8839302fe49cc16091348323443c2e48c4b226a0014a18416385663064119416182c60cac198803f03b60fec0b081b70151058602a803703c60f1c0d680310226)) (q (ReplayFast.packedGroup 6 0x224063802b025a10b421d80531146067a015c0c70bba00ac0cf4089805a104a001c12904ce24e403581cb0006324c04b808780ea0762042c01b00be15ec38d865b03cd0206214847104aa01bc14e839e80fb099c117893880f707f40194075a2e20bcc1c48928805710a4217802a806700cc00d406d862a005c18c4063808a30ba019c14b0066018c06c81ef022e00ec0d585eb197601dc0ee80b700ea137403682b9008201ec9bc81ce80f70bcc19b82b50cd60b6c075407580c6045c2f580770062026c0768267276e010a036c1ef022e036403681cf056e1cfa036c2f300d3016419d40638062003c03180d903de068c9bc81cf074a00ea031c5e500d9012e22384a68067036402f81ee805b06ac0d3820a805312a4188820e8033006411a8017000e005c11c803b00c2006402a802d002e00a40189109188600cca18804b03ee02d412994668097310c016828506763e7483b403388ba1d8c2ef8bbd06f500a601d8061003201540169109039a1174985815f06f642dc0318078803304dc88480330052012c034801914421fb401d806100aa00b421480e9080242dc03a81fd03aa01e601a8ecb03be3eda03ac06503a20abc01a83b7014e0de40438286803300ec01980690202035409b8a210fda507c00b81c5221200a4025806100aa00b4214850f08020d74a2482f9029a0064360946701a60c7a014c03b009601840348055002e34d403a8033221204dc0e2941f00520c8c1b5835d17661a9a014cd35283e0c2c03c82f305f20fa41b889330462153409980cf095600a427e835508b216743928f9880f300b419d40758076012c030840080d3005c003801701f603f40348031015a177c085844f00ca114c016842901d2006c01a83b7050e17a40c981d280d3113c0af801701fa03ec01d804b21c217247f8802d00aa44240338401026e42dc0af815d03fa144400d8055005a519a033c211046200d47db8ef51f723844272874480c707f42884055802e001c14f803b00c208fc09b8017038a0a04019803b06520ab462484dd061610a40748229043e10042ed835d01f61f7c768805507f21a9c085807d00c6096410880e11916405c24b8eca80c7052432f405599f2094c7cd404b800e005a01dc023012d005e011809700aa00ec00b807b088a113c21482e701d20fec0f180a507ba011a01dc01700aa01ec01d85df07d6100201dc407002e01ec3e8842900aa010ca0c804b03fa01940f0910904e60edc01d401780f64afc02a8067002e0ffc1f18063020e155c1078143012d019e1858063002e0ddc0a480550fa2019c17983e304a61074067813309622214042902b0796409a033c401002f019c00b86db0061019e03d806306ee078c36d811301d206cc24485e30302247a031c88700a9018600b82a680ab01148bb911b2212015418b809680b700d4155805a80ab01148bb88ce8077059453a8f68806f091402140238072008c1858079000e00d2011c30b00f2008c007820f0072015401d803680ab00e4011800f00d20c2c03c818300860a6c148805504f607fc718825680ab0c2c0078079041e00de2ab8dda8047008c01d830b006e00e6001801a806f083c03c8dd280570664885402382e2008c018808101be052c0a2809f00c606ac06086270dd20a8423a85f5085216c42c680e3085e02c42ee80b88047020406f81fd00e6019200bc017004607f4015800f07f6010401c81d100ca0abc974803680730cec17380650072078c11080a4805705140b88023001e07f403282af07f600ac01c81a916be078c02f8cc08073113c1bb402b801e07f403280b9007201a2011c1fd002e0fec020800f0646310c16c802b004500e69b181d6806f019c0508b1902f1008e16a8059006e04cc06b8f9b1a06154c01185371292060c7eb80251f9e3f141d68ef8806f00dc00d80390176017c1308dfe80570fec0fe8c43001e113c7c7805922120aac044401783fa019419491b1045208fc197807509ba0fec0078061002e078c04781a5036601bc01580a9085202ac0e180430cf20152055c1fd22ea0a7c10f813504f902a60c783b4802f003c1b083650016004400b86ff0152298404785c522f902a60078445011d018603283fb0082003c1b8837706ea110422780c903a234d40fc84e90cda0182047c1e300ca0abc0f28495011e4d8c48f805f143d029e03283f30f322b0c4a4409d93da23b402f84508123001c021406580ca06540c38091003606d40d5812f01b50246048819d00ca065410e8187036a006c06d805f22f102460328113032a09d40488065030e06d40d585dd013a4e44373871516320334a218030812301940798065036a061c04b81950122036a032c065014e006c054830900be23c2054c01b00c605d2032c0a700f20192053c1b50036036c02f82c50152003c10c809d02a6160c08980a707f61ae456590ad033a0ea407886c48153044c22081b50036036c02f80770566003c04e80a707f62b2c6e8843d0339029e0da8195058a006c0da80db013a033402f8ff68147153c10d409985e63ff415a8abf0a520cec16c82db09561a9c1df801c811f02ac0f29363014d01c62aa80708103037c1ce814480ff41dc19d82de80e30924021404f888e29f403f402b82e61114210401f803e05e400f80bf00560ea402781ab0aca1064936842b03c6) (q (ReplayFast.packedGroup 6 0xbc00082ad0002000c0148115099a001419c80550b660ddc02d40058006000414f8071005203fa001c045031e00041878029057e08fc55a809109722ab408a82bb053e002c00684cd0d6600fc00189330a8e0a4c9398005000e00ec0f6400780360c3c014805f1b9d001610584e903f1000e1a981e2800301140008003002e010a001c003000a06c40008025001e443c03d8c4b0b8e001c00c8011080241cc7de840920d60bec08d83f90c92297a003c003001e000400d807b006e013403c400580020ba40008bdf000200dc007801b00f2003c0008021004e288469a864f0082001a000c045001e000c0008bef000a31b4002800f00060004887807b00e2002457880310faa0bb419e813b19bd00160008003036245740078c4b0b8e01ec5f7910f004e36dc002802d19de49cc62f837b14be046a002c0030002009c6db9273001e443c002811b06f500160078003000200f4176813b1896171c887807b15e2039419f833508010006002800f000601ec0248319009e00044b14009801e1f54038804b12590016017800f0006443c004802b004e0054016801304d6100401182c1178e05ec0be817f2216046c002808d003a34bc073402380364a9403b831918260f3c5d881df1d810056004800f007a1f4c4968013801e000c004910f0026006c621840128ce02640494013801e0c52004c00300f62bc419d800300f6006c007910f05aa002400a8af10d85002602384bb05aa000c00d807b001e443c01980070012004c34c8ff10045011e001807b15e20cec001800f00f600f400d910f05aa011c0288015880200540114051800601ec026caf1067d011e578800714be1f9c02684d707f21cfa010c07b0007007c0238165061601dc0018053002e05a42148061003e006c032808b0faa0edc0108297050d011e001801f008e0142029c04500871f541a040038006010a008c04303e2004200ac0150085005e116801680a308b4036400183e20002027c22d04fd012e11683c4809307c41534047845a0a92020c3c9008500fe1168c3a807b091c021403b845a0e82019c1f109a500c60f8822d230100b611d80428057071402140278386010a012c0fd0085001e0f881d48007011400f802d00c200c40f88065061600d401281c5000e059400180210676009c01583b7085205a41228aeb00cd00ae00d8287051a0272013c1c3027204f491d90770ba209f2001c01f02ca00c40328061006a009416a8323005646c439f80670f66000a003c01f006200b40328061006a00940e181c5004e001c00c824505560ddc2d9806e800f0c2c0f880350042001c6638092800f0cec00d807f00a215d426282f10146001c0494027803e018400d803105aa0c8c01591b1004d009600d8073015e074a010cdff004237fc77180251ece3d6486084af259500b600f83148057007c01880192362442415585b304aa035c4ff402785aa008e04980d6803f008c04b800f808a1a84048822d031e007c25e855704d207f41378dbd001e32a4200401f8122007c11686a1002e006c01380590e5605ba013c6a5037e060c0ef8ed2803f024436a8059028d004601881b1221e00642008167027601f2003cd650721000e97292a520450006019802d08e2006c2f5800108f61b9c37186ef0e2a1994345803b0006462c0328007003e010c00881e9002a03e40b54015803604a413380748023324c64781cb127205aa003c179005a4b22001c02d000217ac23d86e90c4e00cc00d82cf00064b240dd4003803600044b78033005a17ac23d86e90c4e0b3c098876b00ca1b8c35886650dce1b242388007000649341d48010800700cc001801a8023010c07a841107aa00ac096400785ce0c841c1809705e60762000c007000211c416e803d062a001e00081e308e2096416e85eb0066006c020800700221004575807509ba20b40b54011800e11c400082dd008200c40f1847104b20b740168aeb003e1374021904b04ce02840b585dd0096159c16584d8800f11c400082dd0082078c12c802908020264024805900e9000600d805309ce0004035804500ba077c00880070061004604b84dd067642bc6528ec901ba3aca003c4710036014c2738097004e000418a806b03be17ac0168c430802001c8c6801500560202003c0330dce1b8c339866524aa324c04381308003006c02984e7012e137401e803f000242bc03440018036014c26e84e7012e009c01e803f006201a401f82bd09ce025c26e84710646001c1378043002e004402b804f0932071c3a480470b46000462d825280af13740c1806303be0552027c471009e067c3e68201052204b42ee8aeb04a5013e5c9828f025a08048b98dbd16f5011e6db80468023002c008915d008f067c5c980ef025a02540a0828f0401009e00d805309ce025c02f806b004e00f602280590529009e01980530036139c04b805f00d600c40428461013e13942f5802d007e060c0238477024a1b9c37186e90c6e199431381270dc207cc14c810d021e06f40418027029e1d041a680590079011e214804f008e518402b8cd4810b146400d805f00d611842f58047024a03d404840478852013c02b81e5087610bc037804724262b7202bc429081210ac023404f809e17744518270809f10a4165843908e2090c08482670086013c8df80bd00ae09e2029c031010a) (ReplayFast.packedGroup 0 0x18001008a00d401c809680070004107801e8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30151 : (runProg 6 (evenMask 217) (s30151,get4 s30151 0) p30151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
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
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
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
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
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
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h38 h42 h44 h56 h58 h76 h82 h84 h86 h88 h94 h104 h106 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s30151 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4746 u76 76),(R (R Z7753 u58 58) u104 104),(R u1 Z3 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5268 u38 38) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R Z6082 u44 44) u70 70),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3318,(R (R Z6972 u28 28) u70 70),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z199 1),(R Z4875 u38 38),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5563 u56 56),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2499,(R Z6431 u44 44),Z2499,Z2499⟩,⟨Z3614,(R Z7135 u118 118),Z3614,Z3614⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5011 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1812,(R (R Z5722 u38 38) u56 56),Z1812,Z1812⟩,⟨(R u49 Z2705 49),(R Z6628 u58 58),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3810,(R Z7445 u85 85),Z3810,Z3810⟩⟩,⟨⟨(R u79 Z745 79),(R Z5136 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2001,(R Z5830 u124 124),Z2001,Z2001⟩,⟨Z3124,(R Z6811 u104 104),Z3124,Z3124⟩,⟨(R Z4416 u124 124),(R (R Z7655 u28 28) u44 44),(R Z4416 u124 124),(R Z4416 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4767,(R Z7793 u58 58),(R u1 Z36 1)⟩,⟨Z1274,(R Z5303 u84 84),Z1274,Z1274⟩,⟨Z2343,Z6136,Z2343,Z2343⟩,⟨Z3378,(R (R Z6996 u44 44) u70 70),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z309 15),(R Z4903 u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5608 u38 38),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2531 113),(R (R Z6506 u94 94) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3649,(R Z7158 u44 44),Z3649,Z3649⟩⟩,⟨⟨(R Z587 u44 44),(R Z5031 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1843 u44 44),(R Z5751 u56 56),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u127 Z2840 127),Z6663,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3873,(R (R (R Z7473 u58 58) u85 85) u104 104),Z3873,Z3873⟩⟩,⟨⟨(R u15 Z762 15),(R Z5155 u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2052 u38 38),(R Z5864 u124 124),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3197,(R Z6835 u94 94),Z3197,Z3197⟩,⟨Z4512,(R Z7675 u28 28),Z4512,Z4512⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4823 u56 56),(R (R (R Z7826 u44 44) u58 58) u104 104),(R u65 Z115 65)⟩,⟨(R u82 Z1329 82),Z5465,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2376,Z6256,Z2376,Z2376⟩,⟨Z3454,(R (R Z7032 u70 70) u118 118),Z3454,Z3454⟩⟩,⟨⟨(R Z378 u24 24),(R (R (R Z4928 u38 38) u76 76) u84 84),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1655 u94 94),(R Z5660 u56 56),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2594,(R Z6543 u104 104),Z2594,Z2594⟩,⟨Z3701,(R Z7337 u28 28),Z3701,Z3701⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5054 u56 56) u76 76) u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1870 u104 104),Z5782,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2947 113),(R Z6702 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨(R Z4076 u76 76),(R Z7595 u118 118),(R Z4076 u76 76),(R Z4076 u76 76)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5179,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2130 u106 106),Z5960,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3242 63),(R (R Z6864 u44 44) u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩,⟨(R (R Z4616 u38 38) u124 124),(R (R Z7695 u94 94) u118 118),(R (R Z4616 u38 38) u124 124),(R (R Z4616 u38 38) u124 124)⟩⟩⟩,⟨⟨⟨Z159,(R Z4856 u56 56),Z159,Z159⟩,⟨Z1390,Z5531,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6330 u44 44) u85 85),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3522,(R Z7109 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4977 u76 76) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1761,(R Z5702 u56 56),Z1761,Z1761⟩,⟨Z2656,Z6580,Z2656,Z2656⟩,⟨Z3756,(R (R Z7422 u58 58) u85 85),Z3756,Z3756⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z5103,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1918,(R Z5806 u38 38),Z1918,Z1918⟩,⟨(R u63 Z3019 63),Z6742,(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨(R Z4156 u38 38),(R (R (R Z7638 u28 28) u44 44) u94 94),(R Z4156 u38 38),(R Z4156 u38 38)⟩⟩,⟨⟨(R (R (R Z991 u18 18) u24 24) u28 28),(R (R Z5232 u56 56) u84 84),(R (R (R Z991 u18 18) u24 24) u28 28),(R (R (R Z991 u18 18) u24 24) u28 28)⟩,⟨(R Z2214 u44 44),Z6016,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3263 127),(R (R Z6890 u70 70) u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩,⟨(R Z4701 u124 124),(R (R (R Z7725 u44 44) u94 94) u118 118),(R Z4701 u124 124),(R Z4701 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4750 u76 76),(R Z7760 u44 44),(R u65 Z19 65)⟩,⟨(R u88 Z1228 88),(R (R Z5275 u84 84) u124 124),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2300,(R (R Z6098 u58 58) u70 70),Z2300,Z2300⟩,⟨Z3322,(R (R (R Z6977 u28 28) u44 44) u70 70),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z233 65),(R Z4880 u56 56),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1501,Z5577,Z1501,Z1501⟩,⟨(R Z2504 u104 104),(R Z6448 u58 58),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3618,(R Z7143 u118 118),Z3618,Z3618⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5017 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1817,(R Z5729 u56 56),Z1817,Z1817⟩,⟨(R u113 Z2738 113),(R (R Z6636 u44 44) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3817,(R (R Z7451 u85 85) u118 118),Z3817,Z3817⟩⟩,⟨⟨(R u79 Z749 79),Z5140,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2019,(R (R Z5835 u56 56) u124 124),Z2019,Z2019⟩,⟨(R u127 Z3151 127),(R Z6819 u28 28),(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨Z4440,(R (R Z7659 u28 28) u58 58),Z4440,Z4440⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4774 u84 84),(R (R Z7798 u44 44) u104 104),(R u1 Z42 1)⟩,⟨(R Z1286 u81 81),(R (R Z5308 u84 84) u124 124),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2348,Z6148,Z2348,Z2348⟩,⟨Z3397,(R (R Z7011 u44 44) u70 70),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z334 79),(R Z4910 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5622 u38 38) u56 56),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2537 113),(R (R Z6514 u44 44) u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3665,(R (R Z7166 u44 44) u58 58),Z3665,Z3665⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z5035 u76 76),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1852,(R Z5756 u38 38),Z1852,Z1852⟩,⟨(R u127 Z2849 127),(R Z6676 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3880,(R (R Z7487 u58 58) u85 85),Z3880,Z3880⟩⟩,⟨⟨(R u15 Z766 15),(R Z5160 u38 38),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2083,(R (R Z5869 u56 56) u124 124),Z2083,Z2083⟩,⟨Z3215,Z6839,Z3215,Z3215⟩,⟨(R Z4556 u38 38),(R (R Z7679 u28 28) u44 44),(R Z4556 u38 38),(R Z4556 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4834,(R (R (R Z7832 u58 58) u104 104) u118 118),(R u65 Z126 65)⟩,⟨Z1341,(R Z5496 u56 56),Z1341,Z1341⟩,⟨Z2383,(R Z6290 u58 58),Z2383,Z2383⟩,⟨Z3463,(R Z7067 u58 58),Z3463,Z3463⟩⟩,⟨⟨Z406,(R (R Z4933 u76 76) u84 84),Z406,Z406⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5669 u56 56),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2621 113),(R Z6552 u44 44),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3710,(R (R Z7341 u28 28) u118 118),Z3710,Z3710⟩⟩,⟨⟨Z671,(R Z5061 u84 84),Z671,Z671⟩,⟨(R Z1894 u38 38),(R (R Z5786 u56 56) u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2956 113),(R (R Z6711 u58 58) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨(R Z4100 u76 76),(R (R Z7613 u44 44) u104 104),(R Z4100 u76 76),(R Z4100 u76 76)⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z5184 u56 56),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z2135,Z5992,Z2135,Z2135⟩,⟨(R u127 Z3250 127),(R (R Z6868 u58 58) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩,⟨Z4636,(R (R Z7704 u58 58) u94 94),Z4636,Z4636⟩⟩⟩,⟨⟨⟨Z164,Z4862,Z164,Z164⟩,⟨(R (R Z1441 u76 76) u84 84),Z5538,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6338 u85 85),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3553,(R Z7115 u28 28),Z3553,Z3553⟩⟩,⟨⟨Z459,(R Z4991 u76 76),Z459,Z459⟩,⟨Z1770,(R Z5706 u56 56),Z1770,Z1770⟩,⟨(R Z2668 u56 56),(R Z6596 u118 118),(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3761,(R (R Z7426 u28 28) u85 85),Z3761,Z3761⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z5111,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1923,(R Z5810 u38 38),Z1923,Z1923⟩,⟨(R u127 Z3056 127),(R Z6746 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z4176,(R (R (R Z7642 u28 28) u58 58) u94 94),Z4176,Z4176⟩⟩,⟨⟨Z1037,(R Z5247 u84 84),Z1037,Z1037⟩,⟨Z2223,(R Z6023 u118 118),Z2223,Z2223⟩,⟨(R u63 Z3268 63),(R (R Z6900 u58 58) u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩,⟨Z4720,(R (R Z7730 u94 94) u118 118),Z4720,Z4720⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4757,(R Z7766 u118 118),(R u65 Z24 65)⟩,⟨Z1256,(R (R Z5281 u38 38) u84 84),Z1256,Z1256⟩,⟨Z2327,(R Z6112 u85 85),Z2327,Z2327⟩,⟨Z3326,(R (R (R Z6981 u28 28) u58 58) u70 70),Z3326,Z3326⟩⟩,⟨⟨Z258,(R Z4895 u56 56),Z258,Z258⟩,⟨Z1507,(R (R Z5584 u56 56) u124 124),Z1507,Z1507⟩,⟨(R u49 Z2514 49),(R (R Z6474 u28 28) u44 44),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3633,(R Z7147 u44 44),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5021 u38 38) u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1822,(R Z5740 u56 56),Z1822,Z1822⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R Z6647 u104 104) u118 118),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3858,(R Z7465 u85 85),Z3858,Z3858⟩⟩,⟨⟨(R u79 Z753 79),(R Z5145 u56 56),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2027 u104 104),(R Z5854 u56 56),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3162 127),(R (R Z6824 u28 28) u44 44),(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨Z4468,(R (R Z7666 u28 28) u58 58),Z4468,Z4468⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4781 u56 56) u84 84),(R Z7807 u58 58),(R u65 Z65 65)⟩,⟨(R (R (R Z1310 u18 18) u28 28) u58 58),(R (R Z5312 u84 84) u124 124),(R (R (R Z1310 u18 18) u28 28) u58 58),(R (R (R Z1310 u18 18) u28 28) u58 58)⟩,⟨(R u42 Z2354 42),Z6156,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3420,(R (R Z7018 u70 70) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z343 79),(R Z4916 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1606,Z5643,Z1606,Z1606⟩,⟨(R u49 Z2544 49),(R Z6522 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3680,(R (R Z7172 u58 58) u118 118),Z3680,Z3680⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z5045 u76 76) u124 124),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1859,(R Z5760 u38 38),Z1859,Z1859⟩,⟨(R u88 Z2892 88),(R (R Z6684 u44 44) u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3886,(R (R Z7573 u28 28) u44 44),Z3886,Z3886⟩⟩,⟨⟨(R u79 Z787 79),(R Z5164 u38 38),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u42 Z2093 42),(R Z5895 u85 85),(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R (R Z3227 u94 94) u118 118),Z6844,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩,⟨(R Z4584 u124 124),(R (R Z7683 u28 28) u118 118),(R Z4584 u124 124),(R Z4584 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4844,(R Z7839 u58 58),(R u65 Z130 65)⟩,⟨Z1370,(R Z5507 u56 56),Z1370,Z1370⟩,⟨Z2390,(R (R Z6302 u28 28) u85 85),Z2390,Z2390⟩,⟨Z3505,(R (R Z7075 u85 85) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4957 u38 38) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5677 u38 38) u56 56),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6563 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3722,(R (R Z7351 u94 94) u118 118),Z3722,Z3722⟩⟩,⟨⟨Z689,(R Z5065 u84 84),Z689,Z689⟩,⟨Z1900,(R Z5792 u38 38),Z1900,Z1900⟩,⟨Z3009,(R (R Z6724 u70 70) u104 104),Z3009,Z3009⟩,⟨(R Z4124 u84 84),(R (R Z7626 u44 44) u58 58),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩,⟨⟨Z941,Z5189,Z941,Z941⟩,⟨(R u42 Z2154 42),Z5999,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3254 127),(R Z6874 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩,⟨Z4676,(R (R (R Z7713 u44 44) u94 94) u104 104),Z4676,Z4676⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4866 u124 124),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5548 u56 56),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2454,(R Z6408 u94 94),Z2454,Z2454⟩,⟨Z3572,(R (R Z7121 u94 94) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u42 Z472 42),(R Z5002 u76 76),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1789,Z5712,Z1789,Z1789⟩,⟨(R Z2694 u124 124),(R Z6604 u104 104),(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3765,(R (R Z7431 u28 28) u85 85),Z3765,Z3765⟩⟩,⟨⟨(R u15 Z731 15),Z5117,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z5814 u38 38) u56 56) u124 124),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z3063 127),(R (R Z6782 u85 85) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R (R Z4241 u56 56) u84 84),(R Z7646 u28 28),(R (R Z4241 u56 56) u84 84),(R (R Z4241 u56 56) u84 84)⟩⟩,⟨⟨Z1129,(R Z5257 u84 84),Z1129,Z1129⟩,⟨Z2236,(R Z6028 u58 58),Z2236,Z2236⟩,⟨(R u127 Z3292 127),(R (R Z6938 u70 70) u85 85),(R u127 Z3292 127),(R u127 Z3292 127)⟩,⟨(R (R Z4734 u76 76) u84 84),(R Z7736 u44 44),(R (R Z4734 u76 76) u84 84),(R (R Z4734 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4763,(R (R Z7777 u44 44) u104 104),(R u65 Z30 65)⟩,⟨Z1264,(R Z5287 u84 84),Z1264,Z1264⟩,⟨Z2338,(R Z6128 u94 94),Z2338,Z2338⟩,⟨Z3357,(R (R Z6989 u70 70) u94 94),Z3357,Z3357⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4899 u124 124),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1516,(R Z5599 u38 38),Z1516,Z1516⟩,⟨(R u113 Z2526 113),(R (R Z6492 u28 28) u58 58),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3642,(R Z7154 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5026 u38 38) u56 56) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1830,(R Z5745 u124 124),Z1830,Z1830⟩,⟨Z2806,(R (R Z6652 u58 58) u104 104),Z2806,Z2806⟩,⟨Z3863,(R (R (R Z7469 u44 44) u85 85) u104 104),Z3863,Z3863⟩⟩,⟨⟨Z758,Z5149,Z758,Z758⟩,⟨Z2037,(R Z5858 u124 124),Z2037,Z2037⟩,⟨(R u127 Z3166 127),(R (R Z6828 u28 28) u58 58),(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨Z4492,(R (R (R Z7671 u28 28) u104 104) u118 118),Z4492,Z4492⟩⟩⟩,⟨⟨⟨Z88,(R Z4810 u56 56),(R (R Z7821 u104 104) u118 118),Z88⟩,⟨(R u82 Z1322 82),Z5460,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u42 Z2361 42),(R Z6164 u118 118),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3436,(R (R Z7022 u44 44) u70 70),Z3436,Z3436⟩⟩,⟨⟨Z353,(R Z4920 u76 76),Z353,Z353⟩,⟨(R Z1630 u24 24),Z5653,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6535,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3691,(R (R Z7300 u85 85) u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u79 Z647 79),(R Z5050 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1866 u104 104),(R Z5776 u56 56),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2932 49),Z6691,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨(R Z4016 u38 38),(R (R Z7587 u58 58) u94 94),(R Z4016 u38 38),(R Z4016 u38 38)⟩⟩,⟨⟨(R u79 Z794 79),(R Z5169 u56 56),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2109,Z5915,Z2109,Z2109⟩,⟨(R u63 Z3235 63),(R Z6849 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩,⟨(R Z4605 u38 38),(R (R (R Z7687 u28 28) u58 58) u118 118),(R Z4605 u38 38),(R Z4605 u38 38)⟩⟩⟩,⟨⟨⟨Z149,Z4849,(R (R Z7845 u44 44) u58 58),Z149⟩,⟨Z1382,Z5522,Z1382,Z1382⟩,⟨(R Z2397 u106 106),(R Z6319 u85 85),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3514,(R Z7105 u118 118),Z3514,Z3514⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4970 u38 38) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1750,Z5693,Z1750,Z1750⟩,⟨(R u113 Z2636 113),(R Z6568 u58 58),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3737,(R Z7368 u118 118),Z3737,Z3737⟩⟩,⟨⟨Z694,(R (R Z5070 u56 56) u84 84),Z694,Z694⟩,⟨Z1907,(R Z5802 u38 38),Z1907,Z1907⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z6737 u94 94),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩,⟨Z4140,(R (R Z7633 u28 28) u94 94),Z4140,Z4140⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R (R Z5219 u56 56) u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2189,(R Z6004 u104 104),Z2189,Z2189⟩,⟨(R u127 Z3258 127),(R Z6880 u58 58),(R u127 Z3258 127),(R u127 Z3258 127)⟩,⟨Z4696,(R (R (R Z7717 u58 58) u94 94) u104 104),Z4696,Z4696⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4871 u38 38),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1454,(R Z5554 u38 38),Z1454,Z1454⟩,⟨Z2478,(R Z6423 u104 104),Z2478,Z2478⟩,⟨Z3598,(R (R Z7127 u58 58) u94 94),Z3598,Z3598⟩⟩,⟨⟨Z480,(R Z5007 u76 76),Z480,Z480⟩,⟨Z1799,(R Z5717 u38 38),Z1799,Z1799⟩,⟨(R (R Z2698 u84 84) u124 124),Z6616,(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3774,(R (R (R Z7437 u85 85) u94 94) u104 104),Z3774,Z3774⟩⟩,⟨⟨(R u15 Z741 15),Z5128,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1977,(R Z5825 u56 56),Z1977,Z1977⟩,⟨(R (R (R Z3094 u28 28) u44 44) u58 58),(R Z6790 u85 85),(R (R (R Z3094 u28 28) u44 44) u58 58),(R (R (R Z3094 u28 28) u44 44) u58 58)⟩,⟨Z4356,(R (R Z7650 u28 28) u118 118),Z4356,Z4356⟩⟩,⟨⟨(R u88 Z1162 88),(R Z5264 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2241,(R Z6062 u70 70),Z2241,Z2241⟩,⟨(R u127 Z3299 127),(R (R Z6959 u28 28) u70 70),(R u127 Z3299 127),(R u127 Z3299 127)⟩,⟨(R Z4740 u76 76),(R Z7747 u58 58),(R Z4740 u76 76),(R Z4740 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4747 u76 76),(R Z7754 u44 44),(R u1 Z4 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5272 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R Z6084 u44 44) u70 70),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3319,(R (R Z6973 u28 28) u70 70),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z200 1),Z4877,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5564 u124 124),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R Z2501 u104 104),Z6438,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3615,(R Z7136 u58 58),Z3615,Z3615⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5012 u38 38) u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1813,(R (R Z5723 u38 38) u124 124),Z1813,Z1813⟩,⟨(R u49 Z2706 49),(R Z6631 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3811,(R (R Z7446 u85 85) u104 104),Z3811,Z3811⟩⟩,⟨⟨(R u79 Z746 79),Z5137,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2002,Z5831,Z2002,Z2002⟩,⟨(R u63 Z3127 63),Z6815,(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨Z4420,(R Z7656 u28 28),Z4420,Z4420⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4770 u84 84),(R Z7795 u58 58),(R u1 Z37 1)⟩,⟨(R Z1282 u81 81),(R (R Z5304 u56 56) u84 84),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2344,Z6140,Z2344,Z2344⟩,⟨Z3380,(R (R Z6999 u70 70) u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4904 u76 76) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5613,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),(R (R Z6507 u94 94) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3656,(R Z7162 u58 58),Z3656,Z3656⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z5032 u76 76),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1846,(R Z5752 u124 124),Z1846,Z1846⟩,⟨(R u127 Z2841 127),(R Z6668 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3874,(R (R Z7479 u44 44) u85 85),Z3874,Z3874⟩⟩,⟨⟨(R u15 Z763 15),Z5156,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2053 u38 38) u56 56),Z5865,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R Z3198 u58 58),(R Z6836 u94 94),(R Z3198 u58 58),(R Z3198 u58 58)⟩,⟨(R Z4520 u38 38),(R (R Z7676 u28 28) u118 118),(R Z4520 u38 38),(R Z4520 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4824 u124 124),(R (R Z7829 u58 58) u104 104),(R u65 Z116 65)⟩,⟨Z1330,(R Z5470 u56 56),Z1330,Z1330⟩,⟨Z2377,(R Z6276 u44 44),Z2377,Z2377⟩,⟨Z3456,(R (R Z7033 u58 58) u70 70),Z3456,Z3456⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4929 u76 76) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1659,(R Z5661 u124 124),Z1659,Z1659⟩,⟨(R u49 Z2597 49),Z6547,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3703,(R (R Z7338 u28 28) u44 44),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5055 u56 56) u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1871,(R Z5783 u56 56),Z1871,Z1871⟩,⟨(R u113 Z2952 113),(R Z6703 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨(R Z4084 u76 76),(R Z7596 u58 58),(R Z4084 u76 76),(R Z4084 u76 76)⟩⟩,⟨⟨(R u86 (R u82 Z907 82) 86),(R Z5180 u56 56),(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨(R Z2131 u106 106),Z5980,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3247 63),(R Z6865 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩,⟨(R Z4620 u38 38),(R (R Z7696 u58 58) u94 94),(R Z4620 u38 38),(R Z4620 u38 38)⟩⟩⟩,⟨⟨⟨Z160,(R Z4857 u124 124),Z160,Z160⟩,⟨Z1392,Z5532,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6331 u44 44) u85 85),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3524,(R (R Z7111 u28 28) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z450 65),(R Z4981 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1762 u106 106),(R Z5703 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2661,(R Z6584 u44 44),Z2661,Z2661⟩,⟨Z3758,(R (R (R Z7423 u28 28) u85 85) u94 94),Z3758,Z3758⟩⟩,⟨⟨(R Z719 u70 70),Z5104,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1919,(R Z5807 u38 38),Z1919,Z1919⟩,⟨(R u63 Z3023 63),(R Z6743 u44 44),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z4160,(R (R Z7639 u28 28) u94 94),Z4160,Z4160⟩⟩,⟨⟨(R (R (R Z992 u18 18) u24 24) u28 28),(R (R Z5233 u84 84) u124 124),(R (R (R Z992 u18 18) u24 24) u28 28),(R (R (R Z992 u18 18) u24 24) u28 28)⟩,⟨Z2217,Z6018,Z2217,Z2217⟩,⟨Z3264,(R (R Z6894 u70 70) u104 104),Z3264,Z3264⟩,⟨(R Z4703 u124 124),(R (R (R Z7726 u44 44) u58 58) u94 94),(R Z4703 u124 124),(R Z4703 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4751 u84 84),(R (R Z7761 u44 44) u118 118),(R u65 Z20 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5276 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2318,(R (R Z6099 u58 58) u70 70),Z2318,Z2318⟩,⟨Z3323,(R (R Z6978 u28 28) u70 70),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z238 65),(R Z4891 u56 56),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1503,(R Z5579 u124 124),Z1503,Z1503⟩,⟨(R Z2505 u104 104),(R Z6454 u28 28),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3619,(R Z7144 u58 58),Z3619,Z3619⟩⟩,⟨⟨Z512,(R (R Z5018 u56 56) u76 76),Z512,Z512⟩,⟨Z1818,(R Z5730 u124 124),Z1818,Z1818⟩,⟨(R u113 Z2743 113),(R Z6639 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3823,(R (R Z7452 u58 58) u85 85),Z3823,Z3823⟩⟩,⟨⟨(R u79 Z750 79),Z5142,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2022,(R Z5836 u56 56),Z2022,Z2022⟩,⟨(R u127 Z3152 127),(R Z6820 u28 28),(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨Z4452,(R Z7661 u28 28),Z4452,Z4452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4775 u38 38) u84 84),(R Z7799 u104 104),(R u1 Z44 1)⟩,⟨(R Z1287 u81 81),(R Z5309 u84 84),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u42 Z2349 42),(R Z6150 u44 44),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3399,(R (R Z7015 u58 58) u70 70),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z335 79),(R Z4911 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5629 u56 56),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6516 u44 44) u94 94),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3666,(R Z7168 u118 118),Z3666,Z3666⟩⟩,⟨⟨Z618,(R Z5042 u76 76),Z618,Z618⟩,⟨Z1853,(R Z5757 u38 38),Z1853,Z1853⟩,⟨(R u127 Z2850 127),(R Z6679 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3881,(R (R (R Z7488 u58 58) u85 85) u118 118),Z3881,Z3881⟩⟩,⟨⟨(R u15 Z767 15),(R Z5161 u38 38),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u42 Z2084 42),(R Z5870 u56 56),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R Z3224 u118 118),(R Z6841 u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩,⟨Z4568,(R (R (R Z7680 u28 28) u44 44) u118 118),Z4568,Z4568⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4835 u56 56),(R Z7833 u44 44),(R u65 Z127 65)⟩,⟨(R Z1364 u28 28),(R Z5501 u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2384,(R Z6292 u58 58),Z2384,Z2384⟩,⟨Z3465,(R (R Z7070 u28 28) u85 85),Z3465,Z3465⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4934 u56 56) u76 76) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5671,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2622 113),Z6555,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3715,(R (R Z7342 u28 28) u58 58),Z3715,Z3715⟩⟩,⟨⟨Z676,(R Z5062 u84 84),Z676,Z676⟩,⟨(R Z1896 u38 38),(R Z5787 u56 56),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2958 113),(R (R Z6712 u58 58) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨(R Z4104 u76 76),(R Z7615 u104 104),(R Z4104 u76 76),(R Z4104 u76 76)⟩⟩,⟨⟨Z917,Z5186,Z917,Z917⟩,⟨(R u42 Z2141 42),Z5994,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3251 127),(R Z6869 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩,⟨(R Z4637 u56 56),(R (R Z7707 u44 44) u94 94),(R Z4637 u56 56),(R Z4637 u56 56)⟩⟩⟩,⟨⟨⟨Z165,Z4863,Z165,Z165⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5539 u56 56),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6346 u58 58) u85 85),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3557,(R (R Z7116 u28 28) u118 118),Z3557,Z3557⟩⟩,⟨⟨Z460,(R (R Z4993 u38 38) u76 76),Z460,Z460⟩,⟨Z1786,(R Z5707 u124 124),Z1786,Z1786⟩,⟨(R Z2670 u56 56),(R Z6599 u58 58),(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3762,(R (R (R Z7427 u28 28) u85 85) u104 104),Z3762,Z3762⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z5112 u56 56),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1955,(R (R Z5811 u38 38) u56 56),Z1955,Z1955⟩,⟨(R u127 Z3057 127),(R Z6747 u58 58),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R Z4180 u56 56),(R Z7643 u28 28),(R Z4180 u56 56),(R Z4180 u56 56)⟩⟩,⟨⟨(R Z1045 u22 22),(R (R Z5249 u38 38) u84 84),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2224,(R Z6024 u118 118),Z2224,Z2224⟩,⟨(R u63 Z3270 63),(R (R Z6920 u28 28) u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩,⟨(R (R Z4724 u56 56) u124 124),(R (R Z7731 u58 58) u94 94),(R (R Z4724 u56 56) u124 124),(R (R Z4724 u56 56) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4758,(R Z7767 u58 58),(R u65 Z25 65)⟩,⟨Z1259,(R (R (R Z5282 u38 38) u56 56) u84 84),Z1259,Z1259⟩,⟨Z2328,Z6120,Z2328,Z2328⟩,⟨Z3327,(R (R (R Z6985 u70 70) u94 94) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R Z268 u22 22),(R Z4896 u124 124),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1510,(R Z5585 u56 56),Z1510,Z1510⟩,⟨(R u49 Z2518 49),(R (R Z6476 u28 28) u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3635,(R Z7151 u58 58),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5023 u38 38) u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1824,(R Z5741 u124 124),Z1824,Z1824⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R Z6649 u58 58) u104 104),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3859,(R (R Z7466 u85 85) u118 118),Z3859,Z3859⟩⟩,⟨⟨(R u79 Z754 79),(R Z5146 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2028 u104 104),(R Z5855 u124 124),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3163 127),(R Z6825 u28 28),(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨Z4476,(R (R Z7667 u28 28) u104 104),Z4476,Z4476⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4783 u84 84),(R (R Z7811 u44 44) u58 58),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1316 82),(R Z5422 u38 38),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u42 Z2355 42),Z6158,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3432,(R (R Z7019 u70 70) u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z344 79),(R Z4917 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z5644 u56 56),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u49 Z2547 49),(R (R Z6526 u94 94) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3686,(R (R Z7295 u28 28) u85 85),Z3686,Z3686⟩⟩,⟨⟨(R u15 Z634 15),(R Z5047 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1860,Z5763,Z1860,Z1860⟩,⟨(R u88 Z2903 88),(R (R Z6686 u44 44) u58 58),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3934,(R Z7574 u28 28),Z3934,Z3934⟩⟩,⟨⟨(R u79 Z788 79),Z5166,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2095,Z5903,Z2095,Z2095⟩,⟨(R (R Z3228 u94 94) u118 118),Z6845,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩,⟨(R Z4592 u38 38),(R (R Z7684 u28 28) u58 58),(R Z4592 u38 38),(R Z4592 u38 38)⟩⟩⟩,⟨⟨⟨Z139,Z4845,(R Z7841 u58 58),Z139⟩,⟨Z1371,(R Z5518 u56 56),Z1371,Z1371⟩,⟨Z2394,(R Z6310 u85 85),Z2394,Z2394⟩,⟨Z3508,(R (R Z7080 u85 85) u118 118),Z3508,Z3508⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4963 u56 56) u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5678 u38 38) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6564 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3724,(R (R Z7352 u58 58) u94 94),Z3724,Z3724⟩⟩,⟨⟨Z690,(R Z5067 u84 84),Z690,Z690⟩,⟨Z1901,(R (R Z5793 u38 38) u56 56),Z1901,Z1901⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R Z6726 u44 44) u70 70),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,⟨Z4132,(R Z7629 u58 58),Z4132,Z4132⟩⟩,⟨⟨Z963,(R (R Z5190 u56 56) u124 124),Z963,Z963⟩,⟨(R (R (R u42 Z2157 42) u44 44) u58 58),Z6000,(R (R (R u42 Z2157 42) u44 44) u58 58),(R (R (R u42 Z2157 42) u44 44) u58 58)⟩,⟨(R u127 Z3255 127),(R Z6875 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩,⟨Z4680,(R (R Z7714 u94 94) u104 104),Z4680,Z4680⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4867,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z5549 u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R Z2475 u44 44),Z6410,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3575,(R (R Z7123 u44 44) u94 94),Z3575,Z3575⟩⟩,⟨⟨(R u42 Z474 42),(R (R Z5003 u38 38) u76 76),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1796,(R Z5714 u56 56),Z1796,Z1796⟩,⟨(R (R Z2695 u84 84) u124 124),Z6608,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3767,(R (R (R Z7432 u28 28) u85 85) u118 118),Z3767,Z3767⟩⟩,⟨⟨(R u15 Z734 15),(R Z5118 u38 38),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R Z5815 u38 38) u56 56),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R Z3068 u124 124),(R Z6783 u85 85),(R Z3068 u124 124),(R Z3068 u124 124)⟩,⟨(R (R Z4243 u56 56) u84 84),(R (R Z7647 u28 28) u44 44),(R (R Z4243 u56 56) u84 84),(R (R Z4243 u56 56) u84 84)⟩⟩,⟨⟨(R Z1153 u24 24),(R Z5258 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2237,(R Z6032 u70 70),Z2237,Z2237⟩,⟨(R u127 Z3293 127),(R (R (R Z6939 u70 70) u85 85) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩,⟨(R Z4737 u76 76),Z7738,(R Z4737 u76 76),(R Z4737 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4764,(R Z7779 u104 104),(R u65 Z32 65)⟩,⟨Z1265,(R (R Z5289 u56 56) u84 84),Z1265,Z1265⟩,⟨Z2339,Z6130,Z2339,Z2339⟩,⟨Z3359,(R (R (R Z6990 u70 70) u94 94) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4900,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1519,Z5604,Z1519,Z1519⟩,⟨(R u113 Z2527 113),(R Z6494 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3644,(R Z7155 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5027 u38 38) u76 76) u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1831,(R Z5747 u56 56),Z1831,Z1831⟩,⟨(R u63 Z2826 63),(R Z6655 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3864,(R (R Z7470 u85 85) u104 104),Z3864,Z3864⟩⟩,⟨⟨(R u15 Z759 15),Z5152,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2039,Z5859,Z2039,Z2039⟩,⟨Z3175,(R Z6829 u94 94),Z3175,Z3175⟩,⟨Z4496,(R (R (R Z7672 u28 28) u58 58) u104 104),Z4496,Z4496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4815,(R (R Z7822 u58 58) u104 104),(R u1 Z91 1)⟩,⟨(R u82 Z1323 82),(R Z5461 u56 56),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2364,(R Z6167 u58 58),Z2364,Z2364⟩,⟨Z3437,(R (R Z7026 u58 58) u70 70),Z3437,Z3437⟩⟩,⟨⟨Z366,(R (R Z4923 u76 76) u84 84),Z366,Z366⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5654 u38 38),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2575 113),Z6536,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3692,(R (R Z7332 u28 28) u94 94),Z3692,Z3692⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5051 u56 56) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1867 u104 104),Z5779,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2940 113),(R Z6696 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z4032,(R Z7590 u104 104),Z4032,Z4032⟩⟩,⟨⟨(R Z810 u76 76),(R Z5170 u124 124),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2121,Z5931,Z2121,Z2121⟩,⟨(R u63 Z3237 63),(R Z6851 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩,⟨(R Z4608 u38 38),(R (R Z7690 u94 94) u104 104),(R Z4608 u38 38),(R Z4608 u38 38)⟩⟩⟩,⟨⟨⟨Z152,(R Z4850 u38 38),(R (R Z7847 u44 44) u58 58),Z152⟩,⟨Z1387,(R Z5523 u38 38),Z1387,Z1387⟩,⟨(R Z2399 u106 106),(R (R Z6323 u85 85) u104 104),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3515,(R Z7106 u58 58),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z441 65),(R Z4974 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1751,Z5694,Z1751,Z1751⟩,⟨Z2645,(R Z6574 u104 104),Z2645,Z2645⟩,⟨Z3739,(R (R Z7381 u104 104) u118 118),Z3739,Z3739⟩⟩,⟨⟨Z695,(R (R Z5071 u84 84) u124 124),Z695,Z695⟩,⟨Z1911,(R Z5803 u38 38),Z1911,Z1911⟩,⟨(R Z3016 u106 106),Z6738,(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨Z4144,(R (R Z7634 u28 28) u94 94),Z4144,Z4144⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z5223 u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2204,Z6008,Z2204,Z2204⟩,⟨(R u127 Z3259 127),(R Z6882 u58 58),(R u127 Z3259 127),(R u127 Z3259 127)⟩,⟨(R Z4697 u56 56),(R (R Z7722 u58 58) u94 94),(R Z4697 u56 56),(R Z4697 u56 56)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4872 u38 38),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1456,(R (R Z5556 u38 38) u56 56),Z1456,Z1456⟩,⟨(R Z2479 u44 44),(R Z6424 u104 104),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3601,(R Z7130 u104 104),Z3601,Z3601⟩⟩,⟨⟨Z491,(R Z5008 u76 76),Z491,Z491⟩,⟨Z1800,(R Z5719 u38 38),Z1800,Z1800⟩,⟨(R (R Z2699 u84 84) u124 124),Z6619,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3793,(R (R (R Z7439 u44 44) u85 85) u94 94),Z3793,Z3793⟩⟩,⟨⟨(R u79 Z742 79),(R Z5129 u38 38),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1978,(R Z5826 u124 124),Z1978,Z1978⟩,⟨(R (R (R Z3095 u28 28) u44 44) u58 58),(R (R Z6792 u58 58) u85 85),(R (R (R Z3095 u28 28) u44 44) u58 58),(R (R (R Z3095 u28 28) u44 44) u58 58)⟩,⟨(R Z4360 u56 56),(R (R Z7651 u28 28) u58 58),(R Z4360 u56 56),(R Z4360 u56 56)⟩⟩,⟨⟨(R Z1181 u85 85),(R (R Z5265 u56 56) u84 84),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2273,(R Z6064 u70 70),Z2273,Z2273⟩,⟨(R u127 Z3300 127),(R (R Z6966 u44 44) u70 70),(R u127 Z3300 127),(R u127 Z3300 127)⟩,⟨(R Z4741 u76 76),(R (R Z7749 u44 44) u104 104),(R Z4741 u76 76),(R Z4741 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4748 u56 56) u76 76),(R Z7758 u58 58),(R u1 Z7 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5273 u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6088 u70 70),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3320,(R (R (R Z6975 u28 28) u70 70) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z201 1),Z4878,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1496 u94 94),(R Z5574 u56 56),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2502 u104 104),Z6439,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3616,(R Z7138 u104 104),Z3616,Z3616⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5013 u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1814,(R Z5724 u38 38),Z1814,Z1814⟩,⟨(R u49 Z2707 49),(R Z6632 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3813,(R (R Z7448 u44 44) u85 85),Z3813,Z3813⟩⟩,⟨⟨(R u79 Z747 79),Z5138,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2015,(R Z5832 u56 56),Z2015,Z2015⟩,⟨(R u63 Z3128 63),(R Z6817 u58 58),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨Z4424,(R Z7657 u28 28),Z4424,Z4424⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4772 u84 84),(R (R Z7796 u58 58) u118 118),(R u1 Z39 1)⟩,⟨(R Z1283 u81 81),(R (R Z5305 u84 84) u124 124),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2345,(R Z6143 u104 104),Z2345,Z2345⟩,⟨Z3394,(R (R Z7000 u58 58) u70 70),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z328 79),(R Z4907 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5614 u56 56),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),(R (R Z6508 u94 94) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3661,(R Z7163 u44 44),Z3661,Z3661⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R Z5033 u56 56) u76 76),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1847,(R Z5753 u38 38),Z1847,Z1847⟩,⟨(R u127 Z2846 127),(R Z6671 u58 58),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3875,(R (R (R Z7482 u44 44) u58 58) u85 85),Z3875,Z3875⟩⟩,⟨⟨(R u15 Z764 15),(R Z5157 u38 38),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z2054 u38 38) u56 56),(R (R Z5866 u56 56) u124 124),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R Z3200 u58 58),(R (R Z6837 u94 94) u118 118),(R Z3200 u58 58),(R Z3200 u58 58)⟩,⟨Z4532,(R (R Z7677 u28 28) u58 58),Z4532,Z4532⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4828,(R (R Z7830 u104 104) u118 118),(R u65 Z117 65)⟩,⟨(R u82 Z1334 82),(R (R Z5478 u38 38) u56 56),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2378,Z6280,Z2378,Z2378⟩,⟨Z3458,(R (R Z7035 u58 58) u70 70),Z3458,Z3458⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4931 u76 76) u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5662,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),Z6548,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3707,(R Z7339 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5056 u76 76) u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1892 u38 38),(R Z5784 u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2953 113),(R Z6706 u58 58),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨(R (R Z4088 u38 38) u76 76),(R Z7604 u58 58),(R (R Z4088 u38 38) u76 76),(R (R Z4088 u38 38) u76 76)⟩⟩,⟨⟨(R u86 (R u82 Z908 82) 86),(R Z5181 u124 124),(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨(R Z2133 u106 106),(R Z5982 u28 28),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3248 127),(R Z6866 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩,⟨Z4628,(R (R Z7698 u94 94) u104 104),Z4628,Z4628⟩⟩⟩,⟨⟨⟨Z161,Z4858,Z161,Z161⟩,⟨Z1393,(R Z5533 u38 38),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6332 u44 44) u85 85),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3536,(R (R Z7113 u28 28) u44 44),Z3536,Z3536⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4982 u38 38) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1763 u106 106),Z5704,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2662,Z6588,Z2662,Z2662⟩,⟨Z3759,(R (R Z7424 u28 28) u85 85),Z3759,Z3759⟩⟩,⟨⟨(R Z720 u94 94),Z5105,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1920,(R (R Z5808 u38 38) u56 56),Z1920,Z1920⟩,⟨(R u63 Z3024 63),Z6744,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z4168,(R (R Z7640 u28 28) u94 94),Z4168,Z4168⟩⟩,⟨⟨(R (R Z995 u24 24) u28 28),(R Z5237 u84 84),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2218,Z6019,Z2218,Z2218⟩,⟨(R u63 Z3265 63),(R (R Z6896 u44 44) u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩,⟨Z4708,(R (R Z7728 u94 94) u118 118),Z4708,Z4708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4754,(R (R Z7762 u44 44) u58 58),(R u65 Z21 65)⟩,⟨Z1235,(R (R Z5277 u38 38) u84 84),Z1235,Z1235⟩,⟨Z2319,(R (R Z6100 u58 58) u70 70),Z2319,Z2319⟩,⟨Z3324,(R (R Z6979 u28 28) u70 70),Z3324,Z3324⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R Z4892 u124 124),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1504,(R Z5581 u56 56),Z1504,Z1504⟩,⟨(R u49 Z2510 49),(R (R Z6466 u28 28) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3620,(R Z7145 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z5019 u76 76) u124 124),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1819,Z5731,Z1819,Z1819⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6640 u104 104),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3830,(R Z7453 u85 85),Z3830,Z3830⟩⟩,⟨⟨(R u79 Z751 79),Z5143,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2024 u104 104),(R Z5837 u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3153 127),(R Z6821 u28 28),(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨Z4456,(R (R Z7662 u28 28) u44 44),Z4456,Z4456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4779 u84 84),(R (R Z7802 u58 58) u104 104),(R u65 Z63 65)⟩,⟨Z1288,(R (R (R Z5310 u56 56) u84 84) u124 124),Z1288,Z1288⟩,⟨Z2351,(R Z6151 u44 44),Z2351,Z2351⟩,⟨Z3412,(R (R Z7016 u70 70) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4912 u38 38) u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5638,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2541,(R Z6519 u94 94),Z2541,Z2541⟩,⟨Z3668,(R Z7169 u58 58),Z3668,Z3668⟩⟩,⟨⟨(R u15 Z621 15),(R Z5043 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1854,(R (R Z5758 u38 38) u56 56),Z1854,Z1854⟩,⟨(R u127 Z2852 127),(R Z6680 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3883,(R Z7568 u28 28),Z3883,Z3883⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5162 u38 38) u56 56),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u42 Z2087 42),(R (R Z5872 u56 56) u124 124),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R (R Z3225 u94 94) u118 118),Z6842,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩,⟨Z4572,(R (R (R Z7681 u28 28) u44 44) u58 58),Z4572,Z4572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4838,(R (R Z7835 u44 44) u118 118),(R u65 Z128 65)⟩,⟨(R Z1366 u28 28),(R Z5503 u56 56),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2388,(R Z6300 u85 85),Z2388,Z2388⟩,⟨Z3467,(R (R Z7071 u85 85) u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4935 u76 76) u84 84) u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5674 u38 38),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2623 113),Z6556,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3716,(R Z7343 u94 94),Z3716,Z3716⟩⟩,⟨⟨Z685,(R Z5063 u84 84),Z685,Z685⟩,⟨Z1897,(R Z5788 u124 124),Z1897,Z1897⟩,⟨Z2961,(R (R Z6719 u28 28) u70 70),Z2961,Z2961⟩,⟨(R (R Z4112 u56 56) u76 76),(R (R Z7617 u58 58) u104 104),(R (R Z4112 u56 56) u76 76),(R (R Z4112 u56 56) u76 76)⟩⟩,⟨⟨Z922,(R Z5187 u56 56),Z922,Z922⟩,⟨(R u42 Z2143 42),Z5995,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3252 127),Z6870,(R u127 Z3252 127),(R u127 Z3252 127)⟩,⟨(R Z4640 u56 56),(R (R Z7711 u58 58) u94 94),(R Z4640 u56 56),(R Z4640 u56 56)⟩⟩⟩,⟨⟨⟨Z174,Z4864,Z174,Z174⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5540 u124 124),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6348 u58 58) u85 85),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3561,(R (R Z7117 u28 28) u58 58),Z3561,Z3561⟩⟩,⟨⟨(R u42 Z463 42),(R Z4998 u76 76),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1787,(R Z5708 u38 38),Z1787,Z1787⟩,⟨Z2679,(R Z6600 u58 58),Z2679,Z2679⟩,⟨Z3763,(R (R (R Z7429 u28 28) u44 44) u85 85),Z3763,Z3763⟩⟩,⟨⟨(R u15 Z727 15),(R Z5113 u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5812 u38 38) u124 124),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z3061 127),(R Z6767 u28 28),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z4188,(R Z7644 u28 28),Z4188,Z4188⟩⟩,⟨⟨(R Z1046 u22 22),(R Z5254 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2229,(R Z6026 u58 58),Z2229,Z2229⟩,⟨(R u63 Z3271 63),(R (R Z6931 u58 58) u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩,⟨(R Z4728 u56 56),(R (R (R Z7732 u58 58) u94 94) u118 118),(R Z4728 u56 56),(R Z4728 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4759 u38 38),(R (R Z7768 u58 58) u118 118),(R u65 Z27 65)⟩,⟨Z1260,(R (R (R Z5283 u38 38) u84 84) u124 124),Z1260,Z1260⟩,⟨Z2329,(R Z6122 u28 28),Z2329,Z2329⟩,⟨Z3351,(R (R (R Z6987 u44 44) u70 70) u94 94),Z3351,Z3351⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4897,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1512,(R Z5586 u124 124),Z1512,Z1512⟩,⟨(R u49 Z2524 49),(R (R Z6486 u28 28) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3639,(R Z7152 u104 104),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5024 u38 38) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1825,Z5743,Z1825,Z1825⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6650 u58 58) u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3860,(R (R Z7467 u58 58) u85 85),Z3860,Z3860⟩⟩,⟨⟨(R u79 Z755 79),Z5147,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2029,Z5856,Z2029,Z2029⟩,⟨(R u127 Z3164 127),(R Z6826 u28 28),(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨(R Z4480 u38 38),(R (R (R Z7668 u28 28) u44 44) u104 104),(R Z4480 u38 38),(R Z4480 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4804 u38 38),(R Z7814 u58 58),(R u65 Z70 65)⟩,⟨Z1317,(R Z5429 u124 124),Z1317,Z1317⟩,⟨Z2358,Z6159,Z2358,Z2358⟩,⟨Z3433,(R (R (R Z7020 u70 70) u104 104) u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4918 u56 56) u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z5645 u124 124),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u113 Z2569 113),(R (R Z6531 u58 58) u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3689,(R (R Z7296 u85 85) u94 94),Z3689,Z3689⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5048 u56 56) u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1864,(R Z5765 u56 56),Z1864,Z1864⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z6687 u44 44) u58 58),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3980,(R (R Z7576 u28 28) u118 118),Z3980,Z3980⟩⟩,⟨⟨(R u79 Z792 79),Z5167,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2099,(R Z5907 u28 28),Z2099,Z2099⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z6846 u118 118),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩,⟨(R Z4600 u38 38),(R (R Z7685 u28 28) u118 118),(R Z4600 u38 38),(R Z4600 u38 38)⟩⟩⟩,⟨⟨⟨Z141,(R Z4846 u56 56),(R (R Z7842 u58 58) u118 118),Z141⟩,⟨Z1376,(R Z5519 u124 124),Z1376,Z1376⟩,⟨(R Z2395 u106 106),(R Z6312 u85 85),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3510,(R (R Z7081 u58 58) u85 85),Z3510,Z3510⟩⟩,⟨⟨(R u65 Z434 65),(R Z4968 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1712,(R Z5679 u38 38),Z1712,Z1712⟩,⟨(R u113 Z2634 113),(R Z6566 u58 58),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3733,(R Z7360 u118 118),Z3733,Z3733⟩⟩,⟨⟨Z691,(R Z5068 u84 84),Z691,Z691⟩,⟨Z1905,(R (R Z5794 u38 38) u124 124),Z1905,Z1905⟩,⟨(R Z3013 u124 124),(R (R Z6730 u58 58) u70 70),(R Z3013 u124 124),(R Z3013 u124 124)⟩,⟨Z4135,(R Z7631 u58 58),Z4135,Z4135⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z5191 u56 56),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R (R (R u42 Z2159 42) u44 44) u58 58),(R Z6002 u104 104),(R (R (R u42 Z2159 42) u44 44) u58 58),(R (R (R u42 Z2159 42) u44 44) u58 58)⟩,⟨(R u127 Z3256 127),(R (R Z6877 u44 44) u58 58),(R u127 Z3256 127),(R u127 Z3256 127)⟩,⟨(R Z4684 u56 56),(R (R Z7715 u94 94) u104 104),(R Z4684 u56 56),(R Z4684 u56 56)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4868 u38 38),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1447,Z5550,Z1447,Z1447⟩,⟨(R Z2476 u44 44),Z6412,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3578,(R Z7125 u94 94),Z3578,Z3578⟩⟩,⟨⟨(R u42 Z475 42),(R Z5004 u76 76),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1797,(R Z5715 u124 124),Z1797,Z1797⟩,⟨(R Z2696 u84 84),(R Z6611 u44 44),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3769,(R (R (R Z7433 u28 28) u58 58) u85 85),Z3769,Z3769⟩⟩,⟨⟨(R u15 Z735 15),(R Z5124 u56 56),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1975 u70 70) u118 118),(R (R Z5816 u38 38) u124 124),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R (R Z3092 u44 44) u58 58),(R Z6785 u85 85),(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩,⟨(R Z4252 u84 84),(R Z7648 u28 28),(R Z4252 u84 84),(R Z4252 u84 84)⟩⟩,⟨⟨(R Z1154 u24 24),(R (R Z5259 u38 38) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2238,(R Z6052 u70 70),Z2238,Z2238⟩,⟨(R u127 Z3294 127),(R (R (R Z6941 u44 44) u70 70) u85 85),(R u127 Z3294 127),(R u127 Z3294 127)⟩,⟨(R Z4738 u76 76),(R Z7740 u58 58),(R Z4738 u76 76),(R Z4738 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4765 u56 56),(R (R Z7781 u58 58) u104 104),(R (R u65 Z34 65) u81 81)⟩,⟨Z1267,(R (R Z5300 u56 56) u84 84),Z1267,Z1267⟩,⟨Z2340,Z6131,Z2340,Z2340⟩,⟨Z3372,(R (R (R Z6991 u58 58) u70 70) u94 94),Z3372,Z3372⟩⟩,⟨⟨Z300,(R (R Z4901 u56 56) u124 124),Z300,Z300⟩,⟨(R Z1521 u22 22),(R Z5605 u56 56),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2528 113),(R Z6495 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3645,(R (R Z7156 u104 104) u118 118),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5028 u38 38) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1834,Z5749,Z1834,Z1834⟩,⟨(R u127 Z2834 127),(R Z6656 u44 44),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3866,(R (R Z7471 u85 85) u104 104),Z3866,Z3866⟩⟩,⟨⟨(R u15 Z760 15),Z5153,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2048,(R Z5861 u56 56),Z2048,Z2048⟩,⟨Z3177,(R (R Z6832 u94 94) u104 104),Z3177,Z3177⟩,⟨Z4500,(R (R Z7673 u28 28) u44 44),Z4500,Z4500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4816,(R (R Z7824 u44 44) u104 104),(R u1 Z92 1)⟩,⟨Z1324,(R Z5462 u124 124),Z1324,Z1324⟩,⟨(R u42 Z2367 42),(R Z6168 u58 58),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3439,(R (R Z7027 u44 44) u70 70),Z3439,Z3439⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4926 u76 76) u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u88 Z1649 88),Z5655,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6539,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3694,(R Z7333 u28 28),Z3694,Z3694⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5052 u76 76) u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1868,(R Z5780 u56 56),Z1868,Z1868⟩,⟨(R u113 Z2943 113),(R Z6699 u58 58),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z4036,(R Z7592 u44 44),Z4036,Z4036⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5171,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2122,Z5943,Z2122,Z2122⟩,⟨(R u63 Z3239 63),Z6853,(R u63 Z3239 63),(R u63 Z3239 63)⟩,⟨(R (R Z4611 u38 38) u56 56),(R (R Z7692 u44 44) u94 94),(R (R Z4611 u38 38) u56 56),(R (R Z4611 u38 38) u56 56)⟩⟩⟩,⟨⟨⟨Z155,Z4854,(R (R (R Z7848 u44 44) u58 58) u118 118),Z155⟩,⟨Z1388,(R Z5529 u56 56),Z1388,Z1388⟩,⟨(R Z2400 u106 106),(R (R Z6324 u85 85) u104 104),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3517,(R (R Z7107 u28 28) u94 94),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z446 65),(R Z4975 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1759 u106 106),Z5698,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2647,(R Z6575 u104 104),Z2647,Z2647⟩,⟨Z3741,(R (R Z7382 u58 58) u104 104),Z3741,Z3741⟩⟩,⟨⟨Z704,(R Z5072 u84 84),Z704,Z704⟩,⟨Z1912,(R (R Z5804 u38 38) u56 56),Z1912,Z1912⟩,⟨(R (R Z3017 u106 106) u124 124),Z6739,(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩,⟨Z4151,(R (R Z7635 u28 28) u94 94),Z4151,Z4151⟩⟩,⟨⟨(R Z969 u81 81),(R Z5224 u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2211 u44 44),(R Z6011 u44 44),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3260 127),(R (R Z6883 u58 58) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩,⟨(R Z4699 u56 56),(R (R Z7723 u44 44) u94 94),(R Z4699 u56 56),(R Z4699 u56 56)⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4873 u38 38) u56 56),Z194,Z194⟩,⟨Z1470,(R (R Z5557 u38 38) u124 124),Z1470,Z1470⟩,⟨Z2492,Z6428,Z2492,Z2492⟩,⟨Z3602,(R Z7132 u44 44),Z3602,Z3602⟩⟩,⟨⟨Z502,(R (R Z5009 u56 56) u76 76),Z502,Z502⟩,⟨Z1808,(R Z5720 u38 38),Z1808,Z1808⟩,⟨Z2700,(R Z6624 u118 118),Z2700,Z2700⟩,⟨Z3794,(R (R Z7441 u85 85) u94 94),Z3794,Z3794⟩⟩,⟨⟨(R u79 Z743 79),Z5134,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1980,Z5828,Z1980,Z1980⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z6806 u28 28),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,⟨Z4368,(R (R Z7653 u28 28) u104 104),Z4368,Z4368⟩⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5266 u84 84) u124 124),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6075 u70 70) u104 104),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R Z3316 u124 124),(R (R Z6970 u58 58) u70 70),(R Z3316 u124 124),(R Z3316 u124 124)⟩,⟨(R (R Z4742 u38 38) u76 76),(R Z7751 u104 104),(R (R Z4742 u38 38) u76 76),(R (R Z4742 u38 38) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4749 u76 76) u124 124),(R Z7759 u44 44),(R u1 Z18 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5274 u56 56) u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z6090 u70 70),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3321,(R (R Z6976 u28 28) u70 70),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z213 1),Z4879,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5575 u124 124),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2503,(R Z6444 u118 118),Z2503,Z2503⟩,⟨Z3617,Z7139,Z3617,Z3617⟩⟩,⟨⟨(R Z510 u106 106),(R Z5016 u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1815,Z5727,Z1815,Z1815⟩,⟨(R u49 Z2719 49),(R (R Z6635 u44 44) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3816,(R Z7450 u85 85),Z3816,Z3816⟩⟩,⟨⟨(R u79 Z748 79),(R Z5139 u38 38),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2016,(R Z5833 u124 124),Z2016,Z2016⟩,⟨(R u63 Z3140 63),(R (R Z6818 u28 28) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨(R Z4436 u38 38),(R (R Z7658 u28 28) u118 118),(R Z4436 u38 38),(R Z4436 u38 38)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4773 u84 84),(R Z7797 u104 104),(R u1 Z40 1)⟩,⟨(R Z1285 u81 81),(R (R Z5307 u56 56) u84 84),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2347,(R Z6144 u104 104),Z2347,Z2347⟩,⟨Z3395,(R (R Z7008 u58 58) u70 70),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z331 79),(R Z4909 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5621 u38 38),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),(R Z6512 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3663,(R (R Z7165 u44 44) u118 118),Z3663,Z3663⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z5034 u76 76) u124 124),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1848,(R Z5755 u38 38),Z1848,Z1848⟩,⟨(R u127 Z2847 127),(R Z6672 u58 58),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3879,(R (R Z7485 u58 58) u85 85),Z3879,Z3879⟩⟩,⟨⟨(R u15 Z765 15),(R Z5159 u38 38),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z5867 u56 56),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨Z3209,(R (R Z6838 u58 58) u94 94),Z3209,Z3209⟩,⟨(R Z4544 u56 56),(R (R Z7678 u28 28) u44 44),(R Z4544 u56 56),(R Z4544 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4829 u38 38),(R (R Z7831 u58 58) u104 104),(R u65 Z118 65)⟩,⟨(R Z1337 u94 94),(R Z5485 u56 56),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2382,(R Z6288 u118 118),Z2382,Z2382⟩,⟨Z3460,(R (R (R Z7036 u58 58) u70 70) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z4932 u76 76) u84 84),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5663 u38 38),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6551 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3708,(R Z7340 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z669,(R Z5059 u84 84),Z669,Z669⟩,⟨(R Z1893 u38 38),Z5785,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2955 113),(R Z6707 u58 58),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨(R Z4092 u76 76),(R Z7611 u58 58),(R Z4092 u76 76),(R Z4092 u76 76)⟩⟩,⟨⟨(R u86 (R u82 Z909 82) 86),Z5183,(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨(R Z2134 u106 106),Z5991,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3249 127),(R (R Z6867 u104 104) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩,⟨Z4632,(R (R Z7700 u44 44) u94 94),Z4632,Z4632⟩⟩⟩,⟨⟨⟨Z163,(R Z4859 u38 38),Z163,Z163⟩,⟨Z1421,Z5534,Z1421,Z1421⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6336 u85 85),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3542,(R Z7114 u28 28),Z3542,Z3542⟩⟩,⟨⟨Z455,(R (R Z4988 u56 56) u76 76),Z455,Z455⟩,⟨Z1765,(R (R Z5705 u56 56) u124 124),Z1765,Z1765⟩,⟨Z2667,Z6591,Z2667,Z2667⟩,⟨Z3760,(R (R Z7425 u28 28) u85 85),Z3760,Z3760⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z5106 u38 38),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1922,(R (R Z5809 u38 38) u124 124),Z1922,Z1922⟩,⟨(R u63 Z3025 63),Z6745,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z4172,(R (R (R Z7641 u28 28) u94 94) u118 118),Z4172,Z4172⟩⟩,⟨⟨(R (R (R Z996 u18 18) u24 24) u28 28),(R (R Z5244 u56 56) u84 84),(R (R (R Z996 u18 18) u24 24) u28 28),(R (R (R Z996 u18 18) u24 24) u28 28)⟩,⟨Z2219,(R Z6022 u118 118),Z2219,Z2219⟩,⟨(R u63 Z3267 63),(R (R Z6899 u70 70) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩,⟨(R Z4712 u56 56),(R (R Z7729 u58 58) u94 94),(R Z4712 u56 56),(R Z4712 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4756,(R Z7765 u58 58),(R u65 Z23 65)⟩,⟨Z1236,(R (R Z5279 u38 38) u84 84),Z1236,Z1236⟩,⟨Z2326,Z6108,Z2326,Z2326⟩,⟨Z3325,(R (R (R Z6980 u28 28) u70 70) u118 118),Z3325,Z3325⟩⟩,⟨⟨Z249,Z4894,Z249,Z249⟩,⟨Z1506,(R Z5582 u124 124),Z1506,Z1506⟩,⟨(R u49 Z2512 49),(R (R Z6467 u28 28) u104 104),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3632,Z7146,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z517 15),(R Z5020 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1821,Z5738,Z1821,Z1821⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6643 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3854,(R (R Z7460 u58 58) u85 85),Z3854,Z3854⟩⟩,⟨⟨(R u79 Z752 79),Z5144,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2025 u104 104),Z5853,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3154 127),(R (R Z6822 u28 28) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨(R Z4460 u56 56),(R (R Z7665 u28 28) u118 118),(R Z4460 u56 56),(R Z4460 u56 56)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4780 u84 84),(R Z7803 u44 44),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1294,(R (R Z5311 u56 56) u84 84),Z1294,Z1294⟩,⟨Z2352,(R Z6152 u44 44),Z2352,Z2352⟩,⟨Z3418,(R (R (R Z7017 u44 44) u70 70) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z341 79),(R Z4913 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5640 u56 56),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2542 49),(R Z6520 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3670,(R Z7171 u58 58),Z3670,Z3670⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5044 u56 56) u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1858,(R (R Z5759 u38 38) u124 124),Z1858,Z1858⟩,⟨Z2855,(R (R Z6682 u44 44) u118 118),Z2855,Z2855⟩,⟨Z3885,(R (R Z7571 u28 28) u104 104),Z3885,Z3885⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5163 u38 38) u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u42 Z2089 42),Z5883,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R Z3226 u94 94),(R Z6843 u44 44),(R Z3226 u94 94),(R Z3226 u94 94)⟩,⟨(R Z4580 u56 56),(R Z7682 u28 28),(R Z4580 u56 56),(R Z4580 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4840 u38 38),(R (R Z7836 u44 44) u58 58),(R u65 Z129 65)⟩,⟨Z1369,(R (R Z5506 u56 56) u124 124),Z1369,Z1369⟩,⟨Z2389,(R (R Z6301 u28 28) u85 85),Z2389,Z2389⟩,⟨Z3498,(R Z7074 u85 85),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4936 u76 76) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5675 u38 38),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2624 113),Z6559,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3718,(R (R Z7348 u44 44) u94 94),Z3718,Z3718⟩⟩,⟨⟨Z688,(R (R Z5064 u38 38) u84 84),Z688,Z688⟩,⟨Z1899,(R Z5791 u38 38),Z1899,Z1899⟩,⟨Z2998,(R (R Z6720 u70 70) u94 94),Z2998,Z2998⟩,⟨(R Z4120 u76 76),(R Z7623 u44 44),(R Z4120 u76 76),(R Z4120 u76 76)⟩⟩,⟨⟨Z934,(R Z5188 u124 124),Z934,Z934⟩,⟨(R u42 Z2145 42),Z5996,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3253 127),(R Z6873 u58 58),(R u127 Z3253 127),(R u127 Z3253 127)⟩,⟨Z4648,(R (R Z7712 u94 94) u104 104),Z4648,Z4648⟩⟩⟩,⟨⟨⟨Z180,(R Z4865 u56 56),Z180,Z180⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z5541,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6402 u28 28),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3563,(R Z7118 u94 94),Z3563,Z3563⟩⟩,⟨⟨Z471,(R Z5001 u76 76),Z471,Z471⟩,⟨Z1788,Z5709,Z1788,Z1788⟩,⟨Z2685,(R Z6603 u104 104),Z2685,Z2685⟩,⟨Z3764,(R (R Z7430 u28 28) u85 85),Z3764,Z3764⟩⟩,⟨⟨(R u15 Z730 15),Z5114,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5813 u38 38),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u127 Z3062 127),(R (R Z6781 u28 28) u85 85),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R Z4216 u84 84),(R (R Z7645 u28 28) u104 104),(R Z4216 u84 84),(R Z4216 u84 84)⟩⟩,⟨⟨(R Z1048 u22 22),(R (R Z5255 u56 56) u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2235,(R Z6027 u58 58),Z2235,Z2235⟩,⟨(R u63 Z3274 63),(R (R (R Z6934 u28 28) u70 70) u85 85),(R u63 Z3274 63),(R u63 Z3274 63)⟩,⟨(R Z4733 u76 76),(R Z7734 u104 104),(R Z4733 u76 76),(R Z4733 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4762,(R Z7775 u58 58),(R u65 Z28 65)⟩,⟨Z1262,(R (R Z5284 u38 38) u84 84),Z1262,Z1262⟩,⟨Z2330,(R Z6124 u28 28),Z2330,Z2330⟩,⟨Z3352,(R (R Z6988 u70 70) u94 94),Z3352,Z3352⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4898 u56 56),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1513,(R Z5589 u38 38),Z1513,Z1513⟩,⟨(R u113 Z2525 113),(R (R Z6488 u28 28) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3641,(R (R Z7153 u44 44) u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5025 u38 38) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1828,(R Z5744 u56 56),Z1828,Z1828⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R Z6651 u58 58) u104 104),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3861,(R (R Z7468 u85 85) u104 104),Z3861,Z3861⟩⟩,⟨⟨(R u79 Z757 79),(R Z5148 u38 38),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2035,(R Z5857 u56 56),Z2035,Z2035⟩,⟨(R u127 Z3165 127),(R (R Z6827 u28 28) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,⟨Z4484,(R (R Z7670 u28 28) u104 104),Z4484,Z4484⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4809,(R (R Z7818 u44 44) u104 104),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1318,(R Z5440 u56 56),Z1318,Z1318⟩,⟨(R u42 Z2360 42),(R Z6162 u118 118),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3434,(R (R (R Z7021 u58 58) u70 70) u104 104),Z3434,Z3434⟩⟩,⟨⟨Z349,(R (R Z4919 u76 76) u124 124),Z349,Z349⟩,⟨(R Z1629 u28 28),(R Z5647 u56 56),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2570 113),(R (R Z6532 u58 58) u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3690,(R Z7299 u85 85),Z3690,Z3690⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5049 u76 76) u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1865 u104 104),Z5767,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2912,(R (R Z6688 u44 44) u58 58),Z2912,Z2912⟩,⟨Z4012,(R (R Z7577 u28 28) u58 58),Z4012,Z4012⟩⟩,⟨⟨(R u79 Z793 79),Z5168,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2102,(R Z5911 u94 94),Z2102,Z2102⟩,⟨(R u63 Z3233 63),(R Z6847 u58 58),(R u63 Z3233 63),(R u63 Z3233 63)⟩,⟨(R Z4604 u38 38),(R (R Z7686 u28 28) u58 58),(R Z4604 u38 38),(R Z4604 u38 38)⟩⟩⟩,⟨⟨⟨Z146,Z4848,(R (R Z7844 u44 44) u118 118),Z146⟩,⟨Z1381,Z5521,Z1381,Z1381⟩,⟨(R Z2396 u106 106),(R Z6317 u85 85),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3512,(R Z7095 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z437 65),(R Z4969 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1735 u38 38),(R Z5684 u56 56),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2635 113),(R Z6567 u58 58),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3735,(R Z7361 u58 58),Z3735,Z3735⟩⟩,⟨⟨Z693,(R Z5069 u84 84),Z693,Z693⟩,⟨Z1906,(R Z5795 u38 38),Z1906,Z1906⟩,⟨(R (R Z3014 u106 106) u124 124),(R Z6736 u28 28),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩,⟨Z4136,(R (R Z7632 u58 58) u118 118),Z4136,Z4136⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z5192 u124 124),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R (R (R u42 Z2162 42) u44 44) u58 58),(R Z6003 u104 104),(R (R (R u42 Z2162 42) u44 44) u58 58),(R (R (R u42 Z2162 42) u44 44) u58 58)⟩,⟨(R u127 Z3257 127),(R Z6879 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩,⟨Z4692,(R (R (R Z7716 u94 94) u104 104) u118 118),Z4692,Z4692⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4870 u38 38),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1452,(R Z5553 u38 38),Z1452,Z1452⟩,⟨(R Z2477 u44 44),Z6416,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3589,(R (R Z7126 u94 94) u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u42 Z478 42),(R Z5006 u76 76),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1798,Z5716,Z1798,Z1798⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6612 u44 44),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3773,(R (R Z7436 u85 85) u94 94),Z3773,Z3773⟩⟩,⟨⟨(R u15 Z737 15),Z5127,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z5823,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R (R Z3093 u28 28) u58 58),(R (R Z6786 u85 85) u104 104),(R (R Z3093 u28 28) u58 58),(R (R Z3093 u28 28) u58 58)⟩,⟨(R Z4336 u38 38),(R Z7649 u28 28),(R Z4336 u38 38),(R Z4336 u38 38)⟩⟩,⟨⟨(R u88 Z1161 88),(R Z5260 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2240,(R (R Z6054 u28 28) u70 70),Z2240,Z2240⟩,⟨(R u127 Z3298 127),(R (R (R Z6945 u58 58) u70 70) u85 85),(R u127 Z3298 127),(R u127 Z3298 127)⟩,⟨(R Z4739 u76 76),(R Z7743 u44 44),(R Z4739 u76 76),(R Z4739 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4766 u124 124),(R Z7786 u58 58),Z35⟩,⟨Z1268,(R Z5302 u84 84),Z1268,Z1268⟩,⟨Z2342,Z6132,Z2342,Z2342⟩,⟨Z3375,(R (R Z6994 u70 70) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z308 15),(R Z4902 u56 56),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1525 u22 22),(R Z5606 u124 124),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2530 113),(R Z6496 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3647,(R (R Z7157 u58 58) u104 104),Z3647,Z3647⟩⟩,⟨⟨(R Z586 u28 28),(R Z5030 u76 76),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1837,(R (R Z5750 u56 56) u124 124),Z1837,Z1837⟩,⟨(R u127 Z2837 127),Z6660,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3868,(R (R (R Z7472 u85 85) u104 104) u118 118),Z3868,Z3868⟩⟩,⟨⟨(R u15 Z761 15),(R Z5154 u56 56),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z2051 u38 38) u56 56),(R Z5863 u56 56),(R (R Z2051 u38 38) u56 56),(R (R Z2051 u38 38) u56 56)⟩,⟨Z3192,(R (R Z6834 u44 44) u94 94),Z3192,Z3192⟩,⟨(R Z4504 u56 56),(R Z7674 u28 28),(R Z4504 u56 56),(R Z4504 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4817 u38 38),(R (R (R Z7825 u44 44) u104 104) u118 118),(R u1 Z104 1)⟩,⟨(R u82 Z1328 82),(R Z5464 u38 38),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R Z2372 u38 38),(R Z6246 u28 28),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3452,(R (R (R Z7030 u44 44) u58 58) u70 70),Z3452,Z3452⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4927 u76 76) u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u88 Z1650 88),Z5659,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6540,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3696,(R (R Z7336 u28 28) u104 104),Z3696,Z3696⟩⟩,⟨⟨(R u79 Z657 79),(R Z5053 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1869 u104 104),(R Z5781 u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2946 113),(R Z6700 u58 58),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨(R Z4052 u76 76),Z7594,(R Z4052 u76 76),(R Z4052 u76 76)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5178,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2125,(R Z5951 u58 58),Z2125,Z2125⟩,⟨(R u63 Z3241 63),(R Z6855 u58 58),(R u63 Z3241 63),(R u63 Z3241 63)⟩,⟨(R (R Z4612 u38 38) u56 56),(R Z7694 u94 94),(R (R Z4612 u38 38) u56 56),(R (R Z4612 u38 38) u56 56)⟩⟩⟩,⟨⟨⟨Z158,Z4855,(R (R Z7852 u58 58) u118 118),Z158⟩,⟨Z1389,(R Z5530 u124 124),Z1389,Z1389⟩,⟨Z2401,(R Z6328 u85 85),Z2401,Z2401⟩,⟨Z3521,(R Z7108 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4976 u56 56) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1760 u106 106),(R Z5700 u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2655,(R Z6576 u104 104),Z2655,Z2655⟩,⟨Z3746,(R Z7387 u58 58),Z3746,Z3746⟩⟩,⟨⟨Z710,Z5092,Z710,Z710⟩,⟨Z1913,(R (R Z5805 u38 38) u124 124),Z1913,Z1913⟩,⟨Z3018,(R Z6741 u104 104),Z3018,Z3018⟩,⟨Z4152,(R (R (R Z7636 u28 28) u94 94) u104 104),Z4152,Z4152⟩⟩,⟨⟨Z980,(R Z5225 u84 84),Z980,Z980⟩,⟨(R Z2212 u44 44),(R Z6012 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3261 127),(R (R Z6889 u28 28) u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩,⟨(R Z4700 u56 56),(R (R Z7724 u44 44) u94 94),(R Z4700 u56 56),(R Z4700 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4874 u38 38) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1492,(R Z5558 u38 38),Z1492,Z1492⟩,⟨Z2493,(R Z6430 u44 44),Z2493,Z2493⟩,⟨Z3613,Z7134,Z3613,Z3613⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z5010 u76 76) u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1809,(R Z5721 u38 38),Z1809,Z1809⟩,⟨(R u49 Z2701 49),(R Z6627 u58 58),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3799,(R (R (R Z7443 u58 58) u85 85) u94 94),Z3799,Z3799⟩⟩,⟨⟨(R u79 Z744 79),(R Z5135 u56 56),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1989,(R Z5829 u56 56),Z1989,Z1989⟩,⟨(R (R (R Z3097 u28 28) u44 44) u58 58),Z6808,(R (R (R Z3097 u28 28) u44 44) u58 58),(R (R (R Z3097 u28 28) u44 44) u58 58)⟩,⟨Z4375,(R Z7654 u28 28),Z4375,Z4375⟩⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R Z5267 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6080 u70 70),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3317,(R (R (R Z6971 u28 28) u70 70) u94 94),Z3317,Z3317⟩,⟨(R Z4745 u76 76),(R (R Z7752 u104 104) u118 118),(R Z4745 u76 76),(R Z4745 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30151 ok30151)
