import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s22845 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112163608395811) (lf 90117) (lf 90117)) (node (lf 1368227) (lf 9298122889031309770816) (lf 1368227) (lf 1368227)) (node (lf 113813078204559) (lf 120952453726216) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880279) (lf 16375513168) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624254603) (lf 112159850397712) (lf 13624254603) (lf 13624254603)) (node (lf 1974417) (lf 108858027065352) (lf 1974417) (lf 1974417)) (node (lf 48934106603545) (lf 7748461254658811691028) (lf 48934106603545) (lf 48934106603545)) (lf 3187075)) (node (node (lf 14161240211) (lf 7379481341585722294300) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 13154902084) (lf 1531963) (lf 1531963)) (node (lf 1597603) (lf 7748515306650433257508) (lf 1597603) (lf 1597603)) (lf 3350935)) (node (node (lf 14698111115) (lf 918844287226544180) (lf 14698111115) (lf 14698111115)) (node (lf 44535120453701) (lf 828752495148040200) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676941) (lf 115460666966066) (lf 15906676941) (lf 15906676941)) (lf 3260781))) (node (node (node (lf 1335435) (lf 131955086876784) (lf 1335435) (lf 1335435)) (node (lf 1035927981061849222) (lf 1135017065582329928) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50033483997203) (lf 6789068428839538032652) (lf 50033483997203) (lf 50033483997203)) (node (lf 8389615707) (lf 891820485338775620) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731940491) (lf 85767544340504) (lf 9731940491) (lf 9731940491)) (node (lf 8929061901273753084066) (lf 909804096918732812) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 138003542139083) (lf 8117450179329202356244) (lf 138003542139083) (lf 138003542139083)) (lf 3375377)) (node (node (lf 99516339626131) (lf 918836589034422300) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564847) (lf 972885278027612228) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 8117513238520078680100) (lf 16443547845) (lf 16443547845)) (lf 3227975)) (node (node (lf 88521223348365) (lf 9298086853637220974644) (lf 88521223348365) (lf 88521223348365)) (node (lf 57730333810761) (lf 91266444738568) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911023) (lf 118759604551736) (lf 16040911023) (lf 16040911023)) (lf 3187075))) (node (node (node (lf 10000375941) (lf 981863889643962384) (lf 10000375941) (lf 10000375941)) (node (lf 10994736874783047434250) (lf 1135024767532761174) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51132995625029) (lf 9395896332) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727329366109) (lf 1098986069003403332) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 9731956871) (lf 900819985864507416) (lf 9731956871) (lf 9731956871)) (node (lf 101716973625493) (lf 81370840555540) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832853197) (lf 9003074038853966594068) (lf 14832853197) (lf 14832853197)) (lf 3375389)) (node (node (lf 12282159239) (lf 112160655704092) (lf 12282159239) (lf 12282159239)) (node (lf 1728707) (lf 1062960569982378058) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 828753597881057318) (lf 7315742795) (lf 7315742795)) (lf 3293521)) (node (node (lf 778267) (lf 7896107283534492270646) (lf 778267) (lf 778267)) (node (lf 99740291233317385788735498) (lf 891813885987192840) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986896947) (lf 1062950674377605176) (lf 7986896947) (lf 7986896947)) (lf 107215269134360))) (node (node (node (lf 13356032135) (lf 8855247882485865283600) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 12818571272) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102762089264516544363790356) (lf 8117306064141126238228) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1056863) (lf 9002984000946279481426) (lf 1056863) (lf 1056863))) (node (node (lf 10035389081661512728584) (lf 1080973869248479256) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9076653868811560468630) (lf 1062954526426628132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1769632) (lf 828752496758816804) (lf 1769632) (lf 1769632)) (lf 3326245)) (node (node (lf 1269787) (lf 8855337970971087274030) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768226848834) (lf 9395339272) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1639371844329750628) (lf 828755795293700138) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3473755)) (node (node (lf 2214830105) (lf 8855337980866691924032) (lf 2214830105) (lf 2214830105)) (node (lf 130306960629957) (lf 891820483057057800) (lf 130306960629957) (lf 130306960629957)) (node (lf 112434676543674628493180980) (lf 111063962566726) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 900827139535339566)))) (node (node (node (node (lf 155655) (lf 927851487487967304) (lf 155655) (lf 155655)) (node (lf 10773348927598900822020) (lf 927853686846767176) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130855776862350) (lf 972892974139195400) (lf 130855776862350) (lf 130855776862350)) (node (lf 16577650871) (lf 120960775323736) (lf 16577650871) (lf 16577650871))) (node (node (lf 13624369291) (lf 7896134284241535614992) (lf 13624369291) (lf 13624369291)) (node (lf 32439150206995) (lf 120952655151112) (lf 32439150206995) (lf 32439150206995)) (node (lf 12691760790363645214744) (lf 9002839851673342902292) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3285391)) (node (node (lf 15944596496403) (lf 7084360458003596869660) (lf 15944596496403) (lf 15944596496403)) (node (lf 138001260109979) (lf 778320) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852597349) (lf 9002893903664964468772) (lf 7852597349) (lf 7852597349)) (lf 3473729)) (node (node (lf 15944730714125) (lf 8043681235024925491252) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933703852103) (lf 90165322481672) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584211051) (lf 129754318340146) (lf 7584211051) (lf 7584211051)) (lf 3375473))) (node (node (node (lf 7158066364012550996100) (lf 117660831105108) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046750245) (lf 9298140907827865796680) (lf 7046750245) (lf 7046750245)) (node (lf 102158438020456222141603906) (lf 7748371178268217606156) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980599027) (lf 107759119499332) (lf 16980599027) (lf 16980599027))) (node (node (lf 112710479126669) (lf 95663149137944) (lf 112710479126669) (lf 112710479126669)) (node (lf 1482805) (lf 76972794044428) (lf 1482805) (lf 1482805)) (node (lf 138003407855771) (lf 972858889278717972) (lf 138003407855771) (lf 138003407855771)) (lf 3522833)) (node (node (lf 98966516703378) (lf 7600923335263932383260) (lf 98966516703378) (lf 98966516703378)) (node (lf 11806492703664705568800) (lf 1062957271447494724) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892455) (lf 972867686445547556) (lf 1892455) (lf 1892455)) (lf 3195211)) (node (node (lf 720662262378037388) (lf 1135006070466052148) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 99135754527523827993837576) (lf 882798990016725000) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 62129856946281) (lf 7305793459875714990136) (lf 62129856946281) (lf 62129856946281)) (lf 3539325))) (node (node (node (lf 13221666949) (lf 7084252365015470014480) (lf 13221666949) (lf 13221666949)) (node (lf 15772115115) (lf 1080977167783460942) (lf 15772115115) (lf 15772115115)) (node (lf 46734814781461) (lf 129751768203276) (lf 46734814781461) (lf 46734814781461)) (node (lf 139105067245805) (lf 108858631127110) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 13892706443) (lf 102260219002904) (lf 13892706443) (lf 13892706443)) (node (lf 1098979476296319124) (lf 882810541331480612) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16980353229) (lf 7969741127546529169444) (lf 16980353229) (lf 16980353229)) (lf 3490077)) (node (node (lf 13745439023113) (lf 927827290783072284) (lf 13745439023113) (lf 13745439023113)) (node (lf 97926681115941660810297348) (lf 1062964968028889170) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16846266603) (lf 11140923430) (lf 16846266603) (lf 16846266603)) (lf 3227987)) (node (node (lf 86441664369572614215221262) (lf 864793388674187322) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129207314800843) (lf 101162049536008) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846332147) (lf 8707836081472738623544) (lf 16846332147) (lf 16846332147)) (lf 13086916632))) (node (node (node (lf 1677795333) (lf 918839886764048400) (lf 1677795333) (lf 1677795333)) (node (lf 16040452267) (lf 76972189384712) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151126) (lf 91269397528596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974959) (lf 1098993765584797778) (lf 974959) (lf 974959))) (node (node (lf 87970662170764) (lf 117661435084824) (lf 87970662170764) (lf 87970662170764)) (node (lf 31339772813337) (lf 860285396771553322) (lf 31339772813337) (lf 31339772813337)) (node (lf 942187) (lf 107763145932836) (lf 942187) (lf 942187)) (lf 3309867)) (node (node (lf 6107144219) (lf 981880382318870574) (lf 6107144219) (lf 6107144219)) (node (lf 118211393167559) (lf 801722100888010760) (lf 118211393167559) (lf 118211393167559)) (node (lf 139104396091627) (lf 111062083518506) (lf 139104396091627) (lf 139104396091627)) (lf 3244381)) (node (node (lf 4362346521) (lf 1080976073640771648) (lf 4362346521) (lf 4362346521)) (node (lf 1062970472097464516) (lf 990899676335603720) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16980549861) (lf 129755660517446) (lf 16980549861) (lf 16980549861)) (lf 878307492667850806)))) (node (node (node (node (lf 1138821) (lf 981894680869027912) (lf 1138821) (lf 1138821)) (node (lf 3691372583) (lf 1080976074177642568) (lf 3691372583) (lf 3691372583)) (node (lf 62127843434513) (lf 1098993765584617480) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443449529) (lf 14764802140) (lf 16443449529) (lf 16443449529))) (node (node (lf 15944059559947) (lf 8043744265628499492880) (lf 15944059559947) (lf 15944059559947)) (node (lf 63225878437907) (lf 134153237331976) (lf 63225878437907) (lf 63225878437907)) (node (lf 1777865) (lf 115458653700116) (lf 1777865) (lf 1777865)) (lf 3211529)) (node (node (lf 46731190542357) (lf 810733700471226396) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126004372998013082) (lf 852031) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7315693637) (lf 891802893152731172) (lf 7315693637) (lf 7315693637)) (lf 3178821)) (node (node (lf 85837127537679366701088780) (lf 112162266316852) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 48933166964745) (lf 90166933094408) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449731119) (lf 9002902918560800620594) (lf 7449731119) (lf 7449731119)) (lf 3539315))) (node (node (node (lf 2483101701) (lf 810727101253746704) (lf 2483101701) (lf 2483101701)) (node (lf 3825508361) (lf 981897982155374670) (lf 3825508361) (lf 3825508361)) (node (lf 1089990970954113218) (lf 93467883945996) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315739) (lf 945863680867319876) (lf 16846315739) (lf 16846315739))) (node (node (lf 7526974222789667537028) (lf 112162266054680) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64324987412501) (lf 860285395295158292) (lf 64324987412501) (lf 64324987412501)) (node (lf 1126020317460381850) (lf 945837292588253204) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3293461)) (node (node (lf 1237015) (lf 918844285615931420) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 108864469794886) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 1098968476817358884) (lf 16040911047) (lf 16040911047)) (lf 3342667)) (node (node (lf 990878240020267148) (lf 9298239976024551850036) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13490503876) (lf 11945787400) (lf 13490503876) (lf 13490503876)) (node (lf 13577380161132323242064) (lf 8117450199120411656248) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 79167186206736))) (node (node (node (lf 1543577607) (lf 8043483056850111528976) (lf 1543577607) (lf 1543577607)) (node (lf 1941675) (lf 9298140911126400680014) (lf 1941675) (lf 1941675)) (node (lf 51133264076821) (lf 6789140490831622602772) (lf 51133264076821) (lf 51133264076821)) (node (lf 1139548161054703836) (lf 972888577166475338) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 7600842263877932630150) (lf 105558753935384) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407855638) (lf 909832139095752740) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778331) (lf 7231889378995314442276) (lf 778331) (lf 778331)) (lf 3473695)) (node (node (lf 48929945329673) (lf 1080949679992766492) (lf 48929945329673) (lf 48929945329673)) (node (lf 125907840311429) (lf 120953259155548) (lf 125907840311429) (lf 125907840311429)) (node (lf 16846250187) (lf 7969876236634862157862) (lf 16846250187) (lf 16846250187)) (lf 3359063)) (node (node (lf 1564833) (lf 963882482926272570) (lf 1564833) (lf 1564833)) (node (lf 8634058123378647646346) (lf 13556596744) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577880243) (lf 111063828348996) (lf 16577880243) (lf 16577880243)) (lf 810733698323603484))) (node (node (node (lf 4899151881) (lf 8043645186436697161744) (lf 4899151881) (lf 4899151881)) (node (lf 8781505959233624260750) (lf 90166329114632) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116164807) (lf 6789167512429386874900) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056383) (lf 1098999263142936668) (lf 2056383) (lf 2056383))) (node (node (lf 5570453523) (lf 113255335444504) (lf 5570453523) (lf 5570453523)) (node (lf 4362543157) (lf 1062942977796333610) (lf 4362543157) (lf 4362543157)) (node (lf 1990885) (lf 115459727441956) (lf 1990885) (lf 1990885)) (lf 3457327)) (node (node (lf 6107389979) (lf 7379517383576880857140) (lf 6107389979) (lf 6107389979)) (node (lf 127008023109831) (lf 81369229328392) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726093) (lf 134151828045866) (lf 15906726093) (lf 15906726093)) (lf 3162467)) (node (node (lf 1319069) (lf 8043708263219759530048) (lf 1319069) (lf 1319069)) (node (lf 8707854107422429315212) (lf 108857020432392) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135041812513980596) (lf 13556842570) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 112163072270400)))) (node (node (node (node (lf 1138823) (lf 1135017070347386952) (lf 1138823) (lf 1138823)) (node (lf 127005875298439) (lf 9298086864632337252424) (lf 127005875298439) (lf 127005875298439)) (node (lf 12396716465226540187664) (lf 1098997064119549960) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16510550200) (lf 16375513192) (lf 16510550200) (lf 16510550200))) (node (node (lf 1206973497100812292) (lf 819740897712504856) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 133602945179827) (lf 765688908842614796) (lf 133602945179827) (lf 133602945179827)) (node (lf 104576584825608357357895706) (lf 129752305074196) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3244301)) (node (node (lf 83418980840616371656237074) (lf 9297969746852769595420) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 516143) (lf 16375513183) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 945846087204864036) (lf 6778560549) (lf 6778560549)) (lf 3293509)) (node (node (lf 10478164982626875768844) (lf 927840484922605620) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 44535120437257) (lf 11140382728) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194287) (lf 1098976173398753330) (lf 16175194287) (lf 16175194287)) (lf 3309941))) (node (node (node (lf 4630618117) (lf 112159849906192) (lf 4630618117) (lf 4630618117)) (node (lf 1333096278577676296) (lf 119860458373204) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 51133264076883) (lf 828739304229896204) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846119099) (lf 9002983993249698086980) (lf 16846119099) (lf 16846119099))) (node (node (lf 3154255887) (lf 981883680853491736) (lf 3154255887) (lf 3154255887)) (node (lf 101716973740197) (lf 909808494965243924) (lf 101716973740197) (lf 101716973740197)) (node (lf 68725718605853) (lf 9002983966861419020308) (lf 68725718605853) (lf 68725718605853)) (lf 3424537)) (node (node (lf 5838659591) (lf 8043681221830785957916) (lf 5838659591) (lf 5838659591)) (node (lf 680003) (lf 972888576562495562) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 97867675353126) (lf 15503777959) (lf 15503777959)) (lf 3178833)) (node (node (lf 270351) (lf 7600923349557583544374) (lf 270351) (lf 270351)) (node (lf 12175328519692063694914) (lf 1062947375842476040) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175186156) (lf 891813888269008952) (lf 16175186156) (lf 16175186156)) (lf 900799095143686160))) (node (node (node (lf 11208351879) (lf 7600869285471334072336) (lf 11208351879) (lf 11208351879)) (node (lf 1941645) (lf 1080983764853276756) (lf 1941645) (lf 1941645)) (node (lf 64327672045637) (lf 7453223277486374420500) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104597410012) (lf 1098999263142838352) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 44531361882121) (lf 112163608395800) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802102669479) (lf 972867685841567780) (lf 135802102669479) (lf 135802102669479)) (node (lf 1802456) (lf 7305712384087305895972) (lf 1802456) (lf 1802456)) (lf 3195173)) (node (node (lf 84628054252200188107210772) (lf 864786791604420654) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1026930679425286276) (lf 666609712007053320) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68727060930667) (lf 9002956955159259398182) (lf 68727060930667) (lf 68727060930667)) (lf 3227993)) (node (node (lf 1237135) (lf 7600959383852160712768) (lf 1237135) (lf 1237135)) (node (lf 112713566560397) (lf 14764703752) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224480056519836713138) (lf 120959433146436) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 112160655302684))) (node (node (node (lf 2885787659) (lf 900799095949033488) (lf 2885787659) (lf 2885787659)) (node (lf 16174817455) (lf 778248) (lf 16174817455) (lf 16174817455)) (node (lf 1108004270018969750) (lf 7305712375291212873748) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 8658067569)) (node (node (lf 14161191059) (lf 138546787287064) (lf 14161191059) (lf 14161191059)) (node (lf 12416639157) (lf 945860937054306354) (lf 12416639157) (lf 12416639157)) (node (lf 1892547) (lf 129753378816036) (lf 1892547) (lf 1892547)) (lf 3424567)) (node (node (lf 14698127515) (lf 837768492375031860) (lf 14698127515) (lf 14698127515)) (node (lf 8486430125394151096454) (lf 81370839941128) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980517101) (lf 972870984980430890) (lf 16980517101) (lf 16980517101)) (lf 3309929)) (node (node (lf 319523) (lf 1080969471202066496) (lf 319523) (lf 319523)) (node (lf 44535523139599) (lf 1098987168514752520) (lf 44535523139599) (lf 44535523139599)) (node (lf 2023667) (lf 14496235600) (lf 2023667) (lf 2023667)) (lf 963877535526600768))))) (node (node (node (node (node (lf 155653) (lf 112163609141320) (lf 155653) (lf 155653)) (node (lf 1400995) (lf 8855419045659984740416) (lf 1400995) (lf 1400995)) (node (lf 130855776895174) (lf 6979977224) (lf 130855776895174) (lf 130855776895174)) (node (lf 16577880247) (lf 120960372670546) (lf 16577880247) (lf 16577880247))) (node (node (lf 11476787339) (lf 981896878617214992) (lf 11476787339) (lf 11476787339)) (node (lf 131954281660560) (lf 111057050353672) (lf 131954281660560) (lf 131954281660560)) (node (lf 48934106505241) (lf 8117396136133673811988) (lf 48934106505241) (lf 48934106505241)) (lf 3195139)) (node (node (lf 14161436819) (lf 918829991964557340) (lf 14161436819) (lf 14161436819)) (node (lf 11585104751532957909018) (lf 13154115652) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8929278100447367282850) (lf 7969876235535350530084) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375425)) (node (node (lf 14698373275) (lf 7600959377255090946100) (lf 14698373275) (lf 14698373275)) (node (lf 48933166964805) (lf 11006148616) (lf 48933166964805) (lf 48933166964805)) (node (lf 16980484301) (lf 118759201898546) (lf 16980484301) (lf 16980484301)) (lf 3309933))) (node (node (node (lf 1597579) (lf 963883580894396494) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 8043744296414825070664) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 63228026216531) (lf 81373255860236) (lf 63228026216531) (lf 63228026216531)) (node (lf 8389615675) (lf 9002902928456405270596) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537246859) (lf 1080949679992307736) (lf 10537246859) (lf 10537246859)) (node (lf 8929043885775664726162) (lf 945832893937762316) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510733373595) (lf 882786897804951572) (lf 121510733373595) (lf 121510733373595)) (lf 3408145)) (node (node (lf 99516339626117) (lf 837755298235498524) (lf 99516339626117) (lf 99516339626117)) (node (lf 1581121) (lf 990899676537126980) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 945846088681275428) (lf 16443547813) (lf 16443547813)) (lf 3260743)) (node (node (lf 121506840682645) (lf 963869282075836468) (lf 121506840682645) (lf 121506840682645)) (node (lf 48933703852041) (lf 1098969576328445960) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040714415) (lf 120958627840056) (lf 16040714415) (lf 16040714415)) (lf 3219847))) (node (node (node (lf 11074117765) (lf 1080943082922508304) (lf 11074117765) (lf 11074117765)) (node (lf 10994736881380117200906) (lf 1080983771027472474) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327672045651) (lf 118756651761676) (lf 64327672045651) (lf 64327672045651)) (node (lf 14020102025499227619436) (lf 9003074065242245660740) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 11745239183) (lf 112162400288792) (lf 11745239183) (lf 11745239183)) (node (lf 134702591025317) (lf 1062930883168428052) (lf 134702591025317) (lf 134702591025317)) (node (lf 16980353243) (lf 6789149506826970382372) (lf 16980353243) (lf 16980353243)) (lf 3391773)) (node (node (lf 14429642887) (lf 963882480913006620) (lf 14429642887) (lf 14429642887)) (node (lf 1613893) (lf 972892974609006674) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 8707691956389057855526) (lf 7315742763) (lf 7315742763)) (lf 3342673)) (node (node (lf 188431) (lf 8855337975369133785142) (lf 188431) (lf 188431)) (node (lf 120410416455883) (lf 909828284765110280) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255332435) (lf 7969939296925250109496) (lf 8255332435) (lf 8255332435)) (lf 109964249595928))) (node (node (node (lf 891803995751956615) (lf 9297969740255699828752) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 11142328850567594819598) (lf 107764958093380) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761367) (lf 738671709728833556) (lf 1761367) (lf 1761367)) (node (lf 1007735) (lf 990907373722501202) (lf 1007735) (lf 1007735))) (node (node (lf 10035389081661512712200) (lf 1135017065582231576) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1515577) (lf 1062939679261450276) (lf 1515577) (lf 1515577)) (node (lf 876645) (lf 7969822192339821985828) (lf 876645) (lf 876645)) (lf 3375401)) (node (node (lf 1946378259) (lf 112161863663662) (lf 1946378259) (lf 1946378259)) (node (lf 98530627489893313900199942) (lf 972854491231649800) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1639378441600868458) (lf 7969822195638356869162) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3490139)) (node (node (lf 2214830097) (lf 9298059838636526469184) (lf 2214830097) (lf 2214830097)) (node (lf 121509793800333) (lf 107757508788232) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980549875) (lf 13288210502) (lf 16980549875) (lf 16980549875)) (lf 95663149137955)))) (node (node (node (node (lf 155659) (lf 109956800512067) (lf 155659) (lf 155659)) (node (lf 12148056197) (lf 112163608494152) (lf 12148056197) (lf 12148056197)) (node (lf 1071970524325265550) (lf 990907372917112840) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577896665) (lf 14496366680) (lf 16577896665) (lf 16577896665))) (node (node (lf 13624500363) (lf 8043708236831480463376) (lf 13624500363) (lf 13624500363)) (node (lf 63225878454323) (lf 12818645000) (lf 63225878454323) (lf 63225878454323)) (node (lf 14564384969) (lf 107762072190996) (lf 14564384969) (lf 14564384969)) (lf 3293443)) (node (node (lf 29139004465171) (lf 7379508363183486566428) (lf 29139004465171) (lf 29139004465171)) (node (lf 855786745484361882) (lf 14093639762) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7047258181) (lf 891802891542118436) (lf 7047258181) (lf 7047258181)) (lf 3506497)) (node (node (lf 18143888187405) (lf 8855337974269622157364) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729796874311) (lf 945846087204503560) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584211047) (lf 134152364916786) (lf 7584211047) (lf 7584211047)) (lf 3457393))) (node (node (node (lf 1089541) (lf 1080981571400237142) (lf 1089541) (lf 1089541)) (node (lf 3825524745) (lf 9298239987019668127816) (lf 3825524745) (lf 3825524745)) (node (lf 102158438002440724053245970) (lf 9002749775282748817420) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980599019) (lf 1098986069003206724) (lf 16980599019) (lf 16980599019))) (node (node (lf 13758505101) (lf 819754091852234776) (lf 13758505101) (lf 13758505101)) (node (lf 64325255864371) (lf 1062926485121916940) (lf 64325255864371) (lf 64325255864371)) (node (lf 990912328639266970) (lf 1098959680724140052) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195157)) (node (node (lf 98966046916740) (lf 864776895999770652) (lf 98966046916740) (lf 98966046916740)) (node (lf 1441222253865320480) (lf 909835982755938374) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7047274567) (lf 9002983975657512042532) (lf 7047274567) (lf 7047274567)) (lf 3244363)) (node (node (lf 8117288054694580748428) (lf 8043744285419708792884) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 119310502125765) (lf 93463857414152) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129722695761) (lf 882806687403638840) (lf 62129722695761) (lf 62129722695761)) (lf 3359103))) (node (node (node (lf 13221798021) (lf 7379400270195359711248) (lf 13221798021) (lf 13221798021)) (node (lf 8633913991695749628042) (lf 8043744299713359953998) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135158293) (lf 134149814779916) (lf 64327135158293) (lf 64327135158293)) (node (lf 139105067245789) (lf 945864780378947654) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 11745222791) (lf 900825483422728216) (lf 11745222791) (lf 11745222791)) (node (lf 1098977826827436180) (lf 882795693293994020) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832738461) (lf 747687705076613156) (lf 14832738461) (lf 14832738461)) (lf 3522845)) (node (node (lf 48929945346057) (lf 7896134290838605381660) (lf 48929945346057) (lf 48929945346057)) (node (lf 11953940565910645915652) (lf 990910671653404760) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726091) (lf 129753513033766) (lf 15906726091) (lf 15906726091)) (lf 3277139)) (node (node (lf 1319067) (lf 918844287629197370) (lf 1319067) (lf 1319067)) (node (lf 8634058124478226456770) (lf 1062950674377408520) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16443662547) (lf 1062950674377801784) (lf 16443662547) (lf 16443662547)) (lf 117658683621400))) (node (node (node (lf 1677860873) (lf 7600923328666862616592) (lf 1677860873) (lf 1677860873)) (node (lf 11745419407) (lf 105013292728328) (lf 11745419407) (lf 11745419407)) (node (lf 103367511432038939215052822) (lf 7231871355800711905300) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 115457138689183988937637950) (lf 9003002018643323879512) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1204243) (lf 119860458373144) (lf 1204243) (lf 1204243)) (node (lf 4362543159) (lf 11409285162) (lf 4362543159) (lf 4362543159)) (node (lf 106994141370981130044981282) (lf 108862657576996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326251)) (node (node (lf 3959644179) (lf 1080959575597416494) (lf 3959644179) (lf 3959644179)) (node (lf 127007486189767) (lf 828743699054886920) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175177963) (lf 11409162282) (lf 16175177963) (lf 16175177963)) (lf 3277149)) (node (node (lf 4362346513) (lf 1135019269169315904) (lf 4362346513) (lf 4362346513)) (node (lf 990904631520952460) (lf 107759119400968) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16980549813) (lf 134153707094086) (lf 16980549813) (lf 16980549813)) (lf 900827140072210486)))) (node (node (node (node (lf 1204357) (lf 981894683016511560) (lf 1204357) (lf 1204357)) (node (lf 100617059360903) (lf 1135019269706186824) (lf 100617059360903) (lf 100617059360903)) (node (lf 62127843385361) (lf 990910671452045320) (lf 62127843385361) (lf 62127843385361)) (node (lf 16510779608) (lf 129757136912476) (lf 16510779608) (lf 16510779608))) (node (node (lf 15944059559941) (lf 8855419019271705673744) (lf 15944059559941) (lf 15944059559941)) (node (lf 92487031301390908245950482) (lf 666609717040283660) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1794139) (lf 118757188632596) (lf 1794139) (lf 1794139)) (lf 3227913)) (node (node (lf 46732801155093) (lf 7896017197248293535772) (lf 46732801155093) (lf 46732801155093)) (node (lf 532543) (lf 1564776) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 9002902910864219226148) (lf 7315693605) (lf 7315693605)) (lf 3195205)) (node (node (lf 10478164982626875818004) (lf 963882482523619380) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 57729259986953) (lf 1098968476816801800) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194347) (lf 97863514849330) (lf 16175194347) (lf 16175194347)) (lf 3178869))) (node (node (node (lf 4630585349) (lf 837748699420622864) (lf 4630585349) (lf 4630585349)) (node (lf 7046897701) (lf 1080977173957705806) (lf 7046897701) (lf 7046897701)) (node (lf 981902380672499858) (lf 97865930522636) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315707) (lf 9002956971651933814852) (lf 16846315707) (lf 16846315707))) (node (node (lf 1171471) (lf 927840484519739416) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 12819005460) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810525) (lf 9002956945263654748180) (lf 1810525) (lf 1810525)) (lf 3326229)) (node (node (lf 1677910023) (lf 7600959364060951412764) (lf 1677910023) (lf 1677910023)) (node (lf 565315) (lf 108858631249990) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 9003074047650059616292) (lf 16040911015) (lf 16040911015)) (lf 3359055)) (node (node (lf 990879889489035404) (lf 918836590779252790) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14497161414) (lf 882803388063301640) (lf 14497161414) (lf 14497161414)) (node (lf 13577380161132323209296) (lf 882806689014251576) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 79169333690384))) (node (node (node (lf 2617319431) (lf 783705505637187600) (lf 2617319431) (lf 2617319431)) (node (lf 15906201741) (lf 981902372551442516) (lf 15906201741) (lf 15906201741)) (node (lf 64327403610181) (lf 90169885884436) (lf 64327403610181) (lf 64327403610181)) (node (lf 139105000128748) (lf 990907372917112912) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1187857) (lf 981890277923356696) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 909817291058266148) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778327) (lf 7748398213060121411620) (lf 778327) (lf 778327)) (lf 3490079)) (node (node (lf 48932092846089) (lf 1134992876326518812) (lf 48932092846089) (lf 48932092846089)) (node (lf 1026932878649893058) (lf 1062970465587028060) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16846250155) (lf 9002893904764476096550) (lf 16846250155) (lf 16846250155)) (lf 3408215)) (node (node (lf 1269911) (lf 927843783457488954) (lf 1269911) (lf 1269911)) (node (lf 8634058124478159274122) (lf 655368) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315731) (lf 13153992772) (lf 16846315731) (lf 16846315731)) (lf 810733699330375708))) (node (node (node (lf 79791760533807327459983364) (lf 8855301925681393827856) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1581231) (lf 105015306240008) (lf 1581231) (lf 1581231)) (node (lf 1108004270019068102) (lf 93468420816916) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2023663) (lf 1099008059235991656) (lf 2023663) (lf 2023663))) (node (node (lf 10134659219) (lf 963883575726948376) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542169) (lf 860288695843356722) (lf 35737953542169) (lf 35737953542169)) (node (lf 1876163) (lf 118758262374436) (lf 1876163) (lf 1876163)) (lf 3162419)) (node (node (lf 10537361555) (lf 819754093865517108) (lf 10537361555) (lf 10537361555)) (node (lf 118211393151111) (lf 945837291111350280) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104396091621) (lf 882798992432857130) (lf 139104396091621) (lf 139104396091621)) (lf 3309923)) (node (node (lf 1319057) (lf 8855365002464456196160) (lf 1319057) (lf 1319057)) (node (lf 1062970472097415308) (lf 945864778902454280) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023543) (lf 129755928952906) (lf 2023543) (lf 2023543)) (lf 112163273834560)))) (node (node (node (node (lf 1204359) (lf 13691543636) (lf 1204359) (lf 1204359)) (node (lf 819750800901554310) (lf 963880277192114248) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1513271052884049936) (lf 1098999263142838280) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16376332472) (lf 134156257230956) (lf 16376332472) (lf 16376332472))) (node (node (lf 1206980094371930122) (lf 864776894657298456) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 102816485367955) (lf 9396019212) (lf 102816485367955) (lf 102816485367955)) (node (lf 121510733439179) (lf 134150351650836) (lf 121510733439179) (lf 121510733439179)) (lf 3260685)) (node (node (lf 83418980840614172431630340) (lf 7084369465202851627036) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1581247) (lf 891820484734795844) (lf 1581247) (lf 1581247)) (node (lf 16443613413) (lf 972867685371740196) (lf 16443613413) (lf 16443613413)) (lf 3342661)) (node (node (lf 86322065875085) (lf 7896134304032744914996) (lf 86322065875085) (lf 86322065875085)) (node (lf 57730333745221) (lf 91264834125832) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943823) (lf 107764488110136) (lf 16040943823) (lf 16040943823)) (lf 3342709))) (node (node (node (lf 2483200005) (lf 927820693310210064) (lf 2483200005) (lf 2483200005)) (node (lf 1333122668064718856) (lf 131955086458964) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 48933972369477) (lf 107761535320076) (lf 48933972369477) (lf 48933972369477)) (node (lf 9298289549712696230074) (lf 990899677141106756) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5301739535) (lf 1080962874132037656) (lf 5301739535) (lf 5301739535)) (node (lf 101716973740181) (lf 945837291984273428) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725718556701) (lf 990873288862040084) (lf 68725718556701) (lf 68725718556701)) (lf 3473689)) (node (node (lf 5838921751) (lf 8855337961075482624028) (lf 5838921751) (lf 5838921751)) (node (lf 1614019) (lf 990902975072010314) (lf 1614019) (lf 1614019)) (node (lf 1108016365720617126) (lf 8707664934791293583398) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3211601)) (node (node (lf 778273) (lf 8855301946572114755638) (lf 778273) (lf 778273)) (node (lf 12175256455500754599946) (lf 1098976173398310920) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7852679251) (lf 7969903268128231079992) (lf 7852679251) (lf 7852679251)) (lf 900827137522073616))) (node (node (node (lf 13355835527) (lf 810727103401459728) (lf 13355835527) (lf 13355835527)) (node (lf 129753781928076) (lf 1135039055815114836) (lf 129753781928076) (lf 129753781928076)) (node (lf 51132995510293) (lf 738671708118220820) (lf 51132995510293) (lf 51132995510293)) (node (lf 1056891) (lf 129749620686928) (lf 1056891) (lf 1056891))) (node (node (lf 10035172900632860393480) (lf 109956800512024) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651925158) (lf 990882084351082532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14765719712) (lf 801730898994544676) (lf 14765719712) (lf 14765719712)) (lf 3227941)) (node (node (lf 84628054252196339615170568) (lf 918844286823890990) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1026932878448541828) (lf 738667307118723080) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 68727060930661) (lf 972868785957175334) (lf 68727060930661) (lf 68727060930661)) (lf 3277145)) (node (node (lf 1564823) (lf 900825484228100160) (lf 1564823) (lf 1564823)) (node (lf 130306960629963) (lf 851976) (lf 130306960629963) (lf 130306960629963)) (node (lf 2007157) (lf 13154189380) (lf 2007157) (lf 2007157)) (lf 112161126055964))) (node (node (node (lf 5033271307) (lf 8855337954478412857360) (lf 5033271307) (lf 5033271307)) (node (lf 16174669969) (lf 107764957872136) (lf 16174669969) (lf 16174669969)) (node (lf 1108003719927611542) (lf 801722104512135188) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8658067521)) (node (node (lf 12013723795) (lf 981902372551442456) (lf 12013723795) (lf 12013723795)) (node (lf 12953526455) (lf 105015306682418) (lf 12953526455) (lf 12953526455)) (node (lf 1990891) (lf 134151425392676) (lf 1990891) (lf 1990891)) (lf 3359035)) (node (node (lf 12550627475) (lf 7379562419573154644020) (lf 12550627475) (lf 12550627475)) (node (lf 8486466154191170060422) (lf 1098959680723648520) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175177933) (lf 107764085456946) (lf 16175177933) (lf 16175177933)) (lf 3178861)) (node (node (lf 352291) (lf 1135012667535818816) (lf 352291) (lf 352291)) (node (lf 100949364644900102929465358) (lf 972888576092618760) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023655) (lf 14764703824) (lf 2023655) (lf 2023655)) (lf 981891934036115520))))) (node (node (node (node (node (lf 286725) (lf 112163608395843) (lf 286725) (lf 286725)) (node (lf 1466531) (lf 9298140903429819285568) (lf 1466531) (lf 1466531)) (node (lf 113813011087502) (lf 129749620490248) (lf 113813011087502) (lf 113813011087502)) (node (lf 16577781975) (lf 14093713490) (lf 16577781975) (lf 16577781975))) (node (node (lf 13624270987) (lf 1080976070419546128) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 115455096930312) (lf 1466419) (lf 1466419)) (node (lf 48933972287513) (lf 828743702276407316) (lf 48933972287513) (lf 48933972287513)) (lf 3219847)) (node (node (lf 7748434236364146507923) (lf 783712102706954268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957843482) (lf 13288333382) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876069) (lf 882795693897973796) (lf 1876069) (lf 1876069)) (lf 3408193)) (node (node (lf 8043618171440365453450) (lf 900818887158333492) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729259987013) (lf 882795691481792520) (lf 57729259987013) (lf 57729259987013)) (node (lf 9298240007368016167116) (lf 120958225186866) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3342701))) (node (node (node (lf 1335443) (lf 963883583041880142) (lf 1335443) (lf 1335443)) (node (lf 3825524773) (lf 8855401035659521736776) (lf 3825524773) (lf 3825524773)) (node (lf 50033618214931) (lf 9002677717688710758412) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255332411) (lf 945863679390908484) (lf 8255332411) (lf 8255332411))) (node (node (lf 9731940485) (lf 900815587817930776) (lf 9731940485) (lf 9731940485)) (node (lf 8929061900174174208146) (lf 972854491702034444) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003542139035) (lf 9002893894868871446548) (lf 138003542139035) (lf 138003542139035)) (lf 3457297)) (node (node (lf 810733704834072708) (lf 7379562406379015110684) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1441187619047669792) (lf 107764958167108) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15369543845) (lf 8707809048879858073636) (lf 15369543845) (lf 15369543845)) (lf 3457353)) (node (node (lf 121506840682637) (lf 981883680853753908) (lf 121506840682637) (lf 121506840682637)) (node (lf 57729796874249) (lf 828755793682972680) (lf 57729796874249) (lf 57729796874249)) (node (lf 8855513644349823500462) (lf 12348883000) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3391869))) (node (node (node (lf 13221601413) (lf 1134986279256260624) (lf 13221601413) (lf 13221601413)) (node (lf 12550791339) (lf 963883575726997582) (lf 12550791339) (lf 12550791339)) (node (lf 51132995624981) (lf 120955675049996) (lf 51132995624981) (lf 51132995624981)) (node (lf 14020102025499227619420) (lf 945864778902536262) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 13892722831) (lf 100061195714584) (lf 13892722831) (lf 13892722831)) (node (lf 134702591025301) (lf 860280998322323492) (lf 134702591025301) (lf 134702591025301)) (node (lf 14832853149) (lf 91270471270436) (lf 14832853149) (lf 14832853149)) (lf 3440925)) (node (node (lf 14429905047) (lf 1080976071224852508) (lf 14429905047) (lf 14429905047)) (node (lf 11953940565910847266882) (lf 990907373118521426) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7181262891) (lf 107763280150566) (lf 7181262891) (lf 7181262891)) (lf 3162451)) (node (node (lf 778263) (lf 112162400534582) (lf 778263) (lf 778263)) (node (lf 129206509478091) (lf 101160438923272) (lf 129206509478091) (lf 129206509478091)) (node (lf 111830139851395719213236274) (lf 8117513249515194957880) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 13691543576))) (node (node (node (lf 13745036271623) (lf 7379517363785671557136) (lf 13745036271623) (lf 13745036271623)) (node (lf 11745452199) (lf 115461539487826) (lf 11745452199) (lf 11745452199)) (node (lf 48934106587207) (lf 8707601874500905631764) (lf 48934106587207) (lf 48934106587207)) (node (lf 1007727) (lf 9003002015344788996178) (lf 1007727) (lf 1007727))) (node (node (lf 9731956877) (lf 113263388508184) (lf 9731956877) (lf 9731956877)) (node (lf 35737953558581) (lf 1098983323445657636) (lf 35737953558581) (lf 35737953558581)) (node (lf 876647) (lf 828752498369429540) (lf 876647) (lf 876647)) (lf 3424553)) (node (node (lf 1946378251) (lf 927837186387722286) (lf 1946378251) (lf 1946378251)) (node (lf 98531217785703672605851654) (lf 76972793364488) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1639378441399517284) (lf 828755796904312874) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3539291)) (node (node (lf 4362346525) (lf 112163071623232) (lf 4362346525) (lf 4362346525)) (node (lf 130305886822541) (lf 945863679390810120) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662517) (lf 120959567364166) (lf 16443662517) (lf 16443662517)) (lf 95663149309998)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109964249694280) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 963882483865796680) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 62127843434569) (lf 115455700910088) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577896633) (lf 129756868477016) (lf 16577896633) (lf 16577896633))) (node (node (lf 7453250302387237781643) (lf 981863889644453904) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 32439284424723) (lf 6980100104) (lf 32439284424723) (lf 32439284424723)) (node (lf 1777879) (lf 108861583835156) (lf 1777879) (lf 1777879)) (lf 3318163)) (node (node (lf 15944596496389) (lf 918833290499489820) (lf 15944596496389) (lf 15944596496389)) (node (lf 1126004372998078634) (lf 14497079384) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047258149) (lf 7748524313849688014884) (lf 7047258149) (lf 7047258149)) (lf 3522881)) (node (node (lf 51129237020685) (lf 9298059832039456702516) (lf 51129237020685) (lf 51129237020685)) (node (lf 44535120453641) (lf 972867685371379720) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584211023) (lf 882803390479368242) (lf 7584211023) (lf 7584211023)) (lf 3482023))) (node (node (node (lf 872488965) (lf 702640708586242064) (lf 872488965) (lf 872488965)) (node (lf 7046897703) (lf 113263388557390) (lf 7046897703) (lf 7046897703)) (node (lf 102158438020455122562727954) (lf 6789149493632830849036) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980599003) (lf 7969939303522319876164) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537246853) (lf 864790088797028376) (lf 10537246853) (lf 10537246853)) (node (lf 29140480991253) (lf 860277698713649172) (lf 29140480991253) (lf 29140480991253)) (node (lf 1126020867820241050) (lf 7969939277134040809492) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3227925)) (node (node (lf 810733704834072708) (lf 8855301932278463594524) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953526433) (lf 945864779774967878) (lf 12953526433) (lf 12953526433)) (node (lf 7047274535) (lf 9003001990056021557284) (lf 7047274535) (lf 7047274535)) (lf 3260747)) (node (node (lf 990879889489084564) (lf 9298122882434240004148) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 118760746303684) (lf 945849385739436040) (lf 118760746303684) (lf 118760746303684)) (node (lf 13577380161132323242088) (lf 7748515317645549535288) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3383707))) (node (node (node (lf 882795696851353733) (lf 918820095554453520) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1400997) (lf 8855401038958056620110) (lf 1400997) (lf 1400997)) (node (lf 51133264076869) (lf 945832894541742092) (lf 51133264076869) (lf 51133264076869)) (node (lf 139105067180253) (lf 972886378143219782) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 13892706439) (lf 112163071459352) (lf 13892706439) (lf 13892706439)) (node (lf 1098979476296204436) (lf 891817740586237988) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16980353181) (lf 9002758795676143108132) (lf 16980353181) (lf 16980353181)) (lf 3359007)) (node (node (lf 18143619751945) (lf 8043708243428550230044) (lf 18143619751945) (lf 18143619751945)) (node (lf 125907840344261) (lf 118754235899992) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040943819) (lf 134151559610406) (lf 16040943819) (lf 16040943819)) (lf 3293523)) (node (node (lf 1319063) (lf 900822185693216826) (lf 1319063) (lf 1319063)) (node (lf 8043708269824413548682) (lf 13153894408) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16443662515) (lf 1098979471933636664) (lf 16443662515) (lf 16443662515)) (lf 117660831105048))) (node (node (node (lf 40133852274697) (lf 864770298930003984) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040452263) (lf 81370235961352) (lf 16040452263) (lf 16040452263)) (node (lf 119311441748167) (lf 7748380189865518874644) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056439) (lf 1062968266563846232) (lf 2056439) (lf 2056439))) (node (node (lf 3422724115) (lf 131955086458904) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558553) (lf 105014769811498) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892581) (lf 111061680865316) (lf 1892581) (lf 1892581)) (lf 3359023)) (node (node (lf 6107127827) (lf 1135002771931168814) (lf 6107127827) (lf 6107127827)) (node (lf 113812943986823) (lf 9932275720) (lf 113812943986823) (lf 113812943986823)) (node (lf 139104127639757) (lf 120957688315946) (lf 139104127639757) (lf 139104127639757)) (lf 3318163)) (node (node (lf 10805813393) (lf 927847081992372288) (lf 10805813393) (lf 10805813393)) (node (lf 1062962225558880396) (lf 1062957271447273480) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16443547829) (lf 13556645962) (lf 16443547829) (lf 16443547829)) (lf 1080971125167358006)))) (node (node (node (node (lf 1335429) (lf 1080973869248479267) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 7896134315027861192776) (lf 127005875364007) (lf 127005875364007)) (node (lf 1513271052884099144) (lf 118754235842568) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 16510779576) (lf 134155183489116) (lf 16510779576) (lf 16510779576))) (node (node (lf 9887580933094851559428) (lf 9298140877041540218896) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102816619602099) (lf 860277698176778252) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133398278219) (lf 120956211920916) (lf 51133398278219) (lf 51133398278219)) (lf 3178765)) (node (node (lf 46732801187861) (lf 8043591149838238384156) (lf 46732801187861) (lf 46732801187861)) (node (lf 516155) (lf 852063) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 7748542328248197529636) (lf 7852564549) (lf 7852564549)) (lf 3227973)) (node (node (lf 10478164982626875817996) (lf 1080976072835465268) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 48933703852101) (lf 801731996492808200) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175194343) (lf 8707809056576439468082) (lf 16175194343) (lf 16175194343)) (lf 3228021))) (node (node (node (lf 1409392645) (lf 864770297587499024) (lf 1409392645) (lf 1409392645)) (node (lf 7046733833) (lf 1135020369486250062) (lf 7046733833) (lf 7046733833)) (node (lf 1089988771729391762) (lf 101164465455116) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846250203) (lf 8117540277710028996676) (lf 16846250203) (lf 16846250203))) (node (node (lf 1140973579) (lf 98961684070424) (lf 1140973579) (lf 1140973579)) (node (lf 64324987297813) (lf 882786897200971796) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725718605909) (lf 8117540251321749930004) (lf 68725718605909) (lf 68725718605909)) (lf 3375385)) (node (node (lf 3691192343) (lf 900805693018800156) (lf 3691192343) (lf 3691192343)) (node (lf 581699) (lf 1062958370959122502) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 6789167522324991524902) (lf 16577781959) (lf 16577781959)) (lf 3457359)) (node (node (lf 270363) (lf 7379562420672666271798) (lf 270363) (lf 270363)) (node (lf 14497161412) (lf 97861903990792) (lf 14497161412) (lf 14497161412)) (node (lf 13577380161132188991568) (lf 891813886658396216) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 107212047581200))) (node (node (node (lf 4764803079) (lf 7379508356586416799760) (lf 4764803079) (lf 4764803079)) (node (lf 1351821) (lf 1080981565829988436) (lf 1351821) (lf 1351821)) (node (lf 48933972254741) (lf 7231862348601457147924) (lf 48933972254741) (lf 48933972254741)) (node (lf 139105000128732) (lf 115455700910160) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 9346855575561) (lf 1080969471201902616) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107957927) (lf 105014366961700) (lf 101717107957927) (lf 101717107957927)) (node (lf 778319) (lf 9002776810074652622884) (lf 778319) (lf 778319)) (lf 3522847)) (node (node (lf 84626873552489231146975240) (lf 8043744272225569259548) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 918844288368394372) (lf 129755190755432) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15772246187) (lf 91266445082662) (lf 15772246187) (lf 15772246187)) (lf 3424599)) (node (node (lf 1269903) (lf 1080966172667183162) (lf 1269903) (lf 1269903)) (node (lf 121509793849541) (lf 14093533192) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846315699) (lf 115461874925636) (lf 16846315699) (lf 16846315699)) (lf 878307490923020316))) (node (node (node (lf 1006739467) (lf 9298023783451228373008) (lf 1006739467) (lf 1006739467)) (node (lf 1433745) (lf 105015708942344) (lf 1433745) (lf 1433745)) (node (lf 972895731106496662) (lf 9002776801278559600660) (lf 972895731106496662) (lf 972895731106496662)) (lf 1958079)) (node (node (lf 10403094675) (lf 981897974504865816) (lf 10403094675) (lf 10403094675)) (node (lf 3825639449) (lf 891817741525762098) (lf 3825639449) (lf 3825639449)) (node (lf 1925351) (lf 120957285662756) (lf 1925351) (lf 1925351)) (lf 3309875)) (node (node (lf 10537361547) (lf 7896026217641687826484) (lf 10537361547) (lf 10537361547)) (node (lf 8486466157489772093634) (lf 972858889278226440) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175177957) (lf 93465468338218) (lf 16175177957) (lf 16175177957)) (lf 3342691)) (node (node (lf 1581217) (lf 9298086860234290741312) (lf 1581217) (lf 1581217)) (node (lf 1695823) (lf 972886377069330440) (lf 1695823) (lf 1695823)) (node (lf 7986896983) (lf 134153975529546) (lf 7986896983) (lf 7986896983)) (lf 927848738507571264)))) (node (node (node (node (lf 1597575) (lf 117661435715670) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652258) (lf 981894675970031688) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1728595) (lf 134148204068872) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 891820483728162884) (lf 2056315) (lf 2056315))) (node (node (lf 1206980094170578948) (lf 900805692213133336) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 133603213615283) (lf 882782499154460684) (lf 133603213615283) (lf 133603213615283)) (node (lf 138003542139091) (lf 7748515297854340235284) (lf 138003542139091) (lf 138003542139091)) (lf 3293453)) (node (node (lf 83418980840616371454885892) (lf 918834390011133980) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564859) (lf 909834883244310596) (lf 1564859) (lf 1564859)) (node (lf 15906676933) (lf 90166933454884) (lf 15906676933) (lf 15906676933)) (lf 3162439)) (node (node (lf 121506572230805) (lf 8043708256622689763380) (lf 121506572230805) (lf 121506572230805)) (node (lf 48933166948361) (lf 945847186716147720) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943791) (lf 111063023042616) (lf 16040943791) (lf 16040943791)) (lf 3252619))) (node (node (node (lf 4630683653) (lf 79170474541072) (lf 4630683653) (lf 4630683653)) (node (lf 1333122668064702472) (lf 138552156323924) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 64327403610195) (lf 108861046964236) (lf 64327403610195) (lf 64327403610195)) (node (lf 2072701) (lf 9003002007648207601732) (lf 2072701) (lf 2072701))) (node (node (lf 5301985295) (lf 1135006070465789976) (lf 5301985295) (lf 5301985295)) (node (lf 134702591025331) (lf 972858889748545556) (lf 134702591025331) (lf 134702591025331)) (node (lf 1567320846287716436) (lf 9003001981259928535060) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3490073)) (node (node (lf 12282159251) (lf 9298059818845317169180) (lf 12282159251) (lf 12282159251)) (node (lf 1630403) (lf 111063493050442) (lf 1630403) (lf 1630403)) (node (lf 7584161865) (lf 7231952430489609371686) (lf 7584161865) (lf 7584161865)) (lf 3244369)) (node (node (lf 221207) (lf 918844287360761910) (lf 221207) (lf 221207)) (node (lf 12175328513094792527882) (lf 12348489736) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679219) (lf 972878680488017976) (lf 7852679219) (lf 7852679219)) (lf 112161125957648))) (node (node (node (lf 11208417415) (lf 7896017190651223769104) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 8855419057754612645974) (lf 1433647) (lf 1433647)) (node (lf 64327672045589) (lf 7748371182666264117268) (lf 64327672045589) (lf 64327672045589)) (node (lf 1056887) (lf 134148204068944) (lf 1056887) (lf 1056887))) (node (node (lf 10035389073414974177288) (lf 963880277192015896) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653869361651925142) (lf 105014367158308) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14765719712) (lf 801730900605157412) (lf 14765719712) (lf 14765719712)) (lf 3260709)) (node (node (lf 84628054252200188107210760) (lf 7600959373956556062766) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1630279) (lf 747674506507681800) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408036) (lf 97867943788586) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359067)) (node (node (lf 1564815) (lf 7896107289032050409536) (lf 1564815) (lf 1564815)) (node (lf 121509793849485) (lf 15838576648) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727329169461) (lf 129755526299716) (lf 68727329169461) (lf 68727329169461)) (lf 112160655564828))) (node (node (node (lf 5033517067) (lf 9298059812248247402512) (lf 5033517067) (lf 5033517067)) (node (lf 1581201) (lf 107758515421192) (lf 1581201) (lf 1581201)) (node (lf 1777753) (lf 101165002326036) (lf 1777753) (lf 1777753)) (lf 8657969217)) (node (node (lf 14161207443) (lf 1080983764853276696) (lf 14161207443) (lf 14161207443)) (node (lf 12953526453) (lf 1098983324385181746) (lf 12953526453) (lf 12953526453)) (node (lf 1925315) (lf 7305793448880598712356) (lf 1925315) (lf 1925315)) (lf 3391803)) (node (node (lf 14698111123) (lf 918839889179967540) (lf 14698111123) (lf 14698111123)) (node (lf 8486466157489704943750) (lf 747687700647411720) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104127590605) (lf 111062620389426) (lf 139104127590605) (lf 139104127590605)) (lf 3195245)) (node (node (lf 417827) (lf 8043744292016778559552) (lf 417827) (lf 417827)) (node (lf 100949364644900102929432590) (lf 115454224498696) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2023639) (lf 852048) (lf 2023639) (lf 2023639)) (lf 1080971125838446656))))) (node (node (node (node (node (lf 90119) (lf 112163609403464) (lf 90119) (lf 90119)) (node (lf 1351717) (lf 9298239982621621616704) (lf 1351717) (lf 1351717)) (node (lf 130855776895118) (lf 134148203872264) (lf 130855776895118) (lf 130855776895118)) (node (lf 16577781943) (lf 134154512400466) (lf 16577781943) (lf 16577781943))) (node (node (lf 11476885643) (lf 1135019265948090384) (lf 11476885643) (lf 11476885643)) (node (lf 32439284441139) (lf 118753631862792) (lf 32439284441139) (lf 32439284441139)) (node (lf 1549287205854937160) (lf 8707691946493453205524) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3227907)) (node (node (lf 1220629) (lf 6715425576528734748700) (lf 1220629) (lf 1220629)) (node (lf 138001260109995) (lf 13556768842) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315726437) (lf 8707745998485074772004) (lf 7315726437) (lf 7315726437)) (lf 3440961)) (node (node (lf 1286173) (lf 7896107282434980642868) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 891802890870751240) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 11946229810) (lf 1957999) (lf 1957999)) (lf 3285391))) (node (node (node (lf 1597587) (lf 1080977173353726030) (lf 1597587) (lf 1597587)) (node (lf 2617548809) (lf 8855419050058031251528) (lf 2617548809) (lf 2617548809)) (node (lf 63227757748243) (lf 90169349013516) (lf 63227757748243) (lf 63227757748243)) (node (lf 8255135803) (lf 990899676335702084) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537279629) (lf 112161863352344) (lf 10537279629) (lf 10537279629)) (node (lf 8929061901273685835922) (lf 990868890211549196) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407855819) (lf 9002902902068126203924) (lf 138003407855819) (lf 138003407855819)) (lf 3490065)) (node (node (lf 85771907383428) (lf 918839887569354780) (lf 85771907383428) (lf 85771907383428)) (node (lf 1441222253865320504) (lf 107759119622212) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1099008066820014244) (lf 9002956954059747770404) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3162443)) (node (node (lf 121506572181645) (lf 1080962874132299828) (lf 121506572181645) (lf 121506572181645)) (node (lf 57730333745161) (lf 11408850952) (lf 57730333745161) (lf 57730333745161)) (node (lf 1974385) (lf 129754720993336) (lf 1974385) (lf 1974385)) (lf 3416479))) (node (node (node (lf 11074183301) (lf 6641530507245635469328) (lf 11074183301) (lf 11074183301)) (node (lf 12550758539) (lf 981897974504915022) (lf 12550758539) (lf 12550758539)) (node (lf 64327135158341) (lf 9396092940) (lf 64327135158341) (lf 64327135158341)) (node (lf 14020102025499227553884) (lf 972886377069412422) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 11745222795) (lf 112162668757016) (lf 11745222795) (lf 11745222795)) (node (lf 134702322458773) (lf 12819136548) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510733389981) (lf 747687703466000420) (lf 121510733389981) (lf 121510733389981)) (lf 3473693)) (node (node (lf 963870385950048390) (lf 1135019266753396764) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11953940559313576148996) (lf 115455701016658) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040960235) (lf 120957419880486) (lf 16040960235) (lf 16040960235)) (lf 3195219)) (node (node (lf 778255) (lf 1080963973643927606) (lf 778255) (lf 778255)) (node (lf 129207314784459) (lf 972878680487821320) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577896691) (lf 972878681561825336) (lf 16577896691) (lf 16577896691)) (lf 113262784528408))) (node (node (node (lf 1677795335) (lf 7379562399781945344016) (lf 1677795335) (lf 1677795335)) (node (lf 11745452175) (lf 12818645087) (lf 11745452175) (lf 11745452175)) (node (lf 65426781003799) (lf 9002749779680795328532) (lf 65426781003799) (lf 65426781003799)) (node (lf 1007711) (lf 1062964968028962898) (lf 1007711) (lf 1007711))) (node (node (lf 10805715085) (lf 13690896408) (lf 10805715085) (lf 10805715085)) (node (lf 3825655861) (lf 12819152934) (lf 3825655861) (lf 3825655861)) (node (lf 942183) (lf 9002839860469435924516) (lf 942183) (lf 942183)) (lf 3162411)) (node (node (lf 3959660571) (lf 963865983540953134) (lf 3959660571) (lf 3959660571)) (node (lf 98531217821732469624815622) (lf 738671705165299720) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1639378441600868452) (lf 107763548586026) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3195229)) (node (node (lf 2214797329) (lf 963882483328925760) (lf 2214797329) (lf 2214797329)) (node (lf 130306960629901) (lf 972885277557686280) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104664576181) (lf 13288407110) (lf 139104664576181) (lf 139104664576181)) (lf 900827139937992756)))) (node (node (node (node (lf 1106053) (lf 963880284506996808) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 981896882375311432) (lf 1368103) (lf 1368103)) (node (lf 44535523123217) (lf 1062964968028782600) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577667257) (lf 134154915053656) (lf 16577667257) (lf 16577667257))) (node (node (lf 1155085) (lf 1080943082922999824) (lf 1155085) (lf 1155085)) (node (lf 63225610002451) (lf 129749620613128) (lf 63225610002451) (lf 63225610002451)) (node (lf 14564384969) (lf 9932767252) (lf 14564384969) (lf 14564384969)) (lf 3326211)) (node (node (lf 29139004497941) (lf 7600869292068403839004) (lf 29139004497941) (lf 29139004497941)) (node (lf 1126004372998078618) (lf 14496292952) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852630117) (lf 7969885242734605287460) (lf 7852630117) (lf 7852630117)) (lf 3547567)) (node (node (lf 10477894764999764770828) (lf 927853685504589876) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 57730333745223) (lf 990882084149297160) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584210991) (lf 8707755013380910923826) (lf 7584210991) (lf 7584210991)) (lf 3539313))) (node (node (node (lf 1409359877) (lf 783705503086870544) (lf 1409359877) (lf 1409359877)) (node (lf 7046750217) (lf 963883583645859918) (lf 7046750217) (lf 7046750217)) (node (lf 133605361377491) (lf 747674510937079820) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980598971) (lf 8117513256112264724548) (lf 16980598971) (lf 16980598971))) (node (node (lf 13758603405) (lf 900818886352863256) (lf 13758603405) (lf 13758603405)) (node (lf 64324987412517) (lf 738671709124853780) (lf 64324987412517) (lf 64324987412517)) (node (lf 1126020867820175514) (lf 8117513229723985657876) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3277077)) (node (node (lf 98966516703364) (lf 9298023790048298139676) (lf 98966516703364) (lf 98966516703364)) (node (lf 106115624272032) (lf 990900776048754758) (lf 106115624272032) (lf 106115624272032)) (node (lf 6912794663) (lf 1062939679261524004) (lf 6912794663) (lf 6912794663)) (lf 3293515)) (node (node (lf 990879889489084556) (lf 8855419039062914973748) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 118760746303684) (lf 972870983906312200) (lf 118760746303684) (lf 118760746303684)) (node (lf 13577312605488510992464) (lf 7969876246530466807864) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 109964249595939))) (node (node (node (lf 1105927) (lf 702640712344371216) (lf 1105927) (lf 1105927)) (node (lf 1400973) (lf 9298122896727891165262) (lf 1400973) (lf 1400973)) (node (lf 64327672078421) (lf 6125057704176870785044) (lf 64327672078421) (lf 64327672078421)) (node (lf 139104664527069) (lf 1098987168515031110) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 13892968591) (lf 927847081589604376) (lf 13892968591) (lf 13892968591)) (node (lf 1499191) (lf 891802892548751396) (lf 1499191) (lf 1499191)) (node (lf 1135028616763637916) (lf 93469494558756) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3408159)) (node (node (lf 31337759285257) (lf 981870486714220572) (lf 31337759285257) (lf 31337759285257)) (node (lf 125907571875973) (lf 1062968266563772504) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040943787) (lf 7748515307749944885286) (lf 16040943787) (lf 16040943787)) (lf 3391829)) (node (node (lf 1319055) (lf 112162668970042) (lf 1319055) (lf 1319055)) (node (lf 8634004080183119200394) (lf 13288128520) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577880275) (lf 108864805060676) (lf 16577880275) (lf 16577880275)) (lf 131954482479128))) (node (node (node (lf 4899086345) (lf 7896071233846752313360) (lf 4899086345) (lf 4899086345)) (node (lf 16040452239) (lf 105014366601224) (lf 16040452239) (lf 16040452239)) (node (lf 119311441649815) (lf 9002758786880050085908) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056431) (lf 1098997064119681112) (lf 2056431) (lf 2056431))) (node (node (lf 5570207763) (lf 138552156323864) (lf 5570207763) (lf 5570207763)) (node (lf 3825655833) (lf 93465468461098) (lf 3825655833) (lf 3825655833)) (node (lf 1925349) (lf 11006509092) (lf 1925349) (lf 1925349)) (lf 3440943)) (node (node (lf 6107127819) (lf 7084369478396991160372) (lf 6107127819) (lf 6107127819)) (node (lf 127008023060679) (lf 882786895388639240) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980484331) (lf 11409358890) (lf 16980484331) (lf 16980484331)) (lf 3514795)) (node (node (lf 12953329821) (lf 7896134310629814681664) (lf 12953329821) (lf 12953329821)) (node (lf 1062970472097464460) (lf 1098986069003108360) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104664461493) (lf 118760812511306) (lf 139104664461493) (lf 139104664461493)) (lf 900827140743299136)))) (node (node (node (node (lf 1597573) (lf 1080973874818842696) (lf 1597573) (lf 1597573)) (node (lf 127005338427527) (lf 8855365006862502707272) (lf 127005338427527) (lf 127005338427527)) (node (lf 1513254010252492816) (lf 1062968266563715080) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 135256306548920) (lf 15838576744) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 9887580933094851559428) (lf 810733698323546136) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 100617462112403) (lf 738667311078342668) (lf 100617462112403) (lf 100617462112403)) (node (lf 104576584825608357357961242) (lf 9932963860) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195149)) (node (node (lf 83417800140907063963435012) (lf 8855247889082935050268) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 516151) (lf 16376127604) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 9002920925262728740900) (lf 7852564517) (lf 7852564517)) (lf 3260741)) (node (node (lf 10478164980977407000588) (lf 1135019268364009524) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729796874309) (lf 828753594659684360) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175194319) (lf 1062947375842918450) (lf 16175194319) (lf 16175194319)) (lf 3277173))) (node (node (node (lf 2483134469) (lf 900799095143333904) (lf 2483134469) (lf 2483134469)) (node (lf 7046897673) (lf 117661435084884) (lf 7046897673) (lf 7046897673)) (node (lf 1089990970752647314) (lf 7969822179145682452492) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846250171) (lf 972885278631592004) (lf 16846250171) (lf 16846250171))) (node (node (lf 1140973575) (lf 963869282075574296) (lf 1140973575) (lf 1140973575)) (node (lf 11363446580124630417428) (lf 891794096455729172) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 51133398294557) (lf 972858890352525332) (lf 51133398294557) (lf 51133398294557)) (lf 3408153)) (node (node (lf 5838675991) (lf 7896107269240841109532) (lf 5838675991) (lf 5838675991)) (node (lf 614467) (lf 945866978798223434) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 93469628776486) (lf 16577781927) (lf 16577781927)) (lf 3490127)) (node (node (lf 270359) (lf 918839889314185270) (lf 270359) (lf 270359)) (node (lf 1663051) (lf 97863514603528) (lf 1663051) (lf 1663051)) (node (lf 16175194349) (lf 7969885253729721565240) (lf 16175194349) (lf 16175194349)) (lf 878307490117713936))) (node (node (node (lf 4765048839) (lf 918833289694183440) (lf 4765048839) (lf 4765048839)) (node (lf 1941669) (lf 1135024762163740756) (lf 1941669) (lf 1941669)) (node (lf 64327403610133) (lf 7305649324896429572116) (lf 64327403610133) (lf 64327403610133)) (node (lf 139105000063196) (lf 118754235842640) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 44531361898509) (lf 1135012667535654936) (lf 44531361898509) (lf 44531361898509)) (node (lf 101717107859607) (lf 945846088077295652) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832836769) (lf 97867541135396) (lf 14832836769) (lf 14832836769)) (lf 3178789)) (node (node (lf 84628054144109948558278664) (lf 7379562416274619760686) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 8412634141899923931268) (lf 129749620686943) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941613) (lf 945847188192903206) (lf 1941613) (lf 1941613)) (lf 3178841)) (node (node (lf 1564827) (lf 918844288031850560) (lf 1564827) (lf 1564827)) (node (lf 130305886871749) (lf 14496235528) (lf 130305886871749) (lf 130305886871749)) (node (lf 16309182643) (lf 118760409858116) (lf 16309182643) (lf 16309182643)) (lf 900827138327379996))) (node (node (node (lf 1812045835) (lf 918844284810625040) (lf 1812045835) (lf 1812045835)) (node (lf 1974447) (lf 1564680) (lf 1974447) (lf 1974447)) (node (lf 1108004270019068054) (lf 97866467393556) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 137455464202430)) (node (node (lf 12013707411) (lf 131948912214040) (lf 12013707411) (lf 12013707411)) (node (lf 4362543129) (lf 909832140035276850) (lf 4362543129) (lf 4362543129)) (node (lf 1990887) (lf 11006705700) (lf 1990887) (lf 1990887)) (lf 3424565)) (node (node (lf 12550643867) (lf 8043600170231632674868) (lf 12550643867) (lf 12550643867)) (node (lf 7896134315035445444742) (lf 990873288056143880) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104396091597) (lf 945849387216158762) (lf 139104396091597) (lf 139104396091597)) (lf 3211625)) (node (node (lf 303139) (lf 981890277923520576) (lf 303139) (lf 303139)) (node (lf 44535523139655) (lf 108858631045128) (lf 44535523139655) (lf 44535523139655)) (node (lf 7986667575) (lf 14093533264) (lf 7986667575) (lf 7986667575)) (lf 107215269298240)))) (node (node (node (node (lf 1204363) (lf 119860458971226) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 1080973869248577608) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50033618231379) (lf 6051198665889813790732) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389615731) (lf 7969885260326791331908) (lf 8389615731) (lf 8389615731))) (node (node (lf 1206980094371930116) (lf 112160655245336) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 6863008549520194945170) (lf 891789698409218060) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121510733439131) (lf 7969876226739257507860) (lf 121510733439131) (lf 121510733439131)) (lf 3326221)) (node (node (lf 83418980840616371656237060) (lf 819740899725983772) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1564855) (lf 945863680263340100) (lf 1564855) (lf 1564855)) (node (lf 15906676901) (lf 1098968476817162276) (lf 15906676901) (lf 15906676901)) (lf 3211591)) (node (node (lf 121506572230797) (lf 8855364995867386429492) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259970569) (lf 972868784883023880) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911055) (lf 12348686392) (lf 16040911055) (lf 16040911055)) (lf 3449251))) (node (node (node (lf 4630814725) (lf 963849490866044944) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 981902380201885782) (lf 1400875) (lf 1400875)) (node (lf 48933972369429) (lf 111060070252556) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727732084845) (lf 1062957271447568452) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 9731956875) (lf 864791188308672536) (lf 9731956875) (lf 9731956875)) (node (lf 99517816152213) (lf 990873288258060308) (lf 99517816152213) (lf 99517816152213)) (node (lf 1567303803656110108) (lf 1098959680724336660) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3522841)) (node (node (lf 14429642899) (lf 927853683893977116) (lf 14429642899) (lf 14429642899)) (node (lf 1663171) (lf 111057654505546) (lf 1663171) (lf 1663171)) (node (lf 13282160193960349040712) (lf 7969822193439333613606) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3260753)) (node (node (lf 221199) (lf 900819986669961270) (lf 221199) (lf 221199)) (node (lf 12175328519691862294538) (lf 882806686598234120) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7986896979) (lf 101162049732664) (lf 7986896979) (lf 7986896979)) (lf 1080971122617221136))) (node (node (node (lf 13355901063) (lf 8043591143241168617488) (lf 13355901063) (lf 13355901063)) (node (lf 11142112669538808283150) (lf 9298140915524447191126) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327135043605) (lf 7969732111551181389844) (lf 64327135043605) (lf 64327135043605)) (node (lf 1056879) (lf 8117540285406610391122) (lf 1056879) (lf 1056879))) (node (node (lf 10035389081661512728588) (lf 981894675969933336) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9076653869361651826838) (lf 90166933577764) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1802400) (lf 101166076067876) (lf 1802400) (lf 1802400)) (lf 3309861)) (node (node (lf 84628054252200188107194376) (lf 900815588623450158) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 47834058006599) (lf 828739301008310280) (lf 47834058006599) (lf 47834058006599)) (node (lf 13429788193594314408036) (lf 101166478721066) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3391835)) (node (node (lf 855771900466610318) (lf 8043681241621995257920) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 130305886871693) (lf 16375513096) (lf 130305886871693) (lf 130305886871693)) (node (lf 13724904574675183108148) (lf 134153572876356) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 878307492130979886))) (node (node (node (lf 10403029131) (lf 927853683088670736) (lf 10403029131) (lf 10403029131)) (node (lf 1974465) (lf 108864469516296) (lf 1974465) (lf 1974465)) (node (lf 48934106603593) (lf 828743700665794580) (lf 48934106603593) (lf 48934106603593)) (lf 3162371)) (node (node (lf 12013756563) (lf 6641611578635998052380) (lf 12013756563) (lf 12013756563)) (node (lf 105565532897460) (lf 12819300408) (lf 105565532897460) (lf 105565532897460)) (node (lf 1990851) (lf 882795692287361060) (lf 1990851) (lf 1990851)) (lf 3506491)) (node (node (lf 12550627467) (lf 864790090139303988) (lf 12550627467) (lf 12550627467)) (node (lf 1646665) (lf 801730896981164040) (lf 1646665) (lf 1646665)) (node (lf 16980484325) (lf 11946033202) (lf 16980484325) (lf 16980484325)) (lf 3244397)) (node (node (lf 1351843) (lf 8855401031261475225664) (lf 1351843) (lf 1351843)) (node (lf 131405532717255) (lf 118753162035208) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023607) (lf 15838576720) (lf 2023607) (lf 2023607)) (lf 1135014321366990912))))))
set_option maxRecDepth 524288 in
private def p22845 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dcc27541c98da60722368c6d103911b3636a81c88d1f1b340e4400d8d1e0032345c68b00191a1e343800c8d071a0c006467f8cfe00327a1c0490e390c0e18a8302860b0c54182449789a2125a234c4d308d111ae269846a87fb13541fe43bb866e0eea1dfc337077d0ee619b83b8885b0ce42164b5b88aa2d6a79bc31d1e853abe19d8eae9e6b0cec79a4f3386823cca776c5391dd93c662a28f18842f032c10b4eeb867e3baa76bc33f1dad3ac61998eb08413144c1044ead840a3ab276ac3151da906ce19d81b29d470cec7514271864209c2106c1ff04190d5e19d835686a70cec1a943d3867e0f4a1e6c33f07990f2e19f83ca9cff081473f42db863e0b6a16fc31f05bd0b8618f82e088630d04218430d863a0c32185c31d061508861008220843b080410e42238402088a740c2031d010a7e102829e854708141514433868210ca10dc20104350dee19e837a85bb0c7c16e42a7840a0a9a150c20505410a9610282a48497080c125437d867a0df21bcc33d06f10dd619e837486ef0cf41bb43cf867e0f3a1e8c33f07a110de1a084369cf70cfc73d4f2b867a3caa280c5011e6d3bde2918ef69e2b07fc78a4f6180923a2a35cc79f0d71087e29c821e8d9f1b3c0e44f5f807a0d227aec11d1eb7306c1a446e58f3e1b9237cc79f0df13a7e74f82929eb309141854f5782ee06a279cc21b043a003c276820c8e33177c1a487190f3131be0768f3898d731ac63746e38dda1b8a7aac6b10f313d4e29b86149ea315a42b985029e57018429c837c818f032c063802886930ccc1a44d4f89f200747714cad9e8216e264fcc9f087a115c2298c9c993f32b42258447193d32b6656845f1c5931b663682f71e5531b646582ef136910d61a0843498d731ac636845f1a9d31ae225844718d53d3e0f28f4d82ce064a7a5c44b1c5d3d2622f844b1c613d1e0c986cb8e1e1b2a7a2c1710c4e107c24b4f438c5e0c327a0c5950b26140a79fcb6d16c206345ec4f3d994a38e421f8e329e7732f471e84491cc93ce6199803d0236306c1a444358bae10d26acc175014606a26a9c5790ca50dbe302836f08f131be6378d590892354a703cc9b1c0e11246ef4435820610d279bc4f9003a0882757c0451d5d0c3e18e830e8dd71c04375435b87aa0d6a79ac04b06b53cce07c84369e6314dc2998676852707f41494f2f868203e421a4f2d868210d2795c8c105d6232a794c0b904c50c4618e83109e4f0c7431783109e4b05dc0d74f239e3a3c822cec5a10b3a140a790c1fb00f2090a70fcf211c6e0e4c70f4f21873e0e1c7264f1f8a8607ec03c8f0104863c7674986949e3719b430c4f1780723c5a78cc1fb00fa090a78bc51106951c663b687189e2b1494025820c8d631db43584c1b8e361ace38086b29817302c60d844717d13c4e789845d088a3042789cc0b0896306a788c4f509ee18ea741c5391d053c3e08a81929e1b19c4337866d042a0b840ec8270842f19c4337821704e13c2e0628406865f0c6c0fa832e9e13163c18c80b904c13c1e33d83289ceb02bc05380a31cea01640144ef783fe0b1c77b4f05866614441a34f0384aa30ea780c0791d853bfe77286769dfb054422b811a9df701f412046f38f421bca77cc1ff05823bde023820c9deb07d42704ef3818a03a2778c5030bc61612168c31705a13bbe0198346843f0804030826d043d3bb616a8e829dd702041e64ee98e061bb63d686ec9dcf07440ee80e88d871e9c3614ee58c5618a42814ee38402087a741c2011d053b8618d832e9dbf06fc06f4edd82d2126276dc58f0b653b662c7821104c53a760678e9c9daf02041e84ed58c4e05c41814ed38b2619da0d9c04906ad06c60d881cb03653b46158845f01da04724dbc2f705de26da767c6d90d231e8c3484ecd830e124c31e84ce9b7b0fdc6de4ecb8c5e19da764c77f0db53b1e32085ab09c53b163a887ad0d69159632085649d8700b406c80989d8316ac29585611d7f13ac3bd87a10ee13af6320845d0bc108260fb803704113aee2d58eb98a82158275bc5430ac13ace38a877f8f3a1dfa373ceb30dcd3ad60fb82088e4f1c9c759c7a10e213ac628a803d08be0d2a757c3e306b53ab62ea863905493aae22580ef02393aa628b82b504113a9e304814508ed1abe3c386ae9d4b1c9c3d086949d4701141ab4567831a027a097c62d095904a609780130251158e19f8ea289c7159c2718562824b3a840924ea38aaa022c1e74e9999360b0c63e4005800a000c74c4ea181ea03cc0ef4e9f8de61e843c94e9d8b46101a74dc5a308150d5619d83549ceb066c0d080a303be03cc10080b10052066c0d08e749d3316f41494e8d9d1a1b9a74bc7a10e4d1c7619d835a8d031a0438e4e95867614941ad4e8b86763a2a749c7a10dcd3a4638f87288e970014000854304811a26344874a8eef14ac1b246858d0a1dda38fc6850e3d0d6619d83589d1f1c9c746c7a10ef53a2e290835a8e5f0954623412d81ee04b2346c68d0e5d1a963c686a49d1304fc0a180289d0f050409e80289d0b02e40704e8380c20882195c31306553a060418267049539fe15d80f7054539f60e681d3035d39ee0ba817907a139e61c2839f07362fd273bcda50b56369a73ac05d03bd2d6e21d844d195d2d665ad8b59005a00c460f4b5996b62d9c01b8b5896b700bc01a803b16b5) (q (ReplayFast.packedGroup 6 0x417e007801b02554176589823514ed416e18e831f0642086c00d82a709ee0872111c2a1053e13dc00d822294ff0e141cf8a7ea0b301e404c49b38e220d1a147c543066607f418e831f00fa0d1c38884eb0cfe0a4414789b2a0af1554045824aa0932b9c18f8321209213b410e50558a8613aa829c00f06ad41462a283bca09f004c38e5049a0922b9a826c0ed05623d5681b8f550f4540de28482b1206d139e1b384e70855412e21587238d121c8a341c71f0d0540de2de903695f33cb457c5049863e0c8438e9047801e086a822c31f0642410e29c80610445410600c80b08db71b5c36f86db1d2e1a743bf83bd013210442b0503f9f96064a1b0c52b06c140f62d58560a077126c76b503980f63b0a81bc4570bbd40d62908eaea0670f9438e50318206175c153502f8a961612816c7710bbd157e3bf855ea0571b7c34e8098a053082436d877f0a26158208dc11b1eaa177a813c07901393c862a18f20a04b1a6436d50238a3a0f841a95021872614ac80fc05506cd40762368f2ea03703e4095497192e222bc176897a8dbb177c3b886dca03316f42ef50178bbe1e6c3708eb4a02b0c6c17f4315862a188c33550138cfa3e660f58f988ba317542e850118c46191a807c5211d4540360e984b09f8302f47e044ad830618e4256500b817e030401450099ee20ca2803c1670c460c0a801c4c9200540160fa84dea007160c32b500183e213727ffc1f309c13ff62fb813b05a50a5e7438029052e0b727fdc29b061d04060a2847a81fb040407e81de9ff307a433d82f306513fde18e817703bd3fd60368fc49fe7168c06784089fe301240954305860a1bf637e87048933189c24c4f0f82d212dc7874edf83c61a9c3648ede9fdf09141884fed80da05727f5c10f03c2064a7f4c6e903253ab61528ead0bae12b27f3c2871da93f9614383029fc703dc14f4fe1828a11e27efc341067e12aa35bc5dd022a32f20c7c6b7031d1bfe79480e08dd31b2437f405380a614b4777468d9f2a1912345c169092d0fee1fe83fb0a561a341df416b82d60c0a121c0990d3e1c6a0b1c24300a61a2c374410b8216058a792c0af1e493f767d183289fb7383c649845f1bad3f665ec8d47044e33d27ebc6b90e0e0ca27eac5790b713f4e0bc84c5035d2e6e6018b8904522e6a7e8c4c909bd3f3e08881909f9b0cac0ca8fcb8d921c2a7e4c5a705053f1e1db8e9c82eb05cc0ba80289f8b04d40ae46a98a7a01bc3544fc38d3e1e12300c6010ced3f062c883fa8ba3174433b4fbf8b220982369c1ef1e491a3634686d29f7b00e404e46378c6e0c427ddc62d0986195a7dcc16703293ede29083589f6b19ec7d9c32b0c8e3ec63b987049f5f01b40704fad8d0a1df27d5c04506a93ea62648f649f4f1b8438d4fa58dda1a827d1c6bd02b93e8631c84b082c7058c0c940a58aea140a050c0a5014200a27cfc793016e19fa7b6c58d1ed93e7605d83fd072616ca7cdc04101613e661958f7101bd3e5e2c78f771ece16c27cac6cb0f513e4e0b8862706091b1e0ca86c701bd12660b884989dbf3b7c0ca4f918b3216e27c7c51d06a53e3609b815c9f1719ec1954f8980de03827c3c53906f53e160ea80e89f0705a425c8f818c4212627bfc3c31d393df60f884cb09bd3dee0c18639095d3de608881928d7f0da4204867308f116d60ab86bf0ec916be2da865f0b5d3dde0f28f758cfa0caa7b9c4c509bd3dc6353870a899b13347ac4f6f8e0a0caa7b6c0bb07f53dae3ba85b29ed316341af83fc9ecf1c343c74f6583e6137a35bc6c30d6d3d8e17b83249eb307c426f46bd8d7a1c2a7a2c1690c423cf620f84969e531ccc3504f078b22098a354c0e10d5216ca363c6a50d8d3bf634487169df7188424b4ef183e21382777c68b0da51aa6354878e9dbb165c2044ed38a2a1c62768c5970b713af61b484789d5302ec0704e85847e0c1273ac1030bae0a923d6c6450a1e191a3d5c0411ce91e9e28d8ef08f4b327c79e47a3805e3bf22b3c0350acd1e862878ebc8acb143c2b2479f863a3d623cec4d11e891e5e3158ed286b70cfc1ad479186323ca23c6c3131e0d1e2e1998eee8f0f151477d477789a23b723b7c3350eed1db601d8ea88ec700f4768426186320982121c1fb048509060fd824087830cdc1e0470f83d63a121b0c33506c10d9e19a836685a70c5c16942638632098a12fc31904bd0ef619b83bc86530c4c194432786260c9a192c31306490d1e1998346868b0ccc1a2434b86660d2a215c33908550d8e19a836286cb0cd41b24429867210a224cc4d109310fee26a83fa8d9b1c3c366470d8e1e1c3235fc70f0d7d1aa638786a883931dbc0e446c98ede1b2239bc76f0e6d1c063b787628d4f1dbc35346bd8ede1af2006c70100191b8638086e08d3f1c0434f468b8eda1a2a3a0c76d0e811a763b6869c8e9b1db43a647758f1a1e2a39ac78d0e691c963c687248de31e3437846f78f3e1bda3aac79f0ea91dce3d387a48ebf1e9c3af474f8f4e1d3a37ec7a70df919ae3d6866a8d1f1eb4347475d8f5a1d723a8c7ad0ea11cce3d687328df71eb437d47718f0e1e5a3b5c7870ed51d6e3c3875a8ed31e743b4473d8f3a1cf2395c79d0e551a663ce86988e771e8c39d44eb8f4213aa33fc7a10cfd1d163d087448cd71eac33545c58f221712275c77109d51b563ba84ea8da7) (ReplayFast.packedGroup 6 0x3d8e0f38f629db30c6476c506d8a3241b2801c62f20053dce0f88f729f1707947c54fd383e23f4a78bc3331e2d1e1e0fd8786a0df031476e506d807e0d1a832c50b20c941ae03c8543048141a624d83d09fc318247f04e4b848a2bea5f9ce4b074a0e2c5f94e4b9c960e346064ee980be0dda263c4c7086d392602d81de9c530c9477487909c4338847148ca707263642714ce2120ba2f8c1c58bea9c4338a46538e211b2138a682e8be09c43329c1d28e1c9b330be410e4d919c4238a2653c3991c9131e663c82af055a329a63ccc79056a364263dd0691b320ad463d5069855e0ab465f4e49873e0e1c7244e21874a0e34710505da0ba300c1c28bf0a0bb0e5c1c08bf6854b075c2e882a4a0ab03140ef504f83d205623e6c201067a14e477247cb8f961f34281504983ca07ac0f4882c8ed31da43a45045a08a41244bf810f11a1412608a81111159411644d8909022624aa7cec58d01761c2c38486a70e6e1dd47ce80e0a077166c281503389820f0c26f81cb039e12bc3378406a05b02ec208858d07f93f360fa84dc9f7f07b40548ef29f7307bc7704fb383ca3ee27d8c43309e2413a79ac5251e690a4e2de82929f0f148c7c34e9f81da16f474f90369f0f0b0c1064f858a4a012c7644e7f85aa39fa7b5c2d50546006c579455f8abe1c5279cc04506b13b261d583589d2307ec28390549a670bcc685cfd702b1336e38d869f20b1015e1fb80568a5f0fdc3bd8e970e99015e02b852f06c93336022851d20651a1e343872b0e99319628e8f4298b7004c2194c59811615541e94c4f8b9a0a92321cfb10c8530ae2e685f0983f02f47df4b7f8af616e2349c6990d252da633e858d03d610445b3cb3106512d5634c8686967b19f41934b319ed61c22592cfb10c892c5e16a82fe960303e42194aff8a960f2a57dc63903060c4257cc67b0c423eca57bc2b11da92ba60308f8695cf072c7c24ae595ca0abc1588b6695cb2da415a8b7e8db701ec2a086da95c30474357869a95ab112c2dd902c8f031e042714aad8c261db633985b88dbb124427044218a960f3a0fbc1f70ed90d9e2aa83d0869f011402580490056004400785210a3a0d441a786dd06ce112c5ef800f002200ac1b3844b1c3210842258ae88843003c008802b06ce11142258e19155a34cc6968ae509de14142768ad51a2e0f442508237045e339c2108ccc95ab2b5434f87851d76347a56ac07b1d86347a556c00f002200ac1b3844b046a386204ac0650129200606c809e800f001c04a476f80f602621b3cc9716da1414276876f06ce200411a8c66900313bc2768443046a316463083d109422ab411b822f18a2313c210c2211dc609b416c867686cf0d9c11a8c6486cf08d41b38e970ef63aec62d43678a8201ec19c874d077e0fd420f842106f2315c295839300aa0d9c40086828edf08d460f46dd95aa1b745b68ae1046a316a3a6c07b15f51b76282800f15ce1d3436e8b828e9b2be411a85bb01de14142768ae115fe0ac43b7874d15ea2bda57fcae119b52bf6295839300aa0d9257dc54107791dbe3cc876e851f14ac1c9828e95f308d4117823715c22be466282d519c12be6276822119892bde215846306f6342a57ac39314152bce16a822095db18bc3294ae9846a30aa573cbdf15c208d468f4ae1874a282a56ec2d505452b5664b8e190a0a33dc36ec5bb03ee0ad436e876c95a319b4566c5ef0ca5040630481009593126c7994ac78a3200fc75a4ac59f161a3c3814ab383ca3f32558c51b0be12a563b8878095170f7481d434b8d5e1c5c1a54a7f88da0dea53dc2590ca529be009801f01611dbe2dd85de8a533b242b0428f80aa0fdc1b2404fa0ba14a4027828f151614a612a8ac6851f2a540168a6e809f14a41478ae7208a0c7418f832104360874027801909ea092c53f8add159a29bc5628ac907262ac454a807914f60f5c56a8ad107ee15143b74a7b863a0c84573831f043a13d410d8019049614a453f8ac5051e013c56e9045159a2b24537839314f62ac61ec83e515aa2b44570854107ee01f43b7c76f15233a441de4a8b84ae29ee33a8a7a94ff19d412a825714f716e4535c321063629ea294cb1314d614a419082550636169c53dcee7050514a61908ae7063e0874294904514fe29d628583470e2629ce342853e94d70c741908ae7063e087427a821b0032092c294850b051e411453f83470e261a1438d869f158a29ac2d3853e94d70c8418d828301a602ac82c8a948e33172c796428fa0922b9c8308a8b051e41a48228201063e0c8410e8f3920b613b45588a7b14ea29cc53f8ef920d629ac548803d0e312ac65808321063e080479c8a8b051e41a48228a7f00662ac438c8aff20d62c5a38ccae9055216f438c845f15652ba61608afe956300cc822828f14fe0ccc18e8321063e087427a821b0032092c29484f709da006c027905b151641a457a8af315d23be483581fb15622bf422f83490e221a041b2836707ea118c1e78af70a8a01f4275867f084e2be2545c28f046e29da4d9c6e7068d0a3e147825716a90a3e8348b25049a2bb48228b3115160e1c02a8033063e0c8410d821d20b6006427a852915f60a3c59e83cf07ea0d9434089b2a0d7080418f832105863ce2834cb130a162c02833c4f50b0941961cf878a81e303c433f506388be31ba830d05d158d))) (q (ReplayFast.packedGroup 6 0x14d433b511b89da08324aec58d0b1e257288cc52506b12eee22084591cd121665dd911710aa103442c5117882610444c14bbb9776262a88ac4cb2001444e02d8376a22307ac1954e2983d619f4714832aa21f402406f510d9c7611147184fa79f4e3902809c4112025442e2c18658a213073c0ea80a720f242f4091900aa20f01241aa51058cf62c947fc51038b1a10342d9411f8cde16e208cc5eb0cb1000e08f8003023136e619e91029b6b14f42d74da99b6a36a46d983811b7134be28c8d2ea1eb069c87a50c583ce4312843c62d210d346e3048d1aa10714e484146a988261aa2881c5310a05336e66d8346a1fb08ec3728706a1f31e9464f8455087632ca86dc15d20eb1af41925051a1b624c27d3ce69089232fa7b3cf6721f2319a7b3c44708be3172767cd4519d208a46ed4e4586aa0d4c00984f1069e3cb45f9cbf31caa39141c98bfc94f729ec0f982750cde03a406090ff16ca393e12b90ee9baf07cc7794d418a6608722d6c5ad21ad34c614a8f3696cb17ac3294b5d96ca08b45ae4d2d9e023c74835439b8736375a2d6cf670b59339606180e88b6316c47ba4cd580e205721c3c39f070e393a2d8cf670b61334e03e905099a33354668844719a5304622c8441182131866908c61089634b2631cc6b044e318a665c5151a6129ee2f58a7a99872b1c7d3906c94f719bc53d4ba1806641d25c0c03100e63b3c75a4225998608945c88b7d045a2e02112cccb046608945d04ccba1fa2f22661ccc3046e08ac1188cca99873504661822f19c9350611a82271a8134be288850b1a5d440628685130a3238fa87fc5331dc543f61148b96a1f743ec5b78b73088e2dea87dd0fb08be112460850fb97de112c5f250f98892349a004c00900e543de2de85e0a1eb010472b50f38b761782877d0ef17b62e0c1148b98a1df43bc67b90f1845e3312877c227046a3522876c7270779318e635822f1a623d246314d019a0231542258d0899c72f1c67182271a7d43ae2f785e71e8143a64eb82f711b1439e2cd8ed71c8d2e6e6638b9a9b5736ac5e2839f1b7d35562f58612998f35541178235198d355668e82271aa943968728bdb179a0e5c5e950e5a1ca0e941cf8dd2a1cb376c1cc8dfca1c7141c2888e36a1c310ec2298c109da700f422f8ed2a187175c86150df97ba385c11a8cf8a1bb19bc32b4b318cfa2cc47bb50db928a103449f4da99b6a0e5c1c58da881fb03f421950d983d2079444e4caf995e111c65050ad8cde19cc85650d78cfa0ca22d8c67d0b6143560f481569f9f07847e745ad8cfa16b2869c5eb0c2943467b38f74a19f07340ec80e8875f0cf419d83aea19b02ac1f650cb8c4205a425c8496a1930a9c16546e99daa1ba478750c7899e137a7bcc4bb1ef10dbe1b78502a18b07a40f088489aa715fc281415f8cde354c2bc815f1e81430e0818436a183072c26f437386e6018a85fc66f0ca541060079040a17b04840d44e5781f2049a726c53106f9391e062840497eb391c72683a507162fd2726cc15071a3932723cbff1c8e0e4c72b439ba17a0e6c1d38bcca17b376c1ce8bda9baf382c6eb839f17ad42ee2a7824aa17314c41ba50b783e613724e0c137026a27026a9c5e71aa542d62a683cea167007c09350a9a1521ad2328c5770ca142c64ed81111249247e0878113123d42be206898ea15b179c2ec50ab83ca0ca2854c1690d1d429e27b84fb0b4933660f08cd90651429608881e909761e3466cc7070e161ae43648cd8a147073423b50a185ba0b6c0a08ee29f2b12ec7ca509f89223ffa84ec201040a0b6a66cccd902b13fa680381671fd13da605e8f68a077167c81d509b853a0c3a84cc4cb1ec9342e17981e9021e342a84bc341067a11ca84ac2050682175c28146278c4e05c424b50939a220e1c682413f88f204fc23944b19e5a12c27cac6451f2a064a6dacdbf1b6a0e146d550918222065a5aacb550139423e0a282e09fa307d47e84c579726315c1c9819899bb04ec2344c7b99ba31ec48b4cdd821e04444d34c7b8226254263cc67321152e4e63d8c7919ba34c20ccc1991725337615882b519b9423620f8468a1171244309413f827e10da844c6bd209d31e663d8c6298af31e462b418f83c2063c0ac5087898612ba169c6f905a539e61d8848f1e55387e70f8e7899fb0e7c1c98cfca10b3a840a3407f818a01fc04090552102101231fc63f0cd5346e0a282de9a27123430c4bbb90c2103c4cf4ae583ca1e32566c75f0e0906de07e8436836b043c0aa4199840e2b945bd82ad1775065e0cb81b50331057e3378acc82b7057c0db815a99b306f40c94c579a26315c1588cd899ff346c67f83a3072a2e1267fccff073a2e2268dcb8d1a360e64681508380c23b8a83fc05d20fd2e4e5728b929cf3305473c8be697f32fe460e838517dd420602f846f06f5194633784c90ca141fe16b8220a0fb17dc83dc35f08d50ade7498786813f0a1415b409b813e000404d507983da06a283bc03d08be41d62de8ed2a0e70474005809c9f3b03b41494af389e213b416a8af300360a9a3d5c2010f5538a62098f9c9b2307ac7144ca7994e364275dc5131d7520060168800a07b141c81e4ff583ce3fd27cbc67d1f2d1ade25d86b6a0bb329c82e42a581fe0a9274fc2b11d3d3b2e18e8ecaa0e3141c75d4f69881a3da27a2c4b71e89) (q (ReplayFast.packedGroup 6 0x126c27d8f33075a2b0a54bcb05007e00e412b8259152d2c1658c850913d62b5c583854b0002135477e83470e221c4c340873b06c210542d38585160a2c3c585846d09a2134c51f862d0936195256bc2590a121c9c56b878b14d12b5e3888e9715330f041288a988e4f00e41b78727068d2b2e2db867694ff2a8459d8b3721ea2ae21e0c4d509a201f42a283c08d472ca412b8acb046a29f225ec00106fe0e5c1d2835314f9000658c80010a3a2b5c25e8b57074a2a3a25ecb15074a12f42928a7115060ee474b877b1d7515762a083b91d1e157225ec3a1074a0e2c1bf84ed097a1a8c1aa800f15022a1c53f8a848d4713b42788a8122ba0f0c351515d86ea2a1c2368a848d472a1c3518a84897b0e941a784bd22ba0f54544515d86fe0d5256dc23515b5456e26a83b9082a456639d87289a4316ac26a8641082a1cec3be84e2965f17f43094ad7962a2b5c0004af18036049a575d0f51585121e269848695af147429285050ef22aee5718235151d2aa620b8a8b81b22a3a3bcc4d50b561d6e20a873b0e821df43bc86898ac2139429f4647857604a2293c0d914f90f9e2d58b268003000458141c79686122c505400196324554278850515520f9c00081c7007a149c22c89eb068a1c4428f87450851149e278850516a62afc12989eb0e721cec5a586810e260d841a28b2f088e40745a241c78002455427885051dfa071c1a3851f8e221c4c340873b06c2094c5a98b49166a11645a7846d08620eee26a84d316860fa41e18a4484a713542d58414838f134c229875b0691000628f915509e2141426a84d113d6149c388871b0d023a5c3708361038e0dbc1dd800100fa3bf432381f715e2094c575464784b2191a293d06d068a116456d41c7960a14148aa89eb0a3e2a2c5838527038e1a2401f8efd04b22a8a344cd210d122b5a293c2591549071e282851f09e21354293846d0f161c4c39d8417229e0f7c5a18abb08b2071a8a7c235152d2d0e2698a36951714148aa89eb09aa134c04780391dfa0d1c389873b082e03645878b0b0a4e11b459d83eb08b228da293c46d09e213b426984311e5a006c1be83c3146e116454443e795522c648aa84f10a0a135429383e7007227ac77e83470e221c4c3408e970e760d841b784150b562d0c28f8ad7159e2b4c5458ad896872d2459a8b41169e2a2e24d86a388da10c21f3cb1922aa14141f384470d1310a4344871706890f9e58c91551552149c32384f109de141426a84d10d46147c1f38ad715162b4c4f58ad915762b3c1b08ac98e421a043958711077600041a34abb89a640742368aaf08be28da351cb1922aa2aa42938647096613c428284d509a62aec1b089eb0d46117c75887130e7610542d58b49169e2cd42368431098228da4f5c4d308a61d6c1a246a389e2141426a86a3068a1c4c39d89ea957713bc28284d509a21c84340873d0e561c4420a83470b5600041dd91568d4713c426a86a313d710542d58b4915862d3c80e8b348d4713c4277850509aa134439c873b1d2e1c4c832834700020eec55d8ac90d462cdc80e8b2a8d4713bc5458a848c8f13c428284d5152e147c55585ab082a1ce439d86810e260d84758834508a6111c578452795522c648aa82070a4e2d0c259914f0b02071e2ab86670376071c33084d30afe08d406d86a30d4a1dcc3848647065627ac5098a4109163bd25a1c50522aa00fc77e83470e221a0474b836106de2c1c1ed84d509a2134c5858b050936283c5188369147d0dbe26a84d106dd2aa65548b1895772ae45458aba95e32a8c5498a9f203a2a92577c24f15e12aa68aa8505151a2bbc5a884590f1644f438b80d90ed62aa48a9825916ad2bbe282915500663bf45a384f115de3ccc56083ad88be0eb2577c4d509a2126c59f878b0e223a5c1dc83bb16ae01ec03e8aa904a62bba1d6c4d509a2134c50e8a4714a60da424583ac9593114c22c8b4b16862b2459c515389a2454a77ec44706923bf4214515796a62aac5a08a8b169110a626884d30b7610a289ec4d5082e44f41a25155a2aa0e641cb8a8ca2ab2c9c3b4c3a514f912f626884d30b76110c25e8769085112f62688641088612f28a9c64109792ade22c845f165e43d455b43b989aa13442a083b886c3135426983608eb71c5c3ad8486a2a311b450d436f80f60eea1a6c33b069a0dba8a7c4d520da44f420b514589aa45121dfc541077d45362f185e92075452e18f85ff0ced02962b580a4a12719f4890436781160d9a29cc0610a7133f62cb84df039e10221c2c38519fa424a5c2c8af00d6215229cc53906f10e165c88b85070a2e1a8a4c07100de20c280bc517202d451e035889c8b9f174c2e786769a4311642238d20a28b41b489e8414a2870a1c374514183c2078c41c513f91b201ac43b513d8e7a1c522e4c5c90b8e19da7c4c1eb081e3e2289dc1210246031a783c0bd1e0d44e62c882110f213b167628468a26f064c89ac6c30e0a0c92899c5fb0bf2140a7fac1eb05da3f5c7fa4d538ade354a898c2fd1f713d467a885f90bc61852804c1eb201144be2ff848d028a346c23b82e105f239d2752c76f1d4a1d32896c1eb00d6402680480e0a257122c1b483b29fdb079c7f646bd8d7a435a894c65d0651008601083d0a24f178c30951258bfa11e2891c49109b144862c780b90d51447e1ba90b9223b) (ReplayFast.packedGroup 6 0x19441d444a3818a1022243c1dd091a0d8a214cb5108b211745938ac1079301241ac43a98aee16e21b1c47d038e2c6426a84d1037607142698a4b06c629747b28f5919fa165c448895506ba137c0e888fb0922288c529806d0222055c35d87250752111c22c8b4506df173c218436389a2134c2488f651446104c44841dd89aa1344269848d03ba0f741ed84c114961244511836314ba104c6eb889086c7134426984d51da2292a0eec1dd163200040e383c909362d1c2438b3306fe135426983b1151a0dbc02a84290e460d8a243c37f07562a345938b470066145477e43c9891a0f0626884d3147d077624684d109a628fc250849b0782123425980011632130c262833f09aa134c517881d146e29044a183c90bba264c89988e90222121c81d840903ba19da243c1bb09a61764142829d1fd227421e0c48d09a2134c51f84a30942126c24681c700022c6426b8353090e10041ff84bd2102077c53183c10066298225ec53514ce19da243ca67223d0f0628a8a6514c20e6477e43bb802a009409343ad802242ca1b7cf43168e112c56041f788da126c83484fb0861071e58c81c70a1207dc3bc434584ca420a0fbc1f71632071c1a2876886c309d484141f787760eb41b081c71632142400083ab1d5e0d4c1ac83d5005601240258abb06de0e945418a6d14e21b6c0fb43bb87760f041d68361075600041ac8a8900962b6a1e0c3ad06c20eac0e385ab1632000426a83c1074a08d420a873f0ed6454c22e83590092012c55743c1875a0d841d5800116320f0422e8359009229b21e0cb19038e16ac32091530ed61e021ddcb19038e0d145918769163234840e343ad875a0e2c1d28a80875b2c640e3836f8a121de21b0cb19038e16ac28484d506c20e843ad436186c22c640e38345164200041d68aa506de3abc5a5436f9632071c1a28b21008a16ac284800109aa19041b7855d0ece2ce439d83d9082a0dfc1ab43ad86c22a1c58c81c7068a2c842d58001074a08d428f915b15b21cfc59c804b0ed60dbc1ad8b4a86df2af48a943619632071c1a28b210b56000426a80490e3a0d641bf915b082a2ce439d83d50efa2d2c32084e2868b16ac284839704a6456c4f587390e761a0438984bd1d620d14782878b08b2111c01c8a6914fe2a1c1a284470f160d84542834508b21e2c2368a8909a2134c1ee849b147d0d862238ab71659071e58c8509038e0f041b78b29072e27ac5a783bb08b2117c2238b5315862d2425f846d166a0d8434084870e222d041a38039075912fe07c8433093643d41f643bb8a122ca41cb89eb169e0d1438886810e8a12f42148b35169211b425f84c1077512fe26884d314a50dbe12c836e890f13542688ac886df0f04243836f16320e5c56b8b06897b0e2c1b04487890e0f040e38b19097a12fc58c8a9b072e142489e80d914f112fe1e08b02897b0f6c25e876907b612f45918443163e117455a80f9153a13542698527082e1ce43408361163611b480e843309ee0f0c44481f301d2016c1be44bd8a120e5c22c8aa700720d1c389873b0d450dbe54e8b1d06de1ca439d851f14f9121e58783c1163214241d089eb16050f060e3848707820f941f083d7097a2a9459c836f0e521cec28f8a86897b000458c84bf097a1ce43408e970e3e0dbc553845d0e551c7e2698b3b150611748108ab91656012476444bd800212fc58c86a308ba12f4394871f0e56147c536804906b20dfc1d5836115011cae2698a69152640840248ec9153d1a8e553851f151112fe58c84bf08521d1c3a4873b0e5612f625e851f06de2a0a25fc4d3097e2a8c53483a50eb22a7c1b087210e5612f225fc4d3097e0dbc59b8a83074a147c39c868120421d6459544bf8e5a1ca43b5873b0a3e2a1454484d1097e061c0c68a6d0092395a28fc4d50d450f0628f8aab0782121c5a78b1909aa134c54783a501b2105c39c86810e8a40842148b3516921d661d591508d470e94351451f890e2d3c00084d3008a147c394871f06b22a3c1d590211669147e51c81c68783121c5a781c700022a3c1d2851f155601141ec835916820eac59a83610e421cac1e0451f8002121c5a78a8f074a071c58c84d501b2105c39c86811d2e0d841b78b3516820eac1ea835916a6012422e8ac2890f071c58c84d50742147c243844f16a60f8c1ea8aab16820dbc394873b1551121e0e3851f0742135424387570eb23a5c39e841715162aac51cc3d916820f061e08aee8a3f0f941f083d707422c6426a851f089e2a9c59d836f0e521cec20b80d91511147e1d084d5090e1d5c3ac8e970e7a105c25e836f01b22a0a25eca991541071e0e3851f18ca12f40e3851f14722b3c58c866709a206ec2698b2f146e28fc77a8abf13ce130c7da8a40957f2afc22b8b4a959f2c6426a84d31f1e2af451b912b14592af6227845d157928e679a8ccd14722aee8a78a6894733e3c1d58f3509aa28e45388acf01b20d8420b8a978e7a1c8251cc23514f11a8e06c84168a3f071c79a8aba838f12f458c850909a2134c3518a97038e00e44f587271dfa0d1c5a78b4116921c4428f868116a60d8424d8b3508da28fa0e3c4bd0d462a5c58c85091556071c77e803f04aa2b8a0e3caab0a122d244f58b4f0a3e2d4c0e3845f15d5147e28489eb09a212cc22c83451686147c2178a38875b0edc5a48b5322ae)))) (q (q (ReplayFast.packedGroup 6 0x239c2658fb905f6231489888b503de09cc0578f25115206bc0d888c9042205cc7f182870256411c69c468b819e06de2e781b68ccf084405c858f0f223e94070466185f6196e2ff86188c63127421845d98fe61fc401445c782b616860f48fd68b37152c1e84523a10a077a28fc5110a16145473945058a16332a271cea71d050b762ff82dc82eb05d40d44357809614941ab449783f601e433f447580964462239c7150efe3ada121c2430f1510b6876906c87ff16ec21640b187b2011405841ad82f207c426281ac838b12dc34541c18cba196c20f8469092e1d7c3a941bba1520562010c3210b4219da000c4d50002008426883ff09a61234525400187fe12441ff848d08e6130480283ff08fa008400085db0cce13540e081bb038a198426988251046285452289ef1eca3df447988891296104c6858363149a266c52790eb075111ce1ff802100021354269849104a612348aa8a1487ff008400085db0cce135426881c1037619841ff84d908e629445238475099625341b188f488eb0084318447380421354268851e8853131480043ff87fe130c26c43ff8cc206ec0e084d50cce000401084e10bb6136426083ff146a23941b18a2c87ff07c401084d5127d05f60c0817c87cf0eac12943698a3616120edc2fb1f7100861f3848d09c207340e786bf03b600842688a1d2066282a0edc00106fe076c819825308e9076e1ff84e106fe0734069802100021344271859703b60da21ffc02109a212347ff888d206622021f3c02109a2134c52980210e3d0f06171832e8773060c31c830e86e31ea4386832a8043008426884d306e2124426c8ef1077210a42ec8a5e87730084269903309861c8c47480210002199c0e081bb0cc2134c4a185db06c50dc6010837107720004819825322a90ee681984d314190dc601084d109a6288c268802109a623ec00085db0cce07040dd866106e2224451f8f7d1f5225541b18a5e86e3008426884d3082628fc52e859716fd0da61b485fd000211dc21b80131f6e11d21b4c5fd091e3af2010c021039e1234270436389761a347bc4021891a0082129c52106a5071e2cf8371081104fe0ce8126804300040e380210ce604fc2e586c4827f19cc84b859b000204fc1b483ff04a614841ac80151b71094e2cb800109a20f0481d85230a360ee423a825307ce289a010c1c70002101c20481db06d20dc41b180210aae16e423a8ef109a2237c49c8a27022216ac5608f330db50f06268847510210d8e19f852106b20d4c00a836280430cfc00084d90772146c2a583db00410ee65948b4f08aa10ec5618f331691071e0e383b9080d076e2e485cb0b8e076c23b43b989b2126c36d41c78782071c1dc849b09b1071e00083c10b9619cc84b859b0b3e071c28143b980021484291847304a62c745908b27074216ac8ad42538a0a094c1dc8b3f15a616ac8a24505872e0e545a642539d2e1c44394873b04a641b456f44738002146c290850516822ca45a78b57072e1154226872715862d4c87a8aaa878319cc23983c0838f1a8c2cb86731d7a40cc41088031ffe104c3de4001838e2cbc00081c709b213042698a37038e000426c84c11de23bd439281c10376134c4f3894311d23e2c7e58f788e4b071c00084d909861304391c4d314811c7e8198b4282fb05f4014447588ea2c841cc8a8688eb0e8c1ca8a7c88e719bc1ff900d08ed0f0623a847303b219cc2044001838e134426983c1000210a452f46db89c217f485140018bfa071c00086c588ee1a8e0e684e08ca33f2c19440218042140a1e0c1c70002136427084c9039a0f042aec5fd08ed00060e384d109a600042ae8a5f09b217662648a3e8abb071c00084299dea134c26889fd1de2255421486c30e0a3e2a214c4d109a623ec0e081bb1ef2294a000c1c700023bd426a84d1038206ec214836908e227c452384e10c2e07c426c88f505c625342598111226d147e2648a30885313840e691248003071c28f8ef10002133c26c400189a2147c0e384291ffe157427081d100021764318c4d509a228c22ecc34109a2165c2e78409086211c41b8881f1dfd157650788830826290a28fc1c71ffe071c26c8429038e000426a84d109c207442ae851f11ea222c5238631090a01b4543451f8b2e147a2aec1c70992132c26884e30c62176447e855d090a2a1a318c4d109a62cbc51145d9838e3bd426884d308262254448887110a221042fe84850c2e0b8c85244e389c628722aeca27112601b447e451f8682173c2048407086210dc1b883c5004a140a214c1c7039e13821b1c3c50a0507760c18fa0838f077426a84d3091a0d8c21481c7148a40cc51b44298a3e13542698a4f206629020e3c491038e000458c855d09ae10a22aec363091a134c26f84c111d212341b18f7309be13042ae84d312851576000849106c613041a9848d08fa04440e081bb038a134c7bc86c50d72055c506839916050d8e2468b1909a207040dd866109a6294c47d8a3f06c6132c26b84c912aa297c2ee89ab0a4e27f47bc86c31edd149e17e8ee08a3f130c860908689c722342098a58897f22042098a3a897b18c431a85028787165c20341dd891a0f0c5a1849103ba071c00084291631121e3168654878707740e38b5109a6135424383c3091a07742488f65148a3dcc50a88891296104c25d8a4d149e) (q (ReplayFast.packedGroup 6 0x23cc3fd881289fb288c0ad894d0fe5056e52187b50f85040627e82f905f6008c19e834102021f041d78a23066218443e381e902b620ac40b813700e2436a0adc33b067a056c71087e682b70a0401181e909e6005c10687c1075e0cec19e87cb0e0e1ae4521815d02b604dc4078385056a2fe23e5c02303d21f0419247c794460cec19e8e210f8513f63fb84fd09221f3c3e0833b067a205c03887ca89fb23d414084fd11d2353c205833d0682040451187c711fa01c43dac06f0f6923f63e0833b067a1f2e51f8bbe8f8f1f0c4078137145d13f619e834102021f0427f84f309fa13e409881d911fa288c51787cb0f6a1f1c3e1806f148128be0f48a2f148701c403587ba945f1f041d7833b067a0cfc5df8bc11786057435d86a5145e20241fb8ea90f7529061af8bc0947f28bc5e048f591ea008a517c3811789252e2fb87fa8f830cf44a587c10f86288e19d833d076123d63ac88f48f83288c6a782e305ee008c3e0822494470bdc3ac4a15862605a4562499b8aae433247acee1039a353c474c5ff05bd06ee268811103751a4e3498072905337642238e028fff19b432a47fd83d2435a213c33b067e132421347fb883e33723fcc3e904b20faa3fbc3af06611fd621f8e2e8ceb163433a47f1887232723e4c67b201111fe33e85b2875f1fc41d787f50f8611fc3e447f58902120c40643af88fa0eba3f8c47d144620a423e84ff09e613f427c87cb090a0ebc40747ef9fd63f2c7fc466780d6199a3efd03f22211ebe2ff86168ec307940b481928dfb188433d86448a031bf480342db8bfe0b6a213c58307d10cc619d833d1c3e1fbc3ef83af0662140421387611ab608ac11387f11a511d8611a8237045e34fc3b08cc8884f0ebc5cf8c15045208b45c68761178d0cc63f78331084e3054285822d04662e7c5c68d4f04aa095c12e826516c6305c5d78039136641aa213c7df05f22f1a198c3af0fde1f7c19882f9075e109c19e833f1b7636dc6718d4f081636f44044427846208dc694433180661ebc198833d0682095412b824d0fea1fc43b08dc31b6e30dc6e48d630a5601e48328711084e3a423b0c4f31df20b0c3b0880c8fe31fc440647f586760cfc11b822b1af239447368d5b21c61e2c6a7871104ba0ada3f7c7df075e0cec5f387ef1b5e08dc71b47ef8f8601ac3dd82f90fdd1fce14088168fdf0cec3f585011aa2084413a87e08fd31fa467947df8fd21f7c67947e997ae08d470547df89e6005c10647d58a221584759878a8f8313cc00b8a3104191ede0f482f721ad1d8619d8341193e38e4360ccb9089239822ecc66d0ca5135619e833f1c8d008e01184d50ffe3ea43f940238eb20a0c26a87ff003a005c01380230bb2132426a87ff003a005c01380230bb215dc360473588fa43e226ac4d50faa0cec19f87f3099602bc1f546c186760cfc1f444d58fe61d643ef833d067e13543fe89d10ff21fdc3e087fb0d823d143db8761213e1cd43f78e471ed21fd23e0c4c111e91b060b481e3145e3d1226ac7f30eb21f7c18c833b067a0cfc1a088e90fea1f0426a80bd03c2285425984c10af61fec1f687f702d2023c08881910d821d743478f45026a1fa2474c33d067e23a23acc27513351d263ac874894730b64110499b84e6266a518c2fd065d28be3b286cb1ef21f02511c5fd212d1fa63f481010ff1266e13b899a942b0cec19f857b07d127f608a85dd1f2927ae7028e110882376a479c4c511e5279e24887bc93a317f424690969337102c3fa87fd0b1a1edc05d833b067a266c3ff867913ce1aa41d887ee93371edc4cd87fd08161fd420889d093cf079c3e049d1804e007401180170bb2132419d834117c62ff460084410fed102e2d1833d067e033c205499b8f6e01ac3e049559cc6112465d494d867a252e19d8e2091fb0cf419f8597081523ee72f8e35088e39aa47ad0c11fbd23ce0bc8fde91d3165c20148d1819e3a6a451c29505b922562e98430912718b421b48918c9a19da0c2c4a50309222e2f6861a9113151c2a486768be3172c2f8488398f6228c08a88ba89c73a7427148518b9610da412c6730c31208e8808d2f1a0e141c68248218bc617a4281481f9fb6207c64584531935207e22a84571bbd207601c83468fe31fc440f881d0586371c22a8c84903f114c22f8cb6903b32fc22a8e6e8fe30b0416387f0902300f41a34803818a02fc1e747f19b8e114c6e647bd899213623d4c0a3075907be0f788d08f030f6c81747798b2e39323b5c66d0c250d3e1aa834f06a51da62468ffe80073d6c00147678c12423a213c05506721a0433f84272041138e2718f2a8943154425083d08ebf14842f8475b893610da3acc2af056a31da3a4cc9b055a362a3a3ce1508be376239fc0bb09aa1c1c38586b90d4e07240aa818901b51cb67b880dc8e5713bc27d85f08e530bb47e247278ba20a9a392c4f10b0919d620885b0823716ec077811a81c709ac771407f83e6020478586750b3e01fc7ff40dd81ba06e40714723862e04d4366471f8cf605a425c8ab28dff02ec809468d81761bfc81643059eee059c18241ef83de1a32362c4911de91afe331830283df1b140fa81ef114209f441e81e304e622a419782fb118a199c03786be8d8b09f441e84131dea124446d46bf8dba236a351c63321351a3613f88f6850f13b427b85f083df) (ReplayFast.packedGroup 6 0xfcc2608c5895b72aac1704ad988e219da56bc7ed0c252b4e444863a954300645504ad190320df2567c5cf1e592b2663d888311ed2b1640c837a9587294410d4ac1955619da55fc2f90bda185255ec81906ed2aee1a088250bda0bfa55ccf3104412ade02a852b1ddd18ce22d86a88c0b1aa422f8f3a8a93152431985028c0318043028502956b005c4044aaf8a620de2555c6070c06140a554c021002d2a9e2a88676954b183433b4aa1803e051a547c60f0ced0e366238a8f18750e2e1c68bdb07162f4a1c6caa11bce0e346fe4aa195420e2e1c583a5179d2a8e3f6861495430e4c6f14a9f880e14e47104a979732351469c8c69152e353254ecb650cda434a54dc62f16c92a6619a83371bc128e629b8a38952f00cc0134a938cda18520d2c1a5033e077a37acafd152e1062149c6f505252a3e1cf8b60951b3a0c1d84a8b99da0fdc6754a8999ee0e7c5c14a878c32186c28d87ec950b039c07281de8be314842f84a8395062a14418811510592a160888113108d2a0e41e885b021e213a540cf2320b129fe01a86b10d3a41ca53ec0fb028d29e64ec841113c129c682c84970d2929b601a8ae1013529a62e882a2895312a43d244af897a12ba533c07b148529961fb8ea494c705fc0bd8028811302241e84105827a0412530c2eb042219a252fc7d701d1297657d90c2902f2f7c06c8e008e931d2440b8c5294a701ac0f382f71f4613ca063c0c704e1294602e805903bd040e08185d715b9090e0198242949f0aa478a4a4d8a2a3d7a158c2b11f39009e22f87631836009a525c01f02551aa63548a4b1966116464e4a4b8882110c65246a9995e32f2043c08703bd06d60f282f303690c3e05d858d0d51060e0c18311061e158c84a81dc8ca307943288f4e8ceb079489a86748bc3123459743bd89ca0ef2274c4e90bc129162d58eb69487082401b902a9483099412d4a238a2a288a51fc5bb1d2128be106800f1dc5288e158906293a30bd417888ca800700f4001424381b2090a4a6c517055e43da479c1e911e5122602a84888d17168c190868a8eaf130c7b245ed8bda179428144e7a1063f82244c46502a203bc24487570d021d1427348fd8f5a23f2486c37b1c4123f63a68e8f1d7123d62fe861691e704dc69948a38c4212e419344ff82d213fa415ccb516b63282407c4b9101d209e26483ee9043163c00e481980be392240bccfb0562335a124c7f904922b442814813815a028c3e0480f82d23bec5668ae4901b18b432948098ce61852403c11305e6120409b908906491fee024901a8a6314c488e4017802e20823fcc0171aa512f600b84bc82fb005c0be4175802e05d23fbc01722111fce00b8f508fdb005c89947eb802e44ea3f3c0172299029600b80a482bf005c0af47e1802e40ea3ebc01720150a5e00b82968b3b005c2ce40a1802e02823e7c0171e811eae00b87aa8f97005c77f47a7802e1e9a3e3c0171dc91f0e00b8e868f83005c7444029802e00a2281c0170a050b4638387030df21bec16847bf87b62bfa2b2c5670c821a6c34f87710f0a17842748564867b00ec012c5bd06790056012801502551eee7d6853e8e830e5c40e46f58dea1d0420c47b583d2436a3d2c1d70ced056622781588eb319ec808447f8b1e11fa39ac1eb21251b8e05d8f888c630be445145d38ba618c2282c5190a0902c604080b08db7123436d46c18bf2449a063c01703fe031a251d0e709451afe0f08f7882e705cc85e467583ca3c3a334c1eb0d421a9437687090f22197c19445f780d6036a27fc4b91fd500060008b088477084476c86e30475081617c820504020b6a27ec0bb201113e60f482f7003913ce0f590d689ab13041e9444d83d619d2224c2f7225910e625c86fc83ff07fc10090ee87fb079c035815485a31afc1684203840a080c79b435f86be1ccc3a883fd0cd241ea213c11102262432205c46d15d10ebe00b8cac872b182c33b438388b611246e243418ce6184a19fc5fb0a750cee64f87a50e6a1b02193c67b164a0c9a198ce1f06760cc41ca838317e10cf6157901686770cc45f0838917c50cc61c883a3073a38720acc453087a38ba011c44f089a10e4719401d8cfa2d9a00bc023002e288c1d7801d0f8225344e881f3101e1f0c406813703d2435c38386b902b2041c08887d7014e056e57381a88047007400b867d14461f04011840b129a1eec40484110176056c8044023802e0c8c7e4801c802f008c5188a23002e25343f3427b83d21af482740278a2a0d2200bc94d04f6005c51184c1100d005e4e883af06620aa43e08027002e0d04248880f1026203409587c30226107c64086111966201c2ee8427103109ee13d8a23100d09ee19f833b0ff1040663190fa803b288c26a801d020225343e0833d0fd61eec837827b10121f8405e85910422098c37786f91ffa274440744d589e6205c00e87bf02021fb427e87c1075e1f3c09a84f9004607a40ae89d109aa1ad441588270ea241f227cc01d04fa1efa279c01d213e1efa00eca23020200744a687ea803b007427e810109f208843e0894d102e13cc5cb821104ee1f82279c3af002e007419884f9044213fc01384f30c2217dc3ac80230fc20bf410882a3041a1f9c5d18b7d055e2e522fbc3af002e1f04013833b068207ac4e887c3101e20344e0815d0bee43ec35a81270ea2))) (q (ReplayFast.packedGroup 6 0x2f165e290c297f308748774bc595f639d25a4cb4919d10c2610e8ac306122c9a5a9c21b21dd2d2622c84411a4d0c3621890a706dd05ee0ff830d061605ec2a4454ba04e027403d8d688113152c0444b2b9fe63a0c4554b0791563a0c4684ab5888638b252eca5d206126d667a8c53031a309a239c4730ac10ea67d38f491962111c651438797f20e1c71183931c81021e2a185411ad1020e041808685b717f46894217842e0dda115c4910769074e26483a8827b2cac4da82db11d217fc09e8615189e173455a8ab1136a2cac47481cd1dc205040e98d1b063e08ac65e8c2d1c4227424dac22b165609fc17345fb8bf62d4a4b8c9711692232c17489b4956b2ad4765422b844a095c1128b0704aa09341154ab583fe164c2ca8ab4965722b4578c257044922b60ff8373965616e20a1c14306e514a62a18528903b069c7cd4373819a0dca239ceb3068d08ae2d38bc504562bc4456851108e620720afc1ff02bd021604281de8dcf1b9c78c4c2d8b720ec440c87788abf14442af8f04979709dc8414bc59796350c1178dca930f261c4c245298a2614a475a47ab82421eaa5d2c00f06f52cfe5938b3e96bf07cc67242df8a720b7a5aec8250b710b7e68d83751dd214d416f48ab8b4622aa5a9c5fd06f52c965c683931a1d22ae0678270845722ac5ae8237045630ba578cb251b6525be0078af0915b35945d2822f1a6922ae61c8b5f045e30b2271c4e307650bbe5a98f2a85d736fc5e2823519c10b9e17382ef115a0bac45542ef85ee0bbc4b74b5b8fc2100a415c5ff195d1fd62f5876b16c91fc65ad87f508a21fc23facb5b0fea20aa657c59d195d338e13682e0930f26244c6897b130e242c20f880e99bf388402b4adf95be0fb266ece0d19ba382a533cdf1188e299c67b4cdd8b5637e266dcf671a01332e0ff8613155a17e42fd80a482bf15e40af85b883770c640dd4cb9891e44921c0ccc31a32111c68f405780ae32e467740578702330c6e78dd11a8a015c6b3438199d6333c6748cc5070233b2657ccaf0f95332608a8113113d32f63bc85b89973330c7674c9188aa10ec64841d783ae06a25d1cba319ed2e7e629845519d122fe45f8a2d1102104451d4b4786ce3a72354c1d3173d138e27190828c6700f47ae40fb81f62d1a302c6050d5211743194cb585fe32ce2ff8612995f085419f45658aca32ba3adc52b0b7a3a42254d06909f61d6a0dbc4a9036d32be45882f712f932b62a683d0994318ec01048bf910228ec4f28a2d0cfa13f2173c2f505e20b9c45f4c9f89823d92553c8db130a043c49a456585ea0bc4466454d8a9a2a9a2a8c45d0ac9126e2a68551151d10ce24d8432993b150c54041bb826e06ea64dc981215e26525a6c1ed1ead27464e88b4d12f51cae39583689903452c55c4c7b8d8216745a04c6395f22872552c5e90f95154e35c83fc8a9f154c2a78aa4986f452c17f4c1b85e20bd40f74c1589da419a600c57f15452b063328fb48c6b0c7c56043cda16a0f3c1e6863515492fc653d8890852f17fc14b4be394f614ec3e54bc99792415a5f0c3670772415a5e4c3b918b1135626a83f2978f11047304bc38fc21022253c03919b50fae253849d07d52f062608bbf9e222c9a5d7cea709cf430c273472589f61c925d1cd87055a325a5d0c67b09f92e7e0e681a884870e641214a458a0e291250ac1e51429224e314889282eb07fc0ba43818702015a013c03d004d2d5e33e8b56972f10447b643098baa0c225cac49b07aa13bc1e8801f09e210da593c20f164d2dfe29b867696fb0ad45ef473f83ce1cfa5b3c2f7226d1f7e0f187de837707840dd436383c20d8a50ac4d114291f562a187d48237112c08d4b578a7a440a14bd09d052d2d4e74e908296a315d40ff80a50f9e14ea26ac4d507d926de7008dd308be323a3ebc9b70fad2d3e0b38fea969b0bdc4574633888a18cc7194b4b80323b8a5a4c97105ca0bcc4604b4781fe077a3b7c76f1f863ae23ebc8cd05d6230a3c6c1ff0fad190e33d86430f192d163e084768c0b3cec3028f4b0d512d0e3e786768c03180433b4b0d961a2d063f68ad70c9219da59fca511dc5075e0bc81d68aef420c1d843a9875215dc86e4ad38242048c01447a5826e3f720ebc1d70f4a05dc5694b39826e2ce259dc1ed015203a259cc15d06be1ad259bcbd71c160e946fc4b339706330c5e6418183022ccc59accf704622f6a599c233046e2e0a116c22d17b608ac6a4422d846e08b45cc4b2f88be112c6ea4b2d8b26165455d4b2b8b2616542f688089653083c10e8b27809e3cc21d7caad0bd20eba562c5311589139e2738766900f07a44034b259a7a08bc5df4b2383e603a20bfccf517b208d4708417b89ee05fc252802902f63c4258ec60d16390c2618480ff054d06065de8cdf046a36920bfc18102fe18ea590c2cb1eae0a9a58fc8db13b626fc09a87b4963b22242f64ad195ce3b9c7798ad0963708447834b19a1b23ed2581cb0312b52c3e6ed8e191b0e41dc64b4b0b97be2f345b6907717612c260ff80170ca52c1e6d58b05960a0e941cc8db2960b2efc1cb8bc89523114c5d040578a8a01f41fb8a9100ad2c0e10889bc95ff07fc0144afd863e140c55585d121412bbe1fb84198e9a456420c4307860e2a3a575cd4b17ba08bc70b4ae3843a086c276905295c317242e882ca95bf) (q (ReplayFast.packedGroup 6 0x41413982fd05f60a1c5fc410580460404308860d020a2ac42e684e11ffe07340e885c905fe338c141410582fa09640118101020a15c4308860d03fe094415e85e50bda13847ff84c103960a0c1858ca082fb008c09fc61109b10416306836914d62222080c0230c22193c26c40fd84fa0bfa011c0231dea05f2015c1e70ccd008e08280fd0056008c12b860f0202084c0be832d04fa439418d90ef03fe087410d90831a820c2456184ed09ee003c00d8059036e04fc3c08b5b0e92260c4c283811316104442a421381fa00ac80a80230c9a03f412b8a8f1a8243ba0bec02b01fa0bfa082c0fd005605ec080c27305fd03f6080827301fa00ac65a410185f603f47ff828281fb08ac18f8251020a123407e8e2115d222ac1ba8217223d03f6082848d0046135c115825704b203f426584c5099a1c9450584310c1e05f4080826d03ad05f6877831f04d60b5c0d140fd80560414139848d0046135c115831f04ae0964094804d0c1e03f4877831f03fe0b8c13582d504260b5c3a481df02fa261a07ec2570b06130c448826d04de03f40808a0a8347068c0ce81de820b0bec011848d0056095c12c82831646030419d81050996305477190ee820b2b9c26b81ff0252013452f90ef063e0b5459f85d302090cee12c828315ce008c26b831f04ae193459f90ee82f7095c65740c78022292a015c2fd0055015e799849d15b21952015c02b0046155c47d80570b06132c87284b3126a276c51081e50982318a02bc8fb00564394505402b804607fc128825705f200ac19d80570242048c0bd828306420d1c4149115182a0d0483f80c680af00ac02b85810ae20ea60ff8ad680af095c12882f900560cec47d82a903fe09640bd828306420d1c3b583410cee17f402b4347864215fc2b78c7a82f73ffc015c0230056132c0bd42d18fee2cea0bdc02b0ff2183c17c802304a2095c12c872501d20a0c0bd82cb14ba43ec1d4822f18d609b426b81d682f71fe412c825704a2008c47d802b0e4a3054074828306420aa40ff819d02461414414907f210222ac710817b1fa61efa0bdc1ff011a1f0479786e7141103a60ff81ed0fee03a2015c7f911f60be4011825104ae096416885810ae21084401828305f20aec4b790ef07b60c84154822104da09ac54f8ab909ee0fac5e0830102f600ac1a385171d6a330c6e886d71d263c645d482351ae5108617c82750842200e1658a5d19b643ec11a83a888430be44b78b5285a3008c3fc860f11f60be4154825104ae0964267848d09ae2bec4018283064222242c2805705962bcc43c4057982a25bc1d6822106f60b44710842100ad200e1288c150552095c12c82751dce03a4568821d1112200c66f47f98c1e0be4011825104ae1fe444a88788ff319342bf860f03fe096415d88bf05060c8401087cb0ff242b424684c3160123ee17c83b104ae23ea45fcee717e10cee1658a5d067520a60d18828912b083c0278bf1112209b41414829833a14140ef46e7942221dc20883808a0b1fdc3f58282868f3344674850510521b9c1a343818702374a43cc2cb14ba0402414cd15088e345a405c62d1129190e4a88413109d145e28285170a1a39022d6c87d1456104450c454b882227d229dcbbf1dc5009634e854a80473d6426c9005004a095c0118cbd05fd0dde248848d06ed0b466eb88ab0505008e011847d05f212447b290e500d326fc50f89db11b6339443c4025a00a008c12b82590aae0b8c29d806902522d643a4897f134e24444d48f3f136a079411a85ad0cca190c0128d8680d309443148068851b288449a84b9143901a612b82cb020e14ec23e802305c60be424890e5137e2c7c5108a1f13b6273440588db126a04d457281670c460c14035806700d20b44146818e8ce3309c06c8cee8cab173c797453b8046094412b82590afe160c29d81290e92264229dc6550c5a07fc3e386710cda0b8c16583ad12de2ad4656853b092212344148275160e22fa414c2830436375c1bb8be2804740140114159977620a2011c251004630bc5e28c2c8047008c12b815913d604a440f49eb82521d24248874721ca21964c684bb121505660ac84d8905338c42218e408c8f230403588648c534304185415982b2095c165896f05f212343148f2f178e27ac11a8b488c5313dc6834605a27e2cca0acc257059625bc17c848d0c0a13dc79781588c0b08847ec43d19ce238ec2238e6282b320a470a40238caa18b401190c30c8e1812011c6550c5a15fc0ff87c704a2008c338866f05fe04a4786860505060dbc24690b680471954316857f03fe1f1c314856f0b06094412b825905963ccc0ac8bc7004614ec1d683d08a7725bc337866d0a752f1e6088be508862fba0acc6550c5218b412b82cb1e6615fc0ff87c70cde19b42c1825104b2056460583ad12de166c29dcab5092212345e3853b06ee375c687cb0705052f1e10d827504d62a7c89f4ab59e1a3d94141445982521d22011c023178e116455a4bc780462f1c71c4c9584e20a0a47dce8321dd10ee46d806b10f10a361468a7082b323ec0ac8e3d087639923a3c7471929342e7298e59088e389a683c22121dd34160bc84aa985f0be46174d01a0b60c22672c13514a5338603585c6997b0b548774caf8762313e84190ee9873110c7124c2f8576297430243eb87d63cca616c1290c09) (ReplayFast.packedGroup 6 0x195466087f1194a32ac28887bb16f61e2c38d869f0fee319c12a8c251e021f0a3fbcb7b046a32fa214c4291dd51a0e2d5868320e11fc65bd8cbf0fe208dc64447f185c608d46338e991e291fae7e18eb68f87093463a465596f632fc11a86548f83036453247bb872e32fa341c52b0f75195612b8c668b93123489243bd80aa1a0c81041a5841e013c820805900ba06921d4c51b04020e5432a85c911120ea21b2ce970d0201541fb83bd06c9154657488ab22261542078c1fd01e11b4e6c486411b0919ce336867307290a4612786d304e6092a0b5c625052205aa1a5c45b007a0d2c08e47bf850e3d4a3adcc3d1896311c619875b18611ebe4128b408f57150c75f8eb6862316ac577429985320c423d4caa1010507b63368b2703d9172e17d87ae8b6b01c40f4867d0a7a43f432644bd826e078425b8667022216d221fcf1b104a32020e8c4e103a23bc477a81ff0aea15e42b58ad70fda133c21f81ff0b9612745a1443f8af2133c81181ff0aea15ac3f68a8709662b2c2bc857503fe155c30e84bd04ae0a1c1cd82c502f610fc5108b1913b510fe648843f1ba91e9e2908f388d5f117c52642dd85f20b72004c02f01b2200434d86970d5e1a4400481168007054422a839d00051e361ec8ea28e5b0a0451d44f38e5a13ca3c0c0c71ab11de60ff88130d51005e2b7857f03fe2a8c324801705051d261278c9481b707ac06d436786ce3a04203472b86a60d542768ba48e4b15444684195837e035c0ca46e789e213b47b546c78b560e5c23946b7867228fa333c1691e791956107804f04022a92327ca7910cd193617b83288c7f04dc2418fec8c7704dc2418cd48c73123477a435f81763aa41af86a08c2f446c77145ed83fe17b2280c5011f1511fe868847e88df11bc0a3460d942221dc2088a08860f15e401142d9860e0a9a0f6c2d9043906be1c786171721048e0f681af0242048c30646379926310c0c68e0882b70f941f18658815302a40ad46298c8228820adc1ed02b518664f0893b144e1c7c515414780be051a30bc3911a2104ee4e088dd02762302306c78d0345167e298837a86d310f45f242498c1622243d383690b3e19241ca41438c9e0922050c143014117966e08c05046e396a2eac521079117466d88383190516a6746906a81ff173407f45898a3e1624720850f1c7d162628385091c850e1e1c38bb7072e2eca1c3c3a507323632159cda9070a0acc1c3455195d209c445590b88a93143c2a8438f964a0e9c1c78b8687c316a431f429f853e29a20a0c6730ece0b840a0877887b7412444d4021888a36b200bc0170fda00821e8c21d1a823c445bf43a98a9218ea190c7a9103905ee5b68c97046a314a051c0a30ae215ec01183e1027e028c2b8857b004601a41f0900481471b141d4817b0ae2095c0518277189e0eca051c60d03fe0a0c2c483211aaa028a1d4c57100d215d40bd82338ad60ea20bdc57102f609fc011851d0e3a003c139825705f62d4a0bdc5710c2208cc2b880690b6e09dc2ba82570c1e0be40bd8c650e3a0eac165800f04362d4483085d082b305641e8417b8ae201a413b817a85d7420c727423387b615c2118c2eb0462300c1198b88846308dc1188d1c8b5b124430c458b8922185a2c4c1ff0e560a0c2b7864915510dae1b58bc28ae3095c0c0436986d2182c44442498ade3002102c2050491122621f8488884307fc21044eb88fa1fc214bc2f9052d136e0538b4c8957120c59c448783c61b1a21ac1e516cd09262ff8abe830718e40c1420384060922202c5890b1613aa184c30909e23cba1ebc079204e3c74120434798fa368c0c68c34867f07c40d742a3899606c2150cb47115503fe15182a101fe3c9a044c4c3090d021604480850b350c4627b860321410a365e38c0a80d301a47be8069004614741a9821789223bc2109c8bd090226b2034c25104ae07fc011851d0aae136c2f283d707c2160c26c84df06b211f424681cb039e003c0098049080a0ddc0348217071605f40bf8571042616b41a386b71d5a0a3210bc4df039618a4188866f0baa152456e833e80d30b2c17c84350956085c1c5817f00d215c425d85ac8b9f173c59b45e589b616167c7802289b70f6c24884da842f37ec7008ded1bee110c24a821689b7008c31b80230bca094428e858509b6008c28e85e50e4a095c17c871d00260124864463787c213622a9c67d0652112438381c30aa5136e57d8637099e072c26d45e58922008c28e856f0751173e1d083a317b5160640b8c4a880b101c202859f06f5033674e9083019915c6425893b082224ca184cb0102f20c2229dcbfd1a3208d472a431d8a723a74185429f863a0a7a28bc3ad1cae2d12282d055157906de40c8376820b04140db839707323072257c1cf09bd111e60c8447181110863f581a887d724c450584b7141d015e2e7805687b7124465a438182fe0d1e094874910ca261219dccc3184d02b60d1896e8147305458e4029814602b4014431b841e013c3d5422385aa088a185cae91d4e410a066c4050806033487f43099e5e2c0427b84ae84df294429d41a983aa073c0d44217948e22344fb844d14b104ae063812b0f8603dc1704213930621544bd844d131506de5f783a51c8105f66fe8bd3046a33ba0b9c1731641041672e8e2b073e301a080c0fb0e4d008e12b80230202))))) (q (q (q (ReplayFast.packedGroup 6 0xec46bf822f1a72420c126825d1aba34b412a8c32810f0aa416182b90d32095c003800900060dfc6c4851f00a3204422f80258e2e1dc480c400b88c611b48108d8e800f095434c800b04ae2f7415c8d8901da0024003845d09660aa41498c491bfe0364536400b84ae0b0c00384b30cb2002434c845d05720b04154864104aa06c44a9818d0d9a30cc2de87a10f2a1dfc7638c40800f095400482570d320aa4003800b17b61b346ed8c471c2e0f542878dfd1be240e4028869b15aa3812006c2cf1d05002e0038025000600345e6800b18750036004850900061a6415c82a9010e30cc5b08c45188203b41ea85ab187e003475c40878012000c12b869905720b041548095010e2f641ea8bd0810f026406c822f01520f5412680871ad240f47e18f00815300d46c28d4701da02a41d5881c81530ecc31b8e83059e3a7a04ccdfb07aa37b204ac0350a1202641d580950152025c08e8d7e81532ec45e99037152a41c204cc541066e142404c8bb117a62f3c0fe85bd1d81026603d8541066e00d428480971afe378c0fe80ed0b7a2ada04bc5ab066502566fc834b17ad0096004800306fe095c34c82b9052636246ee8c4917ba0f5401a8dff1be6036403d80990d2a1a6c1b287711bd240dc1d58e0c800f0254004800304ae1a6415c82a9000e30cc5b08c49188e311407683d5188230fc838800d8ef61e0c34086b1051e1e8c61e83ab1885001e004800306fe095c34c82b90552001c7098d8917ba0f540768dff1be60364536809b00f6115c34a83651c1a0eac6f440078012000c1bf850f000e0f545ec8e111bf620042d586970d3e1a143c2853f09ca40f2003c699006a000c1bf82b9055200346fe8d8717b637c406c80ed00f6001c04b81510d2a382c1b283ab1bcd0036004850f0d3200d400182b9055202a41ee83ab153200942d58bd31afe37b46f181fd01da16f40064025849a021c2b080250f050f76004850f0d3200d412b8bd71bf237bc1a5ccdd066703643b740a980121a6415c82a908ae29fc3c18799206e35fc8388d7c801b150403d852b001a1b5204acc3b1bb6095c6ee8bcd0006002e1d88dd3045e3514841825d1a5a09346b340098586002c6ef82c30d32095c004800b0b120954001837f10221c6c34f8c4b00cf2194700400b84ae0b0c70d825505863864283800b0d3200240178c4b031a38541ea8e010b0237d42d5876e80170b0c12a8c4b0d32002401782b91b1603b4001837f0552160400381511c1e0eac6f5833500aa29c4415400985862f7a001c47505520b0434c80950006002c15c8d7b06960ccc6e985ab07ba02a407690e5005e3c0c1268801001203646b3869500ce1ee424b43dda1ca000c6e9809512763c0c14080d910950d2e001847517990cce001825708ea3772005c00308ea376a001c0950d320ae41a58eb10e361acc3b18d870d320d2c04a8eb10e361acc3b182a908be00f4755871104ae0b0c28f834306660ae416090e5176236246c08003045e360c54b800b049a102c49a80af0eb50d2e12b82c30a3e1a641a1809505720b041548d8b020a03b4408863306961c4438d86810d3e26dc70c8bdf0e8e207c703822f1a9a09342058d711bd63c041478c4b07ba37d204ac475012a0aa416082c305721a6412b8255104a1bbc392882889d313a42af47258b120e5c40887170ee21c946258c3308be4062392c39710221c6c34f872510cb3c04415c24d1ae11c961cb845f10221c5c3b8871b0d3e3c0480c872490530e5c58546ef97a600f41999065073e1c6c34f8c411afe38040fe80ed14461bbc12690591ad520965ed8dfd07322c3a40ecde5066a0154538824d1ad90a4e624818d1c2504760768f54812b025478141178b5607f408b409584ae0b0c2c4869905720aa46e990e5179a35ec6ee8ddf1bb603640fe80ed0b7a16ac1178d45012a373c08bc52b049a359c19a87aa812b3a0c29c82cf07ea0a4a006c6b30d3e045c04a800c80171a6422f8eb10e361acc154803d023a002c34f8fbc8e4b09346ae46ef8122019400646cd9c22063462346ad965e381a28ac50f0a2a3772341c5070d05009e5ef8bcd004e2ec2355d14710951a6612b864d05823262348c3990f15199e74682408c9b09541608c2316da193406c8c8e8c9b0b04611824d18e62db41618655057231dc64b802d0b7a08bc634864d0d2a4162326ce9320d609748418c8d066a14ac748462787aa2f821dfc90b115e04444c242d3899a41420c5c2d30ddd062678a83b080e70be44744051883a06340c58189005a095c1268d6f1c2e2c4458a8e1100f201cc79a83d508ea37f46f8837f01b23b0c78f8ea50d2a1a5c1fc83f71d2e1a446f383bf1f0a189c0288e0a80e701e46ed8511048637f2028c76502a21b340288072800f00b408b86ad0d561a64348800700e512a65ca871d0022004c25443398a263ad2078c33901e1145e0f4864c891312dc33340cf819e1c921ddc3910911038e02c80e2863f0c7c415412b8776145a00ac015025511ce2888472888f438422348198992442a40bc3b71f05204e0f990c6900707840f181e510691fe62218b72888b31843fc8c67088a349a3fcc44308ba3172300c27f0b0a0cba2d2c57d0f8e18022a3c5470b491fde4458358836b07a483a81b48fe3028c76847c385fa0a0a3ddca1d1442276c50a89348cab) (q (ReplayFast.packedGroup 6 0x1154048809312c6279c4b684d90cf613044b481690ec2432c3108439142a3fac08484230f5a3e7c2ef44639efa258a22ac491039e214c76f8ef1120906564548967026e134c24881cf10a6079c77884d9120a12cc0ca868f02d225a4260896287bb04a41ee43af8d820eba1ffc27f12d501ee4ac8f7d206624144b4871f097201ea0e7c281039e09d4454896b03d20bdc3fe87070d72427c4af863b0ed2259a1e9c3b71ef50f360f481370c76120c35a86b90ea21c1c894846a854b0a9446282e511690a9617982ed12e5073e13e827512b104be40c83ff03fe13244f385e31e7211d41ac80110026115416d87190f7a0f3423182a509be072c0e7812f07a61f9c5e181750f9a0892231c583104d115640c86110f79114e2578bc28607059c181443f9daa0c0c0b3894e88673c4c32a87f916ed10ae42a898312f62da44c54199972608d40cc43ff8afa1324290865887bb043c05443db8c0243a21e8c84d127e10444a2404f809e1692033c04f00cd0f3602786728797013c3d443c3809e1eba0dbc04f036d0ea6027843e8247013c0914397809e167a16cc04f05b109260278248861b013c1864395809e1412056c04f0159015e02780568347013c0d14101809e04021b7c04f06dd0e1e0278ace86cb013c65640fb809e03ea1a5c04f09350d26027854e854b013c2a6426f809e0f32119c04f190108660278ac483bf013c55741d7809e2a3a0eac04f158506ce0278a848353013c298419d809e2b2a0bac04f0729056602788908273013c3934125809e447a090c04f20a90416027812481a3013c3cb40cd809e1f2a063c04f1d4102960278676811b013c0ef408582b2041414683a5073e30e4685408394b2296c4fc871f12a1018e0278083049501360f38fae804f07a43944015809e15e414080a30aea15ec0ff82590b6e095c00a802715c2029404281a90d520d4c0f8804d02ea075c29a8062810b013c0ff8257002a16dc0138ae1014a09642bc853703e2075a013c04f04b200540d486a904ae16dc13b85790502028c2ba856b0af607fc0c38c4f1fa60d4c0f88ef1009a43bc71081df1eae05d41e882a504322aac09c83a9227e009a00ac04f04ae16dc13b825904a215e414080a30aea15ac2bd81ff04fe06cc04287ed159602341e18409210604f406682ff1cf6031c00a859b0942004c57d8ead1cfa2b6a066c04f0502028c2ba857b036609dc04285b70ad615e4128825904ae02342049083027a048416282f9046611bc0d18f58811b013c0ff8fd31eb207c4270848d079606740d1808d019a2b4c52890ee819b013c0d9905f0a46033416b90ee819b07fc09e87bf15f9021602781d9039e0a042bd825704ee09642bc8fd3010a07543c0905f01a2033487741d5809e3f4c0e781d903aa09bc56190ee84df013c039863104dd0cce0518319a046008a177c1e511990b2e2f385ef0a050b26209840d10fd0b0e0c382c311ce332445842c3821e04444c842338aea08ca160c45308aa195215cc37f121905ee1658003059102a60bd8c97027232640548c8b057231f411b8b6c8573193478a40a9827232646478c970572308c05487150efe1c4c34285ab072e144434442b9992e04e464c8c8f0b560e5c288825518a641b438a877f1d6e093c639413984ae05ea03dcf8b0e0a1dcc38587010d921c0c33d81e50626134457c86210ec23e0c86584390f5a00d419b807b1d7216ec077876f0ef63a5c3a2874d085602ec50a8467027219ac33f85910fc50ac6189831912b10a4e0f386bd1fd9014e03d854100a50a261e484f1203907f62d0904e83ef0cdc03d8686810f1194043411d900643141ed411787aa12a2076ca81051229c2054c50b0e81013e53b8b13045e013a04cc54308e5021e825901e80cf146c54387cf0729014633e90aa804b175c73f400d80063c52005c5cd0ebd002689f806f00e220e2003c27d13ad000e00182c3000e095462540078586000c0288ddf00123864832871b0d3e019a001c00d05521a64003800300a2095c28a8087001600946e9400d85521a64003800300a2095c28a80870016376c02882a90d32001c004800304ae1454043800b0b7a374c06c85ab045e106c6a28739022e1bcc6e7800d0561021e0288009000e095c34c82a91bba16f46ff83991da500f612e8d2c8007000c79a80070d320aa478190e520ed0096004800306fe0e941ab8dda8017117c0128f168013000c0048357179a0b0c5ef86990552001c22f82570a2a0094758400980063cd4161837f05720b041548b0a800f0ae41618d8b0006095c34c82a9000e362404380091b0e117c01e850f06921c5c3b88d7f0da6002a04ad0bf0b71001e15c80070006021e79a8d7a80a3012c0018e9480130d0c1c380091b25001e00382b90586362c34c845f00060144505800986860022028cd93176e0e645054009873e0e1c5da400785720b0c6c5869908be095c28f803d00060aa41bf86af0e221c6c38b87450d661dc40048006801716ac274400981de43cc1ff8ecd1d55001e34c82b90586362c1bf86af0e221a041a183b1076a000c12b80071b2e2ee46ca800b00120bbc1178d3a801310cc00f81f6800f1a6415c82c31b160d0c1d8845f0006361c5d88d7f0b5608bc51d8bcb1a71000e15c82a90d32000c1bf8009000e095c161851f010e01445d88d870686) (ReplayFast.packedGroup 6 0xb8c03087d70bfe16b40cc42cd959a3e2a0ccc27711b238841cd8199023e0a7e2468ed10249066646c84d105d6388209dc06b09f9018679a813b092204ec1d9822500c20ea20b9c2c3046104ee2698253220e08a41af847d06ae0d0c2468353069e18542788a930be617fc0cc84b309ae0b8446c813b141a282c23487530e9e11840888113001605cc4c0419989a612341aa801306a613c479682530c2a17fc404834f06ae441c114844503320a7c16688b1132201c4219429f85520a7c62b4199859a0a7c0cc8980888b34346918b8b088a2bd2269c2530c3513460518f8e86d32f9c1b48bee896307ac0f388d4895f1f5c2ff858a889f113c31444a98a42173424b449f8b3216542cb8b4b2169126e16180a8891f43fc2dc446da1861b6a1bec1eb06e10de61bc848f06f90b2630682c91466103c44243718cf60dc437e440982ce3f92100d0831a821022029c02d0a0e014a03dcaf104fa09cc100857f0ade01ec10e85470f8e18d203dc5330a6e11b403d861488db1924052445983623cfc0054427825208c4211c16b154d0e0e1508265165508661ff821884f309e439040218ba20e0c0104415891a4452202c8cd11de228c47543e7919a23bc40788ea87a304a4054438781ee0aec7f8435f89223eaa199ca0f126212e4509422987563e3c1d5833304520d7c7338c0f06ae08d4692435f87560d3a199c3ab08da1caa114c3ab04520d3c1a984ed06aa003c1bd846d1bed08a61d5835707ce3eac1a98355069e441c5ac84ed001e0dec2368333045230a45c58d2301b216ac508828110ed0cce1d58355001e0d4c276837b08da0d5c8838fab16b20d3c1f3833304530d7c11a85ab04522dcc5be8b9d068a14a45d6435f989a32c46068e6901b20ad41138a431aae01e41a28d7686672e2c1d28d228147427c05142e188463884203835506a62e5424f801309e212c215cc0b901c23ca47e0423198fe2dac64282e10572321c11a850718a2093411887eb18e10b862d58c870573095c15c424380f2146412142b9846a314213cc73d082908c612a824d18423c0463841f58bba19520cec2a908b105ae24d84a9113905661999004816f09d4058403b83fe185401d85d8816b04dc84640858976239a033c13703ce01b405b403b8fe615a42b984f700ce2a8a005c03b05022134005893102b224fc207889f00da079c75486a10dda02ec05a8085128e05ac49382790cc2240c89c891c82d7227c33d900905c612ba0acc0b5001624c426c8ed120460e6a05ac281109a227c0f3800b126201b423e848d128604dc05b893f1da23e3c05a861104fe095c49382f7160a08c205ac00b113e0a0442681e7126201b423e848d128604dc05b893f1da23e3c2cb8941016a0ae400d896f070e43ea05ac9310fb613b427a8aa304fe0b8c4938e2106ba0f32042c89f05022134005893100da079c3ed80b508fa12344a08943026e02dc49f85971da215a42b98f8f0fda05640ce880b0c92021205bc40f06bd02d60058931113e250424287db016a0d04129839a816b16e42b485731619002e36e81f5124e0734248889f050221340f387db05ee027449f82771206164405a89470cf60ca438186ed22721e4448e820f0bfe0b8432d8cb305f2002c11540b58502028c1d7409d85021fc201dc89f128a109c493867d03d20bdc28b87070d72134c426806b007624c404e912b128613447c6409d909a251433e893f07a213f201dc84d00d62514493867d0a2e1c243ba87030df61c1c37282f703d21f643ee853d0e6a104c2da830f047a240c22485b30b5e154c279820f127e22ac05a80b70a2600ec04e8695048a101433f816b1241134e21389270cfa227c28b87070d720bdc0f4909f126218ec3b4894289a312044a044af85da196c48e442784fa07d44a0889f0a4e109c094884d095e01ac5b844af88261b1449844ab8a5e41c2254c111022a22ba24dc1110226242a043c52b010d0a7614e817a827304e40bd445f98be117c695449783fe1f3a1f0c1ff0b39000600083e088df0004391431580020c52235c0010d9d119e00086d0839300040e4446580021a3a231c0010cd5019e324806688ab0b5459441ab87563eda0bcc4c502f207c40d5428987560a2221cc48d11e9062e0c58790886309f421890990ac910c605380e88287050c2f587ff21a510967d88430884738842038c5b06a9101e710834f17e50ffe33784a1080d06560f5910e80f7028c2c18584809b22a4026807b0782013203dc2f712b1013603d8959009a1b140ca88a9039e214c0f380bb12be01b4255863912cd06560e78853081e1b144af404d80f625640fa88a9039e214c4b286c512be258c7e8903312da13847be8969091a24144b3863f0d6a1aec3ae86a50eea432c7c18425009a104c1ff404d9152073c429806d0fc6013406e80b7012609fc0fb8db512d501ee0e788531152079c19183250e0e1c2c35c86a70e0206544af806d0c7e259c246807b1d5225944b1848d222a1ef481989050db625b44b4841d219501ee0e788530826103c4b189650f7a01ec4b64195839e214c45481e7064a1c2c380849108c624140ca84d90db6258c260841d13ce25a4865896c832b073c42988a903ce0c9438287730e161b24381831312ce065421184b32245108e454813708c6241424887010d921f8c3f281cf10a6))) (q (ReplayFast.packedGroup 6 0x75207dc57b0146136412b81d10fd103460d08128819300340be407b9eca028c1408318802f07fc00b85830ade15fc55183c3049201ea050c129150608c2015c245115500760d383b280030004505802b010a028423e8483146e007417d82011ffe2204141840f03a23b44516401d8056279404282f703d2000450580c9009a073c13b8881147614f433e87b7061e0c1c00e84490e0628b410786650b0e1bec455824506de273a064c001141602840428483146e17f401589e505ee07a4038814514760a0444080b90e1e1f245308669147a2714107857901a244ba050c0c9014200ac4f2808505ee0004505827704ea28ec440867d0526070c22440c98142000401589e5010a0bdc0f48a0b00e20134064863b01f628da0a2c53d104103ee0508001010a282c038848d17fd032635d86b90d4a1c1c38784050e5a2202050c0010056279404282f714160bec02680a111020a0c2078a2d0b2e03ec4e28145146e0f341ae914b19fa3b7420180c9094105160008a0b0056279404282fb009a028444080fb138a0a0c2078a2d0b2e18240528145040212342ae849d09cd03ee17b81351fea084432e865f0315028617d804d000200ac4f2808505ee07a4505807110360a040f98a3b0f6e0c1c2068707041e084451686b9138a031431d815d146e04c43b3812101f6028457342fb8002282c13b8275097d00ae042827d110209cc0268001141609fc51d841300560bec4e240018002306c04286c513ca427c440806b067a28ec189881b0922028c768821722460ebc516800b096628f4572873f037a1fba19ec06b03d21edc38586a7047a28b48958a37026e06d41f34001932228c4000909f110100064f280a31322206c069800105060c9e24888ad0b720be45964001810a01ac17b81e9132209dc51d87b70e0e1c2c38187050dca1b243b98000847b10447544001892208f48918217000108f605187f4800312cc005867d062628f42678e4b139e14041938f4d20220cf4000823c887710ec038806f1079080624684d880b3086c02c820088670af408144058f6e02121f3c21700150bee17d832e821b04343d6876e878305a408c43bda04a200207bc0f71fe10c9e31183268753130426c439d8c420a7a1b9cf8b159a3e0a0b1c79102c6098205ac4890cc602d2068c0d10c5e3b2c2ca8b08834f0d7c1d841a18342069c26f4369888e0da2153c2a702f50dbe05981bf1d0a09c21b5c25b002a008a184c3091a0909660ff825906e50b0e17b82c286af3df409440b5890202d2033c48300cd0c1e17b85b4852b13b414a430583f61eaa027c56d009d0bbe19a83bc85d7142c36342c383d2154a155c3a10d0506d617981b4853f120425e4123824641e20d7c47d035d0a5627b836a847702ec5244203840632ec65184411961080e886845b12a906e66748a7519ed060e56085b082e334c430386030405050e8a48b8482333e2c7e586be810b050c1e0811911de06e400588cd1f161c143b987030dda08ec41c808502860b8c0b888d9030623b433c84af0bb60df432288eb0c460a5211dc171213e2362042c11911de06e4042800a8287050c473411b8126046a0a1c11911de06e40058143119a3e2c38586c9097608ec47583e7080a112c3b04295852a231a11dc11911de06e400584bb0476050c4668f8b0e0a1dcc38186ed062605c446c909f107212440c188ed0cf20a544638623060a19443ac8327047e115c0008da116d20be44728b2b0f8500062ed867900010a560c188ed15f6392c175423b837206660cc800a828705c436288d88003050c00041b982e2085c46c4171830623b40dc8275114e163c0b888cd052a23946eb825504750a5629e840d16ae2cc43c7800b0e1a10c459e423b837243bc1b0838a83730dfc0c188ed001214f45ed417382ee0a543cf4171830623b408c88ef0cf20cbc13e8839082609cc0b888a7037214f476d87890dda3b6417d88c282e3060c476811911de19e41399121114d050e2f98612823308ec08c8565028613341558170828708ec08c8565028613340b8c00b025205ca0a1c119030623b414f88d90a7a050c266861104a6002c09482c3194632dc1ce8b78828708ec08c8565030623b414f88d9119a194c32c90bf101a18bc25988eb118e2cf438587030e121c0437d877509323e4c5ab83b700fa334c2a288e50e621bac12087351e1620e208cc29f11b208ec2f5814316ca046485f880d0c5e12cc47588c702e20b8c17c88cd030623b459e870b0e061c2438086fb0eea12647c98b57076e08fc4728f0b1a1d05c62f58143101a23ac5b2862f118e05c408c84b3217e060c476823b119a1334030800b05de3ddc38586c90872064c473836f020e1ab20a1c7c50556050a175c23f1e12229a155c4d1060d08ee0c188ed047614f414f88d884770cbc171818311da0a7c17d827d0012230c41c8273114e02e411d429f899a0aac463829f01462bb2155c0a3053e2034475800b213e450424882ab0fea22c2155c8e700160aa466486e9228604a432a88c30556172c33a88cc853f002c2f581998252126a0c1c27f0306236414f84d103310a7e08f82eb07360a7c71042eb8b72047c12983410bc20a7c722418385d623343e280a3042e12448918ed1075e2ab42dc800b096623bc2ed85950b2610141938623076a231c290818285d7) (q (ReplayFast.packedGroup 6 0x33dc1138d49030203c466180731ade3c0462380fd01ca039c16a82d7174606cc020819b020901ce1a283b104fa093c039418f9bb61cbc6fe8165873200cc782871b0d3e063a079cddb1bfa03cc6a48bdb21ca00cc1138cf704ae385c782871b0d3e0ada079cbdb1bfa03cc6f8816505ca376c1cc899b1c2e09446b7854500fa10b417442e587ea0fdc29c8de682cb05945ed40f39bb637f41728c4701e6385c1288d6f17b6090c174c25719ed0b961ef80f31c2d05966ed80331bfa0e6405183b11c2e3c1438d869f015637f46238f01068a35ba079d0e51bfa376c5ed80331e0a1c4c39d871b0d3e034c17280f302c90b965ed8dfd21de0ade12a8c47031f3c040bfc24d1add05965ed8ddb1bfa43940198f050e361a7c2ab80ab188e0fb47808d6f049a099467b8181179209f40788b1681e70fd420b40e3802a060205bcbdb21de060470b8dfd01e6012407180b721060d1470c825d1ade3edc1628f61035634b43fd84e307b2311a079cbdb0062385c6fe90e51bb63c1438d869f01e204a40c381a11002311a078c2a9198502de5ed803121de060470b8dfd01c6420c1a28eed04ba35bc6c38d2d055e311c1728339016e1b5c15b8df081c701245ed803121de06046fe8de701e203cc38e84ed20fe038c05681a304420be409440f39c2e0f8c1ea8c470f8237c2078c181002a385c1c5834302d601240bf80f11c160ecc7db8659089e3862078c17f17b6379c02a80310302005470b82e321de0124083847d0c220e1c32c8e191b0e190415782e512de395c0938a391c0a03cc221847b12a6253447c8a570f261e6c09b80f10dc20594104818e85cb00c400a8e17030e068462383bd06710b460ec8b5c859707643b642c183b23b4215cc1d90b71062e1db82b8825b0684096417d82fa09540c5424988e6139453a418b8596092413b85a718820b0478a8dd3027a093401c90831c4211cc2a1818a859709240ec85e48583092414ac1d9115909260ec8dff001a374c62080390b4e09346b5854321ca11ca11dc1d91f2108460ec825a83eb079419541ed82ea13620ecc0150ae106be7be898082b3056422f8d02818705f40f68475035e095c12680d31ba6030c87281d8835f095467780ab17a607b40b58235068609d413e81f506c2329c0d741f5840e331a0f6c1ed04aa07d20f6c1ed03eb032413a8577173507b60b5824d0146030c1bf80d303b335ac2538c40818714442858e5a80e743946eb8a0913ae02140f4828114223dd438186ed1646030c4ad8f07041e07643b48a0d0002201c4c08073163626f20eacc1f16be256a0dbcdd703e638847ff8ae7036d074621180a8838f00040428111001506d661d838d067506be140808512b6275c508858f09f1069e1c781af1a510676143861482e30f8c7ff8320819303240b8418b831635820b5c16b02e1062e6ba8237175505c65e98dfd046e367a0b5c0c91ba5057616a832d1a0105661608c5508ae34220aac2a90a91051608981f4821b0434484889705da241a086c10d11360b9444c410d85e60ba448d40cd8fce0332010c021046103ee2488d5481b7132400040d581aa055203dc0fb146201ec06d86c51269036e19181ef07a22a0c036807b0c8600ac29e8c0280f700ac19181ef00f60f4406d86791506079c08786c5130a448408640db92a6043c4d4402b805603ec06d410d84e6013203dcfd1000100ae03d88f7005628c44fc404f809e27e207dcf7d0001013e027807b80f6000204fc1710149020e0948ac9046101ee13e80fb13f223dc17b807b08fa27e433d8c9f14b223dc0f480d306521c2c38286c90e021dcc041911512a1020e310867b03d205a425c83730e3e01a4086819280f7327c52c862113f219ec31e88f703d2034c03d83290e161c143808773013e05144a8808309720dcc034810d19b105160ff82d0813f27e433d807b11ee07a419487050ee61c0c37d870b0d92327c52c89a709fe254404f810709b6275457b86fd027f12cc7b2409f91ee07a419487030dda1c1c37b81cf0b8e07f4479813514aa3efc4e38a491e0e083c113809f0ecd03ee7d48a5a81b7269c47b83dd12a1013e47b802b80020bdc7be89510056013c0ac86a50e122b92027c08f05ee223c0f5800102b219ec572870b0e0a1c043b9804f01b629248198a5906e612e431088fd00d1036e17b8ae500d60c4c39f8131026a04dc4e38a550c120512027c1eb0aae028c0348a1f14b21b8c8198a4880570bdc44781eb00561a9438483248057223c03582f7030e07ac19181ff01f6036c02680b3038602ec0da8a491fe63a744d385a306ba00ac50f83cd0002295409f83c5038e1324165804f0cb100ae44781eb01f6013403580db017629247f981c3036a269c05981ff052a0db48918491096613840e6802b13aa3ecc7e58f62805718c4110802a82b3000452d8583011e132409783f2828b07fc3718a1f091611dc20e880f14b2130421783ef07e60f1c1a6413f93f2020c06d9033047503ee05c85f680f727e417b88f680d30dcc865849515f1008e08880a8802b005401180a300d2408c09f4069802a01ec0ac8068802b09fc2bd80a300f6393c07d8579002a09dc12b85b7210607b405284d11c4205140ae82a90c09057617f861105aa0e020a2c14502520bfc30880a905aa05ac0ce8984828b135c26784a505f2) (ReplayFast.packedGroup 6 0x5a435f86c3091a3ffc753855d10f6270c09880bb062e11aa031c93b03c212e40b4867b009e3e2c061870b10f61a9c05d87df1d52052450a4055809e030c43d81e90cf60cac38586a712761c04508806301c2019402a80930d9220541fa9033144e3e0c03484b90ec204240fb4063817602e450b896120663a7440b8a2680ab013c33d80c310f628447cc80550176285a027c1e90cf60cac38586c91276013c015805989764242027c93b009e289c0b481190055013e0f4867b06460cac38386b9127628442608c9f10f6036426c820108fa013c5128111026e435202ac63d064640cc30c401b85520604877801b002a0d8471080c300622ccc86f81b50b5608d402a8ce88037060413a90ef06c2005412d805900c6433c573812305f2086c6a0800f003625bc1ac83b30c220b640bd4063a1de060413a84ed1b31007e125801f075a0a9a02cc27509f62b9c3518059002a096c86781f300c5016627b82750532087411240338b7e170c2314025804a076467c4025804a33cc5c1807700ea01642ea80a90a4200cc6788557004a33cc5c183bb19d643bc18e830b0f1a290202cc03100ea00cc678802519e6016404d807500e6441a02cccfb0b760094679843d170602a402c80ef010e33aa039ccef0b5600cc03a802517060f8c1ea8c270ce233b41178aef198a0c74675403380ea00946798b83006601cc0548049220e0f2407c85d509e23cb40188471074e026c263812a813733ec2ab80b119e901de1d18cee80e70094679807500e633ec22b8b8302a233bc1d188da80e7094c7db801310a201cc2608cf480e7148479c8107004a33cc5c184b300e500ce03a80b70152026c0228fb719d600c40128cf3170602dc0548151006633d41c880750aae33ec32c8076816f33ac018803319ea00946798b83072201d42ab85d519f602c632c844e8137309c6758031006633d40128cf317060e4403a810708a206340d8893480ef19044714033804a33cc5c18391022e33b401983e3184e33bc3388310806701d40128cf3220e094c054803319f501d603a8c2700620dfc0128b8319de0ecc33885ab045e331420d87430d3e3c041a28cce80eb01d401284d880eb00941d9903502e2016667d8031004a33cc5c180a90c3608bc8268cc51dda335a012cb83004a309c1af8cef07ca0f6467c807507560164018407580620094613835f07c633d403a80a90f4e33ec22e83e519f219040ad8cef17060e945104075804a309c1af83e319ea0f9467c83d919de01145c18031074a016414483ab035633c467d815b088618a202cc5ab074a33b46758a8b04f20a3a012c08f004a01d467c402580b200c40478b830aae08bc662807719da0f54012825a80ef00c46778b83045e33142d583a5011e19c45778ceb075614e41fa841880b308a4268808f170619c4677803119d60e4c67c822f0b563314577818119da096c132856317c20b5402c407584a20842039c9b5036202a467a845102a22282012c265184e415c6778671004a0d146754025874a16ac0c0802518b20fd437a402599ea12b41dc8433004a040c67d81550151015601c8343006208d41cf8ceb0a5606e201ec039068600c487282488067115c000403180e600f487780770aae01d401e8cf717b600c46fe8033030202c40548055188e036404d8e1104b600cc132828302ba2e8c3138a668137144c2ab856704b61a7413286df05063ad40ae8ba280ab02c4054803d19ee060403b851317b600c46fe824f1ade02dc75a86d71d263a5c04d8bdb19a637c41ec8054816f02a401e8cf705522e8c15a82d50dce386407f8c2a8163155c05b409b80660fd404d8df10f0e0fdc12e90831bcd026e1ec80b106be10a203bc03d19ee144c5ed8dfd1bb643943c5871b030243bc3708ac701e201dc6b782430136311a05bc03d01c9026e04d82d505fe09cc0ae409b807a03445d14077807a43946ed8dfd17b633dc87780f10a261e2c38d86e1158e1a7c0c080750066093c1328c470506036404d815d030e04a45d14075807a33dc0ec8e170a262f6c0188dfd00ea01dc13b81d91c2e169c1278c4701b21dbc6f88ed1179101de03a81d91c2e169c01e8cf717b600c46b78529016e2e8a03ac277007a076408f8b351b4a1154877403d80ea01dc0ec803d115a3c5201ec075065e09546238dfd03b2385c5ed8033049a0a0c01e8d6e80ef01dc12b8e1680ef376c0bf85111bfa2f6c348871b0d3e3c0439740758e5e005470b8dfd17b600340b28dda80e7076470b404182a202a2019c03300821cba019c0330082311c66680e5015202ac0208c4700662f6c02ac35f010a0544705404180e635bc0208cf701c6385c2898bdb01a62c440c090ef044e0d141328de70716015407280a901ce290c1048b8100ea01dc36f8149029a119c34e86f10136097c088804c81cf0aa45d1815d162d039605b8cf680e7010467b80e31c2e2f6c0168dfd01a601e42a18c9d1a5a290c0c090ef0602097415490830446379c6c3833500aa03b2020c03317b600b4069800d1b4a0104116824d06c235bc6f3838b20b20154349404180662f6c0068da5029e02a429281531c160f241d58de700aa0cd4025802d01a610c412681271ade03ac538403397b603cc6ed8dfd073200cc00a80a307b63692019cddb006637f41cc80f31c2e3c1438d869f031e)))) (q (q (ReplayFast.packedGroup 6 0x20b2043c0071069020e003886e80ff001c4344079800e21d203bc007110d01d6003885e80a3001c4204037800e21c201ac2e10ba6101a013c00d0037001401882350049001e01b80070502006c84f8026800f001c00dc0c3000a0e940184007a13e00dc171827d00ee001c84c803513c6238c49e80510e161b247b284b309822884514867502d226347e78003011e006a01ac00700ee07cc01b827d05c6030c14080ab04ea375c591895d01663ffc3b484df193e3df4186847d096601d486c90d70e0e1c2c38186b90e021bb401a85ab00f201fc46f88db1e8a237203fd0a5143604dc3dd407980ea436401b82e3018624e449a889d126e240420f879d1f1a098478f8c4c806b001c13a80ab164602cc3b48c9f1efa3ffc23e8075006a083c01b801515d501d601b827d05c6232c4ee89df12ae276c0dd8924806b3ffc23e80071efa02ac59180b31bae09d44ae803705c6436486b87030dda098c45280751201001e003803500f201dc5094079810a00dc1718fff1ee611f400090a5001500d603b8a1300ee0a0403c8007006e0b8c0618085141e28243fe86210e161c0c3768035014e03a464d813f220a177400040358e021b245078621010a07a44028313006e0b8c06180d30666002c3bb871f02d2203c0c983f9011e00d407781c903aa04cc538407980ee375c251807f018a07cc3b484df1026067c10c407784fa3ea44eb807703e61d5c7d480371bae128c7ff80c51eca01fc1ff81a9210204840b084cd0c1e029453d8423011e0fac17190d921ae1c2c3648191001501de3ab84cd1f520fac7ff847d006e09f417180c305020b4c04289d70002283c33e81110cea09ec3288981026a272c53d89bd0c5e027a03ad0a5039d00fe0188237000900f667382351b9900de0c0909f08ea00da01cc22f1a9500de0c08255213e06041978b23018202fc01b81b718da27441058296806f2b9c0f9909f0ed2433c1ca8e21213e0a04027818104ae39dc0614005806200fc0028b8317a600dc5ee8507007200345de8255049a2d845d38a450ef61df4749868520d6097401e822d21060e2c29f4039806e2f740188bcd17a6001401c8b82807f00145c18bd3006216ac12b8bdc807309545b0803905d6150c1268ba6807b00c42968b990a562f3c272850721060954126825d0ac22d842d48ba6806f001412b8b82800b00141278075007e00c45e98005007a09445ee85ab040e2d8401b802707160d148774075807e00c45e98005007a09445ee85ab040e09dc1278b6100ea43bc03b8345179e0e2c2558bd107aa136428680950136082203ac031006e081c877825117ba0d145718bcf05aa12ac5f08bd0807f081c0c0403d840e01d45e98bcd006216ac002824f007a2d82002c03117a62e9c0028bcd21ca00fc03c8bdd0b56026203cc20701c50016103800500eb038c5ee4005974e00c4286820717a616ac2a18561010e1dec3c28e930dc200140c086110a4200c45e98bd700ea2f3c1d9807905562d843c68bd080eb00c428690831dda020c12e8bb116c21d2c03a8eb5055a02a2002c0310a1a2e9c1038bd30b56021c2a185610ef61df43428bdf016e14ac5e786f30302020c7418eed16c20b3c5d880b1000a14a205bc03117a616ac29f86b706fe173c1c5840b17a9021e10390ee80f301e419a852b010d02c60228bdf05520abc15a8bb1025a02a203bd0ef0a562f2c5e7403786fe00dc286820700ee08d42d5818121de020c1d98bcf0a56025475a809b94e61b6204ac0950c222f7a04ac2a9056a0abc05480f71761021e2d58235006e14342a18a450a520c143bd82a91d260904790825d06020a2c1118bb08107420c1a2825d174e01e42a18667148901de0ec823517b901d603a82c501a101d612a818080e7076408f406983b20252031c1e71195015609481d0809f28440278a2b004e0cbc4f0867b11c207a401582f706521c2c38080631276015425d80690982368a031c8e105ee013c515867b213202bc88a887b054611f40838ce0809f2384013802b099a24ec088804f13c2018c2f58439144a04dc24088190112289c1f5816903820bdc0fe4063809e278426688e1004e262c1798082809f238426680271462262c17a8082804f009c51584cd127600547dd8a2702d200ac25b88e1022201cc518843513c1009e50888e100e60b8c027847d00c6132c03a89e103d219ec19487070d720be47b289c310f601ac0134075946201ca031c02b1276429403a404f91c201cc0278a27222a018c03aca3113c1013e2608fcd13c219ec8198a1711c20b8c88a8fff009e04ec43d407380ee2384308808713c201cc49d898b00ea00aa043c07708fa01cc49d898b05c600ac13e887b11c2044c2668a2b0c2205140d081db138604d41fe86b51fa617843a88a271296289203bc0731276262c01588e100ee021c4f08075899a28ac0a281a103d200ac2ee8074810f01dc015898b11c201cc49d827d10f6021c82f876b068208cc05290ef00d617e42fe84751e5e0da2043c02b028a1334515407791c201dc4f08073127600ac4c581130152417c266828703b6088477b90ee80ef00ac4c5811300e624ec05481a103d2176c039893b00eb00ac7e984cd144e28ac25a837080e700ac4c58115030e0f42031c06300aa285a034c93b144e432c20e8621142e00ac2448a2503c2) (q (ReplayFast.packedGroup 6 0xed402140218042018400581f10dba01dc160808500a60b8c15c84e109be16542468375006a283409b87b480ef07c436e800880c305f40488053011e000c154827f00fe021417180270582057c03084910002429450980cd00ed0246047827f03b2053c004408f830e0662030c01d03b2169c60b8b6317f62e342a0902880a7010c0308053076a027473c40278582009a01cc071010d009e00e85630422009c001803904ee023c1e780110032185a047c4f509de28ba01cc27f004e000c01c8011079e0bfc137834b196500e60138003001a158c0ec85a71f0e083427684ef079e006413f82ff19660de400280311c4200e41178d370faa3512013cf35027a127c15c402184fe01fa00ec021004e007402140279796023a010c08f004201cc01380af04ee2f2c1d8809105f22ca2048ce2100a9023e12a90ee804f009c0104089835601160028235006100861688491011201147db802081131244246827f027a2ba404482591c4227440c7408983b23df47ac812b02b502062428000809714940258c3501020d6c6ce40818a0e001401680971b3d01fe042807f00d60012034c06f00090196016806516a9014e030813c80770d74346403392fa3df40aa40218596185200bc013004200cc01d8017153900ce0108013002a00cc07d86528087002400240338026005432c84c9099a004c00a865900422a6c85f880d00060be47ea8127070604cc019810302a204e2019ca4117350086009802101461764845402180260764329876b0026076432c84c9091a004c0ec86531016008426681290026002487d800080431234009808908ea0244097851d06aa08a41a784250ca6196485f8011094214ec03484030265004e009808f1f9a004c308832e8027023c26c85e90086023c0298013021e00cc2f185eb0c22124424680911016008404080fd05ce0b7c08f4081812219243378081027e0fcc1f487cd0802048a040c62b0c5a1924317866f06ce096c04080cf01f9010e08785e30bd205840214091825e0d4a021c08f09b1004e2f485eb041a076404785e30026012c02380430122184401986570c5a10dc0108203012608dc22c4093811e012c02183f28123023c01984cd03b2195c44984eb0c6e0fcc005408f8bd61334264819880db066c01b40538bd61334094403381ba00cc0ba80db09b100ce0ec80dd022602dc03d85e30bd20f8424b802b009a041c01980b313da078c05c841100a6037c24386a102ce05a439989c913ee2e5c26183d280a7178c2f48497005601ec01980b3020e27b420880b703c60f8402681d9011e00040f784c913ce04bc4ed83f100da062a019c5eb099a00cc0948114806702dc2f185e9092e00ac03d83e11eee1c2c364804d0562041c2c380ff0bb600cc000900313a62d3c47840339eee1c0c3768f0903f61e4405c81e50e161b2408587370d4e1c3433e8411089a1bfc7548b97205a2cc42a1809301220cdc02982ef02c617d4312828b0066171205bc07b0bc617a424b802b020e133405b892b129238a449a89e70001044e2598656821f178c2f484971fa903fe2f5807b01fe2694087800113ce40cc0bf40ff81fe043e0e9800081ff17ac266891100f625fc015867d1eee1c2c38080ff0002160c80184c9021e25e207fc0dd00f617ac259912302fe044c0f640dd80f617ac266864b0c5e192431680ff122203bc4bc89a512fe01cc09488b5005602a433e81b30e161a9c380810f031a448c4c2841300da0372087c16715661264000808f076e04bc1f840ff81fe1bec381807b0bd61334039811d02aa3dd401540ff8bd203fc315862d0c5e192c30e807b0bd6133409481550152043c0da843f050a01cc0db802b0326184426e81cd02e204d20dbc91f1189064e018866d0b5a14f40c9407b84fe01ea0aac12902a9043e464810f124506d62048fe7129d06ce0fa8910836300945cf41ab9512059207dc66d01f5018e0f58062834b05f407e403586fe00d2029c1f900a5067e17b8ce0822b0454054419b883e020a0c9c8db05e6109a0c8c883082604520c7cda9084d05fe4c2802b01de2664714897e82e3085407e4165804a33a20b0c17507c203f20aec77908f5045e2c9811682b709dc247410991c6030e03580c2819b103c51a4081899a0cbc807810901023eec76b8eeb06ca13d430585ff02b617a406685fb0661056e4b8842682ab41140544007800e193a0a9c00710b105460038320819b07fc0664143800e050a03dc00700f5053e0ff83268143001c0504017800e005a0a6c1ff061100a60ff8028828b001c215413f83fe114a09dc00708750476003811c826b07fc56d4133800e0b22098c0070d5504b60ff8a628257001c0d24127800e1f0a091c0070e91048600386468013001c004411f83fe0c7a08bc1ff157504560038a82822707fc3f34109800e4102083c1ff0fc1041600390488207001c53740ff83fe1f1a07ec007050503e6003883c81ef001c42140f3800e1eca078c0070f6103be003885a81db001c43140eb800e2152074c00710b9039e003883081cb001c41940e3800e20ea069c00710d503460038844818b001c43340c3800e21f2060c007106d02fe0038876816f001c42740b3800e21b2058c00710e502ae0038860814f001c41740a5800e215a04fc007108d026e003883e8133001c4244095800e) (ReplayFast.packedGroup 6 0x12447be84e1075224bc4fd81cd140a00cc5008481026e0a7c014841f0cc63b12019c01700f244ac65c89f501ba00ea014c137022212040ab402794820042009c3b70025008e019801701a2003c0438023004e00a4028809502d20b3477d403381f200a4028841d083e1b6c04d40278052014401180950972009a014c029010a02ac26090332246038c20680c0805302ac00b80d10cf200a4053858f0926008c04a80f101e6003c043811d1f163e5c23f870b0e06156c2ac87370dda1bec042903301c602f460f8fc1047e01f457d83fb01ca187c18a85c1060500a604284c1224602ac042903301c616340148023012a030400780870a7a2cc2014c0ab0052030420680851efe038a014c0970109009e00b80d080473df4042401d83e205dc725879f1fde05cc12290c3053619b4337801d1fee09c402e8e8314fa00a40ae81d9057e096a00ec0cb00521082009c179098a0532005c00b001e00ca005c069004e007438586a700b2004c005807703d612441ab8023038603840a4814b1951008e0478027003a01a489184b309220ea402c801300161c2c38086a70e0619f403b807503d60c4c00b802312321f443e98915009a11947c080b901760edc47f8e9d121d01360f581bf02da05bc0ca806501c1008e00e806909220ea41ab8077009a008c4d2404d811e009c034912309661c2c36487070d721c0c03b805903d60c4c00b816908ca02e405d809d1352013403d8998813b044406a8fce811f01a4013801d09220ea438587010e0e1d5403b807506460b8c17682db0cb604341528975016a25da013c0130f6e01da00ec01300b2002c03b8075038e0b0a009c02700260072013c017004e19ec8888058802701a403a809d002e009c0478013012f1304891408f8e161b2425c80cd0ec101de00b88bd00ee002c034849100ea01640f588971f161c2c04286c90e02448c1d484b3116a22e40c18edf0c420df43b081c50ab6046a03ac21700d301a400e80750016016433e81432012070c034808513022644242829280eb0bdc042806980b207ac191801700d20bdc03b867d00ea002c8198f7d117a22e40d2889700f73f1c1b9407580ee0164457830f116501a602c806900f6036c047804f00de01d2047c0db00b219f429e8983028613f203dc06920663df40a1835700f6002c29e83bf16e101ee00b808e80d3005c03490331efa050c03d808f804e01dc04e8013078200aa03dc00b180501a61918069016d01d602c8017004e2e8404b406980d20166007803301ce016417b80a51efa028202cc05900ea085c04f407581de1244007803301ce005c07683c1019201d202cc2e301de005c076800f0066039c0758485214a027c0f4808f0cf2050c3d280e9082a0292005c059001e002c019405981de016400b80ec80b3016403d8075092203261d480a480f7016400782170066039c1e0809e80b3036c0738017001e02940768f7d006640cc04f80ef078201d2005c0fd0822005c07f9123096601640428997131e002c8958f8b13261c1c38581370d721b240e38001032e1204064405981fa005c03d8059116a24444d489a50e3e035c06c405980f603fc07e81eb0822005c02c88bd112e22cc45c8f752256188438588b70e02122202cc0ff01fa19f4208801700b2268448c912b0222084c0cf405980f603f402c40ff81fa104c00b88af1302242c061807b130a0f044c440fd8826085c0d740d98822104c02c8911130a26944cc8a15225604dc4d140598822104c02c83c1121e242c8958913026e12045294059922a26244ce8f8b0222046489587070e1606f44d586b90d92120402c80c981b2435203dd0330982448c88b400f865e401403d82fd01fa132c09486c5019202a40078422819303f426582fd025201ec77a8611019226da07ec6c5008503ee01589ed082202ca07bc2550035037e12e80108187238c061800481bb00642a58078801f003c0c84007801e001a027c00f009d036e00781528057003c01540cf801e12c2066c00f159102de00781448163003c09340ab801e03da04ec00f122d025e007899e8127003c4f94091801e02c2047c00f01550206007892c80ef003c45d4073801e26ea030c00f13d1014e0078a02804f003c4d84021801e235200fc00f13fd007600789948033003c5034013801e26ba008c0fd001f09fc00782cb0b5a003c15c81d9029e31e4115800f00e618441d98c3705fe12a410f8140801f0b04009801d03b2003c00c82b90b26135423a801a801f004c7be800f00aa076400e82950006096c00982b90b2616542f68205047601cc7be801d03b22b7c00f801100920d4485d829d092d007e1ac84f1003e091c0968ffb15fd003e00783770715003e010802700c2003c0294061804e0e6c7db8cca80a701cc0ef8bf4806b01ac1ce4021804211f4013c0131efa0ae466585950b2617b402a4021802611f426c84c11dea05f41d083a3071201cc11d82b917ee06a40928baf022d004e042801300a60b8c160802705fa0be403f82770042282405f895b160616446c8402181020082013c013004211f40ec8ef5029d004e13f823b0086018402982ff006a008423e8cb30026009c2f881dd004211f426c8ef1099d00d6010847d00a60bfc6598035003a076412d8349049600440218e8b00c3008423e83b4806b014c006802108fa))) (q (q (ReplayFast.packedGroup 5 0x137a011ca93072d0086248801720be0dec2fd819c803f124400f8ae9001e008426b80230252417c1ab8fd306ee0a84008402381620be42a883cb048a099c13480c703ae051c04681a303090086248801709be072c0f8812912de0aec058837706f60e5c3cf8f112066010a00fc24f03421544058812880330b1c005401380de01c40114007800e00a400980c500d6232a009c06f0071001e0148019002601fc00383430042004410083f3049e007a010c029002a004c003801104a20b6c00fc55120b9006603f84c10032004c29e800706860044601839b081a104c26b848d016601b4069868b1819004e03f802900263df44924013802e00a406180130976276a009c029003201fc4ed8187002e030c33c80071196044400984c10042277c4ee862102d217842ed836280270d0c5bb81290552330c5c78ef7008e395c146400780260064014801f00fe05ac26c83d500223a74003840d0826034a00fc01f002600640148beb09c214f45b781f12162232a00fc0290026006400f81f102d601fc1ab802b17d616ac0ec8bec805725bc02485d508ea1fdc3098a3921dd007e2708013803200a403f801f0056031403180170186276c25a84bb13be249481989d9047a1a84399848d172e02bc009402b8052007c03f848d13b6232c4ee802117d203dc0ec8475002229047ec4021802e030c26084cb13be0e74492401f82d601fc00f8019081a104c0698023206600dc3108f7d091a02cc04c829f0105007e00c801700f2104c0b5401980c200ac00f8021005200cc02984c10122013c03780170032121460984bb1de2020200fc0290066014c8198093009e1234010809100ce007a019c02b0052013c010801700321884048806f0066007c14f80811efa0182019c029009e00842428017003212d4048806f091a304c00886db09c23bc45ff81cd0102103c2e4811101262dd42d18056805300a40158017003200cc0298621012201fc067802100d612447be84e1010207340b4829f003e44ac36d846d0126107405d90cb0eca1b2c23784ff00e60b740054033812e01fa014c02900fe124489180111d3a0f541da4029892200cc014807f007627bc4f691151252034c1d488cf006a27c201dc03b006601fc88a80290822026404180b309760ea401b862102d2122408e80230eca04447a3403380fe0ea488a80290cf2448c27085fd0db611b4259811d039a11e420e835d0066188401d80fb009a104449488cf02d2432c4fe876500161b2c16e8fcf1372035c237404d8132008c0b490cb0eca1b2c35f403b82d60d0c1da4033806e27c4469841100d61a32014c07f002e01e446b81e700d6) (ReplayFast.packedGroup 4 0xf5a001c2f1000d000600780010112003487240018016000c154801b0012004400b81ad1eb212cc265800080373bc400840018186000405f89d70042283a008c0290016000c15480548017124400f801b0769000e00582fd0016000c87780270022008c005800304d609b452080f7004a0c6c30882f902f607c400e8100804b0114107800700060b8c08282f9002e3a0c1c2804f21ae1c1c37286f90049009e005800321de00440058003148203dc17c8a8c804b011417182390026048409881091ffa001c23e82e3091a009c09d40238016000c87780450046002c00182c505760be474181a702ca33cc0028cfb1522335a011c0450016000c01582bd004a208c67f804502ca33cc0d880a919ae008c637402b800a01140058025000605641da813a804b01140058003004900a60098004804f429446e402380820012010c5dd06f9007e00683b48013007c2488129001203dc8838ff101ea132c19f40098012008c010801503420dac002803100860fc42aa808b052208d401390f080431334014800900160acc061802b000a00842ee813a80573ee44e84029801218440c040098312002409480238996010a004c2571e2a062412a800507e60022010c03d0009007e246849115d2007c010802900460b1c112402992de017c02d81f1015a)) (q (ReplayFast.packedGroup 2 0x32008c007149e002a003c00b0146000400380190922186a006c37f00120012003c00b01be028c000824d04aa0dfc0038005007e0022003c00b01be028c126803f000d002e05180010301002661a802d186a357c0188da71b3641ac28389b2800f00c40008005046200bc12a8c351abe369c0258543068e) (ReplayFast.packedGroup 1 0x6001c000803f000a004c00780df049a095412b84750011001e0c08001802a0002001c00f0146002c12a824d000e004400080df0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22845 : (runProg 6 (evenMask 217) (s22845,get4 s22845 0) p22845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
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
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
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
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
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
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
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
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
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
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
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
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h38 h48 h68 h76 h84 h86 h88 h94 h104 h106 h112 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u124 (R u112 Z3296 112) 124) 127)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s22845 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4553 u38 38),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5742,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2016,(R (R Z6865 u68 68) u104 104),Z2016,Z2016⟩,⟨(R u127 Z3056 127),(R (R (R Z7717 u30 30) u94 94) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4869 u38 38) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5995 u68 68),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2246,Z7112,Z2246,Z2246⟩,Z3318⟩,⟨⟨(R u65 Z450 65),Z5092,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,(R (R Z6494 u30 30) u94 94),Z1447,Z1447⟩,⟨(R u113 Z2539 113),Z7251,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3613⟩,⟨⟨(R u79 Z659 79),(R Z5542 u38 38),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1819,(R Z6752 u68 68),Z1819,Z1819⟩,⟨(R u86 Z2798 86),(R (R Z7582 u30 30) u94 94),(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4610 u38 38),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z967 u84 84),(R Z5773 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2090,Z6889,Z2090,Z2090⟩,⟨(R u63 Z3127 63),(R Z7738 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4914 u76 76) u106 106),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1283,Z6071,Z1283,Z1283⟩,⟨Z2329,Z7133,Z2329,Z2329⟩,Z3392⟩,⟨⟨Z491,(R Z5129 u38 38),Z491,Z491⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6551,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2575 113),Z7279,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3645⟩,⟨⟨Z708,Z5565,Z708,Z708⟩,⟨Z1835,(R (R Z6776 u68 68) u116 116),Z1835,Z1835⟩,⟨(R u127 Z2850 127),(R (R Z7638 u30 30) u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4746 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1046 u22 22),(R Z5806 u38 38),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2141,(R (R (R Z6985 u30 30) u94 94) u104 104),Z2141,Z2141⟩,⟨Z3194,(R Z7767 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z331 79),(R Z4981 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1328,(R Z6159 u116 116),Z1328,Z1328⟩,⟨(R u112 Z2376 112),Z7172,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3451⟩,⟨⟨(R u79 Z555 79),(R (R Z5158 u38 38) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6623,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),(R Z7340 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3694⟩,⟨⟨(R u15 Z734 15),Z5611,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1897,(R Z6820 u68 68),Z1897,Z1897⟩,⟨(R u49 Z2927 49),(R Z7671 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4823,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1153 u24 24),(R Z5875 u68 68),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2158,Z7049,Z2158,Z2158⟩,⟨(R u63 Z3235 63),Z7836,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z378 u24 24),(R Z5018 u76 76),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1393,Z6226,Z1393,Z1393⟩,⟨(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),(R Z7231 u104 104),(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128)⟩,Z3496⟩,⟨⟨Z618,Z5470,Z618,Z618⟩,⟨Z1786,(R (R (R Z6720 u30 30) u68 68) u94 94),Z1786,Z1786⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7427 u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3738⟩,⟨⟨(R u15 Z759 15),Z5714,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1967,(R Z6839 u68 68),Z1967,Z1967⟩,⟨Z2990,(R (R Z7697 u30 30) u94 94),Z2990,Z2990⟩,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4560,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z889 u22 22),(R Z5753 u38 38),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6869 u68 68),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u127 Z3063 127),(R (R Z7723 u30 30) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4877,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1241,(R Z6015 u68 68),Z1241,Z1241⟩,⟨(R Z2264 u48 48),Z7117,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3324⟩,⟨⟨Z460,Z5104,Z460,Z460⟩,⟨Z1492,(R (R (R Z6507 u30 30) u94 94) u104 104),Z1492,Z1492⟩,⟨(R u49 Z2543 49),Z7256,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3617⟩,⟨⟨Z676,Z5546,Z676,Z676⟩,⟨Z1823,(R (R Z6757 u68 68) u104 104),Z1823,Z1823⟩,⟨(R u63 Z2808 63),(R (R Z7586 u30 30) u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4652 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z974 20),Z5782,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2104,Z6911,Z2104,Z2104⟩,⟨(R u127 Z3151 127),(R (R Z7751 u104 104) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z288,(R (R Z4959 u76 76) u106 106),Z288,Z288⟩,⟨Z1288,(R Z6091 u116 116),Z1288,Z1288⟩,⟨Z2340,(R Z7153 u104 104),Z2340,Z2340⟩,Z3399⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z5140,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1629 u30 30),Z6563,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2594,(R Z7284 u116 116),Z2594,Z2594⟩,Z3663⟩,⟨⟨(R Z718 u94 94),(R Z5571 u106 106),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1842,(R Z6783 u68 68),Z1842,Z1842⟩,⟨Z2860,Z7643,Z2860,Z2860⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4757,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1058 86),(R Z5820 u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2145,(R (R Z6990 u30 30) u94 94),Z2145,Z2145⟩,⟨Z3208,(R (R Z7779 u104 104) u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4995 u76 76) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1337 u94 94),Z6194,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u112 Z2388 112),Z7183,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3456⟩,⟨⟨Z567,(R Z5165 u106 106),Z567,Z567⟩,⟨Z1736,Z6667,Z1736,Z1736⟩,⟨(R u113 Z2731 113),(R (R (R Z7350 u30 30) u94 94) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3701⟩,⟨⟨(R u15 Z741 15),(R Z5656 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1911,(R (R Z6826 u68 68) u116 116),Z1911,Z1911⟩,⟨(R u113 Z2943 113),Z7680,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z4096 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4850 u38 38),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u88 Z1159 88),(R Z5955 u68 68),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2212,(R (R Z7057 u30 30) u94 94),Z2212,Z2212⟩,⟨(R u63 Z3241 63),(R Z7841 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z5023 u38 38) u76 76),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1397,Z6298,Z1397,Z1397⟩,⟨(R u49 Z2518 49),(R (R Z7238 u30 30) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3524⟩,⟨⟨(R u15 Z622 15),(R Z5489 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1796,(R Z6735 u68 68),Z1796,Z1796⟩,⟨Z2781,(R (R Z7436 u30 30) u94 94),Z2781,Z2781⟩,Z3745⟩,⟨⟨(R u15 Z764 15),(R Z5722 u38 38),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1971 u104 104),(R Z6844 u68 68),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u124 Z3002 124),(R (R Z7703 u30 30) u94 94),(R u124 Z3002 124),(R u124 Z3002 124)⟩,Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4570,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z922 20),(R Z5758 u38 38),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2040,(R Z6873 u68 68),Z2040,Z2040⟩,⟨(R u124 Z3113 124),(R (R (R Z7727 u30 30) u94 94) u116 116),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨Z249,Z4889,Z249,Z249⟩,⟨Z1254,(R Z6026 u68 68),Z1254,Z1254⟩,⟨(R u124 (R u112 Z2285 112) 124),(R (R Z7122 u30 30) u94 94),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,Z3352⟩,⟨⟨Z472,(R Z5108 u106 106),Z472,Z472⟩,⟨(R Z1497 u94 94),(R (R (R Z6521 u30 30) u94 94) u116 116),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2547 49),(R Z7262 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3632⟩,⟨⟨Z693,(R (R Z5552 u38 38) u106 106),Z693,Z693⟩,⟨Z1827,(R (R Z6761 u68 68) u116 116),Z1827,Z1827⟩,⟨(R u63 Z2826 63),Z7604,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4737 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z984 20),(R Z5791 u38 38),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z2130 u106 106),(R (R Z6935 u30 30) u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3162 127),(R Z7756 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z295,(R (R Z4970 u38 38) u76 76),Z295,Z295⟩,⟨Z1298,Z6118,Z1298,Z1298⟩,⟨(R Z2347 u111 111),(R Z7160 u116 116),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3418⟩,⟨⟨Z512,(R Z5148 u38 38),Z512,Z512⟩,⟨Z1659,(R Z6590 u116 116),Z1659,Z1659⟩,⟨(R u113 Z2632 113),(R Z7291 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3670⟩,⟨⟨(R Z722 u94 94),Z5585,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z6807 u30 30) u68 68) u94 94),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R Z2883 u24 24),Z7648,(R Z2883 u24 24),(R Z2883 u24 24)⟩,(R Z3973 u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4763,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5831,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2149,Z7041,Z2149,Z2149⟩,⟨(R Z3224 u128 128),(R Z7809 u116 116),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨Z349,(R (R Z5005 u76 76) u106 106),Z349,Z349⟩,⟨Z1364,Z6202,Z1364,Z1364⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7192,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3464⟩,⟨⟨Z580,(R Z5175 u106 106),Z580,Z580⟩,⟨Z1757,(R Z6691 u116 116),Z1757,Z1757⟩,⟨(R u113 Z2743 113),Z7357,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3716⟩,⟨⟨(R u79 Z745 79),(R Z5674 u38 38),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1922,(R (R (R Z6831 u30 30) u68 68) u94 94),Z1922,Z1922⟩,⟨(R u113 Z2953 113),(R (R Z7689 u30 30) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4133⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4854,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1181,(R Z5963 u68 68),Z1181,Z1181⟩,⟨Z2229,Z7070,Z2229,Z2229⟩,⟨(R u127 Z3256 127),(R Z7850 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5029 u76 76) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u20 Z1405 20),Z6343,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u113 Z2527 113),(R (R Z7242 u30 30) u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3540⟩,⟨⟨(R u15 Z634 15),Z5511,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1808,(R (R Z6741 u68 68) u104 104),Z1808,Z1808⟩,⟨(R u86 Z2789 86),(R (R Z7443 u30 30) u94 94),(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3765⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z5727,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1975,(R (R Z6849 u68 68) u104 104),Z1975,Z1975⟩,⟨(R Z3016 u106 106),(R (R (R Z7709 u30 30) u94 94) u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩,(R Z4518 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4588,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z963,Z5767,Z963,Z963⟩,⟨(R Z2053 u38 38),(R Z6877 u68 68),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R u124 (R Z3122 u116 116) 124) u128 128),(R (R (R Z7731 u30 30) u94 94) u116 116),(R (R u124 (R Z3122 u116 116) 124) u128 128),(R (R u124 (R Z3122 u116 116) 124) u128 128)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4908 u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1265,Z6043,Z1265,Z1265⟩,⟨Z2319,(R (R Z7126 u30 30) u94 94),Z2319,Z2319⟩,Z3375⟩,⟨⟨Z482,Z5114,Z482,Z482⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6531 u30 30) u94 94),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),(R Z7272 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3639⟩,⟨⟨(R Z697 u30 30),(R Z5559 u106 106),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1831,(R (R (R Z6768 u30 30) u68 68) u94 94),Z1831,Z1831⟩,⟨(R u127 Z2841 127),(R Z7631 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4742 u38 38) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u20 Z991 20) u24 24),(R (R Z5797 u38 38) u106 106),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z2137,(R Z6979 u116 116),Z2137,Z2137⟩,⟨(R u127 Z3166 127),Z7762,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4974 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1316,Z6139,Z1316,Z1316⟩,⟨Z2358,Z7166,Z2358,Z2358⟩,Z3434⟩,⟨⟨(R u15 Z530 15),Z5152,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6611,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),(R (R Z7321 u30 30) u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3689⟩,⟨⟨(R u15 Z728 15),Z5600,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1892 u38 38),(R Z6816 u68 68),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u128 128),(R Z7657 u116 116),(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128)⟩,Z4011⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4818,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5844 u106 106),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2153,Z7045,Z2153,Z2153⟩,⟨(R (R Z3229 u94 94) u128 128),(R Z7829 u104 104),(R (R Z3229 u94 94) u128 128),(R (R Z3229 u94 94) u128 128)⟩⟩,⟨⟨Z366,(R (R Z5012 u38 38) u76 76),Z366,Z366⟩,⟨Z1376,Z6215,Z1376,Z1376⟩,⟨(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),Z7218,(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128)⟩,Z3489⟩,⟨⟨Z588,(R Z5457 u106 106),Z588,Z588⟩,⟨(R Z1762 u106 106),(R Z6713 u68 68),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2755,Z7387,Z2755,Z2755⟩,Z3727⟩,⟨⟨(R u79 Z751 79),Z5709,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1957,(R (R (R Z6835 u30 30) u68 68) u94 94),Z1957,Z1957⟩,⟨Z2961,(R (R Z7693 u30 30) u94 94),Z2961,Z2961⟩,(R Z4153 u38 38)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4861 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1217 88),(R (R (R Z5987 u30 30) u68 68) u94 94),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2240 u111 111),Z7098,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z441 65),(R (R Z5041 u76 76) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u124 Z1424 124),Z6426,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u113 Z2532 113),(R (R Z7246 u30 30) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3575⟩,⟨⟨(R u79 Z648 79),(R Z5525 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1814,(R (R Z6745 u68 68) u116 116),Z1814,Z1814⟩,⟨(R u86 Z2794 86),(R Z7480 u116 116),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3799⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5735 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1981,(R Z6855 u68 68),Z1981,Z1981⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R (R Z7713 u30 30) u94 94) u104 104),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,Z4532⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4554 u38 38),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5744,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R (R Z6866 u68 68) u104 104) u116 116),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u127 Z3057 127),(R (R Z7719 u30 30) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4871 u38 38),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5999 u68 68),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2251,Z7114,Z2251,Z2251⟩,Z3319⟩,⟨⟨(R u65 Z452 65),(R Z5093 u38 38),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1470 u30 30),(R (R Z6495 u30 30) u94 94),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2540 113),Z7252,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3614⟩,⟨⟨(R u79 Z660 79),Z5543,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1820,(R (R (R Z6753 u30 30) u68 68) u94 94),Z1820,Z1820⟩,⟨(R u86 Z2799 86),(R (R Z7583 u30 30) u94 94),(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4626,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,Z5774,Z969,Z969⟩,⟨Z2095,(R (R Z6890 u30 30) u94 94),Z2095,Z2095⟩,⟨(R u63 Z3128 63),Z7740,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4918 u76 76),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1285,Z6079,Z1285,Z1285⟩,⟨Z2330,(R Z7134 u116 116),Z2330,Z2330⟩,Z3393⟩,⟨⟨Z502,(R Z5131 u106 106),Z502,Z502⟩,⟨Z1606,Z6555,Z1606,Z1606⟩,⟨(R u113 Z2576 113),(R Z7280 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3647⟩,⟨⟨Z710,(R Z5566 u106 106),Z710,Z710⟩,⟨Z1836,(R Z6778 u68 68),Z1836,Z1836⟩,⟨(R u127 Z2852 127),(R (R Z7639 u30 30) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4748 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1048 u22 22),(R Z5808 u38 38),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2142,(R (R Z6987 u30 30) u94 94),Z2142,Z2142⟩,⟨(R Z3199 u30 30),Z7768,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4982 u38 38) u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1329,Z6163,Z1329,Z1329⟩,⟨(R u112 Z2377 112),Z7176,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3452⟩,⟨⟨(R u79 Z556 79),(R Z5159 u38 38),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1712,Z6655,Z1712,Z1712⟩,⟨(R u49 Z2707 49),Z7341,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3696⟩,⟨⟨(R u15 Z735 15),Z5614,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1899,(R Z6821 u68 68),Z1899,Z1899⟩,⟨(R u49 Z2929 49),Z7673,(R u49 Z2929 49),(R u49 Z2929 49)⟩,(R Z4084 u76 76)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4825,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1154 u24 24),Z5915,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2189,(R Z7050 u116 116),Z2189,Z2189⟩,⟨(R u63 Z3237 63),(R Z7837 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z379 u24 24),(R Z5020 u76 76),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1394,Z6227,Z1394,Z1394⟩,⟨(R u49 Z2510 49),Z7233,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3508⟩,⟨⟨(R u15 Z619 15),(R (R Z5474 u38 38) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1787,(R Z6726 u68 68),Z1787,Z1787⟩,⟨(R (R Z2777 u22 22) u38 38),Z7429,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3739⟩,⟨⟨(R u15 Z760 15),Z5716,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1968,(R (R Z6841 u68 68) u104 104),Z1968,Z1968⟩,⟨(R u124 Z2992 124),(R (R (R Z7698 u30 30) u94 94) u104 104),(R u124 Z2992 124),(R u124 Z2992 124)⟩,(R Z4341 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4563 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z907 86),(R (R Z5754 u38 38) u106 106),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R Z2029 u111 111),(R Z6870 u68 68),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u124 Z3100 124),(R (R (R Z7724 u30 30) u94 94) u116 116),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u65 Z239 65),Z4878,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1242,(R (R Z6018 u68 68) u116 116),Z1242,Z1242⟩,⟨(R u112 Z2273 112),(R (R Z7118 u30 30) u94 94),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3325⟩,⟨⟨Z465,Z5105,Z465,Z465⟩,⟨(R Z1494 u94 94),(R (R Z6511 u30 30) u94 94),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2544 49),(R Z7258 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3618⟩,⟨⟨Z682,Z5548,Z682,Z682⟩,⟨Z1824,(R Z6758 u68 68),Z1824,Z1824⟩,⟨(R u63 Z2811 63),(R (R Z7587 u30 30) u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3829⟩⟩,⟨⟨⟨Z35,Z4684,Z35,Z35⟩,⟨(R u20 Z978 20),Z5787,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2107,Z6916,Z2107,Z2107⟩,⟨(R u127 Z3152 127),(R Z7753 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u86 Z289 86),(R Z4966 u76 76),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1292,Z6095,Z1292,Z1292⟩,⟨(R Z2343 u111 111),(R Z7157 u104 104),(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3413⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5141 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1630 u24 24) u30 30),Z6571,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2597 49),Z7286,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3665⟩,⟨⟨Z719,Z5572,Z719,Z719⟩,⟨Z1846,(R (R Z6786 u68 68) u104 104),Z1846,Z1846⟩,⟨Z2871,(R Z7645 u104 104),Z2871,Z2871⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4758,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1075,Z5823,Z1075,Z1075⟩,⟨Z2146,(R (R Z6991 u30 30) u94 94),Z2146,Z2146⟩,⟨Z3209,(R Z7784 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z343 79),(R Z5002 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1339 u94 94),Z6195,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u112 Z2389 112),(R Z7185 u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3458⟩,⟨⟨Z574,Z5166,Z574,Z574⟩,⟨(R Z1737 u38 38),Z6675,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2732 113),(R (R Z7351 u30 30) u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3703⟩,⟨⟨(R u79 Z742 79),(R Z5663 u38 38),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1918,(R Z6827 u68 68),Z1918,Z1918⟩,⟨(R u113 Z2946 113),(R Z7685 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4851,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u88 Z1161 88),(R Z5958 u68 68),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2214,Z7058,Z2214,Z2214⟩,⟨(R u63 Z3247 63),Z7845,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z406,(R (R Z5024 u38 38) u76 76),Z406,Z406⟩,⟨(R u20 Z1399 20),(R (R Z6307 u30 30) u94 94),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2524 49),(R (R Z7239 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3525⟩,⟨⟨(R u15 Z630 15),(R Z5491 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1797,(R Z6736 u68 68),Z1797,Z1797⟩,⟨(R u86 Z2783 86),(R (R (R Z7437 u30 30) u94 94) u104 104),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3746⟩,⟨⟨(R u15 Z766 15),(R Z5724 u38 38),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1972 u104 104),(R (R Z6845 u68 68) u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u124 Z3004 124),(R (R Z7704 u30 30) u94 94),(R u124 Z3004 124),(R u124 Z3004 124)⟩,Z4432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4572,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z960,(R Z5760 u38 38),Z960,Z960⟩,⟨Z2049,(R Z6874 u68 68),Z2049,Z2049⟩,⟨(R (R u124 (R Z3118 u116 116) 124) u128 128),(R (R Z7728 u30 30) u94 94),(R (R u124 (R Z3118 u116 116) 124) u128 128),(R (R u124 (R Z3118 u116 116) 124) u128 128)⟩⟩,⟨⟨Z258,Z4895,Z258,Z258⟩,⟨Z1259,Z6031,Z1259,Z1259⟩,⟨Z2295,(R (R Z7123 u30 30) u94 94),Z2295,Z2295⟩,Z3353⟩,⟨⟨Z475,Z5109,Z475,Z475⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z6522 u30 30) u94 94) u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2548 49),Z7264,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3633⟩,⟨⟨(R Z694 u30 30),(R Z5553 u38 38),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1828,(R Z6763 u68 68),Z1828,Z1828⟩,⟨(R u127 Z2834 127),(R (R Z7615 u104 104) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4739 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z985 20),(R Z5793 u38 38),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z2131 u106 106),(R (R Z6960 u30 30) u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3163 127),Z7758,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z300,(R Z4971 u76 76),Z300,Z300⟩,⟨Z1303,(R (R Z6126 u30 30) u94 94),Z1303,Z1303⟩,⟨Z2348,Z7162,Z2348,Z2348⟩,Z3420⟩,⟨⟨(R u15 Z517 15),Z5149,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6591 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),Z7292,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3680⟩,⟨⟨(R Z723 u94 94),(R Z5589 u38 38),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z6808 u68 68),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R Z2884 u24 24),(R Z7649 u116 116),(R Z2884 u24 24),(R Z2884 u24 24)⟩,(R Z3975 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4806 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1112 86),(R Z5838 u106 106),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2150,(R (R Z7042 u30 30) u94 94),Z2150,Z2150⟩,⟨(R (R Z3225 u94 94) u128 128),(R Z7819 u104 104),(R (R Z3225 u94 94) u128 128),(R (R Z3225 u94 94) u128 128)⟩⟩,⟨⟨Z353,(R Z5007 u76 76),Z353,Z353⟩,⟨Z1366,Z6203,Z1366,Z1366⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7196,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3465⟩,⟨⟨Z585,(R Z5177 u106 106),Z585,Z585⟩,⟨(R Z1759 u106 106),Z6695,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2744 113),Z7361,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3718⟩,⟨⟨(R u79 Z747 79),(R Z5680 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1923,(R (R (R (R Z6832 u30 30) u68 68) u94 94) u104 104),Z1923,Z1923⟩,⟨(R u113 Z2955 113),(R (R (R Z7690 u30 30) u94 94) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4135⟩⟩,⟨⟨⟨Z163,Z4856,Z163,Z163⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5978 u68 68),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2236 u111 111),(R (R Z7071 u30 30) u94 94),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 Z3257 127),(R Z7852 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z5030 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1406,Z6402,Z1406,Z1406⟩,⟨(R u113 Z2528 113),(R (R Z7243 u30 30) u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3553⟩,⟨⟨(R u79 Z645 79),(R Z5514 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1809,(R Z6742 u68 68),Z1809,Z1809⟩,⟨Z2790,(R Z7450 u116 116),Z2790,Z2790⟩,Z3773⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z5729,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z1976 u104 104),(R Z6850 u68 68),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3018,(R (R Z7710 u30 30) u94 94),Z3018,Z3018⟩,(R Z4520 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4594 u38 38) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z964 u84 84),(R Z5768 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2056 u38 38) u48 48),(R Z6880 u68 68),(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R (R u124 (R Z3123 u116 116) 124) u128 128),(R (R Z7732 u30 30) u94 94),(R (R u124 (R Z3123 u116 116) 124) u128 128),(R (R u124 (R Z3123 u116 116) 124) u128 128)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4910 u76 76),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1267,(R (R Z6059 u30 30) u94 94),Z1267,Z1267⟩,⟨Z2326,(R (R Z7127 u30 30) u94 94),Z2326,Z2326⟩,Z3376⟩,⟨⟨Z483,Z5116,Z483,Z483⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6535,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2572 113),(R Z7273 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3641⟩,⟨⟨Z702,Z5560,Z702,Z702⟩,⟨Z1832,(R (R Z6772 u68 68) u104 104),Z1832,Z1832⟩,⟨(R u127 Z2846 127),(R (R Z7633 u30 30) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4743 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u20 Z995 20) u24 24),(R (R Z5799 u38 38) u106 106),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2138,(R (R Z6982 u30 30) u94 94),Z2138,Z2138⟩,⟨Z3175,(R Z7763 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z309 15),(R Z4976 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1317,Z6147,Z1317,Z1317⟩,⟨Z2367,(R Z7167 u116 116),Z2367,Z2367⟩,Z3436⟩,⟨⟨(R u15 Z531 15),Z5154,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6615,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2645 u116 116),Z7330,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3690⟩,⟨⟨(R u15 Z730 15),Z5605,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1893 u38 38),(R Z6817 u68 68),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2920 49),Z7662,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4012⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4819 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z5851 u106 106),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2154,(R Z7046 u104 104),Z2154,Z2154⟩,⟨(R u63 Z3232 63),(R (R Z7830 u104 104) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z5014 u76 76) u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1389,Z6219,Z1389,Z1389⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R Z7220 u104 104),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,Z3491⟩,⟨⟨Z589,(R Z5464 u38 38),Z589,Z589⟩,⟨(R Z1763 u106 106),(R Z6714 u68 68),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2764,(R Z7389 u116 116),Z2764,Z2764⟩,Z3729⟩,⟨⟨(R u79 Z752 79),(R Z5710 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1958,(R (R (R (R Z6836 u30 30) u68 68) u94 94) u116 116),Z1958,Z1958⟩,⟨Z2965,(R (R (R Z7694 u30 30) u94 94) u116 116),Z2965,Z2965⟩,(R Z4154 u38 38)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4865,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1218 88),(R Z5990 u68 68),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2241 u111 111),(R Z7104 u116 116),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z446 65),(R Z5042 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 Z1427 124),(R Z6438 u116 116),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u113 Z2534 113),(R (R Z7247 u30 30) u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3589⟩,⟨⟨(R u79 Z656 79),Z5532,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1815,(R Z6747 u68 68),Z1815,Z1815⟩,⟨(R u86 Z2795 86),(R (R Z7578 u30 30) u94 94),(R u86 Z2795 86),(R u86 Z2795 86)⟩,Z3810⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5737 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2001,(R Z6858 u68 68),Z2001,Z2001⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R (R Z7714 u30 30) u94 94) u104 104),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,Z4536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4555 u38 38),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5746,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z6867 u68 68) u104 104),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u127 Z3061 127),(R (R (R Z7720 u30 30) u94 94) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4873 u38 38),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1235,(R Z6007 u68 68),Z1235,Z1235⟩,⟨Z2257,(R Z7115 u116 116),Z2257,Z2257⟩,Z3320⟩,⟨⟨Z455,(R Z5095 u106 106),Z455,Z455⟩,⟨(R Z1471 u30 30),(R (R Z6499 u30 30) u94 94),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2541,(R Z7254 u116 116),Z2541,Z2541⟩,Z3615⟩,⟨⟨Z669,(R Z5544 u106 106),Z669,Z669⟩,⟨Z1821,(R Z6754 u68 68),Z1821,Z1821⟩,⟨Z2800,(R (R Z7584 u30 30) u94 94),Z2800,Z2800⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4628,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z972 20),Z5776,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2096,Z6900,Z2096,Z2096⟩,⟨(R u63 Z3137 63),(R Z7748 u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4956 u76 76),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1286,Z6083,Z1286,Z1286⟩,⟨Z2331,Z7136,Z2331,Z2331⟩,Z3395⟩,⟨⟨(R Z506 u76 76),Z5138,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z6558 u116 116),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2577 113),Z7281,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3656⟩,⟨⟨Z712,(R Z5567 u106 106),Z712,Z712⟩,⟨Z1837,(R Z6781 u68 68),Z1837,Z1837⟩,⟨Z2855,(R (R (R Z7640 u30 30) u94 94) u116 116),Z2855,Z2855⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4750 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1051 86),(R Z5817 u106 106),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2143,(R (R Z6988 u30 30) u94 94),Z2143,Z2143⟩,⟨(R Z3200 u30 30),(R Z7776 u104 104),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4984 u76 76) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1330,Z6174,Z1330,Z1330⟩,⟨(R u112 Z2378 112),(R (R Z7177 u30 30) u94 94),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3454⟩,⟨⟨(R u79 Z557 79),(R Z5162 u38 38),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1733 u38 38),Z6659,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2719 49),(R (R Z7343 u30 30) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3697⟩,⟨⟨(R u15 Z737 15),(R (R Z5618 u38 38) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1900,(R (R Z6822 u68 68) u104 104),Z1900,Z1900⟩,⟨Z2935,Z7674,Z2935,Z2935⟩,(R (R Z4086 u38 38) u76 76)⟩⟩,⟨⟨⟨Z146,Z4828,Z146,Z146⟩,⟨(R u88 Z1156 88),Z5931,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2191,Z7051,Z2191,Z2191⟩,⟨(R u63 Z3238 63),Z7839,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z5021 u38 38) u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1395,Z6230,Z1395,Z1395⟩,⟨(R u49 Z2514 49),(R Z7235 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3510⟩,⟨⟨(R u15 Z620 15),(R Z5481 u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1788,(R (R Z6728 u68 68) u116 116),Z1788,Z1788⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7431 u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3741⟩,⟨⟨(R u15 Z761 15),(R (R Z5718 u38 38) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1969,(R Z6842 u68 68),Z1969,Z1969⟩,⟨(R u124 Z2995 124),(R (R Z7701 u30 30) u94 94),(R u124 Z2995 124),(R u124 Z2995 124)⟩,(R Z4343 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4564 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z914 u84 84),(R Z5755 u38 38),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2036,(R (R Z6871 u68 68) u116 116),Z2036,Z2036⟩,⟨(R u124 Z3101 124),(R (R Z7725 u30 30) u94 94),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z244,(R Z4884 u106 106),Z244,Z244⟩,⟨Z1247,(R (R Z6019 u68 68) u116 116),Z1247,Z1247⟩,⟨(R u124 (R u112 Z2274 112) 124),(R (R Z7119 u30 30) u94 94),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,Z3326⟩,⟨⟨Z470,(R Z5106 u38 38),Z470,Z470⟩,⟨(R Z1495 u94 94),(R (R Z6514 u30 30) u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2545 49),Z7259,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3619⟩,⟨⟨Z689,Z5550,Z689,Z689⟩,⟨Z1825,(R Z6759 u68 68),Z1825,Z1825⟩,⟨(R u63 Z2814 63),(R Z7594 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4733 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z979 20),(R (R Z5789 u38 38) u106 106),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2108,Z6920,Z2108,Z2108⟩,⟨(R u127 Z3153 127),Z7754,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4968 u76 76),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1296,Z6102,Z1296,Z1296⟩,⟨(R Z2344 u111 111),Z7158,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3415⟩,⟨⟨(R Z510 u106 106),Z5145,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u88 Z1649 88),Z6579,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2598 49),Z7289,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3666⟩,⟨⟨(R Z720 u94 94),Z5576,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6787 u68 68),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2881 u24 24),Z7646,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3881⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4759 u38 38),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u88 (R u86 Z1103 86) 88),Z5825,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2147,(R Z7024 u116 116),Z2147,Z2147⟩,⟨Z3211,(R Z7788 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5003 u38 38) u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1340 u94 94),Z6198,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u112 Z2390 112),Z7187,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3460⟩,⟨⟨Z576,Z5167,Z576,Z576⟩,⟨Z1750,(R Z6679 u116 116),Z1750,Z1750⟩,⟨(R u113 Z2738 113),(R (R Z7352 u30 30) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3704⟩,⟨⟨(R u79 Z743 79),(R Z5665 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1919,(R (R (R Z6829 u30 30) u68 68) u94 94),Z1919,Z1919⟩,⟨(R u113 Z2947 113),(R Z7686 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨Z159,(R Z4852 u106 106),Z159,Z159⟩,⟨(R u88 Z1162 88),(R Z5959 u68 68),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2217,Z7062,Z2217,Z2217⟩,⟨(R u127 Z3253 127),(R Z7846 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5026 u38 38) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1400,(R Z6338 u116 116),Z1400,Z1400⟩,⟨(R u113 Z2525 113),(R (R Z7240 u30 30) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3536⟩,⟨⟨(R u15 Z631 15),(R Z5493 u106 106),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1798,(R (R (R Z6737 u30 30) u68 68) u94 94),Z1798,Z1798⟩,⟨Z2787,(R (R Z7440 u30 30) u94 94),Z2787,Z2787⟩,Z3756⟩,⟨⟨(R u79 Z786 79),(R Z5725 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1973 u104 104),(R Z6846 u68 68),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u124 Z3006 124),(R (R (R Z7705 u30 30) u94 94) u104 104),(R u124 Z3006 124),(R u124 Z3006 124)⟩,Z4460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4577,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z961,Z5762,Z961,Z961⟩,⟨(R (R Z2051 u38 38) u48 48),(R (R Z6875 u68 68) u116 116),(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,⟨(R (R u124 (R Z3119 u116 116) 124) u128 128),(R (R Z7729 u30 30) u94 94),(R (R u124 (R Z3119 u116 116) 124) u128 128),(R (R u124 (R Z3119 u116 116) 124) u128 128)⟩⟩,⟨⟨(R Z268 u22 22),Z4897,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1262,Z6034,Z1262,Z1262⟩,⟨Z2300,(R (R Z7124 u30 30) u94 94),Z2300,Z2300⟩,Z3372⟩,⟨⟨Z478,Z5110,Z478,Z478⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z6523 u30 30) u94 94) u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),Z7266,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3635⟩,⟨⟨(R Z695 u30 30),(R Z5556 u38 38),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1829,(R Z6766 u68 68),Z1829,Z1829⟩,⟨(R u127 Z2837 127),Z7621,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4740 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z986 20),(R Z5795 u38 38),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z2133 u106 106),(R (R Z6971 u30 30) u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3164 127),Z7759,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4972 u76 76) u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1308,Z6131,Z1308,Z1308⟩,⟨Z2354,Z7163,Z2354,Z2354⟩,Z3432⟩,⟨⟨(R u15 Z518 15),(R Z5150 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6595,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),Z7295,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3684⟩,⟨⟨(R u15 Z726 15),Z5598,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R Z6811 u68 68) u104 104),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R Z2885 u24 24),(R Z7653 u104 104),(R Z2885 u24 24),(R Z2885 u24 24)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4816,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z5840 u106 106),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2151,Z7043,Z2151,Z2151⟩,⟨(R (R Z3226 u94 94) u128 128),(R (R Z7820 u104 104) u116 116),(R (R Z3226 u94 94) u128 128),(R (R Z3226 u94 94) u128 128)⟩⟩,⟨⟨Z354,(R Z5009 u76 76),Z354,Z354⟩,⟨Z1369,(R Z6206 u104 104),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7201,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3467⟩,⟨⟨Z586,Z5178,Z586,Z586⟩,⟨(R Z1760 u106 106),(R Z6702 u116 116),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2745 113),(R (R Z7380 u104 104) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3719⟩,⟨⟨(R u79 Z748 79),(R Z5690 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1955,(R (R (R Z6833 u30 30) u68 68) u94 94),Z1955,Z1955⟩,⟨(R u113 Z2956 113),(R (R Z7691 u30 30) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4148⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4858,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5982 u68 68),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2237 u111 111),Z7081,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z437 65),(R Z5031 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u20 Z1408 20),Z6414,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u113 Z2530 113),(R (R Z7244 u30 30) u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3560⟩,⟨⟨(R u79 Z646 79),Z5515,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1812,(R Z6743 u68 68),Z1812,Z1812⟩,⟨(R u86 Z2792 86),(R (R Z7471 u104 104) u116 116),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3774⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z5731,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1977,(R Z6851 u68 68),Z1977,Z1977⟩,⟨(R u63 Z3030 63),(R (R Z7711 u30 30) u94 94),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4598 u38 38),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z965 u84 84),(R Z5769 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2083,(R (R Z6882 u68 68) u116 116),Z2083,Z2083⟩,⟨Z3124,(R Z7734 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4911 u76 76),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1268,Z6063,Z1268,Z1268⟩,⟨Z2327,Z7131,Z2327,Z2327⟩,Z3378⟩,⟨⟨Z484,(R Z5118 u38 38),Z484,Z484⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6539,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2573 113),(R (R Z7275 u104 104) u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3642⟩,⟨⟨Z704,Z5561,Z704,Z704⟩,⟨Z1833,(R Z6773 u68 68),Z1833,Z1833⟩,⟨(R u127 Z2847 127),(R (R Z7635 u30 30) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4744 u76 76) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u20 Z996 20) u24 24),(R (R Z5801 u38 38) u106 106),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z2139,(R (R Z6983 u30 30) u94 94),Z2139,Z2139⟩,⟨Z3177,Z7765,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z320 15),(R Z4978 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1318,Z6151,Z1318,Z1318⟩,⟨(R (R Z2369 u38 38) u48 48),Z7169,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,Z3437⟩,⟨⟨(R u79 Z550 79),Z5156,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6618 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u20 Z2666 20),Z7333,(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3691⟩,⟨⟨(R u15 Z731 15),(R Z5608 u38 38),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1894 u38 38),(R (R (R Z6818 u30 30) u68 68) u94 94),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2921 49),(R Z7668 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4014 u38 38)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4820,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1129,Z5854,Z1129,Z1129⟩,⟨Z2155,Z7047,Z2155,Z2155⟩,⟨(R u63 Z3233 63),(R (R Z7831 u104 104) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z376 u24 24),(R Z5015 u76 76),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1390,(R Z6222 u116 116),Z1390,Z1390⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),(R Z7224 u116 116),(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,Z3493⟩,⟨⟨Z590,Z5465,Z590,Z590⟩,⟨Z1765,(R Z6715 u68 68),Z1765,Z1765⟩,⟨(R Z2774 u38 38),(R (R Z7412 u30 30) u94 94),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3733⟩,⟨⟨(R u79 Z754 79),Z5711,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1959,(R (R (R Z6837 u30 30) u68 68) u94 94),Z1959,Z1959⟩,⟨Z2984,(R (R Z7695 u30 30) u94 94),Z2984,Z2984⟩,(R Z4155 u38 38)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4867,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5991 u68 68),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2242,(R (R Z7107 u30 30) u94 94),Z2242,Z2242⟩,(R u63 Z3273 63)⟩,⟨⟨(R u65 Z447 65),(R Z5048 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u124 Z1433 124),Z6446,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u113 Z2535 113),Z7248,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3591⟩,⟨⟨(R u79 Z657 79),(R Z5533 u38 38),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1817,(R Z6748 u68 68),Z1817,Z1817⟩,⟨Z2796,(R (R Z7580 u30 30) u94 94),Z2796,Z2796⟩,Z3811⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5738,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2002,(R (R Z6863 u68 68) u104 104),Z2002,Z2002⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R (R (R Z7715 u30 30) u94 94) u104 104) u116 116),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,Z4544⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4556 u38 38),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z864,Z5751,Z864,Z864⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z6868 u68 68) u104 104),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u127 Z3062 127),(R (R Z7722 u30 30) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4875 u38 38),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1236,(R Z6011 u68 68),Z1236,Z1236⟩,⟨(R (R Z2263 u48 48) u60 60),Z7116,(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,Z3321⟩,⟨⟨Z459,Z5102,Z459,Z459⟩,⟨Z1491,(R (R Z6503 u30 30) u94 94),Z1491,Z1491⟩,⟨(R u49 Z2542 49),Z7255,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3616⟩,⟨⟨Z671,Z5545,Z671,Z671⟩,⟨Z1822,(R Z6755 u68 68),Z1822,Z1822⟩,⟨Z2806,(R (R (R Z7585 u30 30) u94 94) u116 116),Z2806,Z2806⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4640,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z973 20),Z5780,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2099,(R (R Z6906 u30 30) u94 94),Z2099,Z2099⟩,⟨(R u63 Z3140 63),(R Z7750 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4957 u38 38) u76 76),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1287,Z6087,Z1287,Z1287⟩,⟨Z2338,Z7144,Z2338,Z2338⟩,Z3397⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5139 u38 38),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z6559 u116 116),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R Z2593 u116 116),Z7282,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3661⟩,⟨⟨Z715,(R Z5569 u106 106),Z715,Z715⟩,⟨Z1838,(R (R (R Z6782 u30 30) u68 68) u94 94),Z1838,Z1838⟩,⟨Z2859,(R (R Z7641 u30 30) u94 94),Z2859,Z2859⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4754,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1057 86),(R Z5818 u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2144,(R (R (R Z6989 u30 30) u94 94) u116 116),Z2144,Z2144⟩,⟨(R Z3201 u30 30),(R Z7777 u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4993 u38 38) u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1334,(R (R Z6190 u30 30) u94 94),Z1334,Z1334⟩,⟨Z2383,(R Z7181 u104 104),Z2383,Z2383⟩,Z3455⟩,⟨⟨(R Z562 u76 76),(R Z5164 u38 38),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1735 u38 38),(R Z6663 u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2727 113),(R (R Z7349 u30 30) u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3699⟩,⟨⟨(R u15 Z739 15),(R Z5635 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1905,(R Z6824 u68 68),Z1905,Z1905⟩,⟨(R u113 Z2940 113),(R Z7679 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4849,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u88 Z1158 88),(R Z5943 u116 116),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2205,Z7052,Z2205,Z2205⟩,⟨(R u63 Z3239 63),(R Z7840 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R Z5022 u38 38) u76 76) u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u20 Z1396 20),(R (R Z6250 u30 30) u94 94),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u49 Z2515 49),Z7237,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3517⟩,⟨⟨(R u15 Z621 15),(R Z5488 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1789,(R Z6731 u68 68),Z1789,Z1789⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7434 u30 30) u94 94),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3743⟩,⟨⟨(R u15 Z763 15),(R Z5719 u38 38),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1970,(R Z6843 u68 68),Z1970,Z1970⟩,⟨Z2998,(R (R (R Z7702 u30 30) u94 94) u116 116),Z2998,Z2998⟩,Z4384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4568,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R Z5756 u38 38),Z917,Z917⟩,⟨Z2037,(R Z6872 u68 68),Z2037,Z2037⟩,⟨(R u124 Z3107 124),(R (R Z7726 u30 30) u94 94),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨Z247,(R Z4886 u106 106),Z247,Z247⟩,⟨Z1251,(R Z6023 u68 68),Z1251,Z1251⟩,⟨(R u124 Z2276 124),(R (R (R Z7121 u30 30) u94 94) u104 104),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3327⟩,⟨⟨Z471,Z5107,Z471,Z471⟩,⟨(R Z1496 u94 94),(R (R Z6515 u30 30) u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2546 49),Z7260,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3620⟩,⟨⟨(R Z692 u30 30),(R Z5551 u38 38),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1826,(R Z6760 u68 68),Z1826,Z1826⟩,⟨(R u63 Z2815 63),Z7603,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4736 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z980 20),(R Z5790 u38 38),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2121,(R Z6929 u116 116),Z2121,Z2121⟩,⟨(R u127 Z3154 127),Z7755,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4969 u76 76),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1297,Z6103,Z1297,Z1297⟩,⟨(R Z2345 u111 111),Z7159,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3417⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z5147,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6587,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u49 Z2610 49),(R Z7290 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3668⟩,⟨⟨(R Z721 u94 94),Z5578,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6788 u68 68),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R Z2882 u24 24),Z7647,(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3934⟩⟩,⟨⟨⟨Z88,(R Z4761 u106 106),Z88,Z88⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5827,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2148,Z7037,Z2148,Z2148⟩,⟨Z3220,(R Z7795 u116 116),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z346 79),(R Z5004 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1341,Z6199,Z1341,Z1341⟩,⟨(R Z2399 u106 106),(R (R Z7191 u30 30) u94 94),(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3462⟩,⟨⟨Z579,(R Z5173 u106 106),Z579,Z579⟩,⟨Z1754,Z6683,Z1754,Z1754⟩,⟨(R u113 Z2739 113),Z7356,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3708⟩,⟨⟨(R u79 Z744 79),(R (R Z5673 u38 38) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1920,(R (R (R Z6830 u30 30) u68 68) u94 94),Z1920,Z1920⟩,⟨(R u113 Z2952 113),(R (R Z7688 u30 30) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4853,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u88 Z1165 88),(R Z5962 u68 68),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2224,Z7067,Z2224,Z2224⟩,⟨(R u127 Z3254 127),(R Z7847 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5028 u38 38) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u20 Z1402 20),(R Z6339 u116 116),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2526 113),(R (R (R Z7241 u30 30) u94 94) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3539⟩,⟨⟨(R u15 Z633 15),Z5510,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1799,(R Z6738 u68 68),Z1799,Z1799⟩,⟨(R u86 Z2788 86),(R (R (R Z7441 u30 30) u94 94) u116 116),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3763⟩,⟨⟨(R u79 Z787 79),Z5726,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1974 u104 104),(R Z6847 u68 68),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3009,(R (R Z7707 u30 30) u94 94),Z3009,Z3009⟩,Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4580,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z962,Z5765,Z962,Z962⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z6876 u68 68),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R (R u124 Z3120 124) u128 128),(R (R (R Z7730 u30 30) u94 94) u116 116),(R (R u124 Z3120 124) u128 128),(R (R u124 Z3120 124) u128 128)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4907 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1264,Z6035,Z1264,Z1264⟩,⟨Z2318,(R (R (R Z7125 u30 30) u94 94) u116 116),Z2318,Z2318⟩,Z3373⟩,⟨⟨Z480,Z5112,Z480,Z480⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6530 u30 30) u94 94),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),Z7271,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3637⟩,⟨⟨(R Z696 u30 30),(R Z5558 u38 38),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1830,(R Z6767 u68 68),Z1830,Z1830⟩,⟨(R u127 Z2840 127),(R Z7630 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4741 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z990 20),(R (R Z5796 u38 38) u106 106),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z2134 u106 106),Z6977,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3165 127),(R Z7760 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4973 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1309 u30 30),Z6135,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2355,(R Z7164 u116 116),Z2355,Z2355⟩,Z3433⟩,⟨⟨(R u15 Z519 15),Z5151,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6607,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),(R (R Z7296 u30 30) u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3686⟩,⟨⟨(R u15 Z727 15),(R Z5599 u38 38),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1871,(R (R Z6815 u68 68) u116 116),Z1871,Z1871⟩,⟨(R u88 Z2889 88),Z7655,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z4008⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4817 u38 38),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z5842 u106 106),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2152,Z7044,Z2152,Z2152⟩,⟨(R (R Z3227 u94 94) u128 128),(R (R Z7824 u104 104) u116 116),(R (R Z3227 u94 94) u128 128),(R (R Z3227 u94 94) u128 128)⟩⟩,⟨⟨Z357,(R Z5011 u76 76),Z357,Z357⟩,⟨Z1375,Z6211,Z1375,Z1375⟩,⟨(R u112 Z2493 112),(R (R Z7216 u30 30) u94 94),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3488⟩,⟨⟨Z587,Z5454,Z587,Z587⟩,⟨Z1761,(R Z6703 u116 116),Z1761,Z1761⟩,⟨Z2753,(R Z7385 u116 116),Z2753,Z2753⟩,Z3725⟩,⟨⟨(R u79 Z749 79),(R Z5708 u38 38),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1956,(R (R (R Z6834 u30 30) u68 68) u94 94),Z1956,Z1956⟩,⟨(R u113 Z2958 113),(R (R Z7692 u30 30) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4152⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4859 u38 38),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R (R Z5986 u30 30) u68 68) u94 94),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2238 u111 111),(R (R Z7096 u30 30) u94 94),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩,⟨⟨(R u65 Z440 65),(R (R Z5039 u76 76) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1411 20),Z6418,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u113 Z2531 113),(R (R (R Z7245 u30 30) u94 94) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3566⟩,⟨⟨(R u79 Z647 79),Z5516,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1813,(R Z6744 u68 68),Z1813,Z1813⟩,⟨Z2793,(R Z7476 u116 116),Z2793,Z2793⟩,Z3794⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5733 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1978,(R (R Z6853 u68 68) u116 116),Z1978,Z1978⟩,⟨(R u63 Z3037 63),(R (R (R Z7712 u30 30) u94 94) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4528 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4602 u38 38),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R Z5771 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2084,Z6884,Z2084,Z2084⟩,⟨(R u63 Z3125 63),Z7736,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4912 u38 38) u76 76),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1282,Z6067,Z1282,Z1282⟩,⟨Z2328,Z7132,Z2328,Z2328⟩,Z3380⟩,⟨⟨Z485,(R Z5120 u106 106),Z485,Z485⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6547,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2574 113),(R Z7277 u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3644⟩,⟨⟨Z706,Z5563,Z706,Z706⟩,⟨Z1834,(R Z6774 u68 68),Z1834,Z1834⟩,⟨(R u127 Z2849 127),(R (R (R Z7636 u30 30) u94 94) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4745 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R Z5802 u38 38),Z1023,Z1023⟩,⟨Z2140,(R (R Z6984 u30 30) u94 94),Z2140,Z2140⟩,⟨Z3182,(R Z7766 u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z328 79),(R Z4980 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1322,Z6155,Z1322,Z1322⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z7171 u116 116),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,Z3439⟩,⟨⟨(R u79 Z551 79),(R Z5157 u38 38),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6619 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2668 u60 60),Z7338,(R Z2668 u60 60),(R Z2668 u60 60)⟩,Z3692⟩,⟨⟨(R u15 Z732 15),(R Z5610 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1896 u38 38),(R Z6819 u68 68),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2926 49),(R (R Z7670 u104 104) u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z4040⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4821,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1150 u24 24),Z5856,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2156,Z7048,Z2156,Z2156⟩,⟨(R u63 Z3234 63),Z7833,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z377 u24 24),(R Z5016 u76 76),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1392,(R Z6223 u116 116),Z1392,Z1392⟩,⟨(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),(R (R Z7227 u30 30) u94 94),(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128)⟩,Z3495⟩,⟨⟨Z591,(R Z5466 u106 106),Z591,Z591⟩,⟨Z1770,(R Z6719 u68 68),Z1770,Z1770⟩,⟨(R Z2775 u22 22),(R (R Z7423 u30 30) u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3735⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z5712,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1960,(R (R (R Z6838 u30 30) u68 68) u94 94),Z1960,Z1960⟩,⟨(R Z2989 u60 60),(R (R Z7696 u30 30) u94 94),(R Z2989 u60 60),(R Z2989 u60 60)⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4868 u38 38),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5994 u68 68),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2244,(R Z7111 u104 104),Z2244,Z2244⟩,Z3317⟩,⟨⟨(R u65 Z449 65),Z5088,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z6450 u30 30) u94 94),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2537 113),(R Z7250 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3595⟩,⟨⟨(R u79 Z658 79),(R Z5535 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1818,(R Z6751 u68 68),Z1818,Z1818⟩,⟨(R u86 Z2797 86),(R (R (R Z7581 u30 30) u94 94) u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3813⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5740,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2015,(R (R Z6864 u68 68) u104 104),Z2015,Z2015⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R (R Z7716 u30 30) u94 94) u104 104),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,Z4552⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22845 ok22845)
