import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s38380 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 846774590507466760) (lf 57349)) (node (lf 127005338427527) (lf 107214866972730) (lf 9002893914660080746552) (lf 127005338427527)) (node (lf 7896134315035445444742) (lf 13423149096) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1080992019110232232) (lf 116562057658446) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 13624500363) (lf 3285391) (lf 91265370996772) (lf 13624500363)) (node (lf 129754989961386) (lf 85771570872336) (lf 129754989961386) (lf 129754989961386)) (node (lf 133605361377491) (lf 954873083708735532) (lf 133605361377491) (lf 133605361377491)) (node (lf 17248952553) (lf 12818513928) (lf 17248952553) (lf 17248952553))) (node (node (lf 1237015) (lf 756694358065217564) (lf 8707628905994274553894) (lf 1237015)) (node (lf 9076653869361651925158) (lf 8265105194513416765456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439179) (lf 963872580610506804) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250203) (lf 13154115652) (lf 16846250203) (lf 16846250203))) (node (node (lf 221199) (lf 927836092177694764) (lf 111063291478076) (lf 221199)) (node (lf 103916399599773) (lf 117658213859356) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925351) (lf 864793391090106426) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 108864469663814) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3293515) (lf 111056580591624) (lf 1335435)) (node (lf 57727112224777) (lf 119860190797914) (lf 8560235109484052758588) (lf 57727112224777)) (node (lf 99740291233317385788735498) (lf 11275305000) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 14362280022) (lf 15772246187) (lf 15772246187))) (node (node (lf 702640716170477700) (lf 3473785) (lf 14764703780) (lf 702640716170477700)) (node (lf 8781505959233624260750) (lf 6715389541134645952528) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672078421) (lf 954857687324721196) (lf 64327672078421) (lf 64327672078421)) (node (lf 2007157) (lf 945832893937762316) (lf 2007157) (lf 2007157))) (node (node (lf 1515681) (lf 963877533110681628) (lf 8560136018197622521894) (lf 1515681)) (node (lf 12953526455) (lf 756690507627036700) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057755) (lf 131954818023476) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792886373586534460) (lf 15838576735) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8191210140627507527822) (lf 105564055535668) (lf 13288276038) (lf 8191210140627507527822)) (node (lf 1581121) (lf 6715389554328785485864) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 1008908579434659898) (lf 7852630117) (lf 7852630117)) (node (lf 3473693) (lf 1044950569250971730) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543577607) (lf 3178841) (lf 6936741460621285212172) (lf 1543577607)) (node (lf 102816082665643) (lf 16107462768) (lf 9002956971651933814852) (lf 102816082665643)) (node (lf 13893165199) (lf 900815594528817196) (lf 13893165199) (lf 13893165199)) (node (lf 131957302050988) (lf 8043744299713359953998) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 11745222795) (lf 3506559) (lf 909830483788398628) (lf 11745222795)) (node (lf 1089971177395601554) (lf 954842291477315600) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 48934106587207) (lf 100067235512366) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443539668) (lf 108858027065380) (lf 16443539668) (lf 16443539668))) (node (node (lf 12550627467) (lf 837761900606865448) (lf 111062083518506) (lf 12550627467)) (node (lf 102816351084699) (lf 109961632186396) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008927827197329564) (lf 1008923970718318644) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2056431) (lf 101161445818424) (lf 2056431) (lf 2056431))) (node (node (lf 15101075617) (lf 13087244340) (lf 15838576728) (lf 15101075617)) (node (lf 680003) (lf 837761893560385576) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 123158187999296) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 93461307228168) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1188972292932182022) (lf 3440993) (lf 7231970430594467725324) (lf 1188972292932182022)) (node (lf 24741897609229) (lf 117660831416406) (lf 9003002015344788996178) (lf 24741897609229)) (node (lf 1080987069697294480) (lf 819749698234925100) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16040911023) (lf 12818087944) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570453523) (lf 864780748316999696) (lf 111056580591652) (lf 5570453523)) (node (lf 11363716799950966136868) (lf 864770301614358544) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 9076798001593970114710) (lf 8855401021365870575662) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528305946681) (lf 860285396771553322) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 103914386186381) (lf 107213658980392) (lf 120958225186866) (lf 103914386186381)) (node (lf 68723570860085) (lf 900825489059872796) (lf 68723570860085) (lf 68723570860085)) (node (lf 12987084341976450662432) (lf 113261912113206) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8657969217) (lf 1098983325056270396) (lf 8657969217) (lf 8657969217))) (node (node (lf 30239724216359) (lf 107214598537270) (lf 8117450195821876772914) (lf 30239724216359)) (node (lf 8412670170696942895236) (lf 819747499480105000) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642281) (lf 16107765872) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359031) (lf 1044926379994693640) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155655) (lf 3293509) (lf 1062947375842476040) (lf 155655)) (node (lf 8486285992611741450374) (lf 13087801408) (lf 1098979471933505592) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 981894681204572200) (lf 13490512069) (lf 13490512069)) (node (lf 7315742795) (lf 131955220676686) (lf 7315742795) (lf 7315742795))) (node (node (lf 15944059559941) (lf 3457393) (lf 11408850980) (lf 15944059559941)) (node (lf 1433647) (lf 756683905725431824) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 109962706518060) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679219) (lf 127556167467016) (lf 7852679219) (lf 7852679219))) (node (node (lf 5838659591) (lf 89620667072540) (lf 107763280150566) (lf 5838659591)) (node (lf 1515577) (lf 1080943083728535568) (lf 1515577) (lf 1515577)) (node (lf 121510733373595) (lf 109964048203828) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732084845) (lf 13556768842) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86441664369572614215221262) (lf 1080958479508570156) (lf 127555966140476) (lf 86441664369572614215221262)) (node (lf 105565801365660) (lf 10469965852) (lf 105565801365660) (lf 105565801365660)) (node (lf 1990891) (lf 109963646042170) (lf 1990891) (lf 1990891)) (node (lf 3178765) (lf 1044943972181205062) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 134148203937800) (lf 7158066364012550996100)) (node (lf 128105521160359) (lf 13825064995) (lf 1062952873400926268) (lf 128105521160359)) (node (lf 981897982089117834) (lf 954855488033030184) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727060930661) (lf 14630715482) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 774704907479523460) (lf 3219847) (lf 828760191729549348) (lf 774704907479523460)) (node (lf 63225610018867) (lf 94567664025616) (lf 63225610018867) (lf 63225610018867)) (node (lf 12544308438262711230532) (lf 8265123224305089069100) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 68727597867061) (lf 1062926485121916940) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1946378251) (lf 1080971123422527516) (lf 9002893904764476096550) (lf 1946378251)) (node (lf 1531963) (lf 900814493943431196) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 14362001460) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007735) (lf 846774592856358962) (lf 1007735) (lf 1007735))) (node (node (lf 4362346513) (lf 13423370292) (lf 134153707094086) (lf 4362346513)) (node (lf 11806492703664705601568) (lf 94569274638376) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852564517) (lf 13423345728) (lf 7852564517) (lf 7852564517)) (node (lf 3408159) (lf 127556167467096) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3293529) (lf 107761535320076) (lf 11208351879)) (node (lf 129205167038635) (lf 1597560) (lf 1098986069003272260) (lf 129205167038635)) (node (lf 13893181585) (lf 837764092583641132) (lf 13893181585) (lf 13893181585)) (node (lf 7584211051) (lf 963886876812034132) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892968591) (lf 113260637044803) (lf 1062952873400696868) (lf 13892968591)) (node (lf 31339638579237) (lf 7822239221555506102288) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106488855) (lf 8264979110216524578862) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 115455096930340) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286173) (lf 109964250382376) (lf 129753781469226) (lf 1286173)) (node (lf 7010609527555859234970) (lf 1008892084880834588) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794719) (lf 123153624596532) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 1098983324787834936) (lf 1958111) (lf 1958111))) (node (node (lf 352291) (lf 109964250497078) (lf 134155183489116) (lf 352291)) (node (lf 1728707) (lf 954855485616848936) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 8043735284817523802176) (lf 16577798375) (lf 16577798375)) (node (lf 3309867) (lf 103358119837704) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2885787659) (lf 3539297) (lf 9002857861673805905932) (lf 2885787659)) (node (lf 59926403964941) (lf 119857707188314) (lf 1044956066809086040) (lf 59926403964941)) (node (lf 63228026216531) (lf 7896044227642150830124) (lf 63228026216531) (lf 63228026216531)) (node (lf 62129856946281) (lf 778248) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1728659) (lf 927831143100301328) (lf 1098993765584617508) (lf 1728659)) (node (lf 93694038668630720082395158) (lf 113259361976336) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526963769429) (lf 95665834098734) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445950812216) (lf 909832139498405930) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14832378013) (lf 107213659013160) (lf 103366441533496) (lf 14832378013)) (node (lf 35738221977645) (lf 8855301932278463594524) (lf 35738221977645) (lf 35738221977645)) (node (lf 843877) (lf 131953610063926) (lf 843877) (lf 843877)) (node (lf 17248821441) (lf 945863686705791044) (lf 17248821441) (lf 17248821441))) (node (node (lf 30239724199943) (lf 13087752250) (lf 990889780731117618) (lf 30239724199943)) (node (lf 47834057990151) (lf 7896044225443127574568) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196226605860028456) (lf 963886881912307796) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3391803) (lf 11945787400) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 882808885621522440) (lf 1204357)) (node (lf 31338833174565) (lf 1008911880586788928) (lf 7748515319844572790844) (lf 31338833174565)) (node (lf 127556839325892) (lf 109962438082600) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040960235) (lf 119860995244116) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321394720907) (lf 3178869) (lf 11945787428) (lf 86321394720907)) (node (lf 96218744414351) (lf 900812294114836496) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 119858310889516) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 134153237331976) (lf 16846332147) (lf 16846332147))) (node (node (lf 1499287) (lf 837759151358033948) (lf 129753513033766) (lf 1499287)) (node (lf 35737953558569) (lf 6862945485923151052828) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003407790235) (lf 963875879145439284) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366077) (lf 1564760) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1564833) (lf 94568939749420) (lf 111063828348996) (lf 1564833)) (node (lf 532543) (lf 7896161312436369653788) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 123157785346106) (lf 1990819) (lf 1990819)) (node (lf 3326221) (lf 111057050468426) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630585349) (lf 3195219) (lf 1099008059235991560) (lf 4630585349)) (node (lf 127555698237606) (lf 14228414548) (lf 9003002003250161090620) (lf 127555698237606)) (node (lf 1695823) (lf 963862687556223016) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314407980) (lf 15033401440) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5301739535) (lf 3416479) (lf 1044932977064558628) (lf 5301739535)) (node (lf 63225610002451) (lf 8264916043329066860560) (lf 63225610002451) (lf 63225610002451)) (node (lf 14295916741) (lf 94566322470956) (lf 14295916741) (lf 14295916741)) (node (lf 112434676557187077582389332) (lf 778276) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 6107127827) (lf 107212853706780) (lf 1098969576328855590) (lf 6107127827)) (node (lf 94905178124558541550665754) (lf 774704906136551452) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 983092) (lf 68725718556701) (lf 68725718556701)) (node (lf 909407) (lf 945860937054306354) (lf 909407) (lf 909407))) (node (node (lf 10805813393) (lf 1597492) (lf 134153975529546) (lf 10805813393)) (node (lf 869299194305118368) (lf 8855211866882985787432) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15638241477) (lf 1008916280579457088) (lf 15638241477) (lf 15638241477)) (node (lf 3178789) (lf 1044956066809110620) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3490139) (lf 9395961868) (lf 13356032135)) (node (lf 129205167022219) (lf 1008919577168183374) (lf 9003056050843736145988) (lf 129205167022219)) (node (lf 16175079625) (lf 954857684640104492) (lf 16175079625) (lf 16175079625)) (node (lf 7449927759) (lf 1080980466855444564) (lf 7449927759) (lf 7449927759))) (node (node (lf 18143082815497) (lf 878294295977984016) (lf 107758045659172) (lf 18143082815497)) (node (lf 64324987412517) (lf 7896044212248988041232) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215052822) (lf 113261375242286) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781943) (lf 127556167467044) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478164982626875817996) (lf 963862690173468712) (lf 7453367404769078444074) (lf 10478164982626875817996)) (node (lf 9224227823600260169882) (lf 100066027552796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843423) (lf 900825490804703286) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 945860937725395004) (lf 8658067577) (lf 8658067577))) (node (node (lf 1466531) (lf 981884785264377910) (lf 6936804531906789441586) (lf 1466531)) (node (lf 1459221259480481796) (lf 92367298658344) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911015) (lf 1008911877969543232) (lf 16040911015) (lf 16040911015)) (node (lf 3408175) (lf 5905874952) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9597722763) (lf 3178857) (lf 1098955282677694476) (lf 9597722763)) (node (lf 59927477723149) (lf 123156242071648) (lf 1099005860212703320) (lf 59927477723149)) (node (lf 102158438002440724053245970) (lf 900825490133614636) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1657395039200723048) (lf 107764957872136) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 14161240211) (lf 981891930814890000) (lf 134148203937828) (lf 14161240211)) (node (lf 101717107957927) (lf 131951059927056) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248956297302) (lf 12214255668) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8389615723) (lf 1098983323848310826) (lf 8389615723) (lf 8389615723))) (node (node (lf 12684861581) (lf 837764092583575587) (lf 115461069619256) (lf 12684861581)) (node (lf 68723839311917) (lf 954873082634993692) (lf 68723839311917) (lf 68723839311917)) (node (lf 942183) (lf 8855401025763917086774) (lf 942183) (lf 942183)) (node (lf 3219847) (lf 1044942878508122180) (lf 3219847) (lf 3219847))) (node (node (lf 100617059377319) (lf 963877535123947578) (lf 7231970454783723536440) (lf 100617059377319)) (node (lf 12027736550504384708614) (lf 900825489865179176) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789388489) (lf 981902379933450326) (lf 132506789388489) (lf 132506789388489)) (node (lf 3350935) (lf 13288128520) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 1098981670956531720) (lf 1204359)) (node (lf 57728185999399) (lf 1638595) (lf 9002893916859104002108) (lf 57728185999399)) (node (lf 12175328519692063694914) (lf 119858042454056) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943819) (lf 14228095060) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743109) (lf 3375481) (lf 13288128548) (lf 95117487743109)) (node (lf 855780147877691534) (lf 8855193839290336739344) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995625029) (lf 11543740460) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880243) (lf 882810539720867852) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159239) (lf 10940022812) (lf 6936804525309719674918) (lf 12282159239)) (node (lf 66524816023605) (lf 7822176177757792567324) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956933029609626) (lf 1638452) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419772) (lf 14967079004) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1826971) (lf 13087653934) (lf 127556503011396) (lf 1826971)) (node (lf 1581247) (lf 1008892086760243228) (lf 1581247) (lf 1581247)) (node (lf 7315726437) (lf 8855401027962940342330) (lf 7315726437) (lf 7315726437)) (node (lf 3490065) (lf 1062960569982378058) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1155205) (lf 3342675) (lf 882782497342259212) (lf 1155205)) (node (lf 32438747488267) (lf 14631329882) (lf 8117459212916736180292) (lf 32438747488267)) (node (lf 13893198023) (lf 1080956277599633448) (lf 13893198023) (lf 13893198023)) (node (lf 132507057823917) (lf 8043735292514105196622) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731956875) (lf 3539325) (lf 990893079265738788) (lf 9731956875)) (node (lf 133603213631667) (lf 837748699420852240) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443482325) (lf 954858784151732270) (lf 16443482325) (lf 16443482325)) (node (lf 16443654372) (lf 105015977410596) (lf 16443654372) (lf 16443654372))) (node (node (lf 12550643867) (lf 92363473453096) (lf 101166478721066) (lf 12550643867)) (node (lf 138001394393267) (lf 783712105391308828) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709890977949) (lf 981901273039798324) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105583) (lf 1062947375842844722) (lf 2105583) (lf 2105583))) (node (node (lf 1581217) (lf 123156241842228) (lf 129756465823826) (lf 1581217)) (node (lf 1597507) (lf 7084333443002902364200) (lf 1597507) (lf 1597507)) (node (lf 1099008067021611204) (lf 113262583201856) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3309861) (lf 1099008064269221996) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740061023700435124228) (lf 3342685) (lf 134149814779916) (lf 9740061023700435124228)) (node (lf 8633913990596238000266) (lf 113262784905294) (lf 9003056051943247773766) (lf 8633913990596238000266)) (node (lf 131956429406408) (lf 7084369473998944649260) (lf 131956429406408) (lf 131956429406408)) (node (lf 16175194319) (lf 1080981566367072342) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956877) (lf 819744752043212816) (lf 1098986069003108388) (lf 9731956877)) (node (lf 64325524299813) (lf 900825488254566416) (lf 64325524299813) (lf 64325524299813)) (node (lf 1108007568553951430) (lf 123156980039726) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528440295513) (lf 134153237332004) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10478164998020239958028) (lf 1008913530189774888) (lf 108863597101106) (lf 10478164998020239958028)) (node (lf 35738222026781) (lf 8264979100320919928860) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843297) (lf 13423263798) (lf 1843297) (lf 1843297)) (node (lf 8658034801) (lf 990895278490615868) (lf 8658034801) (lf 8658034801))) (node (node (lf 88255274378863047984037892) (lf 1080971125167358006) (lf 8117414167024857743410) (lf 88255274378863047984037892)) (node (lf 117111478853765) (lf 7822239234749645635624) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870068535266164902) (lf 14228717652) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522863) (lf 134148203511816) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11476787339) (lf 3342697) (lf 846767993437601828) (lf 11476787339)) (node (lf 130304812884139) (lf 13087244408) (lf 130304812884139) (lf 130304812884139)) (node (lf 133605092925651) (lf 8855301941074556616748) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175194345) (lf 111063492804616) (lf 16175194345) (lf 16175194345))) (node (node (lf 1286277) (lf 89619862323216) (lf 1062977062656868388) (lf 1286277)) (node (lf 135802102669479) (lf 8043735258429244735504) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398212635) (lf 109963645501492) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255135803) (lf 12348809272) (lf 8255135803) (lf 8255135803))) (node (node (lf 8117414157133615939724) (lf 864785697394393132) (lf 129754720993336) (lf 8117414157133615939724)) (node (lf 68723570810909) (lf 109961632743452) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925349) (lf 900825491073138746) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 1098986074036666436) (lf 3318163) (lf 3318163))) (node (node (lf 127005875314855) (lf 1080971125435793466) (lf 8560136028093227171896) (lf 127005875314855)) (node (lf 127008023060679) (lf 7896071247040891846696) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080992019110461640) (lf 1080987069293920352) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3473729) (lf 15570108424) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 882803388063301640) (lf 90117)) (node (lf 127005875298439) (lf 12885426211) (lf 945857082723811384) (lf 127005875298439)) (node (lf 8486430125394151096454) (lf 927851485676027944) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080992018976014504) (lf 117661569302606) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 7453250302387237781643) (lf 3375473) (lf 1044926379994693668) (lf 7453250302387237781643)) (node (lf 129753983303820) (lf 8855139796094808195088) (lf 129753983303820) (lf 129753983303820)) (node (lf 133605092909203) (lf 963880282963492908) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153054011731837160) (lf 6376062984) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3691175955) (lf 878294296783290396) (lf 97867675353126) (lf 3691175955)) (node (lf 9076653869361651925142) (lf 963849493148254224) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139091) (lf 1008908577555300404) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250171) (lf 13289119814) (lf 16846250171) (lf 16846250171))) (node (node (lf 778267) (lf 963864889196724268) (lf 115461338054716) (lf 778267)) (node (lf 106115557073053) (lf 119857237147676) (lf 106115557073053) (lf 106115557073053)) (node (lf 1990887) (lf 864793391358541882) (lf 1990887) (lf 1990887)) (node (lf 3227913) (lf 108858027212870) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597579) (lf 3342667) (lf 1098993765584617480) (lf 1597579)) (node (lf 57728185999369) (lf 123158725419104) (lf 9002956967253887303740) (lf 57728185999369)) (node (lf 120410416439435) (lf 927833890537193512) (lf 120410416439435) (lf 120410416439435)) (node (lf 9224444023324234301610) (lf 14362312790) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 774698310208405636) (lf 3506553) (lf 15570108452) (lf 774698310208405636)) (node (lf 1466419) (lf 6862963493724590800912) (lf 1466419) (lf 1466419)) (node (lf 64327403610181) (lf 8265105209906579554348) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528306159669) (lf 76972190007308) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 12349341846) (lf 981874339434151964) (lf 9002857875967457067046) (lf 12349341846)) (node (lf 12416639145) (lf 774704901304713244) (lf 12416639145) (lf 12416639145)) (node (lf 53332555816989) (lf 13422788660) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056891) (lf 16376127604) (lf 1056891) (lf 1056891))) (node (node (lf 2214830097) (lf 13422198819) (lf 120959567364166) (lf 2214830097)) (node (lf 11806208975238779568160) (lf 6862963506918730334248) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693637) (lf 1080966173204283450) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 1062964968028889170) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3211609) (lf 97865930522636) (lf 2617319431)) (node (lf 96218878664843) (lf 16107044931) (lf 990899676335767620) (lf 96218878664843)) (node (lf 8781650092016033906830) (lf 95669054717996) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130307833233580) (lf 8265105228598277226574) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 13892706443) (lf 3539327) (lf 103359999082532) (lf 13892706443)) (node (lf 1089973376418857106) (lf 79173159125008) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 65426915254355) (lf 8264961095818015064110) (lf 65426915254355) (lf 65426915254355)) (node (lf 2023543) (lf 111063492804644) (lf 2023543) (lf 2023543))) (node (node (lf 14698111115) (lf 878304193193394216) (lf 11409227818) (lf 14698111115)) (node (lf 138001260109995) (lf 10469408796) (lf 138001260109995) (lf 138001260109995)) (node (lf 123160135155868) (lf 1080981565829988404) (lf 123160135155868) (lf 123160135155868)) (node (lf 2056383) (lf 1044940129259290680) (lf 2056383) (lf 2056383))) (node (node (lf 1335331) (lf 837769597188259894) (lf 16375513176) (lf 1335331)) (node (lf 1614019) (lf 864783491727261736) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 131954281152576) (lf 7986798663) (lf 7986798663)) (node (lf 3424553) (lf 294920) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1188972292932182020) (lf 3473761) (lf 846753701665669132) (lf 1188972292932182020)) (node (lf 59926403964965) (lf 1008926174237950042) (lf 8707908153360427843666) (lf 59926403964965)) (node (lf 131956429357200) (lf 7084387488397454164012) (lf 131956429357200) (lf 131956429357200)) (node (lf 16040714415) (lf 6375637000) (lf 16040714415) (lf 16040714415))) (node (node (lf 1237139) (lf 9663963152) (lf 990902974870536228) (lf 1237139)) (node (lf 1499191) (lf 13422952464) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 1008901982096457774) (lf 53332287348821) (lf 53332287348821)) (node (lf 66527500640313) (lf 882810541734133802) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 121508719730843) (lf 92367298560035) (lf 127555295051826) (lf 121508719730843)) (node (lf 33539064438813) (lf 105563585773596) (lf 33539064438813) (lf 33539064438813)) (node (lf 17248821469) (lf 116560447045686) (lf 17248821469) (lf 17248821469)) (node (lf 8657838145) (lf 891820491177246788) (lf 8657838145) (lf 8657838145))) (node (node (lf 56628003282983) (lf 864793393975787578) (lf 9002893911361545863218) (lf 56628003282983)) (node (lf 1026937276495052932) (lf 7084387486198430908456) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282160193960349040680) (lf 1638520) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3424567) (lf 1062940778772611080) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 1098976173398310920) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 927847087293972544) (lf 9003002001051137835064) (lf 8486322021408760414342)) (node (lf 128106595147973) (lf 1008916278968844328) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742763) (lf 13825409102) (lf 7315742763) (lf 7315742763))) (node (node (lf 24740957921293) (lf 3482023) (lf 846770192460890148) (lf 24740957921293)) (node (lf 11142112669538808283150) (lf 6715371526736136437776) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8929188018558074372242) (lf 113261241024556) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896979) (lf 127550328922120) (lf 7986896979) (lf 7986896979))) (node (node (lf 5838921751) (lf 107212853116956) (lf 11140792358) (lf 5838921751)) (node (lf 35737953558581) (lf 6346436651858344083484) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003542139035) (lf 12885426228) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727732084797) (lf 14094426194) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1319067) (lf 94568939716652) (lf 129754989428796) (lf 1319067)) (node (lf 864795044787617948) (lf 10469998620) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1925315) (lf 113262180548666) (lf 1925315) (lf 1925315)) (node (lf 3195149) (lf 1062958370959122502) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3490127) (lf 1098999263142838280) (lf 1089541)) (node (lf 12349415590) (lf 13825761358) (lf 1098981670956761148) (lf 12349415590)) (node (lf 1053955576127045770) (lf 954855488301465640) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727060930605) (lf 14630748250) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1171471) (lf 3309947) (lf 846774590507466788) (lf 1171471)) (node (lf 63225878454323) (lf 7600833256674315042832) (lf 63225878454323) (lf 63225878454323)) (node (lf 121510330785989) (lf 981879285088993324) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528306044981) (lf 91265840758820) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 3959660571) (lf 89620667629596) (lf 8707773021182350671910) (lf 3959660571)) (node (lf 33539064487979) (lf 94568469331996) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057749) (lf 14630469684) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007727) (lf 882810542271004722) (lf 1007727) (lf 1007727))) (node (node (lf 6509830161) (lf 426019) (lf 13556711498) (lf 6509830161)) (node (lf 11806492703664705568800) (lf 7822194198753371848744) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6778560549) (lf 954873085050912832) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 127550328922200) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3342681) (lf 108861046964236) (lf 13355835527)) (node (lf 129204227498123) (lf 1335420) (lf 8560280149878373056580) (lf 129204227498123)) (node (lf 16175079631) (lf 864785690750517292) (lf 16175079631) (lf 16175079631)) (node (lf 7584211047) (lf 8855419056655101018196) (lf 7584211047) (lf 7584211047))) (node (node (lf 7600842263877932630150) (lf 734172510832263184) (lf 1098981670956531748) (lf 7600842263877932630150)) (node (lf 64325255864371) (lf 7896026197850478526480) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426915254295) (lf 105564793733166) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880279) (lf 12818513956) (lf 16577880279) (lf 16577880279))) (node (node (lf 51129237069837) (lf 11275624488) (lf 134151828045866) (lf 51129237069837)) (node (lf 9224227824150620029098) (lf 1080949679992504348) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778331) (lf 131949717749812) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 882810542942093372) (lf 1958079) (lf 1958079))) (node (node (lf 417827) (lf 12215148598) (lf 129757942218856) (lf 417827)) (node (lf 1613893) (lf 963862685005807656) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 8265096213702441074752) (lf 15638257863) (lf 15638257863)) (node (lf 3326251) (lf 107756703219720) (lf 3326251) (lf 3326251)))) (node (node (node (lf 5033271307) (lf 3162467) (lf 990868890010189836) (lf 5033271307)) (node (lf 33538124849165) (lf 1080987068958376032) (lf 1062970465587003480) (lf 33538124849165)) (node (lf 50033618214931) (lf 8264979109117012951084) (lf 50033618214931) (lf 50033618214931)) (node (lf 13577380161132323242088) (lf 105015306240008) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013723795) (lf 954852740864573456) (lf 120952453791780) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 116557896908816) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691900407449987498068) (lf 837769590141796404) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 113643749955258445145505848) (lf 105014769680426) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 103914654638221) (lf 94568939159596) (lf 107764488110136) (lf 103914654638221)) (node (lf 35738221977629) (lf 864776898415689756) (lf 35738221977629) (lf 35738221977629)) (node (lf 876645) (lf 12214796342) (lf 876645) (lf 876645)) (node (lf 141303352131776) (lf 945863680263340100) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 56628540203047) (lf 927843788759089210) (lf 8560280139982768406578) (lf 56628540203047)) (node (lf 12027736550504854511682) (lf 8043618178033072422952) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132506789404873) (lf 1008922878186094676) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440955) (lf 12348489736) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 103359999082504) (lf 1335429)) (node (lf 22542605918217) (lf 105564055994432) (lf 882808886963765308) (lf 22542605918217)) (node (lf 1663051) (lf 113260972589096) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 123159530176596) (lf 16846266603) (lf 16846266603))) (node (node (lf 95117487743115) (lf 3277173) (lf 12348489764) (lf 95117487743115)) (node (lf 131403384971431) (lf 92368640737296) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133264076883) (lf 123156845821996) (lf 51133264076883) (lf 51133264076883)) (node (lf 16443662547) (lf 765688908842614796) (lf 16443662547) (lf 16443662547))) (node (node (lf 1761431) (lf 864780749122306076) (lf 134151559610406) (lf 1761431)) (node (lf 66524816023607) (lf 7084306414808068325404) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675210) (lf 981890277923356724) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329235005) (lf 778328) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269911) (lf 94566322036780) (lf 115461874925636) (lf 1269911)) (node (lf 516155) (lf 8265096193911231774748) (lf 516155) (lf 516155)) (node (lf 1597603) (lf 131953878499386) (lf 1597603) (lf 1597603)) (node (lf 3375377) (lf 990902975072010314) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483134469) (lf 3227987) (lf 747674506507878412) (lf 2483134469)) (node (lf 15570763945) (lf 14228676692) (lf 9003056046445689634876) (lf 15570763945)) (node (lf 12322848423038629232654) (lf 8855446054063609479208) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 13429788191944845590572) (lf 16107110512) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5301723147) (lf 3441021) (lf 1098976173398310948) (lf 5301723147)) (node (lf 63225878437907) (lf 774698308798349328) (lf 63225878437907) (lf 63225878437907)) (node (lf 16443416787) (lf 837765192095268910) (lf 16443416787) (lf 16443416787)) (node (lf 112434528969722038816768052) (lf 105015306240036) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 6107389979) (lf 774711505823563816) (lf 8707854085975643488294) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 783712100559470620) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839492374438441861204) (lf 1015860) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 115457138689183988937637950) (lf 105015306551346) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12953329821) (lf 113262784528436) (lf 14093582418) (lf 12953329821)) (node (lf 9445602264933595545760) (lf 774711502937882664) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16443613413) (lf 1080973874617516096) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 1062970465587028060) (lf 3195173) (lf 3195173)))) (node (node (node (lf 891803995751956615) (lf 3178845) (lf 120955675049996) (lf 891803995751956615)) (node (lf 6862972516324592599178) (lf 1080977173353726030) (lf 9003074065242245660740) (lf 6862972516324592599178)) (node (lf 15101141137) (lf 963864884029063212) (lf 15101141137) (lf 15101141137)) (node (lf 7449731119) (lf 1080980467123880020) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035172900632860393480) (lf 774708755769425936) (lf 990899676335603748) (lf 10035172900632860393480)) (node (lf 33538930286629) (lf 8855274904083629555728) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804116164807) (lf 116559910174766) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 127550328922148) (lf 16577650871) (lf 16577650871))) (node (node (lf 10478164998020239958042) (lf 963877533915988008) (lf 101167015591986) (lf 10478164998020239958042)) (node (lf 1548349) (lf 7084387479601361141788) (lf 1548349) (lf 1548349)) (node (lf 1827035) (lf 105565330604086) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 105015977639996) (lf 8658067569) (lf 8658067569))) (node (node (lf 29140078370853) (lf 1008906383028650038) (lf 9002839868166017318962) (lf 29140078370853)) (node (lf 11953940565910645915652) (lf 7084369471799921393704) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 1080969472007602240) (lf 16577781959) (lf 16577781959)) (node (lf 3440943) (lf 120952453365768) (lf 3440943) (lf 3440943)))) (node (node (node (lf 10403029131) (lf 3211625) (lf 765703198936973348) (lf 10403029131)) (node (lf 11068316684945203691532) (lf 131954482544752) (lf 1099008059235991640) (lf 11068316684945203691532)) (node (lf 102158438020455122562727954) (lf 105564659515436) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1657395039200706664) (lf 107758515421192) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 14161436819) (lf 1008895936393117712) (lf 1044956066809085988) (lf 14161436819)) (node (lf 101717107957911) (lf 9664659472) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 954863182198259764) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 12819251250) (lf 8389615707) (lf 8389615707))) (node (node (lf 14832345229) (lf 837764099630121004) (lf 12348751928) (lf 14832345229)) (node (lf 68723839311901) (lf 963880281889751068) (lf 68723839311901) (lf 68723839311901)) (node (lf 942187) (lf 963870383869182006) (lf 942187) (lf 942187)) (node (lf 3260675) (lf 1044942872669577284) (lf 3260675) (lf 3260675))) (node (node (lf 96218610196615) (lf 981886984287633466) (lf 7748479288848530505784) (lf 96218610196615)) (node (lf 98531217821735768159698950) (lf 105564391079976) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132506789388457) (lf 1008923977697722454) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375425) (lf 14093533192) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3195211) (lf 107758045659144) (lf 1335431)) (node (lf 57727112241161) (lf 116561655914580) (lf 891816086218522684) (lf 57727112241161)) (node (lf 12175256455500754599946) (lf 123156577386536) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943787) (lf 119861129461846) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293082253) (lf 3408249) (lf 13556596772) (lf 95118293082253)) (node (lf 1071961176664260774) (lf 756683910288834576) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045651) (lf 7896161321232462676012) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315731) (lf 882782499154460684) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429642887) (lf 10469531676) (lf 8560118003799113007142) (lf 14429642887)) (node (lf 66524279119913) (lf 7895963154052764991516) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956382669815962) (lf 116561655005236) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 15570821224) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237135) (lf 107214597963828) (lf 129755526299716) (lf 1237135)) (node (lf 1564859) (lf 85770229448732) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 963872582892437562) (lf 7852597349) (lf 7852597349)) (node (lf 3522833) (lf 115455096979538) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221601413) (lf 3424597) (lf 76971719819276) (lf 13221601413)) (node (lf 58827831894059) (lf 15033720928) (lf 945863679793578052) (lf 58827831894059)) (node (lf 16040714443) (lf 1080956277868068904) (lf 16040714443) (lf 16040714443)) (node (lf 131957302051044) (lf 8265096221399022469198) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 9731956871) (lf 3359103) (lf 1044936275599491108) (lf 9731956871)) (node (lf 133602945163411) (lf 864770297587728400) (lf 133602945163411) (lf 133602945163411)) (node (lf 16443416773) (lf 963865983540690990) (lf 16443416773) (lf 16443416773)) (node (lf 16443654356) (lf 107764957872164) (lf 16443654356) (lf 16443654356))) (node (node (lf 14698127515) (lf 107213658423336) (lf 103365502009386) (lf 14698127515)) (node (lf 103916399583387) (lf 819740897712701468) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733455517) (lf 1008922871206674484) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105567) (lf 1098983324385181746) (lf 2105567) (lf 2105567))) (node (node (lf 1843361) (lf 123158389325876) (lf 134154512400466) (lf 1843361)) (node (lf 565315) (lf 900815594260381736) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 116561118134336) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 9395339272) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1188959098322862084) (lf 3318163) (lf 6936777489418304241676) (lf 1188959098322862084)) (node (lf 8633913991695749628042) (lf 116561319755860) (lf 990907372917162066) (lf 8633913991695749628042)) (node (lf 123159128375440) (lf 100067101294636) (lf 123159128375440) (lf 123159128375440)) (node (lf 16175194287) (lf 1080981566635507798) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715085) (lf 878301992559493136) (lf 990900775847247908) (lf 10805715085)) (node (lf 11363464596172608782372) (lf 105562780467216) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 999917328870719638) (lf 131953073193006) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 70926621122649) (lf 12819152934) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 10537361549) (lf 1080956280485314600) (lf 111062620389426) (lf 10537361549)) (node (lf 68723839311931) (lf 8855274910680699322396) (lf 68723839311931) (lf 68723839311931)) (node (lf 12987084341976450695256) (lf 954873084379824182) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8658034785) (lf 1044940129527726140) (lf 8658034785) (lf 8658034785))) (node (node (lf 88255274414891845003001860) (lf 100066497855542) (lf 8560136024794692288562) (lf 88255274414891845003001860)) (node (lf 1026937276696404162) (lf 7896026211044618059816) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1908841) (lf 14362935382) (lf 1908841) (lf 1908841)) (node (lf 3309875) (lf 11140382728) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13624270987) (lf 3178861) (lf 882796790993436708) (lf 13624270987)) (node (lf 130303739125901) (lf 6198808649475800924176) (lf 130303739125901) (lf 130303739125901)) (node (lf 118211795902611) (lf 864785694508711980) (lf 118211795902611) (lf 118211795902611)) (node (lf 141303419347177) (lf 111057050353672) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1745053) (lf 107212048367632) (lf 1099005860212703268) (lf 1745053)) (node (lf 100617327796375) (lf 8265096187314162008080) (lf 100617327796375) (lf 100617327796375)) (node (lf 104575551798932480008470554) (lf 12482723892) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114248065300118170422165562) (lf 12819333180) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 270363) (lf 11544059948) (lf 134152767569976) (lf 270363)) (node (lf 68723570745373) (lf 109961632776220) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990885) (lf 105565599039546) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 909835982755938374) (lf 3326211) (lf 3326211))) (node (node (lf 127004935774343) (lf 102265521111098) (lf 9002857885863061717048) (lf 127004935774343)) (node (lf 118210990497927) (lf 8265006128515753967656) (lf 118210990497927) (lf 118210990497927)) (node (lf 1080992019110461608) (lf 123158725066848) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3506497) (lf 15838576648) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 990889780730806280) (lf 155653)) (node (lf 6715398561535624495238) (lf 12886237248) (lf 9002956965054864048184) (lf 6715398561535624495238)) (node (lf 8486466154191170060422) (lf 954873083440300072) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 119860592590926) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 3408241) (lf 1062940778772611108) (lf 1155085)) (node (lf 1062952877763674252) (lf 702640715028725776) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 133605361344659) (lf 1008916279237279788) (lf 133605361344659) (lf 133605361344659)) (node (lf 8255348851) (lf 120959097602056) (lf 8255348851) (lf 8255348851))) (node (node (lf 5838659603) (lf 774708756574732316) (lf 101166210285606) (lf 5838659603)) (node (lf 9076653869361651826838) (lf 1008885489422041104) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439131) (lf 1080966172666970164) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846119099) (lf 13288333382) (lf 16846119099) (lf 16846119099))) (node (node (lf 188431) (lf 981879287706239020) (lf 12617187388) (lf 188431)) (node (lf 864795044787617948) (lf 123155772080156) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1892547) (lf 13423296570) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 990900776048754758) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3359055) (lf 120952453791752) (lf 1335443)) (node (lf 10920940896786378440740) (lf 13423108216) (lf 990895278289256508) (lf 10920940896786378440740)) (node (lf 129206509461643) (lf 7896161319033439420456) (lf 129206509461643) (lf 129206509461643)) (node (lf 1941613) (lf 123159932829786) (lf 1941613) (lf 1941613))) (node (node (lf 774704907479523466) (lf 3539321) (lf 15838576676) (lf 774704907479523466)) (node (lf 32439284441139) (lf 7084324422609508073488) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045637) (lf 963864886311043116) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867109) (lf 990868890211549196) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1269787) (lf 1008895937198424092) (lf 882796792335859750) (lf 1269787)) (node (lf 12953526441) (lf 6862963500321660567580) (lf 12953526441) (lf 12953526441)) (node (lf 68725718605909) (lf 13825065012) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056879) (lf 16375513183) (lf 1056879) (lf 1056879))) (node (node (lf 4362346525) (lf 13423108148) (lf 127556637229126) (lf 4362346525)) (node (lf 11806492703664705601592) (lf 7084324435803647606824) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315693605) (lf 1080966173472718906) (lf 7315693605) (lf 7315693605)) (node (lf 3522845) (lf 1098993770618060882) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764803079) (lf 3227993) (lf 101164465455116) (lf 4764803079)) (node (lf 129204361732267) (lf 16107724912) (lf 1044942872669519940) (lf 129204361732267)) (node (lf 15101190345) (lf 8264925065921484406828) (lf 15101190345) (lf 15101190345)) (node (lf 131957302001836) (lf 1008919574282502222) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 11745222791) (lf 102265520676922) (lf 990895278289027108) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 6863008529720864587792) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106587159) (lf 8855256906177794457646) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147479) (lf 111057050353700) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698373275) (lf 864783498371137576) (lf 120957688315946) (lf 14698373275)) (node (lf 138001260109979) (lf 954848888547082268) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510666338460) (lf 117656066375732) (lf 121510666338460) (lf 121510666338460)) (node (lf 2023663) (lf 1044936275599810616) (lf 2023663) (lf 2023663))) (node (node (lf 303139) (lf 878304194132918326) (lf 127558113624156) (lf 303139)) (node (lf 1630403) (lf 109962437492776) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 12885884992) (lf 6912794663) (lf 6912794663)) (node (lf 3162411) (lf 97859890610184) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1006739467) (lf 3490145) (lf 8117414146134136815628) (lf 1006739467)) (node (lf 33538124898317) (lf 1080983770423492698) (lf 9003056058540317540434) (lf 33538124898317)) (node (lf 1728595) (lf 102266124582956) (lf 1728595) (lf 1728595)) (node (lf 8855513644349823500462) (lf 105014769303560) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1269907) (lf 10939924496) (lf 1044950569250865188) (lf 1269907)) (node (lf 31339772796967) (lf 1008916277358231568) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882133) (lf 1008901982364893230) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955258445950943320) (lf 882798991828877354) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10805813389) (lf 92369916493864) (lf 129754318340146) (lf 10805813389)) (node (lf 68723570860077) (lf 7822284264148849655836) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101304993) (lf 117659958689846) (lf 15101304993) (lf 15101304993)) (node (lf 17248952545) (lf 891820484734795844) (lf 17248952545) (lf 17248952545))) (node (node (lf 30239321546759) (lf 109964250529850) (lf 8117459203021131530290) (lf 30239321546759)) (node (lf 1630279) (lf 900822191330246696) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004648) (lf 1638524) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3506487) (lf 1098969576328445960) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 1044936275599491080) (lf 1106053)) (node (lf 8486322024707295297670) (lf 963875884313002048) (lf 8707908139066776682552) (lf 8486322024707295297670)) (node (lf 15638012103) (lf 1080973873006903336) (lf 15638012103) (lf 15638012103)) (node (lf 8255266891) (lf 13825441870) (lf 8255266891) (lf 8255266891))) (node (node (lf 9887652990688889487364) (lf 3506545) (lf 882798990016725028) (lf 9887652990688889487364)) (node (lf 11142328850567594852366) (lf 6862945479326081286160) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929206032956583854226) (lf 116559775957036) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7718199347) (lf 129755190755336) (lf 7718199347) (lf 7718199347))) (node (node (lf 1237139) (lf 819744752848519196) (lf 120957419880486) (lf 1237139)) (node (lf 31339772813353) (lf 756690502795198492) (lf 31339772813353) (lf 31339772813353)) (node (lf 120410684874907) (lf 927847081589604404) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732019293) (lf 14093639762) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1319063) (lf 107213927415852) (lf 134153036005436) (lf 1319063)) (node (lf 103916332482716) (lf 7822347314543632957468) (lf 103916332482716) (lf 103916332482716)) (node (lf 1925283) (lf 116560715481146) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 1098987173548294214) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3539279) (lf 1062977062656868360) (lf 872488965)) (node (lf 15570641062) (lf 13825065027) (lf 8560280145480326545468) (lf 15570641062)) (node (lf 1053962173196812426) (lf 8265105207707556298792) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13429788193594314408036) (lf 131956428636256) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1140973575) (lf 3375485) (lf 882803388063301668) (lf 1140973575)) (node (lf 32439284424723) (lf 7822194185559232315408) (lf 32439284424723) (lf 32439284424723)) (node (lf 14832804051) (lf 1008900882584829996) (lf 14832804051) (lf 14832804051)) (node (lf 66528305913909) (lf 105014769303588) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 6107144219) (lf 107212853674012) (lf 9002956955159259398182) (lf 6107144219)) (node (lf 67623924883483) (lf 8043555121041219354652) (lf 67623924883483) (lf 67623924883483)) (node (lf 53332555767837) (lf 15033172020) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007711) (lf 882803389875388466) (lf 1007711) (lf 1007711))) (node (node (lf 6510092321) (lf 1335348) (lf 127556905664586) (lf 6510092321)) (node (lf 106115557171361) (lf 7895981175048344272936) (lf 106115557171361) (lf 106115557171361)) (node (lf 15906709733) (lf 963880284305670208) (lf 15906709733) (lf 15906709733)) (node (lf 3490079) (lf 129749620613208) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 111060070252556) (lf 11208417415)) (node (lf 102816082649227) (lf 1597564) (lf 9003002007648207601732) (lf 102816082649227)) (node (lf 15101190289) (lf 109962705928236) (lf 15101190289) (lf 15101190289)) (node (lf 7584211023) (lf 1008922872817385556) (lf 7584211023) (lf 7584211023))) (node (node (lf 1187857) (lf 878287698908119056) (lf 909834881834975268) (lf 1187857)) (node (lf 33538661834789) (lf 8855256889685120040976) (lf 33538661834789) (lf 33538661834789)) (node (lf 47834326425623) (lf 13423198254) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880247) (lf 6376063012) (lf 16577880247) (lf 16577880247))) (node (node (lf 51131384569869) (lf 13087604776) (lf 9002839863767970807850) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 85770228891676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778327) (lf 102266795671606) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 882808887433527356) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1368227) (lf 13087719478) (lf 134155988795496) (lf 1368227)) (node (lf 1459221260487139394) (lf 1008898681950601256) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15638257831) (lf 954868682172563520) (lf 15638257831) (lf 15638257831)) (node (lf 3391789) (lf 111055640756232) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2885902347) (lf 3309923) (lf 1044912086343942156) (lf 2885902347)) (node (lf 59927477723173) (lf 123156242038880) (lf 1098999263142838360) (lf 59927477723173)) (node (lf 102158438020456222141603906) (lf 837764096744439852) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1657386792662171752) (lf 105015708942344) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161207443) (lf 963859940119330832) (lf 127550328864804) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 119856431841296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549291054346977364) (lf 864791188308672564) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2056315) (lf 1062954526829281322) (lf 2056315) (lf 2056315))) (node (node (lf 121506840682637) (lf 819749701120606252) (lf 108863999754296) (lf 121506840682637)) (node (lf 68723839311925) (lf 864776898684125212) (lf 68723839311925) (lf 68723839311925)) (node (lf 942181) (lf 12214829110) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 107758515585092) (lf 3162371) (lf 3162371))) (node (node (lf 88859811084653856798556166) (lf 927848738104918074) (lf 9003001997752602951730) (lf 88859811084653856798556166)) (node (lf 12027664488512300269574) (lf 8264979106917989695528) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132506789404841) (lf 116561655300180) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473723) (lf 12616957960) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 990895278289027080) (lf 1597573)) (node (lf 57727112241189) (lf 105564056027200) (lf 8117450201319434911804) (lf 57727112241189)) (node (lf 58829979639883) (lf 116559507521576) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726091) (lf 131955623329876) (lf 15906726091) (lf 15906726091))) (node (node (lf 95118293049483) (lf 3309941) (lf 12616957988) (lf 95118293049483)) (node (lf 131403384971407) (lf 7895963147455695224848) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972369477) (lf 131952938975276) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662515) (lf 12818939916) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159251) (lf 109962102800412) (lf 6936777503711955402790) (lf 12282159251)) (node (lf 66524279136297) (lf 900812294920142876) (lf 66524279136297) (lf 66524279136297)) (node (lf 8191345281055680184474) (lf 1008911876090232884) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68726792364093) (lf 14765514844) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269903) (lf 107213927448620) (lf 13154058308) (lf 1269903)) (node (lf 516151) (lf 8855392004271011168284) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 12483231802) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408145) (lf 1044946171204460618) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630618117) (lf 3277139) (lf 9395535884) (lf 4630618117)) (node (lf 1400875) (lf 14362894422) (lf 9003074060844199149628) (lf 1400875)) (node (lf 12322920488879339945998) (lf 1008898683561574440) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13429788193594314358828) (lf 16107143280) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5301723143) (lf 3473789) (lf 846777889042399268) (lf 5301723143)) (node (lf 92487031319405306755432466) (lf 774698309066784784) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134705007206597) (lf 864786790262145070) (lf 134705007206597) (lf 134705007206597)) (node (lf 112434676543674628493180980) (lf 105015708942372) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10537361555) (lf 92362466721827) (lf 8707908129171172032550) (lf 10537361555)) (node (lf 103916399648939) (lf 95667980976156) (lf 103916399648939) (lf 103916399648939)) (node (lf 105181121531399715726983196) (lf 954876376337989684) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2105595) (lf 1044940128856637490) (lf 2105595) (lf 2105595))) (node (node (lf 15100813469) (lf 116561319460916) (lf 120960372670546) (lf 15100813469)) (node (lf 1153027620231151776) (lf 774711503206318120) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15906676933) (lf 109964048662592) (lf 15906676933) (lf 15906676933)) (node (lf 3227941) (lf 1062977062656868447) (lf 3227941) (lf 3227941)))) (node (node (node (lf 22541129293831) (lf 3244381) (lf 127552744914956) (lf 22541129293831)) (node (lf 8633913991695816810658) (lf 113262784872526) (lf 990900775847395398) (lf 8633913991695816810658)) (node (lf 16174882961) (lf 1008900880973856812) (lf 16174882961) (lf 16174882961)) (node (lf 16175194347) (lf 116556555026516) (lf 16175194347) (lf 16175194347))) (node (node (lf 1224996691971784716) (lf 89619861766160) (lf 1044942872669356068) (lf 1224996691971784716)) (node (lf 64325524332597) (lf 837748703581650960) (lf 64325524332597) (lf 64325524332597)) (node (lf 118211661586583) (lf 117659421818926) (lf 118211661586583) (lf 118211661586583)) (node (lf 1112522164304265398) (lf 129755190755364) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 85837127663781805736280076) (lf 981877088682983464) (lf 103366038880306) (lf 85837127663781805736280076)) (node (lf 35738222026805) (lf 900822190524940316) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827031) (lf 7822284278442500816950) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 103360469073980) (lf 8658067553) (lf 8658067553))) (node (node (lf 88253503491431971867082756) (lf 1008913531129298998) (lf 7453331380370105925682) (lf 88253503491431971867082756)) (node (lf 11953940565910645915652) (lf 900819992306958376) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 105561438748736) (lf 16577781927) (lf 16577781927)) (node (lf 3457327) (lf 127550328438792) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11476770955) (lf 3260777) (lf 11140382756) (lf 11476770955)) (node (lf 11068532865973856059404) (lf 131954482577520) (lf 9003056064037875679324) (lf 11068532865973856059404)) (node (lf 102158438020456222074355730) (lf 7822284272944942678060) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 132507192107241) (lf 108864469516296) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1286291) (lf 1008913528579162128) (lf 1062970465587003428) (lf 1286291)) (node (lf 135802102669491) (lf 9664692240) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398278219) (lf 963870381587218484) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 11946156082) (lf 8389615675) (lf 8389615675))) (node (node (lf 14832607389) (lf 837764093187670060) (lf 120958627840056) (lf 14832607389)) (node (lf 33538661785629) (lf 981894680399265820) (lf 33538661785629) (lf 33538661785629)) (node (lf 106994141370981130044981282) (lf 1080963974181027894) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 1062957277017636932) (lf 3285391) (lf 3285391))) (node (node (lf 127005338443943) (lf 981891933633462330) (lf 846777890921480248) (lf 127005338443943)) (node (lf 118211393167559) (lf 7600923341861002149928) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108474212521) (lf 117661166927958) (lf 128108474212521) (lf 128108474212521)) (node (lf 3408193) (lf 720904) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3244363) (lf 990899676335603720) (lf 1597575)) (node (lf 31338833158153) (lf 117661167280214) (lf 9002920938456868274236) (lf 31338833158153)) (node (lf 12175328513094792527882) (lf 131952670539816) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250187) (lf 123159664394326) (lf 16846250187) (lf 16846250187))) (node (node (lf 95118293049477) (lf 3424633) (lf 14093533220) (lf 95118293049477)) (node (lf 1071961176664260750) (lf 756683910557270032) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158341) (lf 8265096202707324796972) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315699) (lf 891789698409218060) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429905047) (lf 13087506460) (lf 9002839861568947552294) (lf 14429905047)) (node (lf 66524816023593) (lf 8264898035527627112476) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810525) (lf 117661166649396) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 15570108511) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1564823) (lf 102265520603188) (lf 134153572876356) (lf 1564823)) (node (lf 1564855) (lf 6420241649148895789096) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 963872583160873018) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 990907373118521426) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1613957) (lf 3490133) (lf 6272640659568023879692) (lf 1613957)) (node (lf 90068884478223274941366282) (lf 15033983072) (lf 8117513256112264724548) (lf 90068884478223274941366282)) (node (lf 13893197967) (lf 92367299215400) (lf 13893197967) (lf 13893197967)) (node (lf 1080994218402152620) (lf 954876378753957966) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11745239183) (lf 3383707) (lf 1098979471933243428) (lf 11745239183)) (node (lf 837769598262853778) (lf 109960826880016) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098999269653364932) (lf 1008901980485484590) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 134706416615636) (lf 107758515421220) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12550627475) (lf 819747502097350696) (lf 107763548586026) (lf 12550627475)) (node (lf 138001394393259) (lf 837755296490618908) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709890928797) (lf 1080980466318344244) (lf 123709890928797) (lf 123709890928797)) (node (lf 2105535) (lf 882806688410271800) (lf 2105535) (lf 2105535))) (node (node (lf 12953329809) (lf 131954482479156) (lf 14764703832) (lf 12953329809)) (node (lf 581699) (lf 95668786282536) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 117660629778496) (lf 7449944167) (lf 7449944167)) (node (lf 3162407) (lf 882782497342062600) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740061023700435124228) (lf 3375457) (lf 828739303156154380) (lf 9740061023700435124228)) (node (lf 1417261) (lf 116561319788628) (lf 1062964968028831826) (lf 1417261)) (node (lf 131955221397648) (lf 7822239236948668891180) (lf 131955221397648) (lf 131955221397648)) (node (lf 16040943823) (lf 131949717815408) (lf 16040943823) (lf 16040943823))) (node (node (lf 87970662170764) (lf 837759150552727568) (lf 1044943972181000228) (lf 87970662170764)) (node (lf 11363716799950966136882) (lf 7822284257551779889168) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1108007568553951382) (lf 11677925422) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528306077785) (lf 12819185706) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12684861595) (lf 1080971124227833896) (lf 115460666966066) (lf 12684861595)) (node (lf 33539064504365) (lf 837755300651417628) (lf 33539064504365) (lf 33539064504365)) (node (lf 106390194929471084095537184) (lf 963880283634581558) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034753) (lf 1044938474623066172) (lf 8658034753) (lf 8658034753))) (node (node (lf 88255274414894044026257412) (lf 107214598504502) (lf 9002857882564526833714) (lf 88255274414894044026257412)) (node (lf 954873085387358340) (lf 8264961092519480180776) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66528037642343) (lf 14631370842) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375413) (lf 828753594659684360) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11476885643) (lf 3244397) (lf 891803990382395428) (lf 11476885643)) (node (lf 130304812884109) (lf 702640710196887568) (lf 130304812884109) (lf 130304812884109)) (node (lf 133605361361107) (lf 864785694777147436) (lf 133605361361107) (lf 133605361361107)) (node (lf 16175177961) (lf 115461539381256) (lf 16175177961) (lf 16175177961))) (node (node (lf 1745029) (lf 89619862355984) (lf 1099008059235991588) (lf 1745029)) (node (lf 135801968418983) (lf 954842293893496848) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961242) (lf 927843783054671924) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 12617244732) (lf 16846315739) (lf 16846315739))) (node (node (lf 778273) (lf 11543273516) (lf 107764756545596) (lf 778273)) (node (lf 106115557187757) (lf 113260167282716) (lf 106115557187757) (lf 106115557187757)) (node (lf 1876163) (lf 8265006138411358617658) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 945864786217418822) (lf 3350935) (lf 3350935))) (node (node (lf 100617059360903) (lf 107214866939962) (lf 7748515317645549535288) (lf 100617059360903)) (node (lf 118211393151111) (lf 864783495485456424) (lf 118211393151111) (lf 118211393151111)) (node (lf 8855486620552901755048) (lf 123158725099616) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522881) (lf 16375513096) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90119) (lf 3260741) (lf 1044932977064558600) (lf 90119)) (node (lf 8486322024707362447522) (lf 12885450816) (lf 1062950674377670712) (lf 8486322024707362447522)) (node (lf 8486466157489704943750) (lf 963880282695057448) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449976939) (lf 123159127523406) (lf 7449976939) (lf 7449976939))) (node (node (lf 15944059559947) (lf 3441009) (lf 1098969576328445988) (lf 15944059559947)) (node (lf 129754989961356) (lf 6346436645261274316816) (lf 129754989961356) (lf 129754989961356)) (node (lf 8929206034056162730178) (lf 109962706485292) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7852679251) (lf 120952655151112) (lf 7852679251) (lf 7852679251))) (node (node (lf 3691175943) (lf 878296495806578716) (lf 103365233573926) (lf 3691175943)) (node (lf 9076653868811560468630) (lf 1080943083460100112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139083) (lf 102262903357492) (lf 138003542139083) (lf 138003542139083)) (node (lf 1130536563082215610) (lf 13557555274) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 778255) (lf 1008900885470511148) (lf 120958896275516) (lf 778255)) (node (lf 105565801365676) (lf 131951865233436) (lf 105565801365676) (lf 105565801365676)) (node (lf 1892515) (lf 109963646009402) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 1044943978019749958) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3408207) (lf 129749620555784) (lf 1597587)) (node (lf 10920940896786378440712) (lf 13423108220) (lf 1044938474623008828) (lf 10920940896786378440712)) (node (lf 1053962173398212802) (lf 8265096200508301541416) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727060930667) (lf 131956025983066) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 774704907278172292) (lf 3187075) (lf 16375513124) (lf 774704907278172292)) (node (lf 30240126951443) (lf 900814493138124816) (lf 30240126951443) (lf 30240126951443)) (node (lf 12544308438262711230546) (lf 963864886579478572) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 68727597867093) (lf 1044912086343999500) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1946378259) (lf 1008913529384468508) (lf 8707745999584586399782) (lf 1946378259)) (node (lf 105565532897448) (lf 7084324429206577840156) (lf 105565532897448) (lf 105565532897448)) (node (lf 51133398294557) (lf 14227767348) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056863) (lf 860290894866645042) (lf 1056863) (lf 1056863))) (node (node (lf 6509830173) (lf 13422321716) (lf 129755660517446) (lf 6509830173)) (node (lf 96718788228421268288241696) (lf 900814494748737576) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564549) (lf 102262903865402) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 120952655151192) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3277145) (lf 103363488743436) (lf 4765048839)) (node (lf 102815948431499) (lf 983075) (lf 1062957271447437380) (lf 102815948431499)) (node (lf 16174932169) (lf 819749693805723692) (lf 16174932169) (lf 16174932169)) (node (lf 1957999) (lf 113258020143182) (lf 1957999) (lf 1957999))) (node (node (lf 13892706439) (lf 1597475) (lf 1044938474622779428) (lf 13892706439)) (node (lf 33538930286643) (lf 100065222246416) (lf 33538930286643) (lf 33538930286643)) (node (lf 65426915254343) (lf 102266258800686) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121147447) (lf 115461539381284) (lf 8121147447) (lf 8121147447))) (node (node (lf 8043618171440365453450) (lf 109962438402088) (lf 127554758180906) (lf 8043618171440365453450)) (node (lf 138001260044443) (lf 963856087936040988) (lf 138001260044443) (lf 138001260044443)) (node (lf 123160135106716) (lf 1008926169741606964) (lf 123160135106716) (lf 123160135106716)) (node (lf 2023615) (lf 1062950674377728056) (lf 2023615) (lf 2023615))) (node (node (lf 319523) (lf 864791194952532022) (lf 129757136912476) (lf 319523)) (node (lf 1663171) (lf 11274715176) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 12885917760) (lf 16040927463) (lf 16040927463)) (node (lf 3244331) (lf 101158828146696) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1812045835) (lf 3514795) (lf 8707709956493916209164) (lf 1812045835)) (node (lf 59927477723179) (lf 119859854639194) (lf 9003074072938827055186) (lf 59927477723179)) (node (lf 50033618231379) (lf 7822257251347178405932) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974385) (lf 1564680) (lf 1974385) (lf 1974385))) (node (node (lf 1466515) (lf 13087408144) (lf 1062964968028782628) (lf 1466515)) (node (lf 65424633159703) (lf 109960827437072) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769431) (lf 1080959576134516782) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950943288) (lf 891806191083634730) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12684894365) (lf 92367298781224) (lf 134152364916786) (lf 12684894365)) (node (lf 68723570860061) (lf 8265006121918684200988) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564941984) (lf 123157516910646) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248952513) (lf 909834883244310596) (lf 17248952513) (lf 17248952513))) (node (node (lf 56628540153895) (lf 12483584058) (lf 8560181060790966075442) (lf 56628540153895)) (node (lf 56630687948871) (lf 102265856147496) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196226605860044840) (lf 113263120416846) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3359035) (lf 11408850952) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 1098979471933243400) (lf 1138821)) (node (lf 1384489) (lf 981890282822516800) (lf 9003074058645175894072) (lf 1384489)) (node (lf 15638012101) (lf 109962438049832) (lf 15638012101) (lf 15638012101)) (node (lf 7181262891) (lf 117661971955796) (lf 7181262891) (lf 7181262891))) (node (node (lf 9887652997285959254020) (lf 3539313) (lf 990885382684229668) (lf 9887652997285959254020)) (node (lf 11142328850567594819598) (lf 7084306408210998558736) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8929206034056095482002) (lf 117659287601196) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 129749620613128) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237127) (lf 878301993364799516) (lf 127554489745446) (lf 1237127)) (node (lf 66524279136309) (lf 6715371533333206204444) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003407855771) (lf 954868679756480564) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329366109) (lf 720959) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319055) (lf 94566321848355) (lf 108864805060676) (lf 1319055)) (node (lf 105565801250972) (lf 927827293198991388) (lf 105565801250972) (lf 105565801250972)) (node (lf 1990851) (lf 117660227125306) (lf 1990851) (lf 1990851)) (node (lf 3293453) (lf 945866978798223434) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483101701) (lf 3162451) (lf 1099005860212703240) (lf 2483101701)) (node (lf 127555698237606) (lf 13826023502) (lf 8707854098070271393852) (lf 127555698237606)) (node (lf 8634058124478159274122) (lf 963862687287787560) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429734148749317144620) (lf 15033368672) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 3154255887) (lf 3391869) (lf 990889780730806308) (lf 3154255887)) (node (lf 63225878470707) (lf 7895981161854204739600) (lf 63225878470707) (lf 63225878470707)) (node (lf 134704470319301) (lf 1008900882853265452) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329169461) (lf 1564708) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3959644179) (lf 89620667662364) (lf 990883183661350950) (lf 3959644179)) (node (lf 94905178124558541550665770) (lf 8264916049926136627228) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057693) (lf 16107044916) (lf 68725987057693) (lf 68725987057693)) (node (lf 974959) (lf 891817741525762098) (lf 974959) (lf 974959))) (node (node (lf 1319069) (lf 548916) (lf 129755928952906) (lf 1319069)) (node (lf 141300197728441) (lf 8264916056523206393896) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443580645) (lf 981894682815184960) (lf 16443580645) (lf 16443580645)) (node (lf 3522847) (lf 134153237332056) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355901063) (lf 3391835) (lf 115458116829196) (lf 13355901063)) (node (lf 129204361715851) (lf 963883583041880142) (lf 8707908145663846449220) (lf 129204361715851)) (node (lf 16174932113) (lf 11543150636) (lf 16174932113) (lf 16174932113)) (node (lf 7584210991) (lf 1008922873085821012) (lf 7584210991) (lf 7584210991))) (node (node (lf 9346855575561) (lf 756694357259911184) (lf 945863679390810148) (lf 9346855575561)) (node (lf 64325524299827) (lf 7822257235954015617040) (lf 64325524299827) (lf 64325524299827)) (node (lf 103367511432038939215151174) (lf 954873083842953262) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 120952655151140) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478020867438799962124) (lf 927848736896958504) (lf 8707709972986590625834) (lf 10478020867438799962124)) (node (lf 9224227824150619963546) (lf 900819991501651996) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778319) (lf 8855274924974350483510) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 891817742196850748) (lf 2105473) (lf 2105473))) (node (node (lf 1400995) (lf 954863187500105782) (lf 134156257230956) (lf 1400995)) (node (lf 1459212463387459588) (lf 1080956277062271016) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040911047) (lf 954868682440998976) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 115454224138248) (lf 3359023) (lf 3359023)))) (node (node (node (lf 5033517067) (lf 3342691) (lf 1062926485121859596) (lf 5033517067)) (node (lf 59926403915789) (lf 123158389522528) (lf 1062977062656868440) (lf 59926403915789)) (node (lf 102157552558725185994768402) (lf 837764097012875308) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1657395039200723052) (lf 105015977410568) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 12013756563) (lf 981874338628845584) (lf 129749620555812) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 123154966773776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1549304248486510676) (lf 109963377033268) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 8389615731) (lf 1062942977796333610) (lf 8389615731) (lf 8389615731))) (node (node (lf 121508719763613) (lf 878301994438541356) (lf 111063023042616) (lf 121508719763613)) (node (lf 35738221912093) (lf 13423050780) (lf 35738221912093) (lf 35738221912093)) (node (lf 876647) (lf 954863184614424630) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 990899676537126980) (lf 3187075) (lf 3187075))) (node (node (lf 88859811120682653817520134) (lf 963872585778118714) (lf 9003056040948131495986) (lf 88859811120682653817520134)) (node (lf 12027736546106338197510) (lf 837761897721184296) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108608430249) (lf 116561655332948) (lf 128108608430249) (lf 128108608430249)) (node (lf 3506491) (lf 13153894408) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 1044938474622779400) (lf 1138823)) (node (lf 31338833174537) (lf 1638563) (lf 8560172059089269456956) (lf 31338833174537)) (node (lf 50033081278475) (lf 117659019165736) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726059) (lf 14228062292) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321394720901) (lf 3252619) (lf 13153894436) (lf 86321394720901)) (node (lf 131403384938639) (lf 8264898028930557345808) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610195) (lf 11543707692) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880275) (lf 9396019212) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642899) (lf 10469269532) (lf 9002812839971183280166) (lf 14429642899)) (node (lf 35737953542185) (lf 92369446043676) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956933029675162) (lf 105561438289972) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 14764728412) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1564827) (lf 11678277678) (lf 120959433146436) (lf 1564827)) (node (lf 516143) (lf 954848890963263516) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 12483264570) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 1062960575552520266) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630814725) (lf 3293523) (lf 846753699786424332) (lf 4630814725)) (node (lf 32438747504683) (lf 14631067738) (lf 7453376426261984362564) (lf 32438747504683)) (node (lf 12322920488879339913230) (lf 1008898683830009896) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132507057873069) (lf 1015928) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5301985295) (lf 3506557) (lf 101160975794212) (lf 5301985295)) (node (lf 102816619585683) (lf 95667175669776) (lf 102816619585683) (lf 102816619585683)) (node (lf 14832804037) (lf 11677368366) (lf 14832804037) (lf 14832804037)) (node (lf 134706416615636) (lf 101161445556260) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10537361547) (lf 92369915904040) (lf 9003056034351061729318) (lf 10537361547)) (node (lf 103916399648923) (lf 783712105122873372) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709890978005) (lf 963886874261880884) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105591) (lf 1062954527366152242) (lf 2105591) (lf 2105591))) (node (node (lf 1319057) (lf 117660831105076) (lf 127557442535506) (lf 1319057)) (node (lf 1153027620231119008) (lf 783718697629237288) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443547845) (lf 109964048695360) (lf 16443547845) (lf 16443547845)) (node (lf 3260709) (lf 1099005865245966440) (lf 3260709) (lf 3260709)))) (node (node (node (lf 22541129293829) (lf 3277149) (lf 129751768203276) (lf 22541129293829)) (node (lf 8633859947400709554314) (lf 113260637421646) (lf 9003002008747719229510) (lf 8633859947400709554314)) (node (lf 16175079569) (lf 94566321913900) (lf 16175079569) (lf 16175079569)) (node (lf 16175194343) (lf 8265123247394833252438) (lf 16175194343) (lf 16175194343))) (node (node (lf 1224996691971784712) (lf 107212047810576) (lf 1062957271447273508) (lf 1224996691971784712)) (node (lf 64325255864357) (lf 837748703850086416) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 119858445107246) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393833) (lf 129749620613156) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10478164998020038606860) (lf 1008898686447255592) (lf 107764085456946) (lf 10478164998020038606860)) (node (lf 35738222026797) (lf 102265050841116) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827023) (lf 864791192066850870) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 990896933999181884) (lf 8658067521) (lf 8658067521))) (node (node (lf 88255274414894044227608610) (lf 1080963977066709046) (lf 846774592386596914) (lf 88255274414894044227608610)) (node (lf 125908377215173) (lf 100066832859176) (lf 125908377215173) (lf 125908377215173)) (node (lf 15503777959) (lf 13826064462) (lf 15503777959) (lf 15503777959)) (node (lf 3506479) (lf 129749620129800) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13624254603) (lf 3309929) (lf 828753594659684388) (lf 13624254603)) (node (lf 103915460059277) (lf 10939760760) (lf 9003074085033454960744) (lf 103915460059277)) (node (lf 120410953392339) (lf 8265006130714777223212) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194349) (lf 108858027065352) (lf 16175194349) (lf 16175194349))) (node (node (lf 1745043) (lf 1080953530431176720) (lf 1098999263142838308) (lf 1745043)) (node (lf 101717107859607) (lf 7896161305839299887120) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626206978123) (lf 864793387331960884) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255332411) (lf 12819300408) (lf 8255332411) (lf 8255332411))) (node (node (lf 121508719730829) (lf 878304193461829676) (lf 127555697705016) (lf 121508719730829)) (node (lf 68723570810925) (lf 1008916278163537948) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892581) (lf 1080963974449463350) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 1062957271447494724) (lf 3293443) (lf 3293443))) (node (node (lf 100616656707719) (lf 1008908582051905594) (lf 8117414170323392626744) (lf 100616656707719)) (node (lf 113812943986823) (lf 7822284270745919422504) (lf 113812943986823) (lf 113812943986823)) (node (lf 132506789159081) (lf 1008926176720978010) (lf 132506789159081) (lf 132506789159081)) (node (lf 3440961) (lf 14764703752) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204363) (lf 3260747) (lf 1098986069003108360) (lf 1204363)) (node (lf 57728185999397) (lf 117661167542358) (lf 945859281747066940) (lf 57728185999397)) (node (lf 12175328519691862294538) (lf 11275272232) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250155) (lf 131955757547606) (lf 16846250155) (lf 16846250155))) (node (node (lf 6346382602072256233604) (lf 3449251) (lf 720932) (lf 6346382602072256233604)) (node (lf 1071961176664227982) (lf 774698304234946576) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133264076869) (lf 954857687056285740) (lf 51133264076869) (lf 51133264076869)) (node (lf 16309182643) (lf 909804096918732812) (lf 16309182643) (lf 16309182643))) (node (node (lf 1515671) (lf 927831143905607708) (lf 7231970444888118886438) (lf 1515671)) (node (lf 106115288719529) (lf 756690507358601244) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332555817045) (lf 123158724870196) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852565098911132447113276) (lf 15839256684) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1564815) (lf 107214866432052) (lf 111063962566726) (lf 1564815)) (node (lf 1564847) (lf 774711498374479912) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 981886981401952314) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 1044950575089516626) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3424599) (lf 93467883945996) (lf 1105927)) (node (lf 90068884532266470469812234) (lf 16107044899) (lf 8707809066472044118084) (lf 90068884532266470469812234)) (node (lf 16040714439) (lf 783720896652492844) (lf 16040714439) (lf 16040714439)) (node (lf 1080994218402152620) (lf 954876379022393422) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 13892722831) (lf 3473791) (lf 882808885621522468) (lf 13892722831)) (node (lf 1089973376620322978) (lf 9664102416) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1761367) (lf 95665833541678) (lf 1761367) (lf 1761367)) (node (lf 134706416615636) (lf 108864469516324) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 14698111123) (lf 878301994170105896) (lf 108863060230186) (lf 14698111123)) (node (lf 138001394393243) (lf 864776894657495068) (lf 138001394393243) (lf 138001394393243)) (node (lf 123160135155924) (lf 116556554731572) (lf 123160135155924) (lf 123160135155924)) (node (lf 2056439) (lf 105015709204536) (lf 2056439) (lf 2056439))) (node (node (lf 15100813457) (lf 10939760692) (lf 15570108504) (lf 15100813457)) (node (lf 614467) (lf 819747494782468136) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 119859653066816) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 91262015537160) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188972292462395396) (lf 3408225) (lf 9002839847275296391180) (lf 1188972292462395396)) (node (lf 33538124898341) (lf 117660831383638) (lf 1098993765584666706) (lf 33538124898341)) (node (lf 131956429406352) (lf 8264961094718503436332) (lf 131956429406352) (lf 131956429406352)) (node (lf 16040943791) (lf 76972189384712) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570256915) (lf 878304191582781456) (lf 1062958370958917668) (lf 5570256915)) (node (lf 11363716799950764785700) (lf 8265006115321614434320) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1108007568553853078) (lf 11677958190) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528306077753) (lf 11409285162) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14832345243) (lf 92369916461096) (lf 11946098738) (lf 14832345243)) (node (lf 33539064504349) (lf 837755300919853084) (lf 33539064504349) (lf 33539064504349)) (node (lf 12987084341976450695200) (lf 109963377573942) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969249) (lf 1062952873400983612) (lf 8657969249) (lf 8657969249))) (node (node (lf 1368103) (lf 100066497888310) (lf 882803389405626418) (lf 1368103)) (node (lf 1026930679425286276) (lf 819747499211669544) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642341) (lf 15034024032) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424565) (lf 846767993437601800) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13624369291) (lf 3342701) (lf 945847186716147748) (lf 13624369291)) (node (lf 103365704237196) (lf 7084252365015470014480) (lf 103365704237196) (lf 103365704237196)) (node (lf 120410819158163) (lf 13423181868) (lf 120410819158163) (lf 120410819158163)) (node (lf 17248952557) (lf 115455096930312) (lf 17248952557) (lf 17248952557))) (node (node (lf 116558702723204) (lf 107212048400400) (lf 6936741474914936373286) (lf 116558702723204)) (node (lf 7010591510958326464662) (lf 954842294161932304) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 954865381221548084) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 13154902084) (lf 16846315707) (lf 16846315707))) (node (node (lf 221207) (lf 13087637548) (lf 108864268189756) (lf 221207)) (node (lf 106115557187741) (lf 116558702215196) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876131) (lf 8855301948771138011194) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 945864779774967878) (lf 3178761) (lf 3178761))) (node (node (lf 127005875364007) (lf 102265521143866) (lf 882806687940509752) (lf 127005875364007)) (node (lf 8486466157489772093634) (lf 864783495753891880) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1049465172316979368) (lf 13422788728) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3547567) (lf 828760191729549320) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p38380 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f0e44f87c28fc7227c3f153d78cb61a0a44ac6b307a6202444a53d583660ed29e9c1b907694f4602493c704114f3e2da83e2a79b06ec09153cb80a210429e4c0510bae101a9e3c0c5018200a21e9c3bb07a54f162a487630ab942a60a090a889170f2424553c3873e02f496153af82264eba9e0c12b02a54efe2d685fea77b069c43481530f4b1ffc3d245618a921582616c4e909ca30b29ddc5cd0bfd4ee632b86550b294ede1ce811105fd4ed6430889d913e22729d9c549034e14b42ae53b18b9a17ea245c69f09154ebe2aa86cf07f2137a245c0f309154eb61e386210b294eae2c2801d04150d361cd834ca75306ec2b353a78c1601a42ba823d10de1f2e3f887caa74b03a424653a38baa17443a653a184820d2a9cfc27120694e761e480e909154e6e1e4848aa73316fc02285e5272f017c9cac8770f0b216c3c2539382220c129c8c1cd0b9a081a958c0af072a193c3af931d0ce21f3e95887cea71f02bc147434f87360d3a9c6c13902f14e2e310808104b14e263a886a90e350a7e1cf829ea70f0e640d983b0a70b40fc823826720ad4e0e14d93818cc2197c2ca44ef898213ba1e7c3bb079d4dfe0e48069047d4df6208843f080d4dee5718b6f011631fa3e2c2690f890ede3b483b6a6f31d4c38d5377822613729bac03507a94dce1cd86910d2a0d2a9b8c1c900de08fa1eac5a307a91f162d1860b077607240348035047e1f141ea480990b620229b7c18b0326048a9b6c5b30d714dae2c085830e0d4da62bc857b0e0d4a662eb9298a6cf13a42ae536587321da40e083b2a6c71da40e083b4a6c3193c1cb80af05194d7e45788b111094d76327862b0cdd4d6e3ab83a6a6b315243af855ea6af06f41da528381360254941804900514d561dd85a307a14bbe2d0802f25dd4d4e2d087110c654d462d2860b039201a4971823d269f4ab43d8534d80de08f29a5cc930c5638c29a4d3490b5216949295349a1ae168486c5347a12e084c884534581e6123a176c39505d94d0e3c08802a6270e44989534180620f4299fc3c500960324203533d85e24a6215dc029022a0aec181533b80ee10a299cc7f3266f22f43e741518a92157c0a8933590be4cce458879ea66306e4997c11302454cb63af85490c9a10dc995c67101534ac441240a5814a003c0544209839a0822994c07708554a660e69298a64f1874215842700421bf42ca532587320eda991c5af0bf54c860c080d489ff04b427f531f8c9e19c298ec64f03c20a3a98dc077085911f637e847d0a2d4c662d686150c7d4c5e2a481ad2626157c98ac7fb10cb219c4325313835a0eaa988c039256e00a2987c11103720c84091530d8df204cc198530b87361c0c32a874ca613154429e8566a60f154c1cd87050e994c1601e83dea6071a7c07982c0a60302f497fc1bd01b94b962ba92e50c654bf62cf81daa5f7171402383f0a5f306dc09152f784264bd60ec92f380ba4bc63d9878191521e02977c1c505b209b40ee52ed90fa1ed2975c22103b14ba63878632a5cf1dbc40052e590f6229c43552e3838a00cc13781dca5c3182431752df838a0b6412f81dca5bb027c0ad816503414b6e19d81a0a5b30f4431992d5900a21f644b887c8f8b4b543e247758eea224c35a52d78da60474181481990324b564538800a5a7199c22e52d19032229c3d852cf8cf619d43a652cd8d3a1c1416152cb8da6047426e52c9834e06242ae87a7117a21723d4c189109e22c43d452c780760f7a962c18f031a0a7c3a28304a587196c14f52bb80ea027a31ac3c7257518c62e6822905ee0134105456b8c6a15ac31852c182424afe08f81a0a57b182431952bb8c42020421552b98e060d2a95bc0e501c6068295ac39f05394a462ab866308854a0e0ad8165012a068407181cd014200a40ad816525051f060e892908efb1df43e0481590b62052952d2a50f894ace399867111764ac645e8882901b229c40c476f8ede2032957c80d114e21c2410c3c310414ab645387c4a557044c0d051518c1618248a848358eea20d2439c5bf07dd1dc63b88872a54716c4951480f8ee2203a954c81d112e20ca953c63310324a96453887aa5470f0c20783de904316dc25d83e285330e7c14c47798ef220823dec8a70f791f1e44b87c6a54317042f2529f90c61e5e44587968c8b045c08d80288c8319142bc8640822b046408a8028a53b043c0868028876b0e641da529b815e035a94cc05104154a5e1bf81b307690ea61c883a89aaf039c16046c18e7a1ce4121829c8d771b042bd86ba97a72f4c18c830b062e2f7a5e9cbd31aae0c345fe4bd3861e0c6c5e95295a07e09bc8a45293a06a4294134908895f709bc82c4af795fa2bec2738af6a523039c34a82c0a51f06340c98178a3bb06bc8e9c111024542e609b813b085942ce0c7819502f142ae90582d9217107660e281d8a0d307342c182b904190b1e16390ab23a5416e82d903705a241a2855d0ab21960b248ee50a98e7a1cd4123834e858f42a416a82c705a642ca945d28b05aa0b4c853528d8e7a1cd409c834ca1570b2c16b90aaa51342541689154a3a74a24854d1d3059e0b6485451d3a17a0b348e9528ba1260b648bd5289a16a474416891faa50f1cf439d928580924a0e02681a0a50300ec1f1527f807203fa93ec27104ce40fa93dc26704da422293cc1ad074d) (ReplayFast.packedGroup 6 0xc0aa0dc64d2835513e057944aa89b00e4050544b875250ac06a54478c9e511aa24c2412569511ea17888f0cdd51161929324a887051428c47a58f4a22e2a20c1550f420352a1fd3f10abd4c869908154a87b1734104543b8b6a0f6aa1cc757075150de09d8518a86b193421a54338bae1012a18d2ed0c6550960d39424a81b1bd4460864f046e220c99b87e7281a0a32392c1450e0a1462339c74509bd19b633987250cd950be0d2942d8ec20ea2a15c7990ff550a605e92b4a84f1d8c1d45425a7ce4cd40aa542390ca1f5aa10c0bd2805507e3b183a9283b4c542af541b816210d2a0cc8890ce1223e3fe888ea82f06fc2b35415a2e6128c8b55413a80e1582a08c1b50acd503e05e80dca81b0604199540b8c9a19c2a04c55f280f21944465405904a1e4aa01c65b2569500633192b4a7ff194c14753fd8b620f6a9fdc0d727f31e6c33847a18f2e1e829fbc835100d4fd637984fca7e74d7c38e53f18e3a4fbe449885ea7db4f9c9f5d29f01ad4f8610d90a2876f0e641db47af8f961eba9eec86b10b94f460d99324a74f1ddc3d653a18b5a17ea9cfc0d50cde1e6e3cd888e912b169c44a53938b5a4ec29c7c3f509bd4e0e05880d6a6cf425c2d390a6a6bb41548e58269228d4d6e444866ea6a3196c14d534d81e61a7c1615341801a006407f53278e36168438e5317873e4f72941c03925054b7601c92dca5fb07249d342bb873a0aea97bc5b30c754b262a492c8a5b30eec96c429d839a0a72974c1cd27c14b7e1ce9392a58b0e7c9c14151834e054294dc02f25ed49e60e693d091871d6c9b348c18ea64d7245fc5a125d122f61c89316917709b49cf48b1872e4e3a457c39f274122ae1c8935a87ab0eec1ea48a984de4d42453c3bb2681227e307934c89ff152c27f489783224b12439c3bd10e5222e2d492de90cf071497e485b878e4c9a0eac1c503a90eae1c883aa851b0e5c146423f839208fa11ec1c9047910861df842090a306a494d455f8a92157a1f5c3bd07d50fc61de83f085df0e5417741ef838e07ba0f6c1c703d90a3e1cb828e85170e5c145441d877e1072175c39505d50ba61ca82e8865f0e4c19741db838a076a0ebc1c503ad07760e281dc856b072c15a47ff872249e21d3c391074d0e961c883a487470e441d143d187760f421e6c3bb079911c61e0847087db0ef41f643ef877a0fba1f9c3bd07e511b61e0846c88eb0f0423a446f878211ba27dc54b09f510d62a784348f571ffc3d547fd8ffe1ff23ecc7ff0fb11e6e3ff879a8313219c0c4483d90ce20f23d1c8670f4520ae433882a8fe3219c428479990ce1e62005c7f100151eee3f887ba8f231fc43c847878fe21e1a3bbc85b0eed212642d88488f1f216c3c7483790b620da444c88b111120a644588288fab222c3ea483b913e20ea3efc89f0fbd20fe44f883e912722c4457484f9162213a3f4c8b10fd11f3645887cc90d722f4435477b917a1dea426c8bd1099209645e88248fcf22f43f347e1917a1f82440c8811125215e4408856908f22044234855912e215240ec89710391e3644b878c908722a44214575914e15d23b6c8a70ed920be453882e8e6722fc399486f91861cca436c8c10e6521ae45d87328df722ac37d457590d615d23d7c86f0ae91eb6436857483131eb40c447ab8f5e06223d3c7ab03111dee3d3818880171dec00547778eee002a3b9c77300151db63b6800a8f3f069c2a4855f10be22c43cf93c0a7d300f425b83e286630e4c198433387260cca27ec54b09f9133e2a684ce89a3153426844338a9e10ca21bc54f086d106e1df841a883f0efc20f4419877e1062239c3c108e515762a4855c8ab715242ad53cf87864f3a9e2c1ad27890ede0e083b6a75315449d4528187864a029bbc55526ed4eb60e793aca74b0f249d2533d8bae4cf29f3c1ab26b14f263b19312a6e3183c9b8533b878e4cea9a2c69f26894c6e1e3931aa5c716949715309836a4c22966c1d125994c361c9930ca6530f1c99452fb877a4bea982c3c326094b1e1e192c688fb154c23e52c3873e4b0a95cc39b25710a6e1cf829a85430e7c15044438aae110a129c1cf04a5095e0e7825684ab073c12a43e187860f821efc3c307bd144e2a9851287bb0f0c1ee43e387860f8a1edc3c307b510be1e3842e88530f1c2144427878e109a6abc1d11aad0c061ce8300860b0e741824307873a0c1a243c3c9090d0d461cd835086970e6c1a5434987360d22105c1cd0415081e0e68206841b07341064259839e096215ec1d105790b060e882c0891f0f24247448987921222102c1cd040910161e2840489c3155427044df8aaa137a26ec55509b90bfe1ce82fe86070e7418146c181821b0294bc39b252d0b160e882c4857f074415f42c383a20b0a12dc1cf04b5101e1e2840688070f1420143ff878a0ffa200c3c5080110ae1e3842a885b0f1c216448d8792123226cc55509b1136e2aa84da87670e641d943b187320ec22b3c5510acd146e2a9851a8a2f154c28b45158aa6145228cc5530a3142e61e390b8a7570f149e4538b839e4e2a2c9c59327554b2e2aa92caa607074498152d7873a4b5a951c03b254518c60e68630904300f441053e58b5e1ae29f1c04904110a76102820b0ba20a729f0d2990416173420853df81d203fa9eec0e9256e4ddc99f53db8b5e17ec9ecc5830d71)) (q (ReplayFast.packedGroup 6 0x3cfe79f8f491f5e1b7c7d44f498dc61b847db4f3f9e7e3d0c36e8f48abd31604af3c017041957962d8840f2609578e00b80a0abc3535c0a955df8502029aaeec06b0f721e3c04755db8b7e0faa98dc50126355766037860f083d575e035808eabab05dc1c544b58b6e12d494055d38c2a18eaae8c7d910dd573e1cd839f2b7557361cd839f2915341e1ac8d06ab97530404755c980d2023aae3c6932b8b16bc35e55c382e649faae0c6930d7d56fe59f8b3d06b62d32adec6dd1a6156ee03a8252ab7316fcadbc04507e110162e58404ab6b1a340708470ab6703ec1c455b191021edaad7c19d0322048aad6c693274956ae327866eab530db445555a787261bd44354d799af234241ad8cf89af30d841b68d78ab4b1d84a25c1a92895568e5a08d2306ce33e2ad0d46903b1567e0e781cd05351a6634e8698ab3b1b1c152830f05d5566e37a871ca9fb00a49e394fc83eb4ad414f824503ea1652accc1bb0226159c39b84dea97b02dca5e4d8386f2360aacbc7370e8a1a0aa8bc5210de61d540d3949906f2545aacac1b90761564e017821d0b520b5cac8c05f2b1f4bc40ed558d808600c402f9343079d562e0a287050a2d54663aa9518ab1302e405d8028a85750ac1d5558782561bd419855858da20c1aac1c7550a42157aac0c383076953560d594d4aaff1b2408582eeaafb0a7ca368739252d55ee3f187eaaaf314bc6155577843a428aabac5ab07a555ce7f591770442424aab8c64509bd4c4603a81cf262155be03a80a6aadb1b1c1775567aaca559cab486e32ad7415413790a2aad341141379092aacf472c3719178a6974d2c7165277aace48343709276aacf1b74371920e965b2cb4655852316612cb6290852f1659502e2f0940aaacb427c8e0826f20a1558e3158720aac30474270555f8de650faaaed0a715f6473aaadc6c50dd103b607880ed0341556623b84d8aaaf003400b80a6aaab1bcc2929378aaa70e6c09c81a0aaa304e41a754c7a0d2531aaa7c2611d5d553684a904704c244eaaa5c40b0459543e085950eaa9354741635427846e0d5c37c8133284e0ccc3f487f4aa8f01d4aa2c61704ad4ce699c828caa8706b4a13554189761af2a9fc1a926c21d8499b87f3075553160459034a7e31be49f8460390d65312300c6010aee180a990c1a30f321e8c990553d8162068ca9dd4992a734a7c06a553782161b240c487e505d954d606281fd053d54ce07b80fd005154c623b84dcaa43548409f82bcaa5f010c0f755118cc65442a90d3032a420afaa96c7690acd54ae30f8258aa531bcc38e5503aa06054aa93c2d11ff95496717852f1711548e39f86cd0da64e7428b55218d3a145a9f7c52b27dd20a64148862aa3f0bfc36682c2a61b0a94986551d81ce0af2a8dc11d09bd4fbe9bc93ef27cd54662ae9517a7de1c6aa1fc755287d54569e3829eaa270f241e38514aa23032414f53f1846e4d849f88332aa1f1b24176550d82861462a85c12301fa4a729cfc753034618ac045939ea80b501406b4d9f8dea1bcc6cf5509863e4c94a83c7370e7253eaa82c7a502a9540e3d187eea7e31fa43e8535b8c561d549f393f110c61cac9ad52bb80724aeaa80c039013d53fe297879ea9fb090c95a538f82264e3aa7cc2a306051de60f8829b05321d14a7c4435886e10d42df8779083d53ee0f8829f29f3066c18254f788ee4b2aa7ac12f066152461be9490a8030324a0054f3811a53c63c8880aa9df08fc02187770f9153b63b88802a9d7077c2ed8230a9d300ec9e754e78e0609241a754bb873652ea262c7f1025a1bcc0c484c509f953969998154a9c704ec29c8178a9c34a7409154df8af2162435e544384ae094c3109442a9bb20fc43054db86424d92a6cc3a902aa535e3d187faa9ab02c406a5497a8d20f4aa48d49704820ed40c5818f2921534e3a09448a9a306c406e54cf8ece4d5aa66c09b28a55236095948ca99704d409b8028a993044c26f548d86ce5232a63c2fb0581209e4278826a98b220c33754c38bb61042a58c64f015e217443193370f2e22249b094b101a953063c8887ea97f1b2c3a654bd8ca610d2a5dc6ff069a1a6634c874ca97306cca5bc767076952d6329828ca96706cc9c654b184d219baa57c5e5295b1dc43d954ab8ff621942b054938272524a3bcc7790f5952a601a808ea94f187c12d54a58e060d3aa51c1af02455286057864f273d50e61b99438a93f1d9c9e9549d83465264a2ac36728a9526e05780d4a93314bc3aa855ea92f090439a8739069e0654a24549590c622243cb885d266e02bc327931f1162086c06b549384825246a24948f8e820d3aa46c6f50665522e30b8254a557155495554898eae521e1d4871d290b224c3fa548381f203d4014548183e20c140cd92c2a8ff08dc199547d813651d2a3dc82b10d951e63b494448f17023c2f287710f1551de0d6941ea8eb02f4a295413a82619baa39c47726ed4fc63af93f127cd51c601d83dca8df077c116546d85320a7c32f8258a8d707042b354698f76202aa33c0af046e03549b09465a66e1e4aa31c0b7086d1e6e3cd80d4a84b14bca1254618ece5112a2fc7050a3551160dc9444a8bb049c0a95425834e022c9f3942510c606043cb80d4a8b718e42ca54598132024c01454578a36146423b8546a8ab04ac29793bca8a706dc06e54518222) (q (ReplayFast.packedGroup 6 0x530495e42a99db657e41544f2f82e2029a795d34307a53c9e01883d326860172774c28704fe185c12d4ee3873a0e7c9c882291ded3b8633e85f89db320543d647af8c1e1ebc9b84ed1844600c43594ecb8f0e3cda43bcee910ed3afe956823e9d77160432142c587360e741cf82552bd2094a154c2c505523a46748859f0b3a3aea748cf710b563b42154c2c505523b6a744c5810c753a062c4863a9ce356ac3e788b09cd71854994432b8292151a154c2a91d320cac7358ebf1d7539ae7688ed91a621b74765432b85523a64af5832b1cd63e1c7c695eb1a621b747c04e6b873a0e7c1cc8e711cd63edc740820f040a0c9c01f8e892b263d0a740c03703b61ee440483d309463ea2735ce6b006e0e741cc8d31064e083c0ed87b90f0a3cdc74886dd1d0139ae79f8d3086570aa474c95eb1dc60cac7358ee1033a1d1c26f84111f5234742608ec71f3d3b86022803704425642735c0371d3257ac7c382211e4d39962c1820686571a847718e6b2bd60e6c1ce839f1e56083c7708205040e005c2c0825b082239941958cf89e5700dc793d39903b53b8eaf58f631ce33dc47388221005e3ace02295909d5b162435c4e99abd60e6c1cc8ead1d663d8c75d8f2b1eea0ef40e282cd1ef23d2c77086bb07120e1c73884b302e2097413c802f008a3da474c95ed1dc53ace7598eae9d8f1a4c07484b327353afe76595eb1d7e398402280311da216fc7dc86bb100212cc3b78ec709820fc2759c39b073200dc7be8e6b059a3b8475985b31e5e0e1c12e8f269e5f00dcaf58f4f1ea639bc79783d30922125435f86931ea13ace77080372bd63e347598e909dc30e741cf820f040e15dc2c18ee11f6e08847484ee187360e647708f5b2b661afa770c2211ccd39ae7568f3b1e6a3b841108e6a9dc33b8401b8f27a7320762770c39b07320974ae68ee104be0e1c79353998f7220247dcc3d309221aea7d7c39d1f4b0e641934f7d9d5a0b447794f759d760b447954ed5a92e076a761cec303b50aa61548ed49e6f011402f4ed59de63ab61cd839d073e3a3615f82bd0b0639e600c820c85530aa478d487380ea096a433c17705010ac6034808c85530ac44338e711d1a0aa44398e789ceb1dc42f14873806e39d410788730ede20041e84e759dda00dc73282631a9b3b0c0ec4873abd60e741cf8205040e00fc00b85811cea39e4215843110e50aa601b83bb1e6e072c20986091d5a3b541548d4d0f593cdeaf585bf1ce93ab63a1839b0e960e741cf825d1d5a1604311820d002e094a76ac03703ba3b0e3dc8d4d90120f42154c39b073a0aac1548d4c9d5b0e6c1cf825d04c6095476e48679cc20ac6af5839b073a0e7c433820f044208141038ebb1d7e3b5401f80170b0216ec018825b1d5a0ac4761842b086221cc799c76f1002229a158c60b0776072c1cd839d00de0f4440085750eda0acc1588d4c90cf219caf58f0290cf219c75d8f3180623aca774c0452c01219e022802f1dd23dd4afb839b0732219c0ec82cd04ba3d2c1c2826f02e23a62797c02f008a1aca778c0452bed3bb61cd839f1dd71884040825a9dd300dc759c0450f03229c359c80b0f0e017a162cedb2bd60e6c1ce839f0f0215dc2cb85790af616c42db85b5040e0834107803f002e006412d82c52c0a3bac1eb86b31f1a3edc79d8ed91f723bc41de85bf039600bc305826303b21ec43b7857507e21a3425f939b1f491ace1cd839d058a0e7c12d86b31e5e3acc79a8ee11e6e0ef42df81c5005e182c13181d90f621dbc2ba83f10d0e3cc2359c39b073a0b140ce874703961a2477484df27363bb479986b3092e3df2799c6dd07360e7c12d85bf273217947568f3310e13bb63448f871da23e7c01782d10982125c07081db2be211c2774cf811f520ef434481cb07360e7c12d85bf1f5e1dbc2ba8f3310e63bb4218860908563ba27d7c7b11d963e5e01782d110cd3cce2df83bd1f2d3bae76d95eb0f02165c2d885b70b6a0e7c1ce8577040e083c106839b0af2005c12d857b00320b14b02803f001a0f74aff8fa91f020e6c1cf825b1dd63b2c0178faf039216fc1de96071e660b4443387b11f2f1dbc2ba88730c1e182c218842b1f2d581e3448f32ac0b3a447468e751d1239847328e6b0c160ef42df81c504c61a2416885750f62075aaffd5eb2bfd580eafb81d8ac031e1402f55b18c1615d29ccc02f27311ace7c38ebf1e5e3e34017868905a21b7435995b110cd57fe3a3819d09be1cf40c88ddb1bc6139c25b85671bbd1e06aff87811db557fe76d95f9833a06441ce839f2bf24e42afec01107c557ee2c0842aabf308a40914781807a1e041f14d9b906a204a6b9c59f295e219a3c0c7472bd6067426f839b03220e741cc8123104212c4a8e8327041e57f43c08e892bf63a023c0c0450f023ea47d78f331d960b4401795f88f030e6c1ce8781005e3b4476c8ec71d661b742608d311b360a946b94781808a017c3c087b32bfe3edc7688f350b520b440ed55ff808a017c3bf876f0b7e57d41f884c11f4957f6afe8f80abf73a4473595fb1cc157f67c38ebf1e5e3e34afdc6dd05a234c2afcc8672bef4bc402f55f58b361b749cc55f38a9e02dc0c452d38862033496955ed80d20384af681d8abe320dc3dc55ef8eda1dfc02f4f31897e4e6c79855ed8eee1ee2af5c39d073e3d262eb80510419) (ReplayFast.packedGroup 6 0x1ba2b93c631034159460069650ae4b4f2c105570fae1e31841858c7aae4705c405257218f0a1f22b8fc3250c015c760069718ae370bdc10554ab835a52aab8cc07302c2029ab8bc0452df55c56400876f07e15c4e19d807d28d95c4619d8258ae1f0c3c18c8c588d67010c359570d833603729e2d3c5262a1ffaa55c76329561ffa02ed39500b95c2e0de9324ae13198c22f57078dbe49cab82cc5119421aa464f570382ee0292b80c0ed091d5bfeb2e8560ab0f07c4ac356fd8d8e1baab7dc03100ba4d0c45356f9a76a1582b7bc89d110d5bd605e8298ade72e945da835b17455bc664c8c6506b631cab77c6af0d5a32c2b76c18b032a0372b75c36118c95ba607582c0adcf2ffc1bd8b12a507005c12b4773839a4a0a0e5c1cb0ee51ebe1df87aea9fb567ca7e41f5a70207d2a9bc54d2a6d4bf613492fc8577163c15d52d98b464b62358c5a10d615b9601a83d091871d444614e999d223a62aafc5212abd39c63278e70a98f0134a6356e3aad6472aab1c7532ac5511e3b09446a81b0d94a06544f8352513aa7fc36129fd5b8625196cead77171cb5d56ad81de5ab2b51c1ab2d4559562d596548167148c0594f4f80663d3ab6fc03507a557ce1cb95f2a9270e04a49542586f65092a0fc1ab283d4c761cb931cadb316acb6c423d84d208f2b6ec76726495ace08c96b2ac670dbca1752eb805e4baaa97c21b2a5d561e08896329f7b00dc7de54e386ce561aa1cc1a5287106d60da94e2a933069ca4c56db83764cba44fc1c9113d1ffe3b187feaa8f09ecaa355ad896656b2b6cc03707a15b5e1c396d5871e5b4e09c8350ada31674453423d80d2182c11e56cf8b4e0f4ab66c50108595b2e95b80feaa371b4ca8d56c98b8e17243a656c78b624b1aac0c1b32b01230e27488c2ad8b1b1c17656c380ea01c495a56c18abe20a421b416d803e004406d816d01415afe09d8516ad7b013c20056bb8c2216b42ca56b98b9e100ab5bc74b0e8a155408d84df2d6b012c0d056b383ee0c12abbc2232aed10ce0588432ad6306c405d81a0ad5f4e8c942820aad5b06640cb96ab8d320b0ab4ac4e72d295aa61aa835916915a9e1aa8359168d5a9615282dcad4702bca9c93e6917b1d8c45e56a18c561d4c337569f81625a763268436aa5b0704a96569b80fe14242165655806e5952b4cc64d2c8d02ce09680b2ad2f06acac140b3834e0552046c0b101661e2404656958eb6556ab49c8690ffa4f22afed5fd09115a4613d80a2ad1f1304ada568d82e201d413b9500984b30942738c26ac571a5435c4f4389ea58ac7a1560b80020f4a40ad60b102a1ee2b45c0e701fd5a260b895009f2f08847cb56878b1215ec3214ed5806e3b52b42c07504ad5a0e0b8927ead031e1c40b561f8932587ab3fc2f1057d59f62da92c6ab6307242cc95b0acf705c41c7537585820d42358c70f0d613d2e1dd84a51e964b549ba56798d5a394ab3bc01f01fd4a6e021929a8563202c3c882b0856b038415a5675901a58220f6c5c10086086c0f652eb8b3e4baab39c59f03b159c630b8258acdf06b43b183ab262a4f12b36d4f107a159ae2978e2a8ee70efc7d480e10ee559a601e93ceaccf384470985211c313ea627a8fa8accb1a54b31c0e70585598617887c0abd316acaf44773906a1dcab2fc81d2c1159769da86eaacb715442a9853eabfb15ecafe47758eea201a75dc5771d7559666968b430a4634aab2bc5b527d159561e994692bd13d2e1348f4aaca715442a98542aca3005c04f40b58af20f8a059c0b3016a1db2ad0c0372b420f4ab27c0b72969593627693399086200a989c763262602dc3299338ac971d8432681a92c9350641d556478ebe4f9ca03d4070ce159163b083a4a83350643fc5643835a1d8c379852106da56a4b20d4850e3558fe0748488a68b0f249a2563d8c2a109ab1dc7550e4158e63828145069d58de13e80a4a90f1d5c37994869eeb18242d18f74a8670144a1948c38a9214ac35388c32c6b4ed4374563386460c12a76c3cd29da178ab18c6e304321792b17c2f120d20b02b16c5cd2c013d0e0358f42ac5715cc23956298cfa18ec2c08ee0906f172c20147db906e1f6ab13c33505e20af2b12cd9b08d9588e16c826b03b9588636e84eaac3f13d4708561d8c2e09e4321561b8c2e18fab0cc5830415585e30a842aac2b1c3c70c56138c4210b2b08d4ad03b14b4e304960901be4b4c31740df80d60232033c3c101be019c3b6560f8a7e151cb06c13b0a35582e2df804507dd582603586090839581e41b87c8ac0b182c134937eac030bc4105552f8b8254baaffc5bf0bc957e617882c0abef044c26d55618da65582af8c5790aee10e420195ed802e10aaaf4c03703b94a9e0358609254e10727dec033005e3ef2aeac24702820d22ac8c03901fe536600f80a6a92f4fdc1e9539982ea0e2295ec5012749079e13e839b073257520f2c1c703ca079c9d34fb9834a53627dbc2772b9d3ea6070868d08e522963fe88a49f3f1d741d54f8d8c4a0a027c3c77d10153e06305862e9efb005c0514f798022007c0504f7587a64b543174f7187360e641c3809b07113b862d68ee09ed3007c15e4f638552084c7334f5b87360e74a8e4f538086017a7a8c589057d3d3e13781d89e97182c45f4f4389ea107a79fd2ed0c5d3cee02e93950bc53cd62df85e29db7)))) (q (q (ReplayFast.packedGroup 6 0x127492e543184de50c2c0dc69f303561362d19348a2934524c265851a146451c13191caa4f74264131913ea29349ec8a4825f2149613e132927d2291613689d918b04c64252a0cc761283250ba8a7c5231c211fb63f687d52c9d419e833914f04c24322c25c761075561268ca909f1a9b16ac6a642eb8d8e0baac23c7610cdd61168b991bf0dbe470aa09c75f2825610e0d687630ac24c54aa15841911219aac1fc88f2859133e36284ceb07b0f141e184108e3b1bd4095871caf1f1bcc096852909f91c76bc7871cb07754c42a157b1827e5ec21acc35906b60dcc5ae435997360d646d358398fbe5a92bd9c4792f6558d63ad9634adf31aa4b4ac75b09ce5be4b4a58378582163c94e58058c3210ec21351d383760c8c8e947498e961d2430d825b300a01e40d056c5ad8a05fc19858358d4e13a42959518b06714e4a08583186c235eab94c8a52e512b860e7827e95772b841bc8aba83df011c0f7582f831a159ac16c35f06c22db2c15c539286d60a61bc8c48afaf5f5c6e35827914a556ac12c6110c75608e0d68560b043224c38b56ff8eb61b1427396feb03f0fd4a8d581d82224f32c0dc0f3091960661c48280b02f042c0c456c18eaa5b02542ca8506da0dcc53e4a85950a0dac561581587fa014ac09c2a529c55cce0d2973295971b14565573386d65ccac08c0e90979603e0098021014160361fb8052b0170d845aa55e3801a578a15ac68905695e4e3a087452f25602615297bcae5b1d2c3a48745060e0684b96976b8e961d24075976ab00f091c041580580fa5aa26becb671afa0d9c6e85775aeea2e2c1ad8b56aeeb5dd41ac8d96aa4b549471b58038f7a54babd8d7b10a35600634a82c0ae671d74b9957b18a3211fc2a3570d8176014a5b4c02f25e92d2e5a58b68a3bf492416891dead53186c12d5417a82e1162ab8c5cf07fd36860c6970c823302ec08c80529aff5f941164b699ba62da41b38d7e9a075ec4ab84b5f86aa0dac1b68b5e96b35aa46d08b5906f2340abffc1cf05055ff618c8d5e9b5b36b46da84e51b554df69be85cf08215fee1a6825aaff3139c6d65335834e4cd2b98d731167533d63628cf49a0b168cb7d43a7834a0dac1d394d7029d2d6e5998373197d2d2e5ad8b4b06b234125adc36b06aa2d6a59cc36b06da2ce2bf2c74b0e821d2439c97e4afef0d441c457f58c3210aabf9c0bf08b15fc6039807103415c4e3a5874905260a54b8952db8e961d24bec979925b55fbe006800f01955fb6077833705795fae0258402afd3186c12b57e780fa0682bf2d3a304195df60d3977ca593139c08592c8afc7056c05357e185860c1a5a2c6a90d4e2d12befc1cf03a2283cb9c89e2afbb04041834c498de614a40968c48a593148c09692c8afb706acb9857d98c360952a36c017018a51b2bebc5291b7d5f563158d32afa70e3c1a657d183c255fabe7c82b0ff55e9e088832325f150760dd84510cae196439c87452992159ca0e97a6874f06941b583a6af9b073411557cb83561582bb3c3192ecd5f262c185890cc931260a987a58f4a4e22592cb2516460d646244b2586d60d54592430186060c0408c8208af8b1d043a282b92f8a0c1abc8c5312f215f1e08792f8af8b064c1a857c38c365a12be0d34d25955efead386f506ce22b438d45c78b8e17eabded4e306ce04aca8152f3805e4bcc97557bb8c2218fabdcc0150046029a593c379164d5ede6418c8709ca3202bdac1f300a55ece2ca97b187920f1426c57af823a0c1c965950983a20f2434f8594912f0c7ca8481f1112d5eb64c5898d0b295eae18c8b9eaf53073c0e696f488f311e49bb57a78e8a0ffc201937700325adc256815f01fd5e96191820caf471a9c38d575582265d52bd0c0cb03415e6e354875b2f355e7e0d38a7e98571ab43548c2aaf3b14ac64c579b8ab6218442f889d11261ba43949388822f137c08b84d8af3301e412b57979bfe37bc3568d22af2b38dc3568d32af27146c0c984e0af231c6cbc7c7a502a55e363578d30af171aa43538bc8af131bd41975779913a224c3549778af0f1aa45e25785ad0a095c03c80dcaf070dcc59757818eb61582bbfc11d060d5df61bc9334a77b4ef42af577b8eb630e2bbcc7190e521ba2b1dc8932c75401e7ea82d1200d5dde0c58516aeeb14bc1b993c4822f045c246577383260c1aa0ec00d08051ffe3b1941d0ffd5dc6449889aaedf1d7c2b0576d8ebe156ab89d7130341563eac7805880bb011402e8f34aed703bc0d05769a55a4dfabb3c36b27895d960a2813d09195d8e01792eb008a4bcabb0c11d0609353601b8d4caebf06bc052575d834a5d6e1b988aa909f213c3fa575981da1232a82c12d2a0a54a2babc32104154b46b97851882b34b4420f415782ae05ec0ac44a788ca129abaac3e509bd4cd62979499266a0562a7fc75529fd5d4e25695c2aea34eac99f8298ae9f100c0628298ae9b00041e8574b809a082aba4c5372a595d1e03b80a2ae8b4d341835743826e05041c657419c2a18ac70c573f8c56371ab9ec62b1bc95cee71984e71c3d5ce60a28350ae6f014410447bfa686018a0f6c1ed00861efc3c28060ae370134b8d57358c563082b99c3a7114a1baab1ac6a92c6a1582b3cc6a92cf15cc636388c2ae270654b898298ae5f051409d838cae5b0cdc161572b854a5b12b94c7510d52) (q (ReplayFast.packedGroup 6 0xa6c11a97950a6e540c19998b5157e297467d550386661aa4c5a8af314ba3652199cb8b1c562bd46cb81a302561be4a818332af2b62bcbc697949bdb5e5cbc68d1b0d5237b252ec1a314b704aca81948c936b26d452e8a790d5a27024dad78d14b61aa44da5727ae4e4b0ac5bc0170182082c961578d8d4e5e32c5acb430d522e22c59c69b0d2e1d32c58c6cb0e9a1a6c27058af9c32349c3548e16b15b16d41ef58abac2e18d4bb8c0c125695d5e0608258adcb0314bab546b906e172cbf5805125854b4e2e6820a95f762a414d489faee24e22155c7670cce0aac9eb844b08ae227c2bc85b10b5e467485391cf006e51ac969853d0a6e124421391b11eea09740528afa913f1d9ca228767055611449eb9363076e196c2a88399315217fca96829b0b02160cb6492d30a6e0cf438342ab88a24d8c1db865b051215443b383990cfa112c22b98ab05364ad406096170556227c35c96378d221a3c3a6489f855647348d8914b260a4674b1b825d04fa227c82c87c910125b92b1bd0a7006e167c3338c7f07a2200c3218d190ee216040e997eb1e6a46a2155c7670aee165c2bd85b30c7216d4bf591cd2362452c853919d23520efc30781c9006e16fcb1b83d1252e200468c8d852cfe15d41559166b15719f422b844b26c662ac2bb85970b6616d48e690a7233a00dc30b82790ece199c63f83d110061dc4b1b92971a3209640e980171e6a100c8d45637ac6e4dec82c58abac3a4d8ac54c22927754b4e9b1876727ae114422b86bb25a641640bb98a79ef2570a969d3fd239e470c8ce80350b46376457183d1092a20044058805237620343c8887d02ea15145b7808b0a024b4c8d8546b8ece51aac13c1a90eba609c1d558a583460dec0458154a7ff02dc9ff58a38ca6078445858a18b5a17e2a15d4cf04ee5082337c64d0cdd0bb60d482eca4070d4c9b151ffa406482424e91fea63b06fc3b4932485db50ac06b42a7854e0bb23e7c75f2f95108e21184428dcb17843ac80af263e1f3c98e44858eb25f2c4308863113a2224372872f0ce1018e010842c80c3121428d400180c60004030589fa386472424f919caae30ffcab8989d8ba61d32c43d8870c01625e3b49580985730acc4b588d9af26232c4dd1c3059e457a1f0c5b507c1626607c80f5073e4f1c0d081372905625e6988c290d5e30f2c4ac1cd0541624e0d49846b1230c8c8ee588f83520ea2a3dc6f528f6518ac46cdb706aa3622c1ec653297a60f4147588b8a4a119c93055d18a9e0e5c32995d1051d6226a1580d4b10f08ac2e685f8b10b620c6268c7106da3222c41d8831a120dc4691588386d20ddc6db58818b12355ac3fc5832fd561f62bb85810c7960de0e8810d022260dac3dc1a306f6022ca8243dd807a0f72c3cc61d084d61de3a087350d055f06be092d6ae8b0474a8d92cb098a5d12c30c111060d6136b2794bd307b20ac3eb4d7d8b6a18ea5f1cb1317fe0d9c5f14b5996b235f26e9c75f0eaa374abb0cdfd1b620dcc5bb56e58b3a5b92a63c0eb298d509e0d69426ae6f16acc3056e18c4a6132a31c65328c558a601896e09e9f16947a744798d9611e29bec6d32ec113162eb9736811b152c262406580ca02326fac5ad2c5137cec1e937c9bd337a46f98dfb09c637d2c33d78530ee619c6e2587786220c746b55867862a354a6afd8671abe0c5418e8d509abf357c1888db4b0eb10fcb5c58738eb61572316c62d252b4b541e642b185620f42833d8450dc21b8c8e65041a082419a949d29321f24a5413090569be737a42748df29bd337ac6f684e71bd149f63e187f6a08349f4820508b8c32109a820d08b206e098c820508b84de422ac38c5ad0c7d61be0c98516b0db2154402586b80fe14340a34ec38b5600dc76150739b760dbc5bf5033a06609948395869834a223a5f5c12d02562faa2e8c5d1040d50263af94090cdd619e5f88c0f06262f52447c88f309541de83b8feab0cb31c445e8c84af0b307c5f9831317ad44d60db80dd017a5e1287cd29304c64a5283ed07d2395422e1348271211541f67fd8221214940b65f988bd18353f8e7f1913521f2084c8164fe3a0fa3f5c10a8fe2a0fb088483e58639b424be2332c5cf087e1992c23c88f28592fee5fd8bdd062630d2a34c1ad034e2c4a447c88f308d40f6135825f2079446e2d390faa17700c47ba507da10a086c87c500d8086011483e4c59863a0c5462c4fe1843a3f6a7eed5e928d25b627eac02f00b64bc40ee421f8b52473a10cd083043e3f547df82191f8d087e7ee821f04223f827eecfdd2019420e83b8223042e08748415077a23641dc10d90baa2370884109911ab0c3168c2ce90f8a49f167c2d285ab249d617e2e882089fbb08547ee4d738b8208546b95367a6ce16a42d5919cb0bb450c13191c0a02f4f847fc90171f854f86c2e93e120e961761108213221d53667fc821f1f85448600894d8a02f088410a8fda9fbf448480b8fc9042a3f7a890d121218e086c83c5121842608848904fe79ff63f0c1318fe6b0b73fd488598598426427ac2bcff5237e086c8854df389ca37cac2ad1472312097c85158539fea427c11091beab1f303c60584e7180d499e6078c0509d2302a92ec2932fd1494e017958ea047125425190228f7f229c01887bea47f49749239253092e48fa92ed25d092a128c933525da4e6) (ReplayFast.packedGroup 6 0x4802cd0c61f0699667e2808542b33b1cdc18357b1af62150acc8c6173321551613c9544b3171624cc558f3878a0fe4c79599b9b8213a46dd59999b82139c6de5997817e02e42155995850e01d4140599385121312cc8d67104aa01e414f4ed58b563b52cc7c5cd309d5e060d59780b09f0444ba5538586a6613c9c248bb917642941359056aeff1b4cbbf598d84921c0e3818350b3170914962557b86c20a94986957b2a1d58c62e09630b30b010ccc25931b2624eaab12d6252b7166261918f48b30f06dc22f5985842e017acc1c439269d6606bc39401085165fe03d843d08515a06b408f36b2fb160c2bd85f88a0f141cc3c597b84164e4402492b4b2f312dc1ee55fbabe210e41ef800d001e57ec2014ef1a5d6088477859778a021232cbac4e50dd565ce29688bcb2e30c94aca596f86f21aa4390596d82560d9c0aa55058a525412bb1c2212ec556feadf8b5f305a2d4acb5c4a52dbd65a628095aca97f162424651d18b0615ec2ff4555854a4742197c555297d0ba6152886110ba1f8c3f38331065e05fc11a82e903be0a6acb3c57b0c75643e0d9990e88ff04fc23f8514ac4716a4b114717871a0ed2352c6a50c521c5acb2c757025a14a47dc596381625692a02c0b1280a5a7acb0c37d26c54b263ad92c8a74361f49d0595f8ece5c2acaec59d1e4d4d6e1bb935aafcf0d843ee5759819262ccbac425384a601e4bf3595b8422084c7f54fe19fc24412cacc64f280f1d7ca0387ceb2af1d7ca5887ceb2ab5e2c5e856eb86ee5baaca9ca09140a00a2ca8c6150859653e2c6857f0c8565362c3857f0bf1652eca58c9906b63192ca5c37106ae365aca4c1cf252625eaca3d9372ffd65160ba8286a237167488d59438b5a6506c9e863ab27f52141d2593d8b0215e42fd593b8b0a15f42fd59398b0e15fc2fd59378b1a15fc31d59358b1615f431d59338b0215e42fc5895839e6252c98d2cb253164bea8d84c526f964b61cf87650cb61d3216ec31906da1aa416e592b8b62172c20585feb253169479f8f4e80b300bc02c59278b82178ac92c2792b990d16088839d0e9a0c1c1a296acb2470c440f09104b243182c319591f96fe38642978e12b23b5304ae4591b8cfa1902a79d4f3114d5de626095b89e5f00e479748ab8eae0c6445587f72ef21fd2c8cc5b52ba5645e22d82ab08b95b162cf822125d652b4aff47dd861e0a9437a86a92d8a1f74b5259158ece1a0ab62c7e10fce5b12c1cc2a529c61faec1c87eaaa3314bc0d395188cd71c64395866aa62b1f3c98a984a8cc30e7c330874cb227172c1ff59118d2612bc35b58f7828663dac87c383296d64362a785491c0d642e0de83b0b21352141d459078e6e4ddac82c4771c25640e2a3958ab2030514382834cb1ff229437358fd8b6e0f6ac7dc84309d963e601e83e2b1ef04fc01458f5b1ea128c25084971ede14047b558f59eda12742528f9b0a023e9ac79c4790b2963bec778faab1c363847b6406380c6165270dc54d0a96386ac78c54b1bb963be2518f72b1db15242a58e2489c3066c270545f828a517ac75c6fd0e021652c65c5a7319563a62a685491c39639e03f842cb1cb17243658594b1c700ec03b80a08007153c2a58002b1c312847b758dfabb639dac6ed8bf3191636e01a98b910320f42c6cc54f0a9601bc3078420909321243dc48538832214cc6258d78ede576c7c14849909213c2b10c54d0a925882c6ac6dd09e13d369778f4cb1a74a9c35792e288370974052400390221dbc40e88010836000c1e858b98a9e152cc5c58d1894612947d358cfb18a3c5ac66c4ad27494af625692bcb18b152c2a498c4b19712741e993f73193152c2a6868708d9631e24b8f6cb187152c2a6849d0d0e630c1ea58c58e1e14cac61d3f708d96306276804510821dbc1f658bf905e2102c5ed5db09e262ee42388128833153c2a586090831576e2a7854d2bb562e6035841a90a7203442958b7808a0fb2036d2ad00da08fc097876ca9bb141424684890d96532220fc609083d4bd601780a70142097406692f49da3010c76844d1aede537426858b58a5e0dcca0f583d816e60f23ffc1ad0ffd3a062d98e8126d9516e31b945ab15f185c32157878102584ab81c44f017a4b0c9a7c051269d4a16009802101450cce942820c85571d9ca22865b0ece0ccc9eb83b726c6114415581c10aa20e64b81949104f20a6c95a8195018a0c84b57820b26d65d246f6534f8bae100a0eed34f03b95c0e1db83210ece0ccc9eb865b1d760edc9b18451055607042a88399316e5c0c80b9786ae07082cb8d80c503424ad419d9670adcb1b3c26f447b879211ec9e343338ece5114199552b867a54aa199c3990aa207041db936308a219f4a96845706665c0cb729293315e0aacbcb825906fe62d4bc3cc0f2f0e3042c5acd1903a62dbca628ae2aeaf196c9619757053562be060807d2e4d5e5e2c085790bfd5b9619982ab2a07325c6278afb8d523262199c767288a0cca52ec699057d0cce3b395810cb60edc0e08451089651aca96855107320ccc31885cd14ba151457d96e503412bee2e686310a0a142c26d874d05f24eec2bd86d494bb0edc3189581292254b40e08551073214dc52e824305220684072814694bb17341cc92b515f603149b4820b05f21d32199c65b0ece56049b194912a5a147422b82ab06a6))) (q (ReplayFast.packedGroup 6 0x4d5c13b9300855f02f4a22997128a61ce413b942883635ee4980402382ee28242c780270046162ca3e81b10582235c12c942128521ce4ce893d4836351f4011858b112e06c41bf8259284267420d8c0bd004651f4abe81b1003a162c2c283b507621ce4b00942911ae09620bbca09104e0abc0bb85930e2e26c4473851d078e0f243ee88b9119a52441c197072b020c2439a87392c1a0ba4cb8896885d30ba4bf3997112850ba65398a6f13fa367c9f3836105d123362c782e3004e0b044668995131a5f9c4bb88d786fe4a32466c8b911ce14745228a3d26b6293245cc58f0afa14f4c4b86bf146664d452288b933ae293245cc3c3079248fa3eec01d05c61614107820b0fb91c5e2c982e3003a161438b820b12061f76c9d90168e2f0c94485851d12620edc49383c903724c941d88737125a0d4c187979b09ce4ddc490459385c61c5c2c994611205164e3b3857d0b1606ccc8792972dba5d5cce785928e2f1d9c00e858b0b0a083c10588cd003a1614107820b2586242c1558927031e52dc1a996dd0612066c28e892d0e2e5e6c4984717878a0f2427384db124119463ac865082ef0abc5048177104d1946058864d0bc24fea0bbc8e70a3a15f4011858b0e2e1f7446b817706fe0e0c12c86511171236e17c820a91af235c45c83210b1e15f44f0899b06ee0c9435c89dd127e1aa40e990ca91af163c01394910586235cc4b990f11be236c19089d891bf0c844ea48dba7ce217c449832113c227144ee86f506c24e2246bc3b9133522e6190896e8fbb06cc2be858b2dba5c1c31e858f004e008c2c5938702ee0dfc12c82c325260ee44b747178b1e009c1e283c9121e242c0dc9561112e0c84b6e892112061c5ca4882c307711c5e49489310afa162c1e283c9120e18f40e9862b21be439c26090ee8ca3190c94942af9412209c38b949111ce671415780b114b227b432889b32fce2952157c7172922239c28e82af0ca3163c01382c3139a0ee60dc8321022266a418142afb38a0ee4a48801d0b0a0f1c1e482e3072a0abc092812d025627d450089ed0a361bb439a8741133e27f4a2293d306f21d443639389061e1aa410588b3115a0a6c44e886b04f21b9c32685db27ae27e21dcc3c5079215342a795f7149d0abea4881a311ae21a4157810102160ee446f88db06ce19443ee949913751946a4c8a6e87730f141e484db13e10abe1ca877b03121e743f287ef055e28044cf837902a50abe15789c114f20c3cb9542af91720e54ce2828907721bd41b3996d291a538c15282af136634c43a886c72b364c9c437865125f9235e1ca949103461eac080810b11be235c4db89f12fce297a46fd9c314c1236e085810126c60d4c46b89b713e21f7452f48d7878a0f2426d471792fe05240118015013e239cce287170556235c46d8959298a074c4dd48db8292008c00a809f11b6253ca6281d31365236e045953d1499235ea3087168f430f1c1e489e528be288238bc8e7011605240118015013e1474ce2857d0b1618f43d0871720ae18ac5264717811605241e383c914a629d41bd88d714ca517c38b953d14d5235e0d1812d02aa4ccc42f969728f229aa3d0c8e70292008c00a809f0afa162c31e808b0f4240d482b862b12d2074c4e047a192ba25344de40b38f4202ca38bc76903821c5a466d90f252e5d5a413ca09104e6734cde99cd0ece4f4c47f88fb339a0aac47a8767078e0f241a988db28be4a5c47888cd11ae069c62448db86a6236c46f87dd11ad6736ce2952d08bd209e41399d5339967462be80230b160dfc1c1817104b26742ce7c643339d675e315897eb3ab163c2be83c307921ae425e59d38356504ace8c63d252625face6d5133399673e9eb82292ead67362c7857d0d6e28cc51c8a4d1492149435391c8904f282401180150142209ace5c7350a25672639a83b4adef5bdc37349e9a2c2472416890a0929b022c0e99034904f672448e894d33962474a4889e9149a209ca968a3cb39725fca6281d313616726ce499cb28c264d2ce5d9c5148a1d9c9eb85f7322d5156a2a9498b3932934ce299c912fe28bc48e80b10c9a4e7ace4d49113d22474a3c8a3d104f53fc4d844ffa86a209c27f59c78d5e5e42acdc3672b35671633183c5078e0324221525ba4b6490c24e926cb3870f141e495f6aa2704eca8959c1a9aa5194b27529181924a42946d28d27a95eae5d297ab176566fe0d795529a0f0dccadf4b5fab7e2d7c68359bd83721d9c1909324b37714c45c2583bb076151acdcd8b309194daeb97833f26d566de3b29410b36b0c849db59b38e6e4b7ac03c141300d2c4658a94ff17c92c3e5888b212fce2c3acd8cbe52fce3042635cc6b2fce317aa1fc1a70a464ef25fac52f034e50fa414cbb910522fd2badc61f067a096a20ec431083920a64149462ac7714bcbad83732c761fd2cd7c6110c261d32cd6c52b18415e86bf897a09d1315dc74455a18b565682bd7c3f90da65ebacd5c2d705a648aacd4c737264954ae9c085950c2e4ad2756c5791d59197ea9583af0e99093e127865f2851669e4129462b34b5dfcb9bc0f32595493e1c48286a1af0e240508286a1ab493cb9b90d70b324352b83c383270d39d63d9856f1ce943b687686df21e149beb83926eb3470e7c060807f034130be27484e3185d480660a8c1f09d2306a8fed1fd092e) (q (ReplayFast.packedGroup 6 0x24ec0e881cf06961bb41a4813921fe445483c8f8d03bb25e44998985120a0c4429481a532ca25fca43803305a216a40ee9604876707440e7846b137665c451c8933133a0d2c39a83b2933b11ac4dd8a3910ce28d4cb8893303c207440e68973133a25ac1529114946b15fc2c6846b299e26ec31e88f1146928e62bf858d08d6533c4dd863d147128f60e881cd039e0d2c1a4873f2ee5262e4b5898b2fce25ca51cc1cf229128d60e7914912d911aecb8846a925b1aa48c6446b88d6252c4968941839a2502519c12b338d27563128085050911ae2bf858d039a073c235863d229224cc4a0d939202d11ae3b3846b076624ca235c46b13a923c60e881cd336911ae4ce886703a200840e681cf002623c41a58349013e1cfc0c9846b060e25044b281e113bd2506433894106f6078448643b390ce16440e8857f039a26440dc83b313161ae44b583210d5225b40f0911722460b34843494183a2073c499837b06ca2504478890093bb084c7f6492d8ece560449649d584ba008400994b9013e27724cbc08513a9219e4cb81cd039e5bd44334a2f8bc219c24ceca2f12d626741b289be945f28bc1b0837712e528be4c8835d13fd28860e6901694371d7c32693f929a9279626388ec90cf265c4f288671436117a50fc63d2525286e0e681cf26a10bb605882ec943314bca3b4a0983a2073cb694a0186b625ca4fec31d0bc2249a4fcd99d064d27d62c8857f0d7127c64d089bf06b62672473c1a911cd279606486633129219e4cb81cd039e5ea4acf93510e722794a08993710ce27b6bff994893cb265cbd481cd039e4d44c079937328e6522433c1cf10ce4a124f0c58d0afe18fc0e79285252527760e7954c93b3073c140827f0c4a0214a8249d58c4a5ffa4e6d231218a0b448ec49c98a5222e24e2c1d1039e0e0423349c18ea618ac38c49bdb27208624ddc1cf299e64dc14049b58692062cce4834a9277051449d47218bc226d238fc7210e461c7a4dbca9b152a139c54b49b5835a26ce3268926936305cc4d4c0772899267e33b867f2c6d266e6168c24933337f45bb85291bed26562e0859f042a17924c6c5ab0b3a428a4bfc7572c820e924bbc36d171525be80b894692d3405c4a54961a02e30024aec21b20fd2566944918c92a700c496c494f8946125c91e494d8942127c249924092930d9c68b49439a1660b46bd493f834e06940d18ade927707440e7870506a124c60d281a311c124b6c078ae09253151c28a49278ec25922490c5ad0c7524760d594a091eb1d8c47a490f811608dc81f490bb2b63f822aec7550ab9241e3568319304d23ee01887808ab71d6c2ad446ba07a40ca1f3c3e708d64e9a47ad693304523c61bf84668d7b44e4849826322f1163e0d599568afb44e4849826120890f26cd492de811b06ac9f5401d86ce4f0200ac0150039009ec10885e802b670c35e8027002a023407f43c3861a5f42046c3c9011a0f0c25e858f0afa1ae235ec6bd1469239e32698468d7b03ec04695130b1e15f41e486bd146613945338a79136a622a2c9d0931a9a45aa277d1fd09461254902447189de1304070868d317e11c22c5c4a32325132e143828306fa096a0bbc7610ce1023647a84cb11e228642288a4d08a6239c52285930ea623ec51c86f30b16153428e8907146614f448e81a3025a02340bb4907920e23c247dc53711f5241e2728a488b1702c4057858a89970e441cb84ca9207517c2a148ffa446125490c48fb9492139451948f5949223c42738a3c91e3670c51a48df9b42048a468d5e1311d23361c8808d0ff650e2463c2131fd122e637987570e35183e03580330b56098430783d31d7e2002413c08b1f711e863d0909e8fbb617484f47a1a2860984828471783321d322c2c26f2185130e01b85ab09851336137905c8987525c7d444758b4e1684923446782720d221e3c54d0a9611d21e2cd0716bd019e9668512804700bc2d28f3f03b1007684f80671fea0f0c1e284c3041e465401891a1079246cc2d584cd22e608ac00e9561143e008c8e182d7093a3b52011c3c723560f248d9858f004e26a4164915f05860ca43d084f508ce46f425c8a1a803b00742c289c9041a008c1858eb2899b019c7fa84c3078e46ac1e491b30b1e15f44d48717099a457c19189c9054a1e8427a91bd09721afa266c58f004e133238bc9a90b1e009c8e182d122be133619182c0898715f44a4909f30b2088488593bb237d019e1e183c50822130c03384cd041e64ea266c45511cd132e011899880cf3fd41e1919500620f148d08045079246cc7898f0f0822231cce18a35099a132c22884470cfa28f45178a49238206acbc080b10b46217443188a70ef61e5c400806701a9132e261820f078a0f0cc9d841089870f141e1841109861c5c26547a98b56076238bc5f7326a29341e19195213e47043158d4c8b27193c326858b9332671451744fda5ce0f4a265c3c50786104426185f71489130e1e283c3082264ec1e283c30822130c4b084cb337a282418c893a8997258449f830f1275130e2ed83c5079264ec228845512b223444b081ab0eb65e04b7f886112a62274ab096fd127d0ba6168965483df17140f742af8c4a43e20d8c1ab281105de43684c309961ea427e402382ee008c504858f004e06c4a4882c3017a00742c283b9055e082cb7a829f0e72) (ReplayFast.packedGroup 6 0x25b64c8898b12d944068808a40a22f04ac0d18867015e018c1a980d50f2a4ccc0a7511581425ffa880c451142d43fe433949b28ce1e644ff888d1181262643389e1131225e43278926a1f3347468f84e31a35439e02796b4a1c314a4c3d50df8116512a864c0810c42095a842c2c3058d1fae3f5930ca0ff0be436a507b818e00a2833c36f28ed41760d59834a04f0d440d0829127c528ce37a8a32a043024404b8a6e9f7f027404a8644909f04b49fa884f2eb93b660d593ec944f01d4b484a238966571a4d2c0770076028c2da8615089e18fa1f7ced907dd24562c3857f0bfd216e2c385cd0b96014c01441998bee066423ad4611b51066682e8229007201cc07292a30cf21a0433e8457089e17dc2f685f30326033433384751f7e00e40c58195032e06640ad820f010a5b2c42d84790b2a24545118a272efa26927dfc3ff143a5c34014485b8072065c0ad819903160654b658491074240fc12e80e500e6064c2c68029007e014c1ff8fbf204209dc84082490e2e051c269851309720f1442d9027217e430486490bb1f91409ead0901126924a6a42dc85b1a9a447a810c2810c460cfc1c44fbf87424cec31a81453031216e8428fbf20f6168c7934475874200e40c58195032e06640ad8229207e097495190672d96124423a82812042216c86f9328a04341fc81092472036169494d50218b5600dc94d90211eea409a83fd07f21a1437e311933b028a0e2223ac039032e056c0cc818b032a5b2c81f825d01ca01cc0c981cf04ee2b8431a908100a61c5c1ff84d31e1e09240a3851309720f149159013218611d494d50819e7e0d1c0a3507f9fa200c48778f7521c1419e01c903f04ba056c0cc8197032a062c10796cb224a420424895a0a0bb064c97c473b8e761ce40ef82a903424a1c0888a6f2d86083281fc0732fc540f6994945ea06714dc2b3818d2a613f8627198428bd300c4b4095b88bcf17a42b485e68b9f173cc4e4fb986325ca4ad44015802a54aa7c6c0152a293d8e00a998a9e7f0054c754f0f802a639275fc01531ed3ace00a94ca9bef0054c4c4dd3802a516a6cfc01529c1341e00a96ba98930054a7e4c2d802a56220fac01503e9309600a948296bf0054a994ae1802a4c4256fc01527012a5e00a9458952b0054a854a79802a49e253ac015277129ce00a92c48ee700543b94115802a0452537c0152539191600a8644805300540144595802a1652535c3732eba521438f4a678c6a660484597708ad71c3c2b542ad855a1db2512c4e7308528765128a2309ce287238bc1970e2d27261b989c88e430c74390494f8942253a261c499098505de3278176878b0e841e24a65835a4c52530c4552e050a9e08182a694bf0314bda4a35ae2628d215dc59105751ea601b87a894b33d8c7574a558066588a529c5a732d5293e2d5911a949b06a4c25413f8aa264b2030c13f00c129263b18dd2948b1024afd4a3d802a0a2443393c68e3b0d9c38e4a39834e4ef251bc30920cd28d630d92da94030c64b9949f184424bca3d7c1c90f5d277e1ca953685771b3415d49d586aa60b24e8c0c730192716a0097509217242c83a9093042e3f0a099c13327e126ee81f825f206924763af891c92d71524433839703a207343b195430ff61fcc0c489d110d5018e031825d039e653c8a4492d92d614bc496496b92461484492492d8a52298a495c6ed0de61bd4bef43b386aa0eca484c7f3266e1fec1cb80af035222c417381888aab1d5c433944f11c90ece185855480c70ecc0e881cf1376018c4c8890913aa0dcc1a481391209242603185910afe25ac35c892b2319018e4dd8063039a08ac52583b312122714496836d13e124b648487570612073c1408625135a24ac49686f5327e1c62496c9c513cd24ae0e8928892130c245008909135a073c14081d125125d743fa88930eae18944ef87189213280448485910afe1ae4496892a94030db41b9890893bf07440e786ed0dea0d2c4f349bb93760ecc4d08a150b2215fc50986b912592776bf389a093770ecc4bc8ae1076628544dd88e10136244c1bc89a093770ecc50a89bb13be278a4ddc0cd15c22714c0740638766018c4dd8a1513c627744efc361134127761d989dd128926ee4a58063137627760e689d9a20e277484a49d5940225e24e8c6c32fb926ee525835b13cd0776a9c855e80c7018c4b28a3d13be07440e78349027224bc43381e1076628540e6910706d626fa031c1d1039e0d2409c83b303ba018c489836d12112436228854288d700d4ae4406390ce0ecc0e881cf069204e40ee846b147a24340f0893b06e60de44bc8a0f0a5226ec13f893b039a018c886857f0b1a18ec2a18457301d018e49d83290afe07340e79085220244cc031912b26e24ab43d893e92bd2449a4ddc3b306e625e40e78f8c80c700542c8857f0b1a161c031490d938e0dcc486446b928a0dcc48041dd8766219c23581dd03c22754499446b83a2073c1a4813906961bb451e893b138e25b44e8890d034a14a44dd41dd839a41e40e89115039e43fc1a4813906961bb451e893b06520ecc0ee89d508d60c34193911893ab07440e78349027224ec4a2895512021d5c0d289d8937765944ea948888d707440e78349027224240e781d106961bb41d9846b137628140d29488937724ec4cec529146d11ae0e683b30652))))) (q (q (q (ReplayFast.packedGroup 6 0xe5c3fd87f310ca1e6499b87cf0abe035c06a9361051e1c34016821b00d2170443586d90f15004e0058021013e011c47280250036004c0379952813f002c4bd866713c1011e005804700c6027c1c1837f12f6219c525940d13cd027e333809f301e651a04fc6670afe00842c681cf0026027c50f8904808f219c005864f008e02cc47488dd11fa1d4c09888d511e22364bf388f8826304ac43380b70a9e018c1a981d1039a24c447083a90ff61fccaf993372b4e040414786c305ce0c1c46c40b3808e002c0d180b3011643fa059c0b312f501be43380af0c9e018c1a9806e8167002c02380b31456068c0988a7128f2259433381cd327229dc9f086508263153c0d188670c9e0e5c0e881cd0ea604c40bd812b0dea51e488b80852ffe1894738866f0c06223436195f302020b9c18389d282f751e44fb41318cce04be4a0894a8167009400d80210026654c031800b06a6219c057864f00df624c4cb95a4808f292c005893b10ce193c023806f015e4e7c4bd406f8ea6018c1a9886711de234c37985290c564fcc460404780161d4c49d832910ce193c0318353072e09741be8931008e23a447788e10a9e02dc09686f30a52521c1d484ff0c521fec3f987f110564cdc43593f528c6593c2e1806e808f24ec4ce8329004a006c0108013008e654a037c68b0f5d011e43380af0ea6193c03183530386624cad2988f0c4e021c04487fb0fe61e8c3cc882b266e51744289361051e010c9bf87c90eee0ef4b4f88c880174404005806f026202cc51d825d10ce02bc0318353035605ec11b812f06fa27ac4ff86530a5e5264b60885d10be4cdc4129333297a5174a9e93ff010e022446288670386011c3bb87c926e2593a097c06306a6278c49d8a0f142a04b4097423780c60d4ca3b852f0a4608da0bdc06306a6244449d837d125e244c4969476816704c4037800b2202219c059898713ee2494045893b0346526c5318a710f2a04b44969333314902ce010800b0026027c098806f00c60d4c0e781ab01662414488893b124624bc157955e816706ac43380b302f6022ca4d879710c6526411bc9ff127629a20bdc97312762612059c06306a604b4059812f132102ce0d5806306a6219c04580b3293504c6037800b2202018c1a988cb11e6237449d88ef025a23f4097c755287d01be005910100de232c09788f280df01bc0058a410042004c11b84c707424454098879710c62464a4c8a4a826306ac43380af01ae09a40bd813129fe292a134c1cd04d1131e194800b0712018a134c67d27c108de8808a3a82f7244ca308900826352744df412f91aa53fc47e406f80de002c880806306a6219c46588e911e6234c0d3812b046e6134b2784130fae1f44432882b2be61fa4a31947f0e461bb437c855f0ac223bc28e852d0992144c475847711d901be005910110ce01bc5288987124a08dc0d1808b2c9e5194a4d406f8042002c009809f00de219c0e7891f121e2602037c97b10ce08dcce0808b1231002e525806302620dfc1c18a412202008443382890036032c1a9817b001629444c389f7137208dcb2787d10fd25e2415288f113a5002e031837f070606cc1cc814903a2073400589eb025e27bcbbf89c304d201bc36389fa84d31bcc4f9813b255504be031837f0706052400589eb0b220094010858d097e04bc03786ed0de627cc21594372c1a14ec9cd412f8d8a27ea037c8670ca61d540d58549072e21ac437886d10ba1e4c3ec882b2d2e53549c1802d00dd002e51586f50eaa1524433839703a20734329800b0fae21b4b278237025e260cbbf896c825f16442bf858d0b0e1b14bd6400b90ce194c37a875503561524057839710ca1e6441596972f9653549c194bd28c600b4022800b025e131c43787d900dd04be97d83f10b865742005c3bf00d6018c1a988670386205c408879100162074047812f2bb21fb4a3f417b80c60d4c433839703a2073447488f311a6237446a854f0ca61d5437a82372c9e1f5c3e887d510ca20ac3f4873328c65e24a3f82a502f623642b0977f13c904c6520910100c60d4c433813111d223cc470854f0ca61d8cc21954328ee1fec3f9851d105652f4a31841311fa14ac29088eb11de04ec49d851511ba11dc4f295a6826309a450a8a7114ae219c03183530ec6513caa187fb0f32214401687f3266e20aca3b98430292194ca5e94632c9e4ffc035813109ee01be4ee806e826301141df806306a6550c3fe87630356152443380af072e070c43784c725f6205c408800b103a5764098851f12d6242407d89ce84d3219c1348a3b0a921d5427c8a0b1256271c329898a89f31d540a4806306a6219caa19477289e1fec3f985210f3220ac99b8851145601be016808510ce07340e794bd28c6593c9ff806f2bb2208c3be879103de023c9f0867d252509a6031835310ce0e5c4bc8a1114a21d5c2a78653289e623c3fd87f30fea20ac99b8893297a593c50689f70702282449d89870dda298c134886b2a5213e44844a0dab4e1b1c536497990ce018c1a9875512f2550ca3b944f0ff61fcc290879910564cdc428802d14562776a5e94632c9e628caec8ecb104525e60d5806306a6219c50589dd13c60e0449d8979141e560caaf885d10c64cdc3cb964f04d253524eec9dd1425262e433839703a20734bbf8a0d1426139c36293dd2f01) (ReplayFast.packedGroup 6 0x47ee39e874b0d0547e632296bca3b300c42ce805ca343022c5b0514fa3f647e436e91f4a2671cd41a648db8baa236a895c1df05521a6417e899d0b29449e9d58410a24b29bc0d05027a24a409c5b0512586e20dbc5bd40a38cb65b0c0514bf997fa139c5fc511781b6445a891c2292761445603a91152a01446ea00845ea2335b9c1b783711641445e01c89cb207e1a7a88ac075126205940268946814759f422a80a2a20306bc95550ff81ce295a873c5b50c85179eb1486dd0bce200a837c44308bd21de2cf8876814700ec051502786f636da43bc8771e693df61788f489e77010c2e08f3a9e8724bc1064f199306028a768c951014d3b2e75981a09bef039c01447158e1e1c548c642b7856e09440144d9bae1e311c6258d5d862634c26a0d4c9142534de04180289a3b3cfc2894cab905e3ea2641c14703412f4e141833b050d2efe93d91a6972342848a28263238d2b86ab4917894ef0cd4a8e456ba5da15aa239c5730c0a11cc279842e94e3191426d4a6db17613aa534c84709d5298e1378609325123ce4798d3082b318240ac4a5d8626357252bc6990581294696f85c90bfd143e287871694973cfc28c4a2b8bfe5e5c4af839b04b5289679f890e943f09b450bc26b20dd28561cc876712bd284e6438c8309ce3212508c52f0a422dd209ec141027a00a22f3c7710bcd283e2d695d2941b5e34274852b24d9282e5e68bc92fb62efa504c39d02220682502c01f02864b3428d434badaa0d2a4ffc1b7017a06824fdcf0f1a0527de1268141291e4ad24fac335269927ce26985030a0a1d344de9874922314c448849ef8d4e14c438f470b8ea21ca438586e693d710e49d549e78b360b44929469f809a01240d040f381e61a7cafc49e5895a58fa4f1c59b254127864b9815b0341261625c95c2837b196c1cc81bd32be02f49e189e103422614b8d8ebb32292786a1094cf0ece0cec03e967104b25e5c9eb49dd80fa06824edc6f506ce54624ebcc7f2e7a37824e9d0a7239a08847fe49cf885610a430e85169397036c4a349c785265aa24e1c145069e0d3431a950928bd26fe33c86810e9915462a8902689ff154427f49bd8aa2439a2e7c5510b9d267e2a8899e9373154452e49ad8aa2668a4d2c5512f4126762a899ae932f1544cdc49918aa266fa32fc5510cbd094e2a882528cc3154433043458aa20d124c5c551316126262a896aa930f15446fb49858aa25c9a4c1c5512fe126062a898b292f71544b1b49798aa255c2199c551066525ce2a896ca92db1544b57496b8aa25ac24afc5512d911a662a8869892a31544aa949478aa22b82076c55101d925062a894ba9277154498b49318aa24b72497c55127451dce2a88772925b1544967492b8aa24c2a492c5512581248e2a892be923f154495b474d8aa21d320d0c5510341244eabb94d89197232c61449118ea25e8a487c55131665c02484c077134a585a482c31d09d259ba47ec55121ce100a47cc1e1307923de1b987fe91e7347c2738d1c91e317142ba48e18f661dc479a455191c21544b2d8f1891df04b4a1f48ed89d213946a048e181f62382475cd3b09ce34da474c57b0bf523962738d3091c31544b298f1891bb00bcaba934311a523661378d4c91ab1254ad048d3805e010c109805e919f08a4b1647c58f8a0ca41c248cb985e30d2464c80d105e3d0a462c5cb080d2306260884f1b3656d22fec5cd0bf9213e26092fa8d6b0b6413681d70f6e1ed4440887d0d6a15cc9a947ed97261fa65c884e7172d1f6676896d08fab06b427386c51f711f462738e548f1314ac28f8caa8aa730842908c188aa31e2407d85510aa61e2e3c58e251c621494709478b8f1614ac28f8e2a8f1738642908e108f1315442a9877d8eea38c4712852917091dd63ba8b8b0a422e0a3bac5232cd51be637c852d229d1be65c1851f16fd1a2e2c4857b0c7d180e2da863e8b8700347be43c38786518c41587e48aaf13a49d94555816252d229dc6630aae0e7cbac44ff87321d9cc5944f9898a546a264c0c3018e2d7a263c5a7094a1c3c3ba83d4875312c4b3442e58b5e58aa157d30328bd006e3fc88890ea6193cc5a95ab003619c2134c757289d002e00589ac804b022ca9d400b839a09a4005891512d1002e0128447001509a601281cd142e17dc11642378f1257220bdc5a925350096012817b1282233a0bdc1cd045a009447b817b0612018c1a9832511c259143fc8889046e219a0bdc0252f9a07344de88ce804b07440e6802502f6276c9db83231282257a0bdc17b001607440e682692efe4edc191993914420abc2228946855f018c1a9894512a228944ab426982f627d4012806306a6219c0e689c713ae0b940d4831907461fe4444822d046f176c0bb417b804a23c44e5402582f627d4433802503c209a411b8325129509a601281d1055d05ee4fa82e305ca0734134822d04560c242ed89f502f60ea4068994713110ea60e882e7a06a410c168905882f705ec94242e5864e2f4c11b42af85ca459c16b9090804b07440e6802484d30744037423783a2070e8bd909305a2454a0bdc06306a6651c0428a050aaa292a098c1ab01a902ce3af8670813f14a4427406f9f86011ea938fe8804b440c83a82d12225004e0d198288017004c00585590cce117a010c47709b5006e314862b0c9e06ac057875f0a92)) (q (ReplayFast.packedGroup 6 0x258237cc455036e47e4682938128a65bb405e932712c1149e37c8e251c26149c5c2543f962e502629695789227244cab95385a65e563a9adc97b0d6d43be60090ef19994c4e6ed93131bc5262e4c596e50b294d1e0ba85428717020c759814107150986853826122954c4e2738ddea5f7425c8ce82d122ad48a61cd81a0a40f4d1c7f7513da092425c130913ca3f319f40155125807225ca831c04f0226101a81dc07d25553cee10d8f3a943f40ec50f9062885f01fc75f842ea24300e46cf462d8b461294387862ca1df07846ac50838c3e0952180c39d0b2a1b4434c8300a0832fcc60d8c1326262ef250bd229142e43ba7f3cbf111ea302a7a1c0d92f8e272a768c01704092efe60d984317e52e4674a8f1f04de3aba530d77f269e546a266d207099a42da4b7cddf1bca2dbc297834b9bbe51dc6d441bd9bc61aa46f2405da70a4102015c45708aa113c682866723f22e44c3b91fb037a50841a587672e160c847f3914930a2036406d825d019a3d0c80b896f287e555cb8c9125005600ec5df90d500b90d2e0de8fe7284245245c891f901b2036c682825d06962824088971902c200341c2935b30be5f14b96434ba2920974193834b0d7a420cbc241bd9722565c8fc80d901b61154682825d0cce033453081bd1da22824890988329b1448619d8386837b341412e81bd0ece533ca04970a9da30c9c76889132f093b4684991791fd645b48bb95730b4a532a5c8d1f91a0a1a04768950b2e160c8434091f91da2098c33c825d1a0a115448a914908ae025c8908a5725f64f142a18b90a5f747e46828455122a3b448a48263012e09741c640978122025c0b092faaa17036406d825d2a1640fc504550b864e445ec3386bc9da3341422a979701b20974ae79685222e4f0a4b7c0db0122025c0b092f3264e25bc5374b9193322e42530c075039e036406d8455089e29847688257001a160420154d9a12a46247f6822129b1542684a918904423fb2131cedd1e3e098c757549d8b921b528fcc4551a0a09749c096ed1b4222ec94991f90b02186cbcb991526b6565ca68896b070e02f41048335060e405c193978515c147e6949825d22690d9612e994b1af60d946e34ed180ea56ec8fc8ed09a0b1154682949d29c53416682822d293a0334333820f29b21154a82c44f269d536684a91891fda45fc2cf94cb805e0172682c67d29b208a42fb94cb293a533c1079883019a441c8c58fed00863414b63917ca9b308cc33e94d8a9fb4704136909ea9b3532c11992a3045617dc227934f041e0334a4e94d929c7533cc4154d9a12a462c8bf8fed22fa1694b8b54cb84ba3684b769381293a099445d861728a627fcbcc425f9dba097c7574b6da126097c89c49bb86d20dd41bb8b6c84cb55344dd826b04ca4222a63c25d2b9a5362a5dd169208a09ac84948bb91764254823826f23150d2ec3b8f430e724d6c1c38951298e0d2a7a1c1df05523d0cb8e92fca93b5274a30825d2cf5509e6ee8ccd1bbe36a4a138d8493331dd44cc549da93a508412e94bb28a602ec33e822d04660c8ca6554e1adca0832a6ccedd2a9e3a52a65cebb041952eea4e9292a96b16742cc919aa93b518412e967b039e5272a50cddb1bca34646d48de30faa377aa4ed453017202ec12e8c25071d087e2d2821e856b3fa47fe82b51fe5525e6d488f51bbd523e4c19688a91b1b44181548983725b72a43c6d128a1521607d838ea907066c318829ea8ff01f4b88547d83720e64987936f27e1519e0d996dca8cb134c3a6545d8c461652a2dd3f10455516603e8258a87f4aacac787dca8130e6403a97c30cbd4fee9dd9584a7f3094c94946eb8eb21baa9fac5a70b565b8487e53f38b5e25ec35c53f18b9a0cca9f6d2f3207f00e481f4a25944a1d329f5d73725ad4f8e2e596e48d9f0e6c3a6892b0d9d4f863a3819d09bd1f6e3118f0e856b0ad43ed95b4a7bb1bfc1a853c78e7e4f1a911d22304a54ece30f93b2a7ab0e6c1c253c78c461b429e2c7052e714f064ce87068c7b16cc756863c814f260c05353bd92f64db29dcd3cb04194ece19e8254a74f08b4cc48410a74736dc68486a91b694e1e3548bc6a70306440cf80dca6b764541c753538aee0cca838d7c1275541b683686df20e14d0ea6383509337007c06548cb9336232a99dc11313062d7c93f53278d3e081298bd2f3262b260c0a35311817e514a985c73f06720c1a97ec92f066539e673c82c0a5f729bc97952ed858a063c97652f381b603640d052edaf32160419952dd8da21d3296dc73f06720c0a96cc04904154b3e0628b5ea593544422f52c5a5321042960d7b100514afe12e838e92db0e7c9e181b712d94ade22a81bca54306acb1a529d8c261b3e37f8594865f0cbc3678594a0bb14bc5a14d138d8e34361879634959f162412c48c38356417439488c295932bfc5608afd15925f9c5674ced99da34346988b3f1a22344c1ca80b125914a36208844727554a1e3ba93c4a50b066c0c78122a4f750a439c970aa4ef06e44b9526fa4ee49ba93cc0ed273544962e784028da31b44366859490cf0a24433839f049a0cec89252539d7e146230ec61d0e99491e98195f6a4831b543a6523f8e9a0d4434c86d4a47b0cec919c07d2ce1488e19d81a09aa335441878db4a3fb01e4065514fa29e47f491986e1244d47f636f86e32455) (q (ReplayFast.packedGroup 6 0x5145a7415199121afc0aa8151089e05ec14086350136024c04c806314de11542ac802b019a2e3c11496c7033228745ae87470e860aa477f8eaf3076515c2d5877525363a125c7c44f08aa533cacb822d269e53245c74dff9bfe0dac1bc8db69bff2dcc2738b789b0f162430f949d0e99194e2ac8dfe82a3322435f809b02f6533c0aa820f0612199c066827b28421154b3e81510cfa08b47a48f710ca658e41e28d791b6d054664480990126018c53781b704f6508422a967d0c7218dc04d80850ab219f406c86770cfe08b40ef8f490552262c97989e1277a23cc0928b5f03f6374c4c084bd0a3a150cb1c81511b0d3dc62ac85430eea4094921925523b249a2723cf4904592e6e32284dc8d7f05ec644828708aa05eca6780630ab20c2464486370c724e04b768da10cee19fc5cd945313fe1afc05c80bb332e2d7c2a3912f1ee2250439293a51c8e554c32990eb24da0b64aa74f7181723ba46444e47aa524dda6ffc5430eea33a693490eb24aa5d8c8124b9b80c653325a7d55f0ca505ee0aa817b191209f422a809b06a60c2419283891ee22d3c5c7811303324bca5c7c55929412d7622a8c89036e113c04c809301b228740cc92aa943b1564c898a1d2aa629bca954b559bd228745af4b4f889e115464480990126026c0429597045a07349a78a6f29924bcc32981450eea1ffc6db97f9266a2daa59bca7528b905ee644815502f619f414197ff0d0219e49c08229278617cc2fb835306120c94a2994cd017202ec1c48b5f2eb6092419795530ca752ac6d4417b88aa113c0aa8c8902f65ffcacb9453017202ec5af865329924d3c11646538d76554ca1f417b88aa3684b76938106a605541848c890c6e18e433b961d0cfe508411681cd1e92262c0db832528a6533497e869f01720e245af873f260e554c9438da882ab4d6c0bd8455122a06dc6448353089e551c042809b01260264b63827714de50849c886790d0203641938f7127e60df4979812524ee247c5af81472e1a0f94c89953108ee1b0c25e851d02aa05463ad81512ae22d545bd97e7169d05562a48155166e2e6c5c78b5d072e194c3aa947a82ab069c0aa93350f3a391ccd38ce89b0f2de46ff94ff1b0d55c6698875b02a22d02aa3c1b702f61154bcb8c8928a6503c33e80b92a8d55865c48e3729fe3652aa3c28304b60df4193542b80fa096a886c6c532e925e67fb910d042642820bdc969036e113c644817b2a8e026c049809914de2d7c07b832701760e643b3935706fa50ac22a81a104fa051cc3b9597322a54c44bc85d100a5557ebba8da8aa8f05eca2980b901762d7a897c5592a8d05eea6681b7191244bc8fd817b013203644b9417ba25e47eca668455036e00ac06696ed281e4c9c0bd543f9bda470a0bdc5590a8e1aec0bd512fa99a1154644912f04fa4d6ea678326a25f322431c85590a8e06dc01580cd270219dca29940f0cfe02ec102935b02f7405ca1f955f204a44bc875817b24d9557e60284e9181d554e2ac8de892d307344b4554f968234241b98d2297c70f145f146bfa702514c4bd80b901762d7c35f54cd9912533405c80bb184955360768996aa8f647c295852d17155516bad8282804f1d54013855ea47b31c46438319189932961b68bb498fb48f4638432f865e1d32598cc57194a312a593cb31164e31f2455c36d115554f6bb582bca95b178ca5687a8aa77613c0db869f13fe0822644c02b08aa31fa63bcc8918ed54e64c18f2eaa6f083c19355338cb61742a95d70d16bd54a639f832e98f70c6c18b8c7aaa4f01fc21455198d3e0822a8ac5f10b29544e04b8c9caa17025c64954cb867226220cbc13b032d4f06281853e83c30784623523d965248f295bcc5f03c2311294ac1a50755318e1b38c629cdb25ecae24e6194121b441a24c81990232142748c86862f0c5c18e8d30994b0dcc5914c89af0632ba0cbc1970e2e04e49e04b2999120dcc5944b3186da0dac5984ca38eba0e923edc73f0fb5316662c8ca5195a13946514ca5a996138c6524c59993e4adc64e4217855239bc1098eb884230aa4736821704223982188cc5918f60c446304eb58b464a543174e6d855239b41098eb4aa0b139cc978baca9c7562c24593c498a7077c103892f855224ba472cc5511ca314aa65c4e9256f139c64d5135ad7a44d291ecc7129563212495c5810b121b54495497f8de625fa89ac4c52b0a0ffa27cc4f92efd3cee07d9668812f5e74646402b805619f404b4d058426441a04bd135005611546829547247a4f0c04b8667019a5414a6c4d0588aa025ca678d050cce0334a10985531063cea91ec455012e538a79dd0951fda53642cf802f098a3cec88351358056097404b82650c2e44d28fccc11181614bc58a4b3f93762cfc1b88b4c86c70d8c59f435786ae0dbc59e496d8286050438347a18a5e2dc237cc2c12dad025e015825d012e1d9cb8583211d7647e46828455256e532a04bc25d0056653c8fc8d05089e115422b867f0cee1be41ce87a1012e0e3a3d0c39d04ba3aeca2980bb017a5fac10487a10da65dfcab0874d06724d323d0d453017a097475d80bb0412405c05c95452b1e1e8237cc02b08aa097475d91f91a0a1be491e896d0e864bccc278960a47b1154015825d1d7647e4682923d2842532a4b6c455005619fc12e8ebb23f234144b694cb840e) (ReplayFast.packedGroup 6 0x404e14892ec9f1b184c4904f63ab3e3e327a1c5791ec507d66ff81f494e737fc53949f7818227da4ffc39f13fd155e3ad855694bf00dcaba46fd821e297a030c6fd00c137febd4800a9b5714042558579085a007c2bd848c925f077c49748d183462342466c5291199356e01894f2999f0de4ce3465f8732197a036c1c900d933261b3983899131d64a05482786de209a5aec1a72c752d56bd7951a8d4b1d643524b378ea265ba52dc26f3251289607894dc93970d9c52d4945992623d463945d98c7200ac0058dd314ea17624a1cdc51b8e1a9c6dd4915a9fa461235cd097233609bc8244653992e324c2738c8e88af427c7ee919488ab182c75a444f8056002c59b4347b332371219fcccf1b56648c6ad402b88ae00aa0a8cc1f270e308208cd28725fa0db41b98b4881b70b6416790ae805711544a281510222046435c8c8904f6508406d86370c7209f403186d1060e19f4262802b09f266f404d80cd0cce23cca6c8dff2ec104660158151337a044464486b90136021406d839d019a199c08c844f08aa565c97c92f314c20c1c184812511e64d3c5ae81991bfe53620ccc353071205144a48cc8823311540a8811119121ae404c80db128a0e7408c8281089e03649798f430cf21a0453083470e9a644c4e582f900a504664a2891502a266f40888c890d72026c06d839d04ee508422780d925e613e489a92f901ca0e2454b833f16a900ae08c80630d7205441ce811125e6036422a844f036e322404c809b01b629840728a9713c200ac31b86390cfe19dcb3e86d1277a1c5c92a81990406289425e402b88aa377c066802b0d7204649e1844f08aa054408880db2b2e0c1c9a7901319120e74979936f061266f404d8653028a250a809d0132436489cbb190c2a787322408c80630d7205441ce811125e6039454b80db08aa113c530936f01b202644a2867932260d1c5aad3c300a50d1e14091d12f2e018c1a3870716aa54d475f411999121ae413e815108aa66f406d81192b2e50fca28411999121ae413b942102a20e7408892f308aa113ccde809b01b6251448a936f09f2039489a8389152e0cfc08c93c385f219e4340871696ab5e5ca15828093ab371c2978b628d73036c0a8844f08aa514c05d80b90d7229845aa46b9a8a602e405d89d50d7224f60318c248d7327540a88c890d7218dc6d080db0c720bfccde93c3128a0d4c49e8307039a533249ec30905f21b4480b893c93ab1ae433f8677191205441ce86371b42036c31c844f28a602e4b0b80bb2dda66f422a93c3128a00ac06693fb0e7e0c1c0e6953b269e160ca6489d516be194c9ce8928a87f0c24a4b53fb873a1d3436881cf2fee018a35cd453017202ecb768151073a368422a844f2786036c4a28c892ffe565c183953b269e15dc2c186b927f653245af8de8a7f7514c05c97ff01762d7ca1f42ffa91a073417f53c381b625140a8839d19125bb46d0844f08aa19f448a979723a24f0c2bb85af05060a1ca9d863528a627fcbbf80bb0172096c1c08b5f273a151ca2f85272f2a25e4ac7926ca7874fec2ff5375a6ea4e169c293a386320c5c60f538597e60c6c6e25375978e0c5c6854daf8506281412d4cc9a74636bc5b095171b6d036e0a8811101b60e74644938501b64dd4acb8455089e054408881d1128a0e746448cc925e603bc54b82c30b064dbc17893c302325d141ff4cc981b64dd4acb8151022225141ce8c89199216042c496ed2a76039cbf0537588aa036c4a28151191219e4340979702220e749ba9385940a4bcc19b834105014dd6088839d19925ab49794cc9836e0a0ca29940f19914d6e21384290b024c5e00b8208940b0a0c19a828681b705446448a0503a218e431b86d1073a4c5c96f80e7152e080c33f867701b54c5e6448151140a024c0e88099022a18e431b86d105e249561ce867f0cee0d149794a05889e0544644863903a218dc368839d262e19fc33b86990e9a374c92a935b25be07fc502535b9912054431c93170cfe074431b86d1073a19dc3a692550d320bc49e18a05940a0d0c13f53179912054431c81d10c6e1b441ce867f0cee1a643a683392cc54bf668a837916cd4a1e5cc8dd106d63522502d34d0e0e28147745255ac2e58f400f92cca3b3146c2558a4a928b5e9c0a8c151128a618a6a8cd5106165ff2812c319061e354a4a2cc8902a22514be681b70132024c6cf4cc3930213724a2c151036e322466180990126251422a89151b3d2d6607781a081b71d3406c80db19120264049809b0d9e3cfc537891f262d250e4a18b589ee337143548dc69b07139c70949498eea1ffa4a2ccc302a2657c22a80db1226619c9c29172927b2524a558944926f24dc49e830b1289339600f814126e9338e5e3836d1841332605c825a998736840a892f8997b2f1c6108bd717ce5f9c60f4c378a5e37925f6c11317da53224a1d77512852fb63a3898a97bb34646f18d851bca5f9c6ac4b8f97ba30dc5e68c352fce2fb20abd4d702ad2d764798dfd16ee36c43ab83a6969f33946618ce3197a5f9c6644a1d8ea21aa437349d588ae377a0a8c45702a211546ef4949839a405c4ab46bfad52005cbf241998a16150a0bdc94919ed05564ea8d8282a31afc0aa817b1912026c049809901b2018c53781b7089e1154a678309005603340a88f1103420664116934f0ca6)))) (q (q (ReplayFast.packedGroup 6 0x48c08792d3053e0e644a390c928a63ffe206906e9eeb0c4cb7f4d4197662e841878b9e9797303c5ea830f178928365da8a0d175522561fd80528ca72f2c69884e717990c46941943c85ff1d7c47742118422244a165c3171b6a0c6c684421185fe08443008fff121617349dd984f277e16bc2d88123031e06bc0dc8f750cf21a046a082cb14264b5c36992cb325e1d349a6834328050b2e7ff8ae10f8a557418886e10ca6424416588949a830bfc300867912161734c278123031e06bc7ba81b9277e3ffc8e8979726de4a6496995d9002e006412c96371a821cfc16097d29eeb00acb2882c5280650f217fc91305fe3ffa63dc31718f6312a3e2c8bb29e60e12329c21d04de3fea188cfbb043a40d217fc90b0b9a613c09181af26de0844a9d912b2ca2014400b962d05fe64f42fd939321da16bc18881fd2a36095c9498c590922239463d8dd5227245e482287c522d50c46485912b05fe43b42e685fb0b5e58b49b782112a764e4cc9e984f024606bcb2880172722446c12c963706225054849917b16d60b4419a915285ff242c2e6984f024606bc9b782112a7644acb288051002e00340e6962d0be2194c3a286750cb6195453a925d1a06081c17f869505724a4c47283851ba9194e33e890b0b9a613c09181af26de0844a9d912b2ca20144b168f752a3658d43294f75a256111c48585cd309e048c0d7936f042254ecb28962d2bb258dc188840f0cce18d464b8b2b19262aa4822917922d645bc04484e91ee958dec338ae09bab4a2c5b58dd5231944ae485943d0b9a4dbc108953b2256446c48585cd225617ec2d790ed2c5a4dbc108953b272650f4969984f024606bc0c781cd058a58dc206951b18b251ec5af563795c222ec35c955d0dc2128c1c28317049a2d7c6e6512b921650f496985cd309e048c0c785f12c6e196c2e681cd0cf6005489586cd28a158de48592d32c6e1034a8d8652ac6f4dbc108890b0b9a54ecc278123031e50f432d92b5058a06bcb169635871e22eaa3dc08128f5318618d830d18c158b648981b90246043c98792d3121523ae4758d30ac4733941c6554192f65502b0ecfc32caa3fba7ffcfff22e543b62d893b0860b4df41ff96bd0ba60c12836d0ed04de41b2150c6630541584636886ceabf700ac05242a181920a82af9d4a50b295786572808b16ed57662e6997aaba31d342e786d4ab9b005c0a3869eab8f3fec7e1826f1f752256aae86b90946502c44a8689212208747f455bb8062016a906c59d0b464832ad8c40d2a3556a6b9f8dc2a1c30d040a34a69900e1b74534500f8c561d4c8704c23ad3e308a7ffcff5043a427a7e3cfc7201e0b4487f8ffeab4b1a7ca1e559f82ba1a7a2ead2cb2532136426d85d52e9527061bb96a10e562702acdd92f040a1314103811b2dc9504e3279412ab130b2c84850b7b356430c16a90f09bab0b5c84a4be3a16e47d416c920896d74a2c8b44b4bae6a30721accbe316960d642f08b6a9b0360c46e3435586aa0db46cb4b6b96d636041b38dd4a9bb562ca6e4db39bca36a41b98b6e9af336d42f08db2943f30445f8835b17c9285e6bc988d1a45161650b8585143d0d665f18b4b0bc20d62ac1c99d124147868ef90d0a1a74784869458584e2161263acc75117a32728f0d24d05a24782abecdbb1c320db46934d4792ee342c5a183731a6534562b78eb496932d246a38d15013e35220b7c84d02dd55e6abc82d923c70b348f15579a1b20b3c85652118946125c908497792ee371c1bc8b6292ef0dac4bb4b6b86b22daa27dd2f70ed626720b7c12d09f5058e0b78163034105ae75f851a82c305ac0b081a0a78f1d149e353d98aee4f625acd5a1212503ae0758b58aaef00ac320557597aa66c460754af8b3e52bc0ec55738506533c143555f8d1256c2aa9c82f29f9553e30c8426aa9b16242135547ad9a1624cbb450f8a1e5532a95c725269948a6c00869501df03bc0759229057d54a66988bc50bc23482641c399075a0df464154fda1324274b479090a9e74a4c19a88baa9bb5afc1c454d9a12a535ead0917c8c3b1aec8e146198c321872a46c25d291912262808488932b26542cf9610a99f09041c4515b86f60dbc68b4c71a136456c16891b085872814161498b8a6e051a339c67313152ca65948c70a7c34f8419752dd873a4b72a0ad16b21265054b2a54cdb202235c2a152c19d7e146404192c083ff09140ff54aba8024e2c948540b806e502aa50c52d0a562deaa4bc45908865e1cc808eeaa91b43249494457aaca115a474c58311d1497e24c925e867f0cfc602547ba522117aa1fd89f287e465425291bca82b50548bd545d84fe185c490543f894612848cb5243a4863f748754a37946e61148bb86dd22f5508624784bca81700d481a53fb9802378c2f08de0a78754d46245387970e17845c452fda12a3f748be52ed9c2e30542f08e1483ff07fc2ca52878b12659a92ac5e115e51ebe34487aea44f13142eb89c4a437427c828826b230945065a18cfb1a660d9c5fa45d985e21a642ec4bf5968634b45fa8d32a22b374cacb48a9a13e450c82888a92381437eae4808f00d64502162c2c522290ade0e782b699930dbc86f4a3386c228ca483c4e5120d00566ff8014964f1abc6644987835e261a592d7d5189d0d5e1ab8b24937726ec593435786d20d5a89ac61521cd) (q (ReplayFast.packedGroup 6 0x5054168917a960703dc07e849104961734015800b0cce055c12e8b01136e19e434083010c0a45e475a916a9603055c07e824b0b9a613c09181af29124a1401592d3040e005c32d944921ad2bde57b8b031602139458249b78cb64f0a0ffc02b001607fca0148eda456484c24e921e849723b4a44815722e62db4c3392df276e1b3407382c300720b2c3a2873f0056002c2f8824b0da123b6485802b001626dc47685b13256103c33c86812f2e2fb4ac749b792164a1496194890056002c0ab8bd916da619c2f885eb25be4edc9be86cd14ea165439f80e711960b0c07e824b84960282476c90b2b5e23b48e892672b1e124407b811326fa4f8c16085ff0b5e19e43408bc51f8e4414ac692fa91db17c448592852b5e4dbc2ed802b0016055c33c8681081a30a447689b6985344049be8bed2bee4c0ccc68bfc982f4f7413b834c980709242ca4bfd978e2f9c58b8c2129fe306a125c0770496188a5fdd3c50a852f8e32d8f6285970b2c5f88bc50632303a5ecd867325e0b2cac7456b8b4a15ac0ec4b6da3ba619a581c4e909c62c0a476cc1b183e305c0d596fe91d734c447688ea88af16d4982415796da055c489845717662eae4108a3684330064ae6415796da115c5d58b6d08ae055c20884452db64eac10c8ba8976311dc269954e9757244c5d34b6d82ae115c9b792850376048c504810f25a6242c5d44b0ba2d24a2ca0a46b796fe022c575445782ae115c35b81bb1616159c3b286409617055c1db8175071d2a1e5488bf11806239c60646b782ae0edc9b792850376282435b9636941716c41f146b782ae06ec091810f250a4dbc50484572b5e0edc4a386bd1abe05c422980a48b0b2a440458b14899b24bca8c445782ae4d949b792850376282422b98672975115e942936f02ae06ec504936500c6115c2668d5f16da45a2266c15700c611443208c38862305cc0524305a69e0c12108c4510c81055e2c2821102ae2ebc5d28bb306224be40888113277d0c460ab8211150e133435b8310899b08440ab8bb30b0a2e94ad7928526de440407d8bad1756241c5cf431182ae08445d98585174a2ebc1888b0b099a2eac274852d2ece2e7a266c491173e0dac18c914f216a12ecad091f082af1334abb85852b5e4a14108936f1762055c35bc585071d055e5ec8585099a0c44ad7928504224dbc0ab91dd2202619c46586bb17c634c45e88a0b1511055e88c8157229e16ccae086b70d1e4ddc465918497b303ec2c2831104220e3c88c8bd9229e37546984bd9899a56bc31e8a9b933e4db20abd119186a2c7c54d8bfd187a022c29781572a8528366f9906c921f243c25e4a01807a25ca2c2d4890c821336ad7928504224dbc50091dd220203ec266926f06a605c45068585175e2e945d68fe117552836500928524de05c4a294585a4ba55945ec8c2f17f5133650081af02464a14266902128a5133650080fb250a56bc9b7910123ba0c44108800b0b0a05c40ba837f0d76232c5c784cd141a2eca266c4cd20d630a42958c3c8b0b280407d92852b5e4dbc88082110d76232c2c28b9f216f42dc5f14585a292115c2c2526f8422018c61c8ba897b32f645fb830b179130e68a48457117509461288b5e940330e41c78a00a4bb2b8449886bc987328041a9925d06224a14108936f03724c3c9988123021e30e4a299283010a49bc5d78b0b266a2ed2937c7dd30a21af4686c6e3183d30e60dc93250e6a30e45d78bb316162e846868bac9873002c61c8a370f821aec1c68b5f06a201d4ab34d0d89ce2ed436381a71a1a2e7a836d5d1082130e661a8b1f18722a6ca128c3c899b1334836926ea1db219c1c64a0184225654a3d914921da0844500547bab2a018c108928308ae22ec8765393a0c6104222bd28508ae24c292ed25d291256bc942821126de2ec292ed489071e497410888bb175149ae0dc8d9ea0d749ac875826f20d5497694295af04224dbca4495fb176347748808bb0a257044ca8d96e5041540860b880632041445ea1f8c14a1db2ebc5d28a87161662d45da4f758056116a188c311274219f41884bb181f622a6465986722e50c4618890ed042222a4500d2f90222044c88b48a9a7260c4487685db04223dd48ee80a5252649745d78bb3174a2eb45d88a871616139c3629959140222a27bad0ed27260c441088f752256445a9c9c311250a084433394032726564c9498baf176654148a191c1213e51ec8285593a7264774afd5393a1da0c443338211222e4e4c9498bb3174a2e8418991792126411489c947b8c16296a88bd117175e2ecc5d293bf97422eb418984e722e54e4e015912baebe4cba188d12b25064e841885283839e4a14a298457a5f200e403a8a6e862344ac30090ed0bb64a1410889311eea477492e840f06222ebc5d98ba5175a2c2c27386c51402115a188c601081a64f40e795650f8a232c9db80fd01ee0c440fe947b00514976ad886009eeb43b430082111eea4ebc2fd85b12c6e2ecc5d28ba10626164a895c67d250a00ac49890ed04222ea49ba8ae09eeb43b42ed82112c6e2ebc5d98ba517422eb454381a91ee924c60e7803900ea573c5378930a1db08440dc930f266256540919325021e1cd43b392d311d264e4876912b11965714885909f238645cc7fa80432b2544ae07d962316bd43b60dc93250ece180439c9285261e) (ReplayFast.packedGroup 6 0x55425cbcb970d5237347288afd11ce38f208ac115060d293e52785a90b3e49425cbcdcf1ca638fc4738afe972b432c6a69218971b0b3416c900b044247ba425c559088a10449d584bf1a4e393c82d84ed1096211c3dd88071d6a404490b92eb217d2dc600c9600929f26049ce494d929a253a5b2cd230a622d021accb71220a0d645b2849f094249425b8d0c306b249a493a84a324952d9693884a524892a1e7ef8a86929b25345b284a51add2d964a6925f2491147e695851f1a591fa6c4d849f0942478c86c472196ca2e545cb87e90e4253245b883f51719446670c8dbb06b63632882d105093e128490c5105a456129490950d7a5960c9a835c11309ba1cdc835467383be4a6415484df0e6e19ca4a7d25b129e493424a9260a187489491884a32429421e696852d1685223e327888e8cdb178433650778bc24c7a836c13b0a2929965328e129727372c1b58b9294cb38546dd8a6515d541ae39f8745065d409e0bc813718492f3ec0d96392699273606d89cc976f2f3c5e68a89176e193cce940f181e261aa7eccfd921f6086c84350259fb20b3c7e24fe19a662d0c1b38cfa9d6b293cb6f40db81b643dc16691ec9c9f626c91591d705a2430a724c73f0e8a1d1c1974dd18c2a639a077c0ef058135be24d923a8fa339243e88e4e92df36cc4b74c7b98f65eaa0b1c1630a8d29d60b28f188c5f29d43174d5596fe349c70c8e112a2e384a68fc5770b02160cb3194869a13347cc218d08980730accaa8d3097b32f646018319061635ba661c03100861e0263bcc1b335a30525eccc031aaa0c3c6e64b999b52378c18c8d189607005cbfa4a2b80861704515413f960604fca448eb5046200ac0058c7717b12c0e5ec8b9904ba3ad43338b0297332f6475a8231291200ac0059077173231de31b863919852f6675a8bd8973308c4a44959725be619a1bdc37b18ed2d9e577808b17090dee5cc8dd106f62d9a5ccc37106de2e62012c1ab00492d665ac94772bc133ce89799bb1c6116162c28ba69987330cc334bb983761d942b34a8f9772526c5474c2f9ef249fa601cd311a1e0c4c67949419282300c6174fc7a2f245ac84988d920893ad633e813e9abf26f40d088fd018600a26a8c9bd034201e40144d41835e02548904ce394de014a661c6d125bd3296c338ef6920f313c64b8aa9191e31cc4838c8c98c336a46ec8ae31bc6376c4838d189873354461c4c479b8a409468549dd80f2277261ccd3119de0c4c6844c2f928257ca614cd4118c234c418a8c46984f5e649114c07930654025fbc0e7131110061ff84010b0257b25ecc23102ad2ca68138b2896db02bc6644b6b887a06820ffc1ff173e32945d24b59a3422b6258ccb1701162a4a582d18d23161c3c8c34a8582362a12581d16b220a45dc849898d0b8252b255dc173289904fe115813e950b031cc0a4a7f950a2aec53f4a75a5aa0f42266cce317e5115603d81a087f30fe494e832e83ff07fc5ff836917a10d961b296f083ff0ddc1b88bc283d70654029413fa91204fc22a82cb22e504fe0ff98772b2e07ac0ef82a926de04fca44928526de13340ff959730ee11540f5815717b2500c1218b19160513360ff98772b2e07ac0ef82a926de29d409fc765037604fc2664a75a9124a149b781ff2b2e61dc22a81eb02ae2c1432d94032892090c58c8de901f60e2453a4b1983be0aa4015800b0baa532488080512532660c5af945128ae606a582d59b1607244cac74a75942e45a222ac1eb03fe055c2088447098a4a6432d9285289241c20f5c1ff2b2e522496f986708aa4a1496181ff2b2e4b7c83b866717762f548b58feb220a45dc0f5920d0062010c515d3970bc511560ff959725be5224c33917303fe41dc2238451250a4b0ca44815704ba28ac46584910cce410411a8454945707fc83b841108a24a14acb92df29124dbc8fd815726ee44049818a2b2b2e4ddc1fd94890056002c5af84b3332a16e41c4998d31e5294658c8bf7184e502445e4a2b982a306c5f99973162d198660d8bf3162e306429188bc867f260c05040cb80f6032a0ffc1ff02ae0cfc22885b10eca00ac005979723a217fc9dd8a750b920f6c96383df0cc2003c14182872eb628aa19fc33f03fe0edc9b7928503762824c33433f83fe1144528857722e62c0c19f928503764b0cc278122867f0edcb6d936f250a56bc0dd8a092b4a0cfa581c1ff076e1d940ab825d09224c249b7928503762824581890b16032d648b54a5183fe11448e897970cf20edc3b2802b001617fc9dd8b01160a45cc9428a5125860cfe4858c0f180e139419f4b058b9617249f1811709b24f840c685030acd2c060ff84512776474433c876502ae0974ad78a5101ee4fcc1608b048cc31d949a88661053e09040c785670a6e1c1a15dc4ef23fd092e9f185951e1e330a0ffc24b0b9a613c09181af29124a140ab8b01268250f410581ff0be20b2c12585cd309e048c0d78b012682082ca1e865b02ae4a14a2481ff0af6598c2d885af04ba2c120ffd4030cb65124121948903fe0aec01c924e960352249ba824b16d62c048b94b6b8b62103c9dd4b038b9a00ac96982072bc6196ca24924e960303dc07e824b0b9a613cad7815704ba2c0c2bd85af0be22c044db959b11e619e43408b0516d60bf4b3192db0e9911568bc916b08aa44e2582d1532126))) (q (ReplayFast.packedGroup 6 0xc8c7a484111de23a2450b8f871b650a8631291e306b2212c13d901705320a6c0ca8741069e0a8414c80c50536018c6f99061179e0c9a425c35923c609fc120896108223a249439663064e4414bbf8745053f4cfc14f4359873e018c0a6835904f6500422e93cb23dd0d668f1814d06b209fc1209287142e59fc7f69189212a25641108bc486b3018c0dd825d27961044974844511b6175c99e993120c624ec4c3827f052209041218a0916be051c282815506b2212a8f1c22d073e018c0a681f323c609eca00845d23df06ec0bd88291ef24cea8f1c1f3041e097413f82410486018c61281551ce1477ead091de943f56847e142a1943e0a820dfc1bf01ba02ec8ff4b93837e077c1548b929f0f04e41994e71a2fa4634a6c84a323092e4eb7691ee94cb05e49c6942a8cc306fca0744fba8025e1c948414d861213ec0e7827904f6185c0a68b9328a601e405f845928a602ec5af945301765bb449e8da113fe3ba4208999714ca131439290170cc12e4e27d827b029a2e4c9888458972713ec0a693a704f651d20a6c4fb046a0c240a68b931f0e2eec7389016971b25645c69091059e429a5ddcbf1181a2a44a9f8bba9f0f05345c9822d1ce3077c3128ae31bbe37846d48ccd0ec639c25c9cb9309f6090c120814d0c2e09e40e792f712c20a4c7c383272a6a2d7a843cded23192e4e27d822d03e209040a68bdc8ccb546c630414d829a1d1439c87410e961994b84814c94a3425c8cc82211fdd0536528814d1726097427d82790822131480b8491099a53625c9c25d14a2053420884c5202e6124208845f07ea232a0a6d2c909f64f2c5c992c909f6090c2088a5125324cf49e582f909f6185c13d8279039e4bdc1848a65184a05326c1c775139929461168411331213ec11693cb14a22e4e0e7824316bd294627d822d08224f2ccc4876b03be0aa413c81cf0612090412181f113721aec22f83f514ca30945284a65927a151a528c25d14a21fa447590872485294653287219c2e360c707414da87e29946938a51226e0b9c4ac8b93029a1c82748c095013a00a2547d1952b42427a524c095184920561788e8c89f713ec40a809b012a09f40318a49045a405c600841108be0fdc6124a4989f62054414c1df055203d43b9481589f609f440a822d23c613ec40a9017045a09f40428309082248ec1f28e9102aa0464b1c8a4928d21dd42af88630f2e20a422488bd151d20a6a3488289d2309f412e8039024248ac06680d91d2225cc24894d8902b13ec926827d1b6609740ef82a908b24924218805110294936744827d00c610449e581df055249341fa845f036e036448f8a96a49b489c4e297a4a493018c12e811f24564bcc0728a96a48b0b64ad0919ca4775004b7a845e9d7313147784e9185523a4475c929b1cdd3bc684a8fed005e3bc240ad09523123fb48bf881525d548e6cc4822c9de342548c48fed1de245fa915cf7924fe5134090811f0922085c4c1501dab4248e4bb1901ca4471b4488250dfa73a58fc2c18a4a911f429c6a6919c879f223c97d82e72816437c1e7521fa8024d3c539987f0531486681a95a12091485eaea8114a42707c41164e4ba06e3bea71cc4932325372635787ea95f338e457c8dc911ce392a86fd4f121bd48362208410a3ff3a2410451fb82aa41e28f7ce8906653e1e6f68a17231913eec9b84fb23de083c191822d0d763e1c7a484111bda470c8ce8ffd239a46a46f484bf0bd134de0ef8205055234da8f7c27f326e13ec09083091f5e3e1c35d8e8923da405c8f78175222d47be2a3943f14a147b61048d37ab3e4d0227dc0f701fa41fc27d490f947a4ad227dc4fb064610bc1168f490822118a308d0a11a9a465a217c0f701fa03ec090839f2802418451e81f3256a248c13f8b5f0c2210bcc03838889f71dac07b80fb023e0484193839d04fe0e2488d84fb202e4c2c07e80fb250e30049b6841108be10e421f8d3709920fd41fb92c1121d13ee193839d05e20be49e284f909f544de85091c504423fda27dd28709f6150ca10511b81ee03f48308a3d03fa28240a08b5ea1974ddc3a3906aa0ff30b4a295079a20e3fb4ac6917ca0c30a6406092ce9f0f5004cc38f868ccb19942084f87a81e446a75ad37326d9362675a8f8696f7568c6c4980b16f536261bc835f1b1140de1cc839b02a93f9658b837918413e1e16c902f042644da75ac2d9044208547f24217842e432a527c5d520fd0f1681b83c5218e41e485f8fc92a5e3e1c75a43c59f7a293c830417b888a449a0aac17b2b7e0f140aa45d1898a08142e880490885478e6008db31fbd20a62af88bd105105ee1e2817b2b7d475e1bc8bfea34341ec22151538c9e21b269bc3f701ee03ec5af80fd1a6e050c2a1512f96be050c491507b818641ea332c99d0cca1d32830c1d92b421ec490b911f3006404281bd0372b424182896cde11b522dbca238ccca20b618419350e9a82e11725b5d69b16d5408e72484dc950f408c24a84a3150d018603082bc950f44b410990e885430a84543416982d2057c0d04bcfaefe2f3c96550d9afde0682281d8cd0a0651944a750cb9dfe568475c50c3810619126b9c6dd1ae5416e2518f609a6f0fdc22084391a6d38fe58b8bf330d23072447cac11a1e32e469e81a9111d1fa671e87e9139938f688290c29b9b54746ab8d6f8d3a) (q (ReplayFast.packedGroup 6 0x11142068737022e121c4a68d27172e223a381c153029a248430986172aa20ab42d695d330564a1cca18ead04fe027404a82290016625c12e8703261214f4c088737081a12f4681848e8e071c0c88c8173287d268e2298df482a7054c3ce814c82a73a040a682ad328608a40a9827d26c609746a3870282a70534ca1832502a51c7680f82d12005054e38e814d055a650c2d6825d250e574c4d1822907121c942068153302212f4acc848e82a7083c9d283231aae25340a98d2693470ab42b1814d0e3a09e4ca1840d134612b41c4839b064657dc3b549a3a50e15141c483231aae4f124c6d0a72226084c7fe43cf9e1e5322156c14d124264cc0a69943029a0f3c156892101360264049827d04ba08a4756806314de06dc06c840d042e5c345af89e0855b0534156879db2662482156c79d079e09f404a809d1052018c156845e8f3b05343ce898c842f3bfc81b8f1120b6085a4c6c25d029a0f3c13d827d12424a1c7bc994306460b0495c815524551e761929942879f0534ca18325079d0abe15782be8f030ae490b476ba50e5274ac1469d857a1a741a74703a12a3fb46828e70879f0f3cca1814c879f3a041e796ed1b421c7413c814d0452248494399471bea1034b86832328a6355c05c8c250e060e2238fd075212e56347e143cf80161c7413c814d045216b412e86250612248474492872ba63d0c38f814907020c8c15f815d01ea05d452580fb091a25341e7471f924264cc30985ad2ba64a1c3b5800b04520e241cd958306463394a4e81130e3e355c5af835107f607aa38fc5470e4a5e5429391c88e3b51740a6453f82aa53620dfc1bf1dfd0fdeb9d8e2c855b309453789d0852f149c30841c199c600a20dfd5a11d5d054e97d943f26ce502cad08fc3201a1e020a6c14d07ee4d8c0e0827d02a64c04b7684531d1230f40df4153829a0c840a9825d029a0fdcc4b936304fa09e41be947903821da43128297055a55d480b81c1073214fa156d36306fa625c15686bb1bda274a156ca91181a304458a8be5180a1d4c0d18a32852f0e6469189a713462af46908bc519de2d0467c8753202e0a5c528940b131a1c74248965507a63f0c81a90911002015404382ac8e3b2d040d18d231a362d9438e4153829a0fdca3c832126c60df4c4b936306a61da43128309082211149d483e52532147480b89b915121c7cba48beb1526068c0a9879d0f46209445b8a7b166e2f7cc048bee94f7308c61d471f93722a246158a7b0346308438f88b70f4600745f34a89961e2c7a53dca9d15922a2c53d8b27151926e66988a89161a2f445e0875103461c7214bce8d13720a5ca9e453faa5a14dc744845d2802086410643f7829a0e6429f827d06fa0eb41c18321064a0fdc98096ed264e1ba21fbc463029a0c9419083f7141b4b1480b43f7829a0c94190853f326e0eb41d7837d07320974c2484111d124a1c22f83f5241a0fdc46586d5141a26748978706962330445888c0a987b0e6418f8bcd866608b25e4c4c5202d2eee9629856976f2edc5e64299947a0a625dbcbc917a25e2c29591c893f307cc01449b5987a30d42978b1e8a7f053429f93571d121ce4190997113f209ec04d9429040e405c94399710642355c4da8bfc93f3053429f92870642355c98093570e6a09fc97f96ed0c2e01e4bfd453f88c60534312832132e24f4c74492871d0214fca4890a9040e405c9e9873732e20c8403184111aae117c46b83f7271e306c4fc8b5f11d62eda29fc14d06424f4c39a8737073206e4cb884112532117c21c844107ee4e3c5dd80fb250e018c93c960d0a7e29246bfc063204d2eee0a699710dd12e4e85890c7059e43ea4fcd901299a360a4e2d0752caa4422374d01717f919866b38e2f1b225f9c71842a1863e35fa0fec75b0dd1053674081fd04fa053415084530cc227140dfc1bf12c127161918b9304590a860fe827904fa05340dd825d054227144fc89611a324d9c744820704123a6417880170d3e47b40ae92fb09220e24a0583d306524f144009951255a31c49b893fb228d27e615089c5029a07f49438e8904fa06ec12e820f064608b491c8d19041a3a6400680190d3e0b0497d815d281603fc24895a13092429c8518fc32bea42624e2c2a103fa09e4a00845c854305340fe92871d1218941848411088a418c1509239098a405c425838102ea598c4fc93a8854306ec2088e89088a418c943800b04f227141fd898707120a845dd906122364ba25ddce89138a435c07492870c4a0c2424693c5267a0a6c80b86471c7d0a861c4827904fa0c8c2178d57278a15149d29907275107f60a682a108a609745dd809b1be607f46d98eb91fbe4634a6c8bc50d5e30420fecdf300c60a845dd8099012629bc13d814d2dea3e1c5af81fd064d23fe90888fe9f0f06ec7d780d913c137ce1508bbb01360534229825d064608b46d98df31e923bc26f9c09b1b66077c15481f324912eee0a682a10376037405d80b9127a114c33086251b6644b2150cbbb0542097480b84cd1ce12eee150822c942f5e548e1499ba68225cc4cd80fe927743bc9fd910e8a072604281484b9c7e30743278bbc854305340dd82a106b3077c154811f007220a419f42a1854205340dd8359098a104468c81df05520c2413f823517762e3440a82f106824c9a1acc14d0542077c15481bb04ba) (ReplayFast.packedGroup 6 0x63cc9d5822c842f59a410b83b5001618e431b83f9024252dc19386d1073a047c33f86770cfa111c96e84110d3664c48828153068a2fdc025834314e6269413f469b929e1a6c9d78dd287f356bc09f867f0cee19f42238411251a4a641fc9070842f59a41da8677088e3c3c33f86370c7204847a18c2f268217dc12e800b045a09fc10b928d1a2217249bb850f25553d0e1da85f71e8620a41164f4381f203d400583b51e1e17dc208822d04fe27e491c4f0f8bee08ca5dbcbb71a613c2e34d8dd29e0734b4693852b1a65360eb3389cc9a230a448fe42d59a22360c16a82d321ed0d6e5e08bd106b62f0a345c68b09b51ad638886b49c93073c7244c178b925eca37fc6ff182d38fe39a8e3e987b012461e4eb986fe52ca6fbc4b90d752e46a638b908c37065480942958c360a52520c1d11bed256e005802b14810f9e005802b12b50f061e083e68717005c1c54e99873648fa39dc1cd0e7515461cd85509d1b068ca2043ef877a0fba3edc7450fb5398679f91d89b0f186c6c349e78442279a4e1c7051385278601c89e08d6b168435a4e4980fa4202466c1a5119938fe3a094ca99530e6493b4b239b362c8a597ccaf195214a45974e2da24e08c2135c26b212d3126624857b27392d4e20680528d17064c0cd90c284d745f4135904886eb61f4345801486bb3acc0bc435786ea0d5c1ae8b529a0f002c6838ffe89af135c0d043b5876a190267bd0a7231a09ac82c4b2398a2312c62a997316450d8e1ab8cf706c6312a6f9c08b189d0a5614a979888ab374422a99508a3f147c6934d21859e424256fcadf25690ed652783b51baa34c46909943146d348607a822b1a421dce0ef82a90ee5360e86282d7246135f66998d0b06b633ea31dc2431b3d172639b8e48876b0ed42e481170b6a646431d98250c2e09fc7bc803b06b11726aca85c896171034221484b92264ec448545c9839617246ea8d7d1a61172642581cb161637546988a370b5a17ec9d885c925bd2c2e4259867039609745854d2383565e7a688d0ab23ed212e42581cb1ba9212e0e5884b04f63482425c3b50396348c688825d0c4a08cc13f8f8d046634b4698820f185e51342488073069e212c2078a8e9097139cad8884a9afb103c51b49b9973619144dc4d439ffa56348894d2383964a14119822b0bde348c10695e31a41348e2fa928703e927e612189f89a4351741194d1b8e6e60ba3b5c411088a101a281c4ad0a050ed61da8a4f26c90ed61da9943250e3a2400581cb1a361cf40dd92850246247c088810f0ed659a45af82c11a411dae0dd84450ed5346e0e583b5328606ec74493a9088a346a690c2c72baa05548a78d309a37595c3b5d39302450ed60dd876b0ed20ed23b5d1d303764a1c0e592852b5e4dbc48f82c10ed61cd41a68155250a56bc48f928705824dbc1638d31229e17d40fa945a8ed74a1c8e98e892db61b540dd81232b5e2674222876b1afa4e4a2c5d09f0b16429a688c1f1045503ae07582bc96ab2d54a8d8f7d09f13406207822c949f045c2da98f901f6045c2da81cb2cae54b41d483991a020ebc1be863b1d124a1c4ce83253286293c3744d01822e072c01e83991a023416050807300e2249265dd1d5243a0b448604c0dafae2d8a5a3c4e909ca3872425cd111976350c4259447168d2c7e69684e71a51240e481838894e70bc415c8a72963b30342314b1b963a2c7c2738b1a8ba34a6494885d09a074a8c1164d0184fe185c677cd7d022d30ee343868922b9212e68096a71a2110be204951a839733bc07d81ca86b3002c20491a108bd072e08b81cb085e16d4ca041cb822e00f4677842f01ee0c2419381cb05e2405c2da8625304a3d8c42541cb822e00f42da83df19de10bcb2b800b0812072c8828b270e6e1d1430a93a908be132422141cb822e00f42da83df081210bc677832701ee048425884912cae002c31283593232609431d8e890406185c53c827f256a110c1a98209187600fc0e542039a3a14541018ebe99c7338c8e24cefacd2045a624d63f0276437a61ec2910409308e7fe8ff709363fca217c42f2bca045a5f7c1f3189110be08b803d2cae002c2da862507c60ea42488c2306a609f413c80f7064608b4c8c8e89250e60942178d1d05822fbc91c8c3b007e012422181cb839647348b391bb235246c48e48ffd0d1a13d468141cb987a33bc7fc9055005a01ac0e54d038982589267cd0a319eb0b448b14cef8dba2bcc6e28e3311ce382a671cff721425b148d14c3da35a31c4ade4c3ba386457c84f91bd236646ac16884f51a55308e08b85b50c76185c5f5822c981b10248374bef989208325f5c12106b209fa5efd17f220e460c4609154972f462436e918c96cb3ff436e8ff8839747148db9163039646b2538c0e914e1213e1548f03109e3c2a593d223064d2c5619b8388961f0e741934ac99fbe536254ec6dd13c50ce617a83390e992a368cc95a12145223e6f6888e95174284ad0919694f70e6c15e4a3384860a624dcc73720450a7e7b199a5053d269ebca90a68b17125c2c549a386d6475a0a6c14d1e9124863638cf48bfb08a42fe470384320822156c4bd3022123a0a9ce61064d0536a00921f269e15dcba74117855a05344d1814d0f3a0ab40a998970e06053412e80fb3286083c74083531242184c2d695d330564a1c31281752822)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ce423d890f207600a2555c0fd023e03ec22384510922150cc80949f155617dc10781fb2b2e60ec49691fa955711442a1811f0242527c54dd90102aa07ec193839d067e0a1c45d8959189d29fe53d93d709f129eeacb928d060d0d561aa8d8093b3276483c4a75a56e2eba3aac7550ac10f1680b88bb2de60f12539cd1d0ef925064a08d3114ea1b745394a75a1463b548cc4a73a33a3b548534a57aa36491a527c25f1df5283e0f89510936b16741e649a3835e35fa4cfc0e7042d25768ad8b3e925b08a4893470598d632b2376c6dd19f107ee0fd85ee8da71b1495044d58d4e609a10bca7b14ad07ee0fd85f70e0a19fc33b844709aa085c191841103f608b402895eb002a5a1c9b682111d76002c9dc892d20c61b4c3a684d32c1e144c4a68d57130e0e3c6c18d268da75a1c9b6862500161cfc376937701e64f044c393a5071e1c940aa8e3d17ea647c4e644d5802a5a1c9b681fb0bee111c33b867f0422104475d800b09aa08b410b95eb00a21d3436984d3125a12f407d80fd12b9135600a968726da07ec2fb8411088e19fc75d800b0e86184c116821700a2267c25e8bb108ee13543ba87070646268a4d3d1c322be0b4484f49a3a7722d7c07e847b02820934041499f83f617dc20880151d76085c39f8447042225b683180fb307525760b585429283465476a909e925b62ac30a95e708551dd6052803914e91c1619281fa8d2346c48e484f523751a3e625966f18a90a6ea0192d9053519d6872895d1f9d0c0662e8c9f19423144bf38c66816f02bc05b8aaa83f7005432080152d0e4db433e86770cfe111c22881fb08221a3c19386750602445a33ac2e3161e047c09080152d0e3aec0058491302203f407d8f19071e19d49e582f914f200a44ce874d12da2822347c3090a3a2c3c2819931202e40b233ad01703fe0f1458c904683f70054005867526da3ab40fd863c8ceb0054320867d0cee111c19080150cea08441d783ad07323aecb92811f08222834a4786910d1e4a5c07d9991176e30ac381913d287e350a381cba3176a2e84bf38bb28d1f5a1c1c6868f0e4a1df4368c15123911a46b4381750a060e342a1945f0d1f185431a84272c2e1c146724301802a0c0233ad49f0bdf00543204301860217bc0e989a68bdf542c89b43019e0644da08cc20b001a00640628867121d01e61dd83bd246d005608c8079060208ac0ef82a926de4a1411985ad0bde19d48e981bb250e0054199467580f20c049438119250a08cc5078d0686030c0408b4079823217dc03c8232865f2fec1c44079823217dc11681df055218dc31c800b0cfe19dc03c93af20d63c2c1974079823201e4b34821680f3002c03c81190c7218dc1a185f7045a077c1548451064609e412e867f0cee4ef4347838108122fb434885430ce91a6e7e9902b05a24012348c705028a24bc74c43438bee0d0a347c3252b65183e2a4854d0a9e390a08cc1190cfa650a1fcd045212644e48b7860f22d5046608c83f912263a0433dca37183d0fe633d86370c7204640058f3b07f119ee03c811929120e241cd8a9b023201e4a44838908a218dc31c825d00160fe4b2b83a90812562c33ac77d02a646f2330c5170ef9046608c99430cfa04622ecc3892c220c9a1a2cb1f1a61046603c811907060d140e5ce8103950d1600586390c6e01e408c8383064e1b441ce83810cfe19dc3a680fb17ee1a6cb3490cb251a2c9a08cc1191d02293c08cc6770cfe114431b8639061201e41a9800b068a0e2419386d10d9e4c1c9d785430efa46f489b811918350d1633b867f08a218dc31c807904f21894005837d06420d142049669007a2fb407b890f17fa405c62986ed30a64504330847daac2139c6c78b8129fe388a1dac52f15e90d1603c837d0642114420892990dd10c064108a4e840724bc106407984063a0403c42d58bd6175c20842178bee4a34116420380f2002c9b686910d1e1aec25c93d90b6619fc33b8451133e1b3c38b839908fa03ec0aa877d1ead07ee34885b30cfe19dc4cf92dd1f49054e8e491c50dba338a08cc7ff17f101e61da949f03f60ed408c95e304f601e410b86370c72002ca26807300e2500c10185eb0cf619d4a1e894105aa04840a942d58602242caa48bc68407080c587892484071144ad783f9096212dc83582d4823307ec03c8217076a18dc31c800b01fa03dc13f89a3064e04841ce86d1136e04642f5867b0cea24b46e986cf1e7e1a643818b2682330ed431b8079064e18e410b80fd01ee26dc5aa800b0da20e7408f812108a207ec33f8677088e18d41a284b1096e10242ec8b27040626d472789cd0eea549408c8b96936b596489b865323790d161ce8411251a0d146a849a380f20ed422881fb042e18dc31c800b2b5e0fe425884b720d619f416ac91314e60b5485b8b1b136a268c8a74a739a622c345e18bd106e6453a0fdc0fb042d01e610b8a7309620ed42fb840903f657dc03c41fb84f6340c5f5823280f30ed410b85f714e61144223840901f619dc33f84b7096218e412e800b00f20e6cac5963d03f60c2419190ff14fe27343ba81191de129feb2c8ef1023229fc45e8cec83f74dbc94282311282601c0fd8b5e80f3085c07b83b50bee29cc1ec86370016340413f823303be27e41548ee9285601e44924a73876a17dc10b86370c72002c1a1c4470822) (ReplayFast.packedGroup 6 0xac1a1405b86ae0d8a029c0fb03a2054c0db80530246043c0868193152e16342bf92c708924a8c22993e9265212c428a805a83a3014c0ab815300a64a8c1194153836e237c029c0fb00a5016e0318353039a0742029c05b081e014c154946f1f5d014e07e80f702a6018c83f8c2d00b610242078449096e114c1eb84b1023e12ec0db80cd1246260c0538b5f04ba014c4b6806300560bfc2c08201066e577c3be958b10e50cde015890285ff0bfcaef877d1c9218d428942ff80c6240a0a9c05b0812103c22484b708a612c407b80fd023e06dc1a982ff02a603647ad83371306547452082f100a5054e1a984b100b610242078449096e114c07b80fd023e12ec0db80cd05fe054c7d78983014e097413e84c10bb22f1c80b81cd16be00fc69889d30d9e2d9436e8fd521451766c298bc689830d4c17f89a70982173e4f489d30dda5492260c1b71306130401f894b005113060db80a704fa260c24880cd0981054e07e80f7096e12c402d84530892103c1a982ff0812047c25d8491036e03341078325045a07340ef82a91306029c5af825d007e173c2ec81532cb2562c1c445d9a37e457c84f91c313ce3fd22e7c27d019a269c260c3ff0ad21b442ec85cf00021dfc3b783f1098249942d092628da3167c2cd859921f91b3e10f90a50b32428a247d0091fae0b4481843ff80de000497a95530efd0f9e34d848f08fa00044f883bd0b7e1eba17fc1b701ba5bb483f80b9139e073428a81d1845a405c4ab83e712020bfc4aa405b896212dc07b80fd023e06dcc5681d100c641fc616805b1eb61b4414080a680b703f407b81d100c641fc9638579254612ec25b98ad0962047c24881b707fe3ebc4c18b5f1a3200fc963857925461b3c9b1844d2652016a367c9cd171a47e21ffc0fd01ee018c83f8085185a047c18481b7064a08b40ef82a91246260c05381252bbe27e4a15958b07fe34622f3d65913950ffe4e683a713321d3c2b341d19a3203f407b84b7096207442f381b7023e12ec9518933258e15dc2bf89c31f5e260c5af80d912460494042830907fe1b3ca96856707121d3cac583a68d9f57dc4df43ff8056014480b86cf2a5a113486b83fe8d9f1164367958f134d270e06c8085023e0c240db8325045a077c1548923130604945af80512bee270c2b383890e9e562c539cd19074f2dbc1d38c0c938734644dfd313134d179e07b80fd20fe15fc98241d1823e06dc0e88f5b066e179c83f8c2d262a248a499c0fd315a12c425b80f7023e12ec0db80cd12664b1c95185770afe26fc7d780a704ba09dc54b89c32a5a113486b83ff12d9270e01580cd08b21b3c4f489c3244e272e4798ce89387405c5e249bf836e0334bd3822d03be0aa4053825d04ee05344b6c15319d113fe27f848e926741fc0e781cd2ffe4a4c4bc838f064a24ca496c2f12721240e744991914e51ebe857908f21ea43dcaaf877e866f0e6c0e88337185a249202dc02b019a27349fd8b930bb200bc02d8db30efe32ec9108cab23b51b467ad85e7124601f487046cf8baa2a1234ed58b2716096438085128bcf562cb31857b07bd1766803902e8b9f437492c82d123cd13fe34d847d0b7e5d8c857908f21ee1ebc871448fa1e649d416891ea88fb479486d82d124ad11ee8f4926d05a243aa1e2c3992dda4c0499342e385c623d46bc43c3940a3d446d74343afe60372171cdfb0bc237e2124c69d1aad07ae0d2892682d72cb459741198d8e2b2a065c0fd023203ec7ad82e301960e241c78121023e07ec19f8a04819704643b380e705c60c8410b865b260612f415e83ad08a23d6c33c93470822032ca2f4119823207ec171800b08a2111c0b584bd302203ec08f812101fa0e241c7839b067e07ac2fb85b9082248e41418245068507ae07d838f071203f4090811f064e11ec2f585f10cf21a042ec8249050505ae2568175065e18d44814119864a111c17183ad08a21d9c1cc800b01f603dc19083c30bd617c433c840d02d612f427f81eb0efa1b444bc939125d20464ae641eb88ee3cfc920416b81fa047c07d83530612002c28e84ad0a8657dc79f874d293a16240f5851b28be05ac09295d9046a0f142e7847d091d173e5c28aef1c6236440d189ca891f55843ad979b14722e2a1e2cd311a662d0c6968751147107ae284842b00f624920b5c51b03d605aa1e1c2e3073203ec190844708a21d9c0fd849100161044c3b991527ae173c32a83c5078616e460b43c388224a641d68399080e26f41e1877d202e27a44a043c388220f940a283c2878b0e64208876703f661dc2e783e527ae565c17183ad01f60c842238451095a150c4b680cb28be0f0e5fe8bbb068a11f45a78d671c3a0f0c703434f8d9e2fda065c00b0a1224944de84c901950b8e0fd800b08a2111c07d811f024203f407b848f1eb60cfca4f82e306464c0c15e82c1097a160c2c4857b1386150a171cf5b08a2124419382e305e20bd41e28543097a4d349a2951b07f610340149877028235441a743c5a59a26fc20883c5028a3544b1c43c5850e0f12247c48f0bee083ca4f8aab097a03ec22384510cce124449684770efa351c9129215246240542f3922c925b083c4968d4720f1123ea4f8aab097a03dc07e8121023e03ec0fd800b064e0e7423d86790d0210344c0951b1536123a23dc39d082229ec53f84f907f6)) (q (ReplayFast.packedGroup 6 0x36844ff83d70492190445d85470bb109266ab80e70b125e6412445d996461aec4e687e92a2514fea648c5887af0f5c14bd7a700a606dc015940f02a65bb42848117052e0a1a284c40f31f24d4c1164297836e054ca2980b92dda1124a07825d041e014c01581170a120a0c31a975b0a320a5a284c0530a8d0666021819889ff3bfc6a68eae89834ed4375448faf0e174223ec5790995024e21d80928853110c049c07f01261c5a0f5cde3199a4fec6d48de116de193c18e81ea883f014c35d440780d6107a171c2e31fcd0d8e029802b06c50ffe1788e652bf10d8ea1d81168683516c119432fa6ce4bec3df806e85d3460c8c3917d2c3e4602127d78d2dde315a0ebc3571bda275c91a412fa7ea4d22053c1cd00a200a204fce4d0632372a049c51108590166bca8d5480a703ec02c8111036e04bc1ce898300a6124401580cd0126027c12e8099014e64e430080f716be30b442d803f024617ec9918597081a5c34178832f2c3a066421440a780a6029c2088059022206dc097839d1306024c04f80990892093c091802b022e097424880cd21aa075a127cb5f1482161c6ff84f9080d075e01f93cb202e0ffa053c059022206dc091812f00b204441ce80530056027c08b90d5012606dc4c18491019a30045108a5116be00fc0cc93fb1ff1027e02c8111073a04bc0db80fd014d024ebd38059813e018c0978053092206dc01580cd03ae0974049809914de01648908309022e03dc5af8c2d007e0d04206885b2e1a0a0411493911dc64c8c4ff8241049e4ec42cb82e908fa06641b18fe088fb55e47f04429ac3a3f5484b42e9a2fa06647e4901905d240021a0c05903ae027c031812f01262d7c029825d09224f2c1a08a0d15923f945e343ff951a0ffccae8a1e868304bc0eb8093013e018c02c8b5f00a64f2c116405980560164300805903ae027c03181b7025e026404980f7185a29bc12e8341085236cc1cc81a11802093c80b929900564d5c9b1873916f65124a4b44299802405c94c8ef0868304bc0eb8093013e018c0db802b00a6448408b828080b306dc097809f00c6075c0499121064a083c04c8b5f007e03dc616802b00a6045c537825d0922033414081bf0342093c1a0993332fa216c2ca85970b5e36cc02c95a103323f221a0c053036e04bc031809322420c941078b5f007e12446d980cd06810ffe84b8fef2536442202cd011217e142402c4341a2fa3fb4cae9188849f0d0407541d7813e018c0978053092206dc01581d7265e5f1c942936f2b5e055c8908947041e642c1ff84491c5a08ac9f8824f13ee61c48a4853e87ff027c0eb990b165206dc0eb95af250a04bcbe3894726de055c04f80632242083c07e805300560f9c11585cd27e21ceca00824f21d261c425c91491ce10f9e119815686c7409416682d920150d5e4dd835683af04bc04f8053036e047c0eb425f8e062e7a0ebc0fd014e2964aab80630922047c07e8b5f014e01d41548eff1d5e06fc46e825f1cdd027e04f8353025e02140298491036e0d8c049827d04ee44840e697cd121624040eb931d06fa2e3c99a896483af5f340e6890b126e0d1202cc1d725e201621d3cd3320ba34b21b1c09f025e06dc1c783992f8e4a14091936f02ae251ca22927b04561cd49a1838c868b1af4580409f8056014c04f82b5822e190204fc12f023e027c1cc92f30bb2027c1be83af064a03dc08f812f04ee0264049825d00a6124401580cd032a051cba48bfd056a2834c9c88e9327a4f6c42d840d16be1654010803f0b2e0d8c1d381992caa0d147e843a7874e3f541a290d0874f0d1480d4363aa3a1244066832fa5f6066403742b58c021164a00901718a614442e8409f813e0c9a0ccd5bb00623caa04fc11f025e176412e830900a6124410781990452027c0df92f2813f04bc13b8199041e024c02980cd2fda027c229840d2e1a2d7c2c8832f27ca2d7c24884bd08ca0e2412e8353028a1df41b1847d0d36011415a4363934225245a442b5a1a61a6cad08f272dc243d204fc199025e024c04c80f7032a216c015994d0bf22d7c2cb857b0b5e5c34af88389025e024c0158199329a2d7c01f97ed024a09dc107825d00a612440668329028a0f9c2268363097e027c25683ff019a0e9c0eb87b90f0a016415a43ff88523c9c7e78fc51f820ffc7e64429a19e433484690ad07ff4dc4b0395b4874f14243d480370f721e14404805907aa123a04fc12f010a014c0db80cd0ace12f43a78465013e0e9c260409f968634cc685809f1a550f9e22c8a8505590666107812f04ee0264049825d010a014c24881b7045a07340ef8b5f055200fc34f93cb00a20494bf68389065205140cc844d08520f9c25c85670e9e29cc06690a12b42407492543e780a643540978085092206dc066894107ce12b41ff91e123be3c9c7e843e78ace1d3c06683a709fd06661c48145024a083c097808500a60334197877d07ce12ccafb85e70332377a1f3c4bd08ca0f9cab88b488bb304bc06c812f036e1764039892307324f522eccf2f025d14265b4871c89831a6c3df90d287af0c941c74363a866644c116435792ba2cc219bd23d18f904bec31833701ee03f409743438a12549a097c325005604bc83f433781ee03f4029802b20fe073c031838f022e0a0a156c54305590bfe11681cd20fd07465888bc482a7) (q (ReplayFast.packedGroup 6 0x5c6c4e986cf094634641688775206a4dec49ec0fb1bb124ee2bd857716e257e249bc02b0b6a07ec33f86770b6616b42bb893b045a083ca308323127a621449b9086927b044c0ef82a9071e0e1c0d78139132203e407a8a3d066524ee2d6820f005616d40fd867f0cee16cca308323310a24ec49bc491126e250249dc02b0b6a07ec6304937933e52144ac4933a606562ca90492baa2251aa494c02b0195231e84888c72205240e33e98709203159c3b2845c88b33dd422c48df8ec20bb246ec8dd0ebe5dea46ecc330eb230d2453c40d106d216e15e82bf003e2b3a0f0cc3f03c22e7a11fc60b047d1fa601a966d295105dec1f81768f5f0a0ccca824707111e268ce95a1214d1cee0158a9288e71cecc248ff5232a427c107985b08e63f748e1909f1e220b644d39185119e0bc4bf68049124911ce2e6909f232a00dc2d585af1446598499198a92366457c333802b03f6038445391c1100218bc41786090c1637dc8d59143237a020424c844708e51ceec2998488e3b014c05046998a6e11dc81985670e7e5dda277c5f71bd21d94a3081bb0ace1c74277839b273113be27785f71bd21d940dd85670e3a518433c844b13021a6439d83890a8a517c31a93c48e7737a43b281bb02ea159a277c5f71bd21d940dd85670e3a13bc19194610056002c2f985ed0b2a24ac9cc44ef8bee37a43b281bb0056002c2f985ed09de165409181930336067408883411b0e500a277c5f71bd21d9433c84ef2b5e2602277c5f71bd24ff43b2867928c217cc01595af0b12002c4bd8699290e1cec70b8c3909dd1cee6d68dd909ca297427747299ef25a0a38ec5f71bd219f43b2802b0e3a1ca403a861e8e530a048a497b68e3b0a1c45d97b68e2f00cc0ec471585220b12381c02f2c051ba60e78a6f04b2095c51e899088b707ec22d46d1a6f6179a367d1631fd2088484846bd89f63b44216469b85f2081a30fd44d157650422f3d0351f76088482a45d98d3e236a2c6cb4b175115febca955c8a830e0c14343df807a0f7a28dc61f04ad1426947938d04a513fe9e3830687bf16c41ef447d8dba3912224c5b5022d107e9d98a350e9903be17880ee87af381cb278cd886c738dc3158e3285ff3234648852519310b8e3898715239d0a5e8e387112391036663987ff192502e626985d30d2e1b52048c39d07323ebc6524053883e016405c809b01b20244029839b07320d94bca8f6081b301640488171270102e69c080918172024402c40bb82ba248a05cc02b01b20b8c14b93a100b2534405c80bb13da309214bc29700b10b8e06c805900a600aca6880b9017602f4612858d2f9a0b8cc3889ec85c7045cbff40918136024402980f5204240fcb41896b127906dea898789192503ae19a80ea81b3016402981b705c6408406c89e085c70b8c02c80f501f225a483f429781ea03e414b42e38466047c02c80f501f20a5c9f682fe852f0164015809b328e41fa0f5c7290dcd075ebcc99a104a5054e2d294311e9d016602c815300a656449c0415380a601640a980bd03ae06dc0ce8faf0245075e77f825d1e220aa40cf8053019a083ca29927f01d23abc2d5929b1cfa12540df415380b2054c12e8a5903d6075c20484fe849303a44c241eba70206dc0ce812304ba0aa402980cd06c651c486a8eaf2536399a0ebc74729923c4402984531195054e02c8099a8de0aa202cc059036e4a14029912530c501660298059013202f62d8840f07b5026604c81d700b1026604c805300b2054c0ca80bd01b259a4c7c85770af254ecbcc9017017f4a4c5d4409980b2026405f81d780a606dc50040bf80a602e405e80d92cd211f4c7c409980b2014c0db8099032a280204cc059017e014c04c80d92cd20a1a05fc059017e026602981b70342514c086810f01322a5c2bf83e2817f01640a98053007a03fc07490d700b2014c1ee80d9017e02f412e805902a6014c0668453081259a4c7c8283049215dc31a851b2a76149c2a09017119633a206ec8bb2466099202cc1530056016430080dc83a3566451295f681bb014c0db81d700b2054c0db802b1b425bb44ff80dd06420f1449d40dd82a601646d096ed13fe07aa02cc05903a200ac0a993a108a6014c0db9591023e5bb406e89ff2b4a64f4bcc92931752616c6468c9309d2325a0e8c11f00a60164ac8815308a600acb7689ff07ae2ea432092012ac9016602981b703ae016401581530c020742124c0b92a89074602c81d104920c84cb08bdc849306dc02c8153281e07ae01581eb180107460db940f00b200ac08b815305060a1c124832106fa0f1480b81d08493014c184802b064e09246f482e3237d016602981b703ae06dca0784530056045c0a980dd050e02e402c832109960df41e2993d0dd1016601581170506112431a845302a600ac08b828706a606dc14196ed281e014c1938249052e0f5c47495a52b8a4e74c2d920712522a1c02c43d79792104214bc8cb177d092696589f509f1054e02981b702a6075e06c912482a7014c0a9845307ba054c229829704925e9c02981b700565bb46d089ff03ae61f4c508bcc83af0c9435d81d6865f045c1434297864a0e3c124d7a70056045c1248a052a3909260a98453041e014c35d8d19019a0cba0a9c2492f4e014c0db81532dda36844ff850884930a5c19297a700a606dc01596ed01ba) (ReplayFast.packedGroup 6 0x65ca30800b2f2e092c13584592a5a14dc25684db0da228542f887068da30e642ff86d50e9a4da42f8c37d067a142e9498b2b1552326464b8013192109ae0dc83990992110c0d08b6b00fe12f4286842c8497058c34d8399291266f43b3867921fe047c9f99461293e03fc15580e90896136c23d41638d365224cde811f28c2527c0dc826b049615dc0b1850a8a1f00e40b8833e82c7124408f83990ece19e49f981b902c65fac45380bb001a32a20b1c491089611040d08163129a02e4287450b8d3609ac2488399291266f43b3867921fe047c9f9949f03720aac225850b129e4e94a64873f0be202ec0ba843d286d17c62488547287d0aae33c876703720e64015991708b254b40ba82ab13361d34bf7949d03a20682285c49109b6142a125d79709220e643b3867927e600ac00585ff049628544a7894d02ea0aaa285cde9134d0aae1cc802b0a8e1514155844b0a1643644cd426b89220e64a4499bd0ece19e487f93f328c2527c0dc802b0016103422885eb0be2165436894c92bee1cfc9d286d32b024a5c05d817504d6097c96c890c8da712449a0854725a61b4c1be8bfd121b481cc2d849f12f11b4e1c692d1275a4f12368c4910daa253c3a6894d0e0205d4486469b87325224cde87670cf243fc08f93f3032e0c24a30949f0056002c2c4857b13024744125845101961a6c4a681750a8d1a6e1cc93f308f656040b8857f0d3511ee9a08547323e4b4c4bc88cb08f51a6e64d8c59193a327c55686d3194110a601e84b127bd065e33e81970851161655e8c4c885319dca308767293e66f4a44839900564ef42c28429178916163b38399005607ec00a90e708125a1c75d899d14e61b52214cc0f182210a4354929706fa02942c29058885355d45e2429b96322ea20cbc767337a518480b9533293e4a64a4481b9073200ac14d8205040e4c9c34d8c53002e0064024810f0b02160c0cb936b1906005428584292a5a116214dc767337a518480b95332912527c015829b163e439c0fd8b21252e02943684b21b37a518480b92992a660a6ca4f8b1f21ce522401581fb055652ac22c4b1f8056005413c9401322d273e4e78bff17a20dac59041f9a0d216540fc82c0963b185c13c9925184d174e0298ae289bb137426d85d308052c6e58d87610eae38d258dcdc30ea6371a55ecabd01162d020b6d017045a2e9a076d31b0a021624cbf848d02da03b2589c0430b46086c47d4b058b3a2c120acc06b1e9e0564304826f12c214a40a94b11ac624e54cc24b05adf6001c6ad4af78b3e25aa567c2c922cd0abe21c8e6a80c34c0c157945f00c1289630a85012d9a601400f848d132e15ec33f95d289c35e4cb0684430e7e1382462d64f1bad09868e690592352429c7fe826111c11d2e14b8bb4853b500c14e8a2504191cf67a494e085c700a44de86452d6e252a14bcb0505c60a5a1add40d19a50c461888e3923290b3e8838fed00860b3a188c499093e46ca167cfed231645f4131c5a311f5079ea00932f27562314118419fa6a2266a04cd3c728a1024602d80391a09016e7888091033e3abc04c81e71f6e3bfc02d82631e46296425195a0837f03a4ba9419f813205cc725409981223d6c77f805b14b23abc7918ef31e2a12941688ed481232964029873d03220264048856700a6026425b98a68133016c1cc80991e460e6c1ce81711df654741ad82cf1de50246048874b033e638c58e4099a5460262048c2a903be06fc1168090837f19f41888a59037d0c4602d8f231d5e00ac78f92a31dfe3d6c01b8ef30d120b4426383111e2906fe12e802b00b64a8c77f8eaf025e1ea43da887d037e199c78392e11e3d06fe4d48eed02e20a0202dc05b2b5e0e743e082a903be1d1c1cc910480b706fc107839915ee1aec07d805b159d2c3ea7481fa95ef0e64b3d4249897663f20dfc821041e09741548eff1d5e06fc2d58f11093e12544b58e7d04923a12567c491097606fa565c725294e50da37bd0a120a609bc8e342b38dee0acca7a448b94ae122a524c05300162922564ce191c2236346b1957b1c1d2aae01d9746953743e468445538aa6306a54bcde51b520db468c4a87a5c201acae54a8580a6002c6cf4a7f827237341a444d789ae1d324cac2d11ae5180e30a8602842b08544ca469b8e7e1cdc497869a94f71cdc17a8216815302a464448afa9a622ba17ec2fd045529ce1d495f694bb005432148c1a13241d484e88c1212129462d2896a944b17b4119496992d21802510c5a9005e0b5c10e81da941b09dc95a48e18b3e088447092ea93ff167c4fcc22113ef011438149f180a600523e3c0690f8e1e3443e9605011e0d9cc9049ed82e2048408f8c0693cf48e411949cf939e0de41b98bc2939f2c341b68b12939b1a7c969429b8b02185c14d49cba8464d824e1c05308bd26fe00a8286934302741f1496d8eba1b9a4b5c04304261c0a4b4d3bb027d04ce6288ac1197234e469e813319fd2596c3683d281c7038c97949618066577438b495d806600bc7dd4957ab925304c9049558ece4f5a02dc39b00b63bea4a5c4df09b61cdc39f8519132d1fb657b808b0fd92526248939b129924de49b864084d750fc188817504d633dc251921a926f16b449b83e692830e34a338386926f00ac2da81fb0b6616b42bb8937128224ec4b049419802614c52c8a51202e)))) (q (q (ReplayFast.packedGroup 6 0xeb49498a3513ba197c2ec833b28b202fcc9e4a5991ee32624f0c00f003e27824eac9d51c5d278e00789e284bf0e0412f4a4f80a62b1a519c1a3034a28be0298ada942b014c50a4a27845607cc119867d28c2196c0298dff250a500ca248243184a2856a26924e8c8724dc32149ed80b606bc76549e3803e28ca4f0cbef1ec527567188d671b225f9c69649c598422f5c5f397e7178d2656304850e91ef14bc47b498593aa37024c0c37d32e1255e31a963892131d9413548f1805617dc00a9596880310e420048df941216e2457c67f0c81213e00a91348f3b59f400a8908811f116404784428f1f2d6c65a4719a99e0e3a35bcd0b1a5e349446f8abe88d702fc193439f892a3b521aac67d06aa1e721ced6750f610e6e0298aa88733014c9bd419f80b6067a1a4c0330b4a255a19fc1eb0e310aa635b8c8c84e30e5c8a9425f84820d240ca88ae84ab016c01d833e83fb16942cf91ca833b09740ab4191815e04c205ec0531525023e12f846280b7016c0ce8f2280b73abc52c805b17223a5401980bd1e3659cc3d8876f03223bdc04782a903be0e741cc85b7049264441938f112a96213a0ceceaf00b62e4405e8f1b1d2a00cc7ad8ef30552265478840bd9cce023c15480bd09763c8c2d4896a817b02f40474191861256ba0a9c6ad0d8e07f2047c46b03223bfc1cd839f1df63b747758f07011e522cae782551e3e3a5430285a304e20e6c1cc8a591d5e25840a9837318c5023e1cf839b1dd63c1c77f825d00b63a5401a806b1c960524047878f0f723bfc52c819c88d708d40c88eff0732016c52c8a4f1d5e3a543d480690f721e3ca54814911e106763d48eae83230e7c0c8819d13023c7c58e8edd00b63a5477f8eaf0b56296401a8b9103b21ee43c7846b02920e6c1cc838893033bfc7578a5900b6236474a494f8ec24a5236fc6df044657fa4a3c6810cf24fca39dc73b153124c610d89e29243139cc39490d834a3e7a09ac1350a1a52fc85c48f18736055477d48a795e2495454943bd877a23c2425c2f7264d0d6e6c68e191c2a0d6c64647c58c9e0a3a3c0c759145d0b7e17082df061253e23bac30b054a0b6a0f5c72303d51d267f5916b22da45dcb6880450b7e5c523a3c05308c512ae6d584ab07c6003c008954681c705cc07189848e8700ec25880e907c615dc2bd971b273a1b44a8d87732bc6082a399c0532bc50396089898300b1038e07280e31ef11c1e02d89e082b316940ac46d380b627b22ecc7470bb11b4602d87748d7f014c498469b80b6251a339c51b288519563a28a7a8c730a4c35f44238186108a317c0491a2117c63a18e3e8893014c51343bf8c72112203cc3bf00f116e61058583039a15dc56f820487d306b40298d2287830fa41e0438b801e0e2a2c3c25d0f89150e107884a80c7018c3c04527839a19ca287c5a30c5d142e0e78d5088f716dcaa0405980b2513223cc05b180d107e2c38d1e86bb4d8ca664355802a0292156c21108a60052155c3551af909ae29b93a884bf196422c4257872a1d443638732833f277412b419780c606bc1ae4163850e0d5a065cb8f09ce2f6c61897e717d102fe05f99bd28c2065c0b1949f291206e408f99152a661d9c9eb83990056032c1be87490a1e0a0a065d0172b2e4f5c015841f291e4a4c5d98bad0196139c0b68451175d032e84f910b1fea2bdc8df40bfb37a51840cb8163322a54ccacb876727ae527c05f9581252e5f649bb80fb01d25a0c949901704bd02fe0cb81632b2e53240cb8163322a00ac00581b928c2565c32b8655293e02fc1be80cb0732044c3b393d7083e5074cde95330cb24ddc13593030812067c9e285270a86405c94986108197305c9bb8429096616e205fc19702c66454a0e86592b2e522401580bf26ee10a425980cb08b102fe0cb8163322a044c3b393d703721d24cde94612a661964a4f8399033e405c14180be84d753249a096b883c300aca264163b37a527ca44816303c20df4c87826b1a62176c18494610ece0e6401586a127ca1aec9f991d108f2191c32d865908a2183c49082ab169a35245618d4503465bfa155c7510dce226499b95a719662f046758ab9314633f2135c26b02c63462135c1631a62527c1a99489061200ac228840f019634cc55f8d2d1186349a0f0c1631a32103c0f09489293e065c3b38399005619e49f980cb13da15fa0f0c1631a62527c1a9948906121d9c1cc802b18ae2a7c135845118aa230c62881e10cb6103c9f980ca83c309ac0b1949f06a652241848c5700562a7c698845118aa230ca3099bd2722078420789c484d7058c626425984aa0964a4189dc8497128cc2d4163abca058a0cfc02b291e09dc01c819e82c7058c34d8399291266f43b3867921fe047c0cb93f328c2527c0dc802b0016143c155824b0b96103494c892b2f2e09ac07e80f71abe11ec22c82ad16be27741419742855b005c1fe84cb2e5e0ab223dc40d2f2e00aca96844b0a6e229c00b84cb04ae142a135d34104d6112c41b42ab823e06e41cc9581252e03ec05d80f901ea0c0451e93f884970e64a4f9489023e058c34d99bd0ece19e487f93f3049603f4135845108960aaa135d91f0a8e27a2125c16307325224cde87670cf243fc9f994610056092c22880cb08f603fc07495f6849700ac1cc81b9293e522408f850f0d3666f43b3867927e6) (q (ReplayFast.packedGroup 6 0x396afe8486813b06bc09a80e5013a0e0c1c082c706e260cc29c813b0e6e1cd4222982b0a2e4d341c5807b0856160407a80f9150a29e4882446781f64e721c5c371027614e4c1987350a2e04d41638451035e068454c810f01f64e742c1857b11d263e43b54371813a06bc1b88113071605740d0438b87160dc4029800b0af6119c2c490ca88cf06bc0ca837102261b2c26f80e5013a014c09a84510bde120c07c81710a160a0a1c5c371013a06bc07d8175274a641c2b34371813a06bc1b880fb2c7e1aecbca838b017665fc8e491c323761a442498e108717039404e8383058e0dc49ba80fb2f2a1aecb1f838123ba482c904920509262b221b8c17501390b1e09a80e5013a0e0402984510bde06bc07d80f501f205c416383e3081e15e411980bb023e28f43238282858f04d404e817501ca06bc2b391d302ba014c00582c7082226f461286c11c8d0bfe52697cf2d3d0b1e072809d01f606bc0ba86bb02e203e407a8135041e0e0412e805308a217bc2069599058e02ec08f8a3d0506191c2c489492f2a1e22163c09d02ea03940d7856723a6057407c8a850d820d0204ec0e500a604d422885ef013a0a020dac1a93111027609a845101ca0b1c04e80fb02e6014c41481af012a03d4542800b14de1c1c51e952d0c1a309401f861f0e6e1aec0da9599061241ec2f782350c6a08b462495e5129a0a5c17f41b58612097402985ef0502441411a8297091606d417f894d18460f8c20790170b2e30ac38190a685ff014c6698e531b9e54fc57f42c781ca014c09a84510bde0a1a0ebc053001628f412184f6836b345c6a58cbf2a7e2b0a072c053026a11442f781af01f6039436882c7036a075ca96938d06ca22ec17f918683af0b1c02980e50da2149407d813508a217bc0eb94db11765e546398c4f19320db48c641d781f203d40728169147a014c0af86d1058e06d407d813508a217bc0d793cd06120dc40eb9881033d0dc66e6846700ba313c6468c991922319462d96eb1b910b1e0ba952d026a114402981af01ca05740d086d10a4a03ec2f782c7009656641b842c781ca04d40ba952d08a2014c07c80f5035e05740d08a3d088a0e1c2b387350e6e1b4429280fb0bde002c61291fd00f65b5c392981b26ee0dc2072c0f901ea03ec09a81af00a6002c0c9819b0222044c08f8a6f02ae03940ba81710ace54b439a8341070e1114433838b0df2538caa640e5823e055c07c80fb01ca0f8c2d8823281cb014c0d7813508a2064c088811f02ae4d941a0820f0a4a002c07c8a6f021e066c07d85ef0d06373423382c706ca500437d808502e638f407246fb823e4d9408881af026a014c22885ef01f614940cd810f001603e45378157041e064c1a086831b9a119c1b28113134606d402e89e51b362732341c69b049a0d94bca955d1729149607d86ba86e315fc48340e59a7e343c072837118a113763b2868282c305841404135835e13742b3873500a6240409a8439305654b407d86fb312230e429246fb859614966f28da9152e3774bca8dd90a4a25fa306c1af1492056c4de413589ba56640d780531202159c39c80fb07ba1aec09a894d127904d607c8053001603d483d844301f606bcb1f8135084613de53781a089bb14f429c84dd09ee0e8429e805318c113de6d4876902ea4f4a26ec4f70226014c00581af02d203d407c815f009641ec55684dd0b06633227bc11309b6137c36593a483cb1b1c1ca85e1035615243ac864d143632243289699256600b4443888d00aa1f8c44e882b054e1b9c50e941b0d561a8c03584f70c1a07943bb959d0df51176029845c83a3044c0dd8439087a07440d04b1f8bb6405a564cac91a4d2c7669e96791ca12c6632091c0921b1d74c7f890c95ef1a740a34217a5ba085a56fd2a5324103965608d3d1a1e658c69a405b80b60392071c05b01c503b602d80ec9097016c425425980b609624a3c05b128d289602d8a2485c7016c17144d780b6135a14ec05b0539277602d89dc9297016c4a54adb80b639b2284c05b0a11075e02d81d68177016c05d4a0180b62802075c05b01d50d0602d83408673016c19c4ac780b654621a7c05b069d115602d84548a07016c281416980b605a24cdc05b13352af602d8b6a9573016c5fb450b80b6142a556c05b1abd11ee02d847a8433016c10c416180b6058230cc05b0c312aa602d93bc953f016c9934a9980b644024f9c05b13e51a7e02d869e91fb016c47e49bd80b626f24d2c05b1349267602d899c932f016c4cb425380b6094a4c4c05b1311260e02d898292f7016c4bd433380b60cca4b9c05b12e529ee02d92aa92bf016c4af492580b62492491c05b1245247e02d891e8e9b016c3a641a180b60682539d53108ee61ba52ec0152cf927368f891f5216a23548f9464780b6277412d45d9801e59da15bc2b72949026e04d800b1a810f1630b805314b903be19280ef175202fc9ed9503131903be1e282290b9a176405f932306424b641d688e901de01bc62743c580b6176411483ad14e6173405f932306420f1455489cd024a316c1ca92d927224a6464a86310bb6325c474993d01de313c3ac947f05ce5764a0080d1019e1d143238c8b09be19c42a78c8f302e2232539c05b0c620eb4a9c45d9875a08a42ec832100b64b4cb8e89cc8bb31764114867d2741176602d86310452) (ReplayFast.packedGroup 6 0x63d47c8960910461e4419595d6894309bc7664487b2f2121c01a84a331863e6a24ecf25000e1284252849107ba3db2157c0331f5a00cc1578e8e884315342a486dd14da576a157c033000e0abc7bb849d08423e2c255c54f0a9a1524c60449d80663c9425099791f65108601982af1eee29147cc8e8f00660abc7bb800700d600cc792854f0a9615342a493050b2e16c47da8ed70dba08842758841108e203443a84210ade17921edc4b107b50abe01980351f5a3c94251854d0a925934b6740078066127412e800709563ddc01a82af1f163eb40198f2509465b3c400876f0b7512ae0198f250812103c7c58fb51f5a3a3c36e96c51dad001e24e825d1e4a153c2a68549000e10242078f130956180c2c886dd09d62104422876f101a2154aed9609318a17c22c8c54f0a9a3e24745804507da205c40988110f76215c40e9609318a1642301c54f0a9a180c409863f0c1a3e2231fc54d0a921b74aed84eb31ba3dfa301c54d0a9220d442398c909d61b747d044ab892e12ac7bf8e7f1f421b74b628ec88957153c25084ab0c0618fcb04881d108912ae2a78e771d163a1caed84ab1022597c73d463f894216842a7854d0a92180c95386a709e1180e2a7854d0b221ec43b798b70be33dec2558f848b2316447d8861f1d9d16462558f950c3e3b12003cf250a9e15342f8840d000e3db47398f65008a0fb44098811108e2074b048f6704fa124424b84a131ea3dac7b789e5274a16242bd8591079d09f62a6854909d9001e2f8840d1e4a16842a58549006a09f49aa98db100e215c0038f831ef6128c23e98c5088a3e142808e24800f00d49aa880510fa20043b78f250b42636c13e849d04ba153c2a683ed07d61104003856f1cf63a0c3f488bf09460524743847d088a667a2f8cf250b42127412e854f0a9615342a485f11ee600d413e82af26aa636c7c48801100a3e543b7887d07d615bc45f8fb131de1404301847c8be33c947808035055e4d5428198d7100112762f880331e4a12747d68f770812103c7c58fb51d1e576c2cd86dd0ede21c4aff82211dad12762f88f250a9e153431f86f91e02103c7c48fab1d1601141f68813102220d440e96091f2a12742488497094263e47d08dab1f61127620798c9093a3e8237cc409081a3dca31fc5f10c7e10247804683887263d4aa692bc8c7f3c9478986dd0c7e3b041378c968c7f3c4c36e854d0a9262f230fc26f25d50efe1df93548be309f479285a731b6153c2a585490be2128cc688f910a023814301c4451c4917c624e827c8b771104747449d8a9a152423e844531da641470e447d8a9e152c2a68e031c0a11dc70042af84fa3c942d398db006a00cc2a7854b081a1274b6782af100e3ed47ca8857318a10e423e8fb0893b3c942a7854b094663447c8850108723812157cf250b4e636c01a80330a9e152cb6782af100e3eb47c88857318a10e47d3847d8a02381213ecf25006a632c0198fa326aa20043b782111efe10347d085031f3508462208e7e806709f474b8033093a084430a847d126e18fa23ec54f0a92111c2288e0684233c9423e82110b4e636c784450389460aba23ec49d00663c942a785490812103c28185f10c06111c2288f1d08fa3c4a281c40f081216d42a685490b763e0c7c486dd0a0613ac420880d31b20f1477345bb8a9e15342dd95db0c1b0fb40228e8a8b77204c4238f131e3a15342a486dd0b7517c62a685491f2a3dec7c886dd2bb6204c42385bb89d6140e248966884231274019854f0a9a24dc108840d1ce63d9402283ed1022207433e961b2632138677298d91ecd08467b6849d00663c947b986dd04221524717449d893a115c019827d1e4a24dc2818f010b4e634427b8ea30b763a9c33e84e110022034c6c861e8b7715342a486dd09d64ce44da450380663c9413e8457093a24dc28186830be2153c2a698af1dca636440d880f2bb60fac7b985bb1dc117c634189370b4e183475184a30be2153c2a6881b101a203c400960b07d91a0e7b28f831d3a169c25184f68a07115c7808033115e24dc37c8f2504fa1274281860d1d461a0c75046f98cee5eea341cf25094609f4c648835100e1382306c5a709ee128c789449d88ae1274019827d1e4a3a7c7b380351f22128c30682af8a9a1524157461fac363a4a306d91b1f2917c6c6c98af1d25127630a803312063c9449b863f1e3a3c4c36e849c89ef62e440c96de89c358a472f449d8a9e15246f3844b1bf5121ec638f6a88935b3c1dfd2e72bb50abe53496ce8067014c13e80331e49085e3dd8858806700540058e971d6216a4019825d055e3c5c22b8f0108922954af48efd05ae0b4477c8ef5077e045c07385f10c6e19dc33f821688931ec43dc880d101262e41e98f09092212745128f0c855f0abc22b8f00855f294c25288012b42595441782d705a2632477c8ef51e1a37d4079901684fb3c94224848704fa3b7c7588efd1cd200bc44587b10ede2034c6c8f09055e110478244878c821124792802b0cfa3b7c78e84e1014a027424344e194ba09f47588f011dfa00dc44587b10ede2034c6c8f09055e576c78244878a9615247128449005602942438efd297258e41b2448780565c8a224c0390891120e01a93548883153c2a698b687172c9469743718612055a163c40f1f8d04d609d81af022629ec55e844109c1))) (q (ReplayFast.packedGroup 6 0x1a4c210939d01d20d0c2a785491c0e28ec1df813b0891122600381350d2610849ce80e90686153c2a48e0714760efc282854708932a6407c907a826b09dc1a183bf0a92108470984490a9e381cc74960f0a8e1c0409a4449a8be15246c880070d421cb40c1817d0e4e41b4718843b894a2e12210c3bf068609dc003854d0a9212e425985130a2a1cfc0c995311c390efe2a58549068638920e2d2a903890d0e2a7854b068638141a1809d04ee001c396854f030605f439383bf16fa38047068ccf1a490efe25c84b3339609aa1a1c277000e10841df84b909660d0a210c44531e10d0e28983ef0e6a0d0a13bc277077f1aec0034351813a4d0213bc277000e152c2a484b306a20efc210843909b2136c39f81930a2e3892210c277000e12cc1a8990d077f153c2a583bf087238141f7c6990e6e10821dfc4d91a36136a1a8c54f0a9a63a470184451bb50d0e1358e1a84ef001c25c9969068610ec21c8351089609dc1f7844884ef001c2b1897b04ee3e0c1df95c51f5509de13b8563000e122424a8f7f077e2b6c7d04449800e0d0c21d83510ac625eccb484b90892571425043518a9a152470e83430872001ccb495f68687112400384b932d20d0cafb849c868712742838343321a15942b1835132fe601426b4351800e0d0c31a850706a21a84396854f030605f439385391c022df46c58e0d094b0d9cbc844a19d2e09dc01a8fa31e723eb47da81c5092a4fdc0df449d8a9e15347014449800e1f04b3286bb000e153c2a5854d0a9212e4259958b2596395c72084451be110be25986ba877f3a5c13b8035077d108639a8a7287df16ccae943dd813a377a1e3c8211ec909de78082179042001a0e2c68d01c20f1a0dfc59d07a500ceb2683d2800f001c74b8053037e4a8c01d80331e4a085c13b81c51f6a3eac7698497319220e43dd8a2125de3d147ae81710142047c0908982838b06fc951821704ee3c9434380330a9e152c2a6859b07ba10847d68ecd1f06071402285bf2c4a0fbc24d86091f4e26c47c8442188ca125c30143dd837e00cc7928409148a65e41ee8491319220c442196211f223e9c4298fac84ef3c9434381bf00663a2c7418e8f092e1b7421098c91cee20bc204889132f21ac47434217837e4a8c10b876f08921274204827731be3a2a13bc1bf042e1dbc224849d096200ec1f1857b273a10bc20492a300663c942208f8b1f1203a42a685492bb63e0c76086dd109209da224c1bf254600cc792854d1cfe3e8c7d095b91efe1024522997907ba3e3c7ce849110a5085e0df92a31e4a15342a48841042e3e6cc6a8fa0842f21c442087b1037e4a8c01d80331e4a12c4074849d07c610242cb857b273a10bc10b8449094209dc7da8f8b0dba0884aff44a1837e00ec25883e30b2e127420492a31e4a3b4c76086dd0dbe24c4aff8eb71d56083c3a144498a9a1524c6a8e8a84ef4bbcb418f5d1aae3e5c7944217837e00ec25883e30b2e127420488710f624a8c0198f251d063eb47d58ecd1f064bbc36f92eb1eaa3d0412e86d2837f3c940df821731c2085c0df98d11e49085e2758053037e3c9427085a70062129427b84a10892085c1e9827710161eec5104217807200cc792854b0a925d1c4d4825d029205c47af871305b214d410b95e8894306fc27084eb0062129402984f7007200cc7928fb309423e4cba389a904ba05c47ac82d92ca909de79285a707a6201c42b8801101a00cc2a58549089214cc7cc8f470e2663647af8eef04ee1b4a27bc0331e4a3b3c2248ed689c3001c74d8f2500663ddc0df8f6f10a63d9c38780530a9615242708535029226a2270cf2500663ddc0df8f6f10a63d9c0038e9b09d6014c42c87bb135205c427044eb9ce606fc79298d1037e3a1c0198e8f1e4a112401b8e6289c33d3475e44498b4e1122252cf250b4e001c0198ea91d4a11264b298c4873b01dc03a84e0837f3c04224839d1d0600c479298cb037e3e6a1cecf251cd2128c1ce4449800e112474d439d8a9a15241ce44a1883220641ea4449800e3a8c0038f250a9a15242518e5f073b5934b1442af8a920abc23e432b80a62aea157c4451c25001e79282af000e00d4c618f0d1e4a0abc1958007006a16841e9880710ae631442384a11e4a0abc1958007073a1c4401a85a107a6201c42b98c509ee3c242a585490a0211f471284390896389c252850308923e0a252c7310e5a152c3938671110a224c71493891a550e7601a85a107a6201c42b98c5108e152c1ce84a10a0238aa250c54d0a9213b47d3439d8b4213dc7844007873a3c04003849d89620f721cecf01073a0cac15780071e4a12747c798c910662154c6299791f25127678080070a9a1524522849d07ba1284afb8e1c8943291425095590e6e1a62250c0070a9a376a24ece1b148a57da244c54f0a9a383c0e88e00890f153c2a4860f08ee38ea1cec32b1e4a0abc003839d1e010f2e2a5854d0a92387423b8e24873b65e42a79609103e215cc67432b800e3c94248849d065663441ee8f6e8657124415780071e4a121c195997901d20e747b392bd0d06122434b94c8873b153c75e960910461eec2d0826f31a50cae24884a301d2128401a83cb0b42153c1958563073a4a9c7c88501300a265a1cec4910a9e1c443578f5502ea151476698f525c60e747c8432b8922153c2a585491c4a) (q (ReplayFast.packedGroup 6 0x6540cd80c3018e136ca308c2516be03a44a58db30a3a0d2a004c5f30bee19f42f6802b00160cdc01c80770c8a00244fd858913525d1c0b08458801310e419b802b001617b42fb8403001226a219bc0990be617dc33e85ed0056002c19b892b291a0d3c1418c81182e0e1400b8425106d0e16015800b0bee2d7c1fe8458869f17cc2f6802b001602049d686212196120421643378be600ac00583370c420f3a19bc5f70cfa083c94982831902124407d81132bee10a401084ad02d62a2a0b0d3ad087a0582182c28702ea20dc47e801700324d045e9898a85fb2a041da8aee85730d5caa88364853b17cc2fb930484a3011447d86b90e05078684b8fc31e6242620b2c1f3130d05365708b00813317dc0f093fd013217ccc54867d041e02fc0a68283252648f47e3414d817e17dc0f080990be662a433e81652aca2b8445d84ef029a30e20fbc4a32ab905960fb80bf0be617dcc5481e1247a05948b941f7817e17dc0f093fd013217ccc54867d03ee30e433e8099050e09742fb81e127fa17ccc54820f029a13bcc2441f7841e3f1a0f0c0990be617dcc54867d041e07849828fc683c3078404c85f70cfa00ac00580bf01f630e491e81f70f5e2d7a0f0c0990be617dcc54867d0056002c12e8ae111764a4c05f80fb0b0e30e41c2948703ee09420b9c0bf290905962f985f731524a149b780990cfa17b427796db153232041438283144e05349a0820c829b4b2c4fa92d6823b0e140aa9168813300ac08e95e3023a00aca2685f30bee62a40388075053a19e403a807700e201cc2f9867d0056002c9e394030bee053408e98a90bda51f450481bb01320d3c39a844f05720e24140914914260cda0a6c11d0be617dcc54867d0bda00ac005814d031e05940f0807500ee0a743ed951b25ae0c1432c8681069d059608e802b2bc505362f985f731524cba08ec0390be617dcc54867d0bda00ac005817102ca056c34f814d023a1dcc04a8fbf050203a49f589b9048a1cf20a6c173336e17cc2fb867d041e0fb40b88915260a612208ec15b02ca00e4015800b05fa05349f5811d155905360a687151e910bf60b2815b0d3e00ac005951b05fa196c199442184ba084495d87dc85fb00e4a8d820d2d8629c401442f585ea0bf2104c92f041110666a690a487e74a7c3e743ed81f637a21f5c00d002e2a121e6c11f02ad09c65d48c8d192e31cc4828c928007000c13842578006095a1e5c00325650f1e00197be877f000cad3439d80061e9a0c4c00303110d56001877a86a3000c3d5432b800621ba157c00310d909f6001886a842f4a4c0b89148842324540b89564841706bc4ee86e883ab27444f641c581f227b206ec15b0272037205dc167017505f634f820a826b014c5584025927e2d648338db715b25264012885f03025392076cddf186e2dba071cdfd15ca2ddc6d88c850eae013e6648181104d012e0258dfd16ee14c46f5404ba9421e846f74033823e04843834007892a460a002c84b0d3e2692001cf13000a04d4003800302ca00cc03b807500a6048410b839d1d7a39cc79e8f671dca208c017821d0f961eec052825d26e2075419482c92cca3cb2019c13502ca0162001c005000604d4029800b0066012c0ad89bd1849012e0028053026a5134019c135000e01c403b8073141229ec3e08ec7006612d41ce8f6b038a3cb2019c5151c35000e00183c7000d001609a8007000a1a4c259939d006606ec02581350072001c2598053001603a41a88028809701c40398a7a806704d400384b301d2012c019816524fd012e09a800700a6002c07495ad0072000c038907b0052121c025849f06563e12019c13500a600e4019807302b60282019c00709661a4c53d939c8013013c00c803902b60594556400581c600dc002813500663e84004849f1f3a05cc02989b106aa3e3c1df8fa2801315342a48008806715342a484950065038e2a685491d9212547318031006713b42a5854d1082211c4178807091211b2002c54d0a92001473f84951cc60026b268a5e800b16742a68549006200cc09a8007092a127c0718f9c80071534002800304fa002473f8fa10bd208847644009885e001a001c0091bea000c790400980063c844f8991a8007176c0048003092203b47b684ab1ce503b624880050b4605f41e688010ede08441e5844508f9000e13e83eb000a000c1f68e7f1d0603b424f82ae87db168c799844087d7176c0be40ed826a39fc74380ed1cf5061e017821303b105f609a80850e62153c0be81870e4e15246ef8dd7089611346f08ae30f3619c2001c54f0a9a168c20c8003101a0fb4400974c877f106440c96d884fb3c04004c0070b6e001409a9281092212bc1df8f9a800b001c4108009000a3db2004c005026a001c00484931042038c7b740098a9a152400498fb106100262a7854b0a9a11bc23680090ae20fcc409884704f900162a7854b0a9a10ec24a83eb08de11b4002842087d7153c2a68831106a203c40383eb07da15a4b05443b826a001c21d849901c63e9a21dc44910021dbc21d44498a961534224846f08da0014244c56d07a51126418880f087711047414421801215b427e83ec877f12ac73f43439c0211146ec427787ea57da0c1c05316cd04d61a18549077e09dc24487251b22108470980070d421cb40c1817d0e4e38c421d8007026a) (ReplayFast.packedGroup 6 0x14c1078a95049a079c7f5909322f645b42d480450e0602942be437582220434160857b057a066c0c6819306820024107949306ea0d3c16386bf02e23732201c111021a0b042bd998f001218c42e685f9022204340cd818d24524c0c0898053041e49fc50082c705760ab48b990450fda424c8b9916b11aa45c21fdc20f002a0b1a1f7d32507621ce450643ed82ba059c0d043e98a6e0fba1edc1f12b0e541c3bc93b70e8a090455c42098412405a1e7c2bd1ade0b021dac2d7159d0e16a2f84d3260d0dde02985ee869f17fc00485f8814300ec05280a114ba66521a5c28913cd0cfe4ee890e866f00240ab867d0cb600ac05f92852586500ca2485cd309e090c09181af289a055c2e6984f024606bc9274305aa364b2c4f9981b09f214ec53042ed86e62862167d91d1f010a762d2826f12c109b6bbc92af2bfd092616c8d20845f081c54f936b18a5079635e85d083170a1c0ab411d8da20992041c009045d000e0418b81023a2e140018b6317120b3c5c54003817e000a08ec2490007000c58b811d01062e045c48b87270e062c2738b6f170a014c5408b8b053a2d8cb25844516f9062e5c48003162e4e1c5c3811d01062e0436286eb11462284432888900a62a041748b8516de11146448b7c8007000c5b18b8901062e04362818b170a0fa42738b431f722e2a0c5c249023a000c5b18b890eba014c54081a907561fe444487f511261fdc44e87e30fbe083c0418b810d8a2e1c5b791d316a255fc5c58b431a8e1aa450e85df03161114136418b80860b844e08702823b04745b18b8900062c5c18d8b4281072dbc04180bf03162e140298a811712245c48d8b870006044c0dc8b17261e4cbc9c38b5106124ac45a18b3503ca2df41fa80c9252257dc53d89ad08521434208993d0859062e0418451170e014c0c58a8084db2a045c3876105da2df20c5c29d1715000e0c58b8928c20c940dc932f17021b145c38759060a014c54081ab09ce09b45958b8b16865654a228d1306fa1cdc39c8b5116ae53ec37a8003166909b6a30826d17150c16a308b89064a06e49978b81170e014c540886505d20edc5c242e989ce1f3a167c7d516850aae3a982ab113a0cfc37388b50e5e6102155c753110e22cc335429d9712199c5b7844516fa19345a19479162e4e1c18d8c89110e222414e889d06a61c2ca6d825716a10a763b48b8916de11149d4851d16fa19345a186a9053a2cac44688851056224cb4f941b26f20f9420986f50de62d5c5c1837d0a6e6404245945e853b5a841bb935f2ac509b65c3862b04ba2c620c5d4791709047614e8b8881072e245b1829d0eba014c54081a907561fec415811d07ca0fd40418b7d2d3e2e1a08ec75d00a62a040d483ab0ff621941368b85022604742748b7f0042062c5c3877d27cd062ea6486cb2bee546c2148d5709662d0c49481c2823b09b447a8b8481072e243ae8053150206a41d587fb10561e64432826d170a0e841f283fb07ea2df4a6a97cb28c610cc04284e9166a104c5bf891901fa03dc5af8a3d0556062c0908083049a090c08e42ab82262774a01426d849209b214ec319168509b6b6d826d088a2dba136c05315022e1c1848a4d0ff620ac5be969f2c960f945b794c3085257da131cd47311d09262288b6e82e7429c7fe896b222505863908b471c42138c717415581ce589a0a1ceb9083d0506206860081330aac1744081978a30441b68bf080e31d740da403380e200ca004c67d0056083c004808109220a748ca909f01865682040c0090d76285a004c5f70be64c14a3085f70bb6002404e876503764ea40a0805b02860204a64951b2bee1b0c2568da91bca2dbc6ec8c390d4e2432040c0990eca4ea40dd809d089651842f685f70cfa083c1828080828717dc6f141418012027422594610bee00ac27789091b5237945718ddb16de37746eb80b1119902061c78357059d008e1c48a05071d00262f985f70cfa083c04c8009010213bca30802320ea3f0c852804304c6425c1f6814102aa0e2484a414187da0f6c25b90a12b162662011c0090bee02041f684ef028223cca3084910be619f42f6820f0056002c01195a123360f6c12484b7239e471c16c899923163cfca6e4141813208ac090811f0cfa00ac12e847902e622ea011c5f70012020427780990456048408f83ed0056008c12e826d04de11e40b9904680471694004808109de17dc2488099041e5684011824901b33fbc4b59108804717dc004808109de12442f9820f00464c143c44023801202042778491041e56842fb8a1311e6026411583230cfa00ac33386b501b212dc7f792fb059e008ca8e8a05066a26c48a840d9801202042778491041e1ad42fb88f305a20264115832307da199c06c8fe91fee24cc4cc40d9804600bc305856b13d2451453b91868103026411585f70cfa083c01586672382427c0618ff508e600bc9fe8249096e470c2b591bc801302642f985f70cfa083c015800b0cce00248e0909f018602040118ff481031814304860b0b9246ac8a18081045611cc1ed803d1735030e2109564801302642fb867d0056002c0048161002e20dc06194610226071411583090122048449289dd0282050c949828302aa05ac06c4161801217dc015800b08b20ff461280c7a8c225ba004c0090bee1162004c0090bee00ac00586590886))))) (q (q (q (ReplayFast.packedGroup 6 0x2740d78053001605940bc9669002a072c33f867708b241ec4928951027637444cb809882f3059403d81d501ea0a1c3b9822c82cb01ec23e811f01f206bc02986d1271a065c0bc816528d905e60d7807b00a611f408f86d102f204ec9c6832501f60274243966903f6509c240448780f606bc029847d023e1b44284817902764e3419280fb013a0174240c36508ff1aec12781b724610d3603d847d023e0c8c07a80f9035e082c12985890272355c1a643a9989e316c64887eb18c901ee029800b01ea03e423e80bb20f628f40ae817102ea0d4c192811f0646075407d809d035e08b44f386bb07521a7c31785832dca30946ab846700f641b423f966903f637a44d38a9a88ff1aec141929318b206dc127926c88fb075411944719a7e395418c8dce813f027c69d446d95822bf418c8adc821b03d49db810d25bd0716a19811301ea03e4029800b00a24d3c83d81c482cb014c005816483ab03ec04e81af08e2075499786bb2f2a05848e141d588da047c11481d488e3002404e89c283ab03d407c8053001641ec0ea446f801641ec230446d801202743a34037806200dc7e144698c5a15cc2634457852e3262124c2492511066e24a819a877b1d6483b411b823622520fcc1c7077907360e681f886b30d6423142a1854208ca22ac59d29d9099e13387c68127186404941ed843607b2031c6cd00c5114e0458af10c562bd2227cc5b061e325a21dcdf3157d10ce559830f1541106e1b18c96880b5004247951087b3193c48e81b1010a147475c43c188d20f02013c02703f50f161b7808b04e90ea60d798910665098660d8c210aa614bcb5f8002840757940a8cbab0466244c60f40a399e6647a01dc5b5004e0ab49824027804e579422b83770056005410181570cfe19dc33384090b6a0f1455480a304c2405c0a84027abca115c1bb802b002a080c0ab866712b616d431280a50f3a00ec94085c31d76028c75990171cc20544013420388ae0ddc22195e5045a028e22b83770056005433f968721ce3aec309899d05f21b541d485c30146080a1d4c45708120ddc33f8677155216d41e2802b109e199c4ad95e504c25e541ec83a90d15009e5498c1b1842154c60c81ab0de6009a188c02b08350c0e18891b5237a12548cb428588aa5e1c14241e19b8223bc6df4011943e3fba007c3030072004400784330876078410791d1058618042358053001a03e407e80bf0cca1014ab984f883c310cc01e825d03c203f4447443b80720c0c01e81e108660d3c07e8dec869f429c8e7919d20b2274c46c430384ba10cc00781e1007a045c07e867d1bda429c8ce89d31a99078607e86ba801f113c02984430866003c1db8462801f00e41818453001e113c119822b0b9a083c181843304ba00f401c800d041a4b5c202834f0b2e0782007c44f045600e41818011001e281415e82c303e210ea227c433001a113c489890b287a0cdc300445381f255ca227c039060610cc01e8fc717964c3c1654303807a10cc2278303089e10cc2d68443310d113e4898233180210ce07c80fd0865113646382d1131907861288d4d03c1094684b8fef2336463c2d28250886727c401e84330a8e1aecbca943f323e47221dac22b121631dc30841c383860ed4ac490a6886700e41418449001e111422981bb0866474ca3c8a152ae6113419d811f068110ce01c8445007a06ec229844904ba0034219811f089a0c8435d92e926ce5e540b9444d80720a0c007800d142a55cc19d91fd034110ce0dd8039050600f4007800d076e4f3450a81110866242cbc28fc68893014c4df4443801208ca220c2f70522068221dc5891b5d0c0e2d68968839f1cfc96d8ab9060506ce0e781b301ce02fc987811f024203fc6ab89dd1322162451e843b0dd106ce46b844080eb014c0d980750072540446b80e70642620437441b380ea06ccc87944c836701d401c9363039e11040ad88d70366039cc1b81a120f6117a220d3412d1604f489993d2887733bc26544338246055c0888241040910bebf7899a885b17aca8a416386a6058a212d40b1f7a3f2c01690388843196c32b8659262e5fd2205c1a906c1100e63c802b15490cfe6ff80fd16be03dc19f43618eae642445c43318dea0a941b0833087df1bd43d2801c849f093cb8243b3b2fa4f921cfd22f218a09bc8324375892e11c2162c7450172110a160cbc517e22f541d98be480cf11fc033421f80a61b4a0fac93b2761079e2e5834e83b712449d2894c83375a3c9fb8a5e83270444b744081810230446058053152206ac5f88bc506120c9c60788c311561aa4602958f16ba590c07d94f716e9063685282d122c9043639b873f0e8a55444c4404d809a18c42e6984f041e04347f5909322e645ec01785a903b61ee43c288092c5245ac0c6840b1e6e45b20c6c5b1069d04362e6984f0c62083c089804d1d8e2084849917322e20e7c8b5404d809a663c00485cd021a16bc2fc410d83ce18c40e1404d83ce18c40e1804d331e18c40298009041e066c35d8491097618f416382c506890136cc785f503ce18c40c9818d02220d040868053009a066c0e683fb03ea0fbc74886ff00a600541c4869b0501079e318998f032606340888341021a014c107804d033617340e682c124520af42bd837508060d3c210825d048200540f38feb212645b410f89f68843) (q (ReplayFast.packedGroup 6 0x45a04ac005010220a407a80f900a60254005907b0c5e02d2047c08100f603d407d80f9011e02ec53c857731f20b5205dc053000a0054414809581760a1a047c081038a047c0028829013a06bc0298095034202ec09d8285011d025604081c5023e01ec07a80fb01f2014c53c96e518c1020606d809d00a6118c04a8005016a036c07c80dd00f603ec04e862507c2405c040813e81bb001404a867d0169036e04a800500a6005405ac28102e20a0a04ac00501ea03e404e81af00a602540eb815b02ba02662248be32a22118204ac063006603ec07c81af012a057404c83e3141615e480b864704b6047c03d80fb013a06bc4ee8111022622a204cc033000a097407d809d035e0264a6f8647023e0ed204cc0331dd601ec07d809d00a6002c04c85830af6292c3c58979222d02660198eeb01ea03ec04e81af00a6002cb3180991892123408989dd1595026628a894d0f1627a4693409580663bac031800501f602d404a8873159615e42c493a51342026205ac1af000a018c143809f84f6185c53240638066001403d80f501f206bc029815f02ea018c00a809f016a185c0eb8647023e0444485951d058102d600280fb02ea03d4ae1827e813f014c0d7807b01f2057c00280fb02ea03d4ae1800b0d3e309413f807583ae27740888a9e80c7001407a80fb2b866512019c053001603d407c81390066249483d8005070202740bc813901f206bc07a8033023e037403d8075064e00141c080db00c603ec05a846700a6002c492907b29ce097404e827b013e117a06ec053001603d407c81390066249483d8005070203ec04e827f05022c3c22c40db80a6002c07a80f9027200cc492907b000a0e04414862f04fd027e35d80530016036c216809f11d6232c7ef8fe31b123f6438887d1092e19d204fc6bb30ae300c04f40db8d7637b46f4809e816b546c2858bce80eb03e40198005070203ec190807514fd027e878902924e62944898407580ea06ca019c00501f206bc0198005070203d413f8a7f0ee60432019c2471509001603d83cd000a00cc94289908067027c03d83cd01ea03e40d78033034228f4129821701ea01ec1e68005016a03e40d78033034228f41c3811d01ba05c40ba8253013e03ec04e814901b61aec1278301229a483c88e920b20be42f453a852b06910376a8f92de81b702d407a80f900f60f340d78033034228f40028387023a4f44cd98c28816b01ec1e681af01ea03e401981a1147a094c002809f2b2a0d948b4821718f500ce002815d2b2a04ec0ae815f000a01ec07d809d06ca00cc63d81b723ed00ce09d815d02b6057c002809f00f60f3407a80fb01f2027402e820b0b12537c842851f073d001601980f501f201ec1e6800502d228f407d95c3013e05d445d815f013a06bc35d824f2386463462c8c8103fe4ebc563898c806703d407c807b079a00140b48a3d01f6570c04f81751176057c0d783210d76093c54f90a7239e3ff44c691130b4a010c3814005813e01ec1e680f501f603e404e81af000a0c8435d8033147a249405d89510276037414b847f2a3a06dc06d8c56806700cc10b824f2392429c8e785a5036e04ec54f81728067094c1bf80751d71001604f807b079a03d407d80f9013a06bc029800b0286068451e907b000a00cc10b82110416142c14a90c90c5e16042bc894b0bf6405c46540338a4a01ec07a80f9079a06bc04e80fb0286068451e809f064e093c8e490a7239e470c0db85a518b2548c0b984c509bd001607d86bb0cce03d407c807b079a03ec04f8133000a085c05a820a800b03d407c807b079a06bc04e80fb0286068451e809f0292014c0028171070e093c8e490a7239e41640db85a512ba1c9416790c922950016005907b147a1d2c8598297006600145558caf19420b8cc2d84e3194d050e0ae80dd032d04cea1f805300f60f34184809f01f6027409986d10afd04cea898c74813f027c321411d82ba05c40ba807b01f606bc69b8143158d027e07d966903aa027407d807b02ca04740ba80f501f20f340d7815d034228f4029800b20f6072c2c086150af2292ca6f858906a6076c04f837f2cc6070c099409f81f603d407c807b079a06bc0b2811d02ba068451e858902ea014c00585810c2a15e452594df03b6334c0ea809d20f6072c246817106a618941c38af906521a441fc8b1d013e11c4236864f0a4206c20eac09d01f601ec0b2811d02ea03d407c83cd035e05740d08053001641ec0e585810c2a15e452594df0b1205c4a338941065259a40ed937507f1072e029966908b5059603d83cd01ea03e430b820a823b059408e80fb01f2014c9e781fb18fd065e0af8139027612020b2c1af0762047403d8c7b01f645a41b28eb5049e45ea08ec07b079a014c08e407b81ea03ec07c809d00a611f41848323064a01ec0b2851d2b86065c0ea83cf03961aec9e781fb04ca3204727868e83ab065c07a80f908fa047c0b28169147a06bc4ee851b0699072e07a80f908fa047c0b28169147a057c19181d5035e072c11683330aee4fa20e5c0fb08fa1aec0cb80f501f2047c0b2815f2b8601ec192832303aa06bc0e584110a1629fc02e8365090f093c8c641cb8d766214843419782ca03e407a847d023e01ec07d95c300a602740b4800b20f605e6143801508b1059603d847d064a047c07a80fb01f2) (ReplayFast.packedGroup 6 0xa0c1d4800318ca0d7c627407580a601d2052c0a5128e270a052c0c30d7612ec0028a23092216bc4a39123004e54b417293db014a1034107816304a223045ef92bf1a99030e35d84bb092216bc4a3912300a6009c061985b151d05764b688a51f3d056e0d481a5150503b632680ec827702c4099c64d265650d208ec5af310d045e32780ed8eb219c2066c5af03cd0296029809080b706ec02d40a38356077204fc7230e5619c204cc339133d00ee0028428804f00ec09d82ad004e014c1bb8462804f04ec0298026810700bc5154063814655f40528cd31a4e028c6dd80990352033404183091bb2027c4f883a30fee1fec3f1882b023a385c70c80631ac65f9c0768d8d04be1ca4ab9406381060c8c03140a58146027c052957d022e0e0408ed7950d76463208bcd8d1c32349c04180631c2e5f9c1918d6281db018c04183231ac60264184809f1bb20a8c981950f1c1e4ddcafb88f107ca0fd470a969f1c010296031808301320c8c6b18dd91c2e0c240518dbb0352349c001836b07461fd444987f70fc61f7c14480cd013e09741078121001e5a2c07f899b01d202946c68e192f2a2724708844532050296ace82a52d4a1dd40f48fe90d561c0a051c063064a020e04f806301065c1c1db8e190146151c0018e13014a38540298aeb27ce03b442e8cd30fce225ca488d631b1a604c69340ed8c9e45d49f39647015e21741018ed9266e465c3ec87c4814b04cc041c09f1bb2018c0418cd3023a029470a88f129022f62052cdbb023a55f405287fb10ca045c709805315d603b49f3411d813e018c0418cd300a62bac6ec8dbb13e209741078a31023a38540ad964b22ee3804a0095110cc6032412181f3161630942c998e307f5056e6dd805315d606a4031809f1bb227c408e8e1530961fec41587f70fc6020c66991791fd6083c2ed8599046205440ef81f122d6358c47d957f008a383c3a4969f07ea3802041cdbb0106014c57581a900c6027c6ec89f1023a3854c2587f91112193c3b0867100a62bac031809f1bb227c4041811d1c2a193c6dd81a930961fcc99b814fa9d622c208ec25d041e199c004820322ee45e48b58d1508a9020e6ec80631b7655f405287fb0fe61fe44328799266e222408e8083088e077c9ff8e00823b36ec08b8e130ec6014c57580af1c2a001432787cf03221f1442895ab0ce2000c04485991621045e03191d317b102960298aeb03523764aa1942d1c26114470a409f80a6053c70a8c8d000a000c04f811700c62bac05282a9023a36ec1929044823b384c0d3875f0239027e0a7811700c6027c320815b1b761aecbca8325241d056e0028003029e385404f81171bb261a432684451c01053e002802b15d6045c6468dd900060aa40d181331b7641cc1d187fb0f32035405884471c0104cea308062822f018c08b8dbb0266518470a4133822e36ec0998cd30c9e014c57580af0cce323470c809f06b64e7c00183d9013a384a099c063112e358c70b830f1a4d045e04c83a1191a03340998e15000a000c1549073035237642288e130ec6045caa14133991a04cc0a1c005000504ce3b081a9026504de0ef8b1e8133014c57540639bb2018c2288e13017e36ec09b80ed1179018e029809900c636ea04cc05315d6026470a92ed026e592c1a140999c2e38543ac8c151c26014c57581ab028636ec09b88bd149a02643fc88892c2a19b20a1c05300c7018c70c40ed800a028a031caeb182a385470b806319a61b941de80af1ac6220c99b87c503be06e419083c880c74bb470b8e1500c60edc9b1830906420d4cbca8d270556358cbf3809f29223632031d2ed15d63854709845f019254440dc80ed02c21754031809514f65d942e8800501e103b670b97950909038e22c876532f24ea2012cb2901da038cc328025117a2d8209dc625017e0c24002867f1b5225bc68c81bd000637949d4851d14d504e625693a8826f305418e8e168267022c08ed63306de045e66487fb03021e8c0a7410d9b6a0dcc5bc40f9800a5a2a07ac1210881037633e80f501ba31fa07ac40f000a19f406e89471252115c228854681bb001418888ba807700ec15a40db807255ba065c8ff11d9001e8c2800722f902ee60f80cb0ca502d6111821b05dd027eba08c8c81330c742f089fd07561cbcc7f40958af616242c1974b0a4d023e45894ef051902060298121023e11e203dc09d1b8101d6002809080c7117cc0f84628067110c0ab401589ce556c9da8920800b06bc02980f901f600140318383296e00cc00a83e1022e5c1a019c053001603d407c803320f606bc0028063070652dc04e845e806701d40028063070603d407c809d00a601ec0ad8099000a01ec0ad813700c60e0c0198ee880f7018c0028383124a565203ac00500c620a42a04063800a014c031801500e9018e0d780f901ea01ec0408063000a02740e2809f00ea18dc047809503ae26dc09d81e508b1023e00281af01f203d403d80330102023c05a8195147a29e420f8a9e813f03d407c809d00a611bc04f8075811e0014040882900f603d407c81af05060a1c0ae80751509027e07c808f000a06bc029800b013e18ec0408005016b20a413f807b035e057434f88de813f0014040882900c601ec07d81af012a09fc0ae8a091a6d025613c809e811f001407d80f900a6023c04a801507c2))) (q (ReplayFast.packedGroup 6 0x332c37e82b082df36a40518ccb1b82370c3af8a2f035637141a3999b0226001400189c307ea2614afb92910042157c23284131b7e05bc42e42379aa6344c685408f945e37040d587551b8d01b60368237015e023a051cdc30c9e28bc0578dc10ebe06ac5018a0704ce00144c2855f0146591c0d8885d296252542cc93370fce0ace9b088b10b82078602181e084cf370c5178dc102ca00144c2408f8256049c047423f820657ba0f0c60b00d200b402f95ef0efe1e0c956857504ce0acc11f400b868e044c6e0875b000a03f407b800300160f3c6dc83f50042351c0f0400b82ae080c09f959b066e26dc00543d3a6ea45ca0b9c4511b8611146dc864d145e02c49d4851d0bc22fcc8e98d530d8e2c6c04e80030922371c4a18545273e0f1c6398d7b018236f4623816389ca12444a18dc70006556c45188991136351c35d883d0fc2224c4f7902909522c4cabf40c1828a06ec04e8a7b031e0304062817302c5092e24889431b8a114458d8dc3145e11146dc80ed110e223444e882b221a1b9cb4f8dbd0d865d520edc1db240e092c4c643cf8862270a1e6d4072ede1cbc26043c989ce1b14268818502610c760c18c92802b1d6c00a418f831e0c720fdc36703f505e60c781788133026455c43c38dba24c20e7c735039d0ed61ce85408767001493f40d383ca034a02dc09d00b50206002808087630794c8a43ab83ca4f5a0f4c1e503d10b2e0f298768437086c35942b786ce0fba0e7c741039d04f609e82b6826b199c09a82cb08050e7e04e838e837b0e540de413187e604c2156c37f055a37d41cf8027075308cc489867a873b0e741bf439f83ca3a021cec027076d023604687ce8703000c64b808b04b50dfe1bb837e803f005c00f81cc86ff07943a3437783ca0dda03ed0c900f90dbe0f2895486cb66540b94067aa56019a1b0c06132010afe35488a3116e07ae0f59388857b044c0f2947300421034acb4019857a0afc00c961886bf0e5c057835086b70c6c2f087810e5e28721acc1b9064a4cba165c2cb0ffd0d36333804b010611aa06cd5a101b10d26b178814868710648cd415b830a55b204ac0bf2e3d002e005809480a7014c0ad4029801600a20b0c05302c10ce6005926a804b014c012433380a616120e0c00b03810c76029842e8623014c219430780a65c8a182c05308a50c06029843a85fb014cb46429b80a60a6a172c0530d6d0956029825485c7014c39d42d580a6229a09ec00b02790b3e0298900822b002c08a40b780a602da08cc05302310b2e02982fc858f002c92942c180a60d6215ac00b09910ac60058b5e855f002c54a42ab80a6238a154c05315690a760298ab2852b014c550428f80a62b4a145c05315890a160298ad484ff014c551427b80a62b5a13cc05315a109d6005859484e7014c55b425f80a62ba212dc05315e5094e0298aae84a3014c55f424780a629f2118c053160d088e0298acc8413014c58441c580a62bc2088c05315e904360298aec81a71964c8a40c787260712048c1e509b9001e00394d8810700ac6f0405d83ca61dc104404b817e36a40298ae30122012c1d080831b660c240298de31bca346435480c703761d940158bb9060a0172063c1a90eca4ea4484851d06c23772025c04b1bbd024602583dc8107012c041844b1bbd020e08893cd08b1012e0028de505da15641d0802b0596043445e88f509ce012c50894f716e501766f28de315c6376c6ec84e509a900ae23a83a103ca00ac0f48765000a25ba015c00503ca0174041809105060d4c063844b005611d41d08b99048e1fcc99b823501432314666409188ea0e841c7408380560244221405d841e0794015805d04ba0a1c0419095000a02846a6917c810711d41d08a9680bb11d411181e504624524015847507422e6412387f50f9a08c4004918900ba021411a827504e616645718235005611d41d08b99048e1fcc99b87fb0f3200248c48085041e199c0d48ccd015e034c041828a848f328c1d181a915cd08c602e808508ea00ac5538c8718821d74a2742238742621202ec4750742621423a802b03ca088c02e8aa703520e845cc8c871f3e1fcc99b8c41015e00241078667231242542cf90470e2e1ecc3b885e3324e16f4147422388ea0e84004820f0cce08c45949189212a167c82382231e9e39d43338a5a8463052423a83a1310a425423a83a1310a4324107904704460a748c0422383ca462a10bc1e52b2d084676d80de8417452422b407d8e4a19cc841950c80e701cc03e8282821b36d40868dfa840316dcb1541ff83ca19020fdc6f5122107a600493d683cf0c24c0e8c38821b043450c8b7883cb19fc33b867d004e110c4898c1f155228da0eec005071d076e052890a83ab0f0c14182471ed1025694c912b012a5324100911483971f8c1ce41c5825606220dec6c7055d00d601a82b0836f1a9caaa41b383420fb458a8306835f2ce43c7419780620f4a0caca5918e5060619d8af682f3065451e8a9e82eb55cc1c74173801e29020b8d0170cf505a6c438543058d05960578ed882c709049e240298052277414c41619ffe118a0afc027050e0372005c05300150576273858e81871b1c0ae40a59bee251c1d986bb0b5e251c89180530016009c18486a1023e048400280fd014a13244e8892316be04f475f807d00e601fcb32929309fe) (q (ReplayFast.packedGroup 6 0xb941b583a30fee1f7c7f783090906236440182e10ee23f6c7fa8a9d1ff104260838109041e3fbc46c8fc28213004c0bd84bf0822175c9e581df088a041c04e8003023e0c2422885592e4a236c190805b14660b941b583a30fee1fec3e187df0f323fbc2418ff51016201c3dd884709e213b435682df1e9e089c2f082d527063822083c01306ee3fec0098107013a000c1bb90d52336429483e8d4d01161efa083c07500260ddc0528425025e041c1e8880b0f0e042400983771ff6429446991108213004c1bb80a5020e027400184510b9a08a485291cf0bf624ec0c68fdd04ba0c02083c01306ee466a06ac65d0c4502a66978251064a0c845e38cf108ba1b942028cb6802702a403a80d5013a000c08f8de10ba6378c0838325064230046ac845d0dca333406489251a32004c0a28bdc820f34646f18de1013a000c01383090376016c4a787f70ff222744448109020e14749d482cf1bca004c39a8129028a0d6c5ee8323180104a60d0843d0a310426001805b129e1fdc3ef8d191bc6174c095812d1b0a37746f282dd05464f14c808235071e54fcab98ccc820f016c0018de10ba636cc3b088d081ab0d34054c0a9017e1d940dd93a902466074cbc810f03ce0352054c45d03760274091981d000602a42ed8d191bc235646f285d306f2068c1db805b02ee0c2c666804d2a2102a604e80030376048c087845d2db6041c158810927521cd439c8d19002602a421141098a6e3464009cde50ba6378c0098ddc820f02740dd928512e6003c1f340d5827e013401583ab040902a629b80fd08020b1a02dcda900af016c6de8dc500ae018c4a184e50c39015e03d8bf3001611446e18dc50bc2016c6de86c51636371c51780570a6e11146dc80b10c9a04cc644841311061c941df8d7a80af002c2228dc71b7e1bcc005809d181a01ec5f984511b8637142f08b1b000628cc02d8dbd140628bc6dc80b10ca21934099878100ae105420b888d110a1fc441588932f1e10dc35283c080f7002c2ac80a900f6000a054cda90152371402d8dbd00c6371c29881490ea2002c8e98d53188e058c12540a9946637146e3800b1a16474c6a997e71af602a4c148dbe815314dc49993c50e4a111431a408f8ea21bcc294871b116622b444e827d0cd21b9a02dcda900b6002c51784452a3636e41f28dc508a2474c6e18bf301525a7a02dc00b0ab201ec02d8dc30016023c004941d0121016e001805b1996193c51780af1b8e4e7c63986671636354c0058dc50d8e03546df83e900c6250c29883c71af636a4060c3e9088a030206acd530d8e199c58d8dc700b6332c327808f041e0e5400586f304ae0cac3cb80d5021236a202dcda91aa6002c0948dc50d8e371c3a7808f0156016c6e18a2f088a36e4058864d020e36fc1f480631286054c0018531273e0f1c0c241078c9a1b1c107839500161bcc083832a8253002c04780ab00b6370c1078d53145e05bc0948dbf1b5211146dc941b105a041e06a809d0005035651780b1072a280c5038a33025a4e0c06a8351005a021c083823e8253002c0949833000504a600583e900c605bc04780ab1b8628bc58d8129088a36e409d81731b8904a600583e9015611746e2866301920744094929082df002c04780ab02de054c0018a2f00b628cc6dc80b101aa022c639845d06ee0214ab9416f82a6000c209800b011e02ac6e18a2f0cc6032494883fd1b8a04a46df816f1b8e403c63989e1056105be0058545275104a600593a90a3a0fa41c2812900c635ec3d18dc7116e07ea055c76503d1016e005809d00b6018c3ca88932666354c0058a2f000605bc6df8b1b1b8e14c409480c9015605fc6e298a503f6061663980c11af504a600581bb1b8e28cc53d8145003a35ea055ca331b861e644468793104a1e5c1ca8a03140e02ac06483551b7204a4326866f1b8a19c4313862904ae1bbc21a416f80b61e4c426800b037613cc0018dc70a8a5e3c2b38465320d016e3ca93330f262134047800b145e0fa46df8153000604b40dd805b1b8e3034c52978f18e611949bb874513c20abc013957282a702740054109888a36e2047c3272db6002e0478dc5021236a40a9800b07a5054e084800500064dd46e08dc517e628bc0d581531b7a6664b7f85db30a5054e08480a308d6023c6858dc129ee054a047c10926ea342c6e08dc5145e06ac031999b0d5a023cb4a88611b7a20ec00291730006435c29684a68213371408480a31b8236a4ccd99991a16001400182bd02a7371c7b895171b7d042604780a3001228bc6e081ab0212332c6e282171b8e561c11b41099b52028c004820f088e36e45178dc10356280c503886110ba218c3f19337104a1e5cb2793ff28c64e0ca6a8069008617141f2802d2bde017c208877f04061dbc3de83092b6e07bc6e28d0b0d8a0a9a051c9c31b8a37045178da91b861d7c0d5816f0ac2218c444879710c220fc5018a0701460f941fa8dbd0d8a0f2426784d1030a041408480d7000a00b400180872bde1ddc33685e10f021214324864b0b421a1c3d640a382de370c5178dc104ce028c5f985e112861212051c26700c637045178dc30ebe06ac0b7856110c222740518ccb068e0c241918d5302a6342a1a3d173141e311a133c0a31996198c1a38267084613ea1a3c16f1b8628bc6e081ab17e617849ba83cc84cf) (ReplayFast.packedGroup 6 0x1d22055c0ab006600ac00481e5031502b621c80248157009422383530896034c02d98431bbd02461018033804a111c1a640258c6a009401581e5050600ca038c09108b10096002802503ca18d401582831656002418480bf00e261e48458a6726b602ac0489017071e0ae409a8133174902ae0f2802b050602aa038c0bf03ca18d4015828300e202ae1c7815e80e302fc00481e50c6a00ac1418309004a199c055865b0842405c1718b9d05362e9460f80b700e102ae5958091071e58e4081409b88222e62012c02500560794949402584ba18d49c58447013600943b392970731009605586350896111c12e8005004902ae12e800906e1026e12e800906e218d4223802b069a4112041c0ad01ad00ae03a81e50cce00ac24880831fd600cc12e91790156026c03b916f2176080c8b540ab801e00ca04dc03301361c72041c009017e4dd2015c0050bb20162004c00900ea110a005c0310a1d00260158127088e020c004836f0156079400580e50c6a4a4c6498c99000a0bb400140e58012020c1b7812703ca0394084c1dd11750396004808306de02ac0058127088e110c18480e5084a079486a81e90e9e083c3338c8b0736324c1a18c99016206d41768109150e426a093c44701ca1094041865b041e0794333825d13c20a0c122842b0686042484b8995213504266a6904914c64642072c15300560424093859901060a241078667088e0514072905102723eea0a2d04b213209bc7a787b10f6a4ab443e823d25c244fc31a919e827316641078f3510e21dbcbbc814501cb16641078f3510f21eec43892ad0b7e08f47a780e50c6a4222093c109041e07943338ffb20ae469c852802d10ed020e084820f03ca199c09380831ff6415c0168153234e21dc85240838272049c08480830b7e056c0a9904a82b704242df820f0cce054c8cf8a632131054e204802a810704242cc8139024e083c33380830bc61024438876f02a6039610785990bc621e43dd8871101a1dbc7a7909b21323f0c84f8407008a0fc4bbc84f3097e427425880e482a741447dd904b2ef2051601d904e8273199c0048083088e05140f281270cce00245228083088e18d4141948d0272085c08481530a7e532447280fb13760e3c094909511c245fa093c0090cce279c09341538c6a110c184813900120794a468283128a05161d88b03054104ee03186bb287d04e6228802a826705240998c45195e0c741bd826882671d8c1768c9916da337a094c38f06ae3fb2084c44302120794004802b088e41548e5820f0cce04a431a8132825304a40f282828253110c03a8005000604a4004820f03ca199c8e59055026746b43048a5b214504a60158451088e110c1848009082618d40948c8b192604cca5e8c4306de0652099c82d0ffa4f2405f807a825b09ccb27825e825300240f2935c824f10440414109810a01d40049054820f09740ff410399263264a2a8c6480c30de428e9829056e033c03c8e27192a364c030837d06b901e63a885e100f21cbc395889f0dcd033e5d489c518320df41b040798ea219c44438885113a224c0f540579c6a38dc7068c211ada1d642f08c890d8e5bda02ad3832c9627fc17f4001813a000c083801308a20c1402a805b013a000c51983090002033c0098377014a04bc2ed8107081a612c3fb889d00f211144d989271452382c692872f0c92192c4868a1d00ad033e04e800300ea10942ed801308a20714043840d00b602740018a330612004c2288d2f06d60e8c3fd87990fee22740e284451c124e0c08495372a3638cc70f86c5143a38d202ac0750002109405285db020e0274001801308a20c9419088e90282355c18280551a5e4bec287860918e101562228321064a0ddc097830900aa01bc032cbc704a234940948d3080ab01e422280551a4a4bec24188012cea31c202ac321064a0ddc097830900ca01545eb8c1f178e1b1c3ac80ed25f604ec4438609113a28744a9405586120ddc097832506420194067809d0006021c06880550252291c6988d6b072a04b497d848310021db4093810303960a9a096c6c30d92532471041298c9a1d64644813b110e223430487c30fc62274415969f025233c409686c30d8a53246b2412d943a35b2094c759072a1b1c1e586e70e121a14319887b10fe07e43dd82eb044a0b449714065855602f4527825b04a21d643638c89110e1f8c44e82a7143a0194108813282130c2460e83230271015e35192e480030424016801308220f942228107013a000c184845100ae083c191832500b628cc094825d0002021c09c8a4d05fe1fdc6928a29145a358470587e30d8e04b209cca3f148634bc7198d691f3e1b1c3fb87e3025b0a9caf780df8082010cab64001805a097c0e2800113661e0c582878d01be4642094c00307023e7c3fb87fb0ff21f8c4158889025a097ca318128825b022c0678c952d3a322a094c25f038a293c076864d03da056c21b4057802610441f28445013a000c03a845100ae405c2eb84c52e4a64c4190805b146604a41c0812d2ad6022c16a412d992a322c32689fc825303a404e800f278603fc39c813880af0274001830908a20a6c6098c1d017a5a7c41687fd129e015c190936306fa32f2084c01308220f942228107013a000c22881090252405c6098c1d017a068ca0241298612083c192805b1466)))) (q (q (ReplayFast.packedGroup 6 0x405c06c4071a02e1c7a008c0a5004e12ec86a8491007e1094005807107aa2004405876f0f76004482590991fe2187c8d24011897611cc052802721aa12cc248801101362a348db80ab2145004625d8473096612440528fc31fe60044055c19b202e5984367409b93f25de484e4071a332425c7f789f9231d00fe00280272b8e009cab280ab0e6e1d1423d8df70d721bdc24f8063004e0294b71956501561d1439b847b117637dc08f92930242277435c96d110161e1c400882f0dee127c212807104ba12cc15880ad007e53f402f809b202d02ae08f8121015502b612e869d001609bc821904f1f52584c826409b9bee0be430d809b0172247c0c040ab804e097494988bb13ba28d432f838e814722ec143800516560de464c40a180120ab4005841b0012028c156800b015a56a41b48319016e02848b483070155028605182ad00ea22ec056839f014102de00482ad13ae002a056c009055a028c00580a1076e0d8c03a8769261202b43548003060a4162056c00901421da498482ad0146002c1db8075015a16340e98111298a000a056d4790141028e00482ad0016106c0518c73014232641b686a9015a463429e838e815b028c64c82ad290a0a5a051cc9900120ab400580a1076e106c9b18c950d5203bc8e685e10159028600482ad01460c24005934b0e8e02dc4e1841b00ea3264354839b20b206acb4a8c8f07ea295cafb8005095a11dc05040b7816e028c15680752ac902de00480a30e8e0ab400589c300ea02dc1fa8a5705ce0c140a140b780124d2c05b841b09ce388a05bc0090c560fda056c3250b19028e6ea800903860c1c156800b083602b418c8009055a028c07d930f071a53cc22740ad855a002c8bd956915f502ae0048a3702d217d40ab40a193d205ac00181830a46022c0864091a0b2411c16c9034806b120c402887d10161e4440092ad0b423d2c01a96052b92648406897bc80fb00240fa406b940a0066178801880cf00242a1404f80121d1a025c009138500ae0048d92804b09244ac82cd22cd002e7fd91c10056002c119917920fa34348e5400b809e415c01590a5005e41f48e591c1001600948e786dd00964bacb628215295e1ec48d391110ade20345228409235e4d3c035841c8097470401591cb004a473c36e800b007a013c82b90a503fa41f445d9293007646e413691a7148a10248d79979238e13d4025916502aa03e4033822d18110096410800b809e00ac83e919b0686097445d9293004a473c005911101220cec04d80a100fa37dc8e340a1867603d203ec51d00e24594949825d214a01f4a4695ad235e130c8dc409b8c362492048d0a50056466c8e0907d009e0d0c01291cf00e24594949825d271646bc6fb91c7093e130c03184b32371002e015907d0016472a038d4f32cc90096852919b2db2200c3b8804f005641f41a1929311763b0c8e091cb031a0f0c012404f805641f4038834304ba013c1f340718056017603a81508057002402e9179005657948cd90a5043a3b0c16b811d239d017601580a5239e017412e804f20ae01c40c68005066501c6004804f11764a4c12e94f3070e216cb31831f11d1017600495e523364294b6c880b0f76029409791cf00561ea4af48187041e0634888893b0bf900aeaf2840d234e00ac02e917900ea0024af2919b081a469c015805d22f242941099111009a1734b6c880b0f7602948e7820f20ae29548c5807104ba4a4c0aa993d28fe02441f682912f3102461c6838f067a0eb42a84071abca466c20691a7005601748bc90a52db2202c3dd80a5239e29548c58213222257a40c688cf05e20124bf6892480bb0874852404f800a00e412e821f2ade4522025c49b1f2e038446487b080671034066402ba336011447d85ab214900960aa91108017010ca5a88fb23350026019802b03ca002c3b38109006600245d480330096002c3b38005071e0d5ca84400b80ba012c012804f0812114410b800b001200cc184802b017e53245d489451926001464785e709ce0e0202ec04b009e114410b82cb0e9a19641d5800b001200cc184802b03ca4a4c11a97e9002e017405f9040809f012c10b82cb0e9a1964071802480975794012c0090066013c012844708a2012c05e8ba9183e304c60d80b10eb602fc02d80051992000a025c04f001200942088451042e002c80b928d25320bdc025813b000a60ea025c04f0012009420884473262002c2598928804b00940048c010096405ca9985d100e1013e019800b014a03741a98091013602fc002804e813700cc01581e52aca31fa027c03318fe0794004802b000628cc005830900b60e8c3fa87cd084a199c94986b92aba08d460085d31bc653141e286db03a611a402740918016002405281e5005624a4031943f0a3a02fc22882712aca07dc35c40338286002c184802b03ca0a1c1a980bf00b628cc1d187f3266e052414182352ae600cc09684470ba500ce005830906a6016c51983a30fe64cdc0a4803301220284225896e8123002c184835300b628cc1d187f3266e111c22888f707ad00ce66f85551bca111c706400b817e00240ce8203004a00249ba81e50cce3fac8b7916b22f218240054025812200cc012844700120cdc04d804b2721026e0128447006602441ef813e812300cc01284470156034c04880ad0136112c6ef8de309ce) (q (ReplayFast.packedGroup 6 0x23e6448cdc8117027403cc05b04e6337c66c98b5028501b665681ab053901960af800a80af13a4b2e8556808b0c6c00d404193961f3a015d5ef00820114268401d864a05dc190801b17ae304c058864d273e5f9c5d48321064a006c0bb8bd70d8e0e5435483790612097400e8be706fa2ef4015808f1832255c067402b8eb22cdc9af95aa803b52445f34009a406006ca96851d00ca002400d801d0ed2383402b8d6d19125e54372888d110609ac66f93210fce38ac045930d193252446cb4009aa5a147403281a301c202ac05b97e70d5202c4015806d011605cca4880cd11f2104c004406d8d8e4c8474687e5057e05fc05a40659c6e02fc0d18e0b1ad602c4326939f192e6024cb08d94803b1aa403c401b8172006c00e8d0b1a6234cc3a8809f088a0194a9685371a4a34ac32686f3015233ec1c98095178e17841e586c700d902a600d82511a6602a4032801d1a1654b429b8d2b201e658462740a980ca006c00e8d0b0ed24c24001406580ca018a04fc06500c6006c00e8d0b2e92006c00e8d0b1a6202a41db409580360074a3c8d0a80db4c3c6784065803601b422283770172007468584910d7634c400883b7001601d4184947906422f1c2f08d332f1a18a48e6905902820192036c01b003a342c1db84910d7637b4a3c809502aa473200ecd31017234cc036801d00063464128801b06e650e43fd87f50ff220ac449888900c626ac4d78531122206dc4f784452642349439586ef0de2027c3148087016210d2036c06d017234cc3ae801d1a320e441d08251003634a46a38003088a0fa4a178d251a561fcc32686f30a52102ca0c86d704f901b6699801d0006006c68c80b90d8a1d741c8825106e650e43fd87f30ff226ac4d7882b1112111469280b10c9a239ccb180ed04fa18a431380870dde1bcc21a401d813a006e128801d1a1634b400d98b51a65006e03680eb003a342c69680b90ebe2ccc5a6801b04c501b607d806c803b34cc00e8d2d035602e43af801106fe002c31481170c9e0014083852f2932036cb51816510ba525499b87e7127224d415941078172045c327801d1a5a1d7c58681070fae223445881370ce1045e0758cb6803b007469840df8c9e1f5c44688b129d619c200ec0df01720014cb8832506fa007432781070fae223445894eb022d041e05c8d2d10ca0e9c9f3401d81d634b405c8b33196614bc00e40eb81d60e9c07d8f0301d702e469693e710d21ff408380eb1a16507c5268317099901b60368d26820f041c06f8d2d112e342c45e830907b5041e6788d2d01d6342c6ae88bc81d734cc002800301be524469680b919f600769f3885f266606ac00e40df82d2037a036c01101d601b40028b2a81d7001403681331a1634b408380b9048e03ac59981ad26b221a43fe8a4d061234c418b8313161a0f6c59d413381d601b424880b91a5a00141238b330356524459e8d31169a2d1437a93ef06a6565418483212e6103ae075810789223c0a075cd2d01721d7c69884e92eda218c44480eb02d256aa075c0b91a6234b4274976d10c622241de885d266e01b41bf8005048e2c349b0823501d60a04184835311862d32036c06d1a6103ae327814f32b101b624881490a8e34b42968d2d09d246f2034c8b1008601a4016806c81bf0dfc00540db8c9e14bcb2340c582e6004612e8005002207fc12e88bb01b64522008c25d060e041c005816b030206e409980eb0d720044aae956509464a4c00580df04ba1b84ab48325027e51fc08f8925146a067c062833f00c504ce008955d2aca002cab586dd02d503ae008955d2526559400580df04ba06040dc80eb2ad6054436e832506420ebc60f9017187a08bc002803d21d903ae0c081b90022557494995650016037c12e85b101d61b84ab48325075e04e409f813304b20cf44af40eb83024c3c0dc80112526037c69880eb081e0252075d28501d6070a0c0c0df04ba077206fc2ad1175004612e8011117609942d998ae8023004412e82ad03ba0014949825d03720edc992838d0d7637dc39a833b0966198437b408381be020a0bdc1e10f8900d60138081252600fc01a838f06ae121a01ac02701024a4c01f8129071e0d5c89d918d006a12dc1054035a12a2574823800b22fa4bf4168803480c3278c12185b88013002403040578012015a054c0090151014e004805282c300240b04177801230720b9c009192905be004832e82d700241b14141801205020b4c0090715058e00488dc82bf00242c6415b80120b020aac0092a51054e00493da828b0024474413f801264f209dc0092f9104e600485c6826b00249d84133801217ea096c009051d049e0048da2823b0024670410d80123662084c0091ae1040e0048ce681eb002411840e58012088a071c009041103860048d6881bb00246a740d980123962069c009198903460048d74819b002466d40bf801238ca05cc0091a5d02de0048e08815b002472d40ab801238d204dc0091aed01c60048da480a3002472e403f80ea004635d84bb00e2109400885d700a25984052802721aa12cc25c8491007e002c055820f32621314b8d843f013502ae5458a8d243202b484e9097212206fc0708801119220bc84d80ab2b6902b6ad081d90f6220bc8c9915702b256d48c880ab897e27aa04dc121067d01c605284bb092200fc038802721aa) (ReplayFast.packedGroup 6 0x9c00b820f006a124407383b30016028c82388d922f9003624880e701f200341a440358022083c00d8023004e005c01f812f006a08a4ad0804f05b2016680f896b2251013e00895a1004e00fc097801f1fd900d6011803f0022083c00d8017045a03cc92280068047005c011801b1baa1a540c994a28047005c00d80351baa59940ab82ad0046281201ac01704660ab411585cd041e006c01a86950b5e39e413a82f52d66599409e80392b8a0044248814d05a6535a01ac0171baa006a011d99500b1007e4b5911e802f0014011801f002e547419a8d572fda1f0400882ad01ce013401c800f006a03f40a2824f069d013651e89248047005ca8e8335003e355c2bd87c101ce008c0ab800f053204d4033867a8047007c00b951d066a4c0c3e0801100360ab41078023250a4ad439c94452e1e0aec1a24023803e08ac119820f002e547419a94011aae162498187c10022006c156800f050603e481e8491097a4d1c9e695a1009a0b5c8ce401f800a005c00f80491aae5fb402f804f124a008c0c78145002248340b64023843e0ab415a802302760ebc04c40499aae160cbf6820d0092249202fc01f009e005ca8e8335006b0c9401a404f803e005c156807503a9007e00b97ed1aae1f04027834102ce007a027c583040e05140b8401f802e355c2bd85890b065474156822b041a007c00683390e66008a00ec2f105e6039c32a800f147a048498781b2802f00149878017055a01d40114017803a039c0ab800f000a005cc0e93c30cc6012a00bc01d02ae003c07c84910022006c156930f00b64e8c8b595a11216244ca1e80170e3a008a00ec005064608ac0f8820f0022013c07c800f003a31fa027c22b05f6073c17a96b3261e6074158822b0466013c2fa82ad01ce008c1c482fd00ee073406a804a80af16bc09a405399ea4732009c013009d014603a84488087009c035404187465914029402ba922002200ac005002a273c05e81770012005402d8761311e1fcc99b9361046a02bc00e89f128960214141401d800a005400e8011165604a41ab838f005601ec00480c5002250e43f993370c9e0ab40058629008222c41cd404192d64252015c011193100761bb8064802b00741bf800300ca000c0628003003a00540088c92802b000c00a832906b20024015801100820014595852f00860a7427382528087193c05781b102ca5a8c9f38627005a217499b87c5051a010c9bf972100bd010619480090006014405781ab0f9e04c4020808d28262174305937f005a4cdc3e487c50f0a3d4a028c325261e45cc188801a80570d640088329194e32c415484e7015e06accac81310082504c2cc860b15be4dfa00ac0090c9e0d64001801d072e00543af805100ae0044653898f1962264c15486c509ce02bc0d582e902620104046885d047200b413e802b065a04141aa40579b4e31bc13d815d1b390146004801d000600543af864f06b20e5c028801112e231a44ba827f18da139c17480af035604c4362885d282609f4386805680a30024008930f06b20c940288b2b01f6025c62c86f50ebe193c03481ab00da0a540de88650ab501a6a5181010ebe193c2ae885d10d24cdc1df8071015e04c4020816506be072411d897d00d101c608c829c80a31d7c29783670f3d0056987801500221c1400d4015802232ba001c01d001201e40018981261e2752001d30f00360d644c080050006069c03f8083015e00540288071015a026c09582a5061e277a00ac1a7002a049c06c80d102560cc408580c70fdd005629781a70d52021c08680dd061e0052043c6a92fce276c2738108810703d407280e32fce04b203fc005130206e4001930f288a1d3c00d8359064a01fc08881a728aa0a1413c828b061e5be203fc1a7072e02bc06f88650f324f9c0c8814b024604040c44079800a000c00e80791836002460f80bd00fe05dc327825d015e3084297949928aa06c4b51816510ba189c044804300be4cdc3bf9769051901fe0d381770c9e02f405788b10fa61f5c99b87e310ca1e6444187cf2932064406b80b30dc61b644b3896317c2021c04482ef010608fa03cc321000a56541be8bfc80af02bc32793e72c8e059442e85990bba4cdc3f3817b26c100763b493a9088a147404e800328f2307c61080bd003a0eda004c009177a015ca3c8ccb000a000c0d28cdf019a1d8400283a100ae06bc00d8cdd06320e943fa88930fee1f8c0048bbd0d52272403c8cd7199a474c66097e70186331c2ed80c119aa51bcabf405780ae336203cc0111885015e66f8273000a000c02b8009177a62d403d40578036015ca7f8cc700122ef4a1289811885015e29781ab02061aa40048bbd06b2047400a830f261e034a004c20f001101160dc839d09960a0c08f89dc801300240278bbd04e6001400181a30012336466e807919a603342f080452dfe3354089808b19a2607c02b4079819a178413984e9008a0f3202bc0cd177a33742f080790372002466c875f04e6001400181a319820c5436396ff00ae335466993af0226081c07b80fd011633441fa938f04ee0ad40e082c500fe29ea045c273019a02c4b4c932d0a460f940108cd6801309cc00280030346033403c8bbd19ba33342228cd10ca24c3c660801b061a002203ccccd00b601e466f808b000650e43fc8889019a2ef4047844519a1))) (q (ReplayFast.packedGroup 6 0x400480070d76002c0dc944500be0fac00c82b08017000c0a980098012000411580070012003c0008003288a017c00c83388013001c001814500124c3c6ab40098002070c00d4007800657944f880070b5e288c6fb962b0092002c01c804b0606168c0cb8801105e00cc03240078006579401c804b004a0124018962910161e1c00d8007041e3cdc206801e800f00049c280348003006c00180a5001e000407c8009001e00040038003014a0e0c07f80e92bca01ac031400180020142004c24900490006003832500ea006c001813f000e0df40a29663000203dc08f84912bca27c4052812f009600e40cb8801105e01241d68383001e0a0c022805300e201741588b53081a013c03280f102c100060038003014a5794a9684450a6e01d4213800105cd001e02880050006001c114820f2bca27c4052812f009600e46618020800f006c1a980032bca27c4052812f0612016c0048007002a002c0ed804b007200940208021077600dcb6781990fee1fcc0e381e3100202bc3ef9337005e1a242ba86070c160a32003c009023e0c9c0078003014a5794036801d022a56143a2806900ce03a403580070091002602d83530612000c2ed81df00120054020927d008d00264f8807500f1000e002800904660024011800d03724a149878123021e003c80b833900060182011c009001a06e49b7930f02fa4f641d44009801a0c94007803f0036003419081b9023e00249a08ca90046405c6158024804727c49748c3d04aa0a0a004c00d023e06e4190800f01ee008c80b8003005601b402e800900b200a40a38739023609ac05d8048804703dc4f8800d023e06e4190800f007e006c0bc9299124a1044092807304aa00ec25b82b1050e010c1418bd32a5a08641a9863902b61444011816315122e3c1308a388047173cc29400d801a006c9c283090465003601a800500ea00344f8820f00aa008c01c802d009a10441a58076809b0124204801f2bea009e01f8024801b01d4224835300360034208844913e20a0c212800b00aa008c02580390906086c010999300dd003602d84090082012400f87f700761f7c0178027001a0a8c376837480130134004401d803a0022001c289000501161448044802b0a2400a406180c2002203cc175001100a60148008800f001c4604077aae60022038c1d7001101be38c800880db278c004406b800e162a034c29f0011019e9e1800880cb001ca7e405f851251f202eca3d001101667b1800880af09340044055800e428a029c2430011013e14980088097001c84b4049800e427a023c007044900f600390948073001c7e14035800e424a017c00705b5009e00382e0804b001c8534023800e40d2010c00720e9007e003909880331b040044017a56a0022006d09d000f0ab400b8019000e579400f801a800f006400d8017001a001c485805703850066010801712262084008801b002e0062010c0170036001c0e14017800e004400b801b007e008401280ef03b90086013802e802f00bc0068007003600fc03a800f004a01bc01182830442005c09f8631006a0ed41d783ad06fa27744e38647052232a40d0891f0642051c053814504d600840258161293a024a01ac5cd00ea003400281212ae60e245e98ac6805f002c006815f005e01d4143402f801a001c017837d077232f2017c00d02ee0c241a9805b2c8a1fec3cc8075050608d400880bd035254fc02a80091826198c0648121001e247c9e183268033353400c4027807e001c36789d305a2006a011c00708990036107801b001a08ccaf2801f803200446a64019800e455c164916a801b003401f801b041e00440038d4d25f5003600d800d2bca00fc00bc00700a5003603a803f001a009c00d820f000e002c17388d925f5003603a803f003600341688ffd00360034168803f0b3e009c008820f13f2001c00582e723521024522997918e205648e4400d807600fc013801b041e00340038046801b004497587b711021ee43c2802f000e459c2ed800b1876457c8ae86ed1e6e125c8ac86b1081265e48b04007800e57940a880072bca01740038201003600340038019007a03e400b80a080330ab400d8011000e579414380a3007a03e4a8484b70e95005e073802705062814161951d0b120bcc090801d0c8d003600680072bca0172006c0071042001caf28233004e0034143801b007a028407c400d800e5794119822d05e25fb401e80e7009a0122003c023007e0034003802300fa008c013812f0036005c00c8081009d006603a816e801b001c01180270036003400b822900320204051801f2606032c02c401f8646008a00cc02705020904191951c800f006c00b80072a120b644e94007802e006c0118007000a0064040829b0121006600b801b0046009c003800501ce04bc008800d02de0a0493f82410922006400f40078046009c00d8011001a005c1079213045a4c0c0f983650102028c00340238036003400b82ad0046055c14082412cca3752011c0170036003411581f10f823752006c01b0046009c00585a5002e00d4006849101f200e4027c0a300223fb44b59106806b00d400d8023002e013c052892d00b300444ec82d9233a2634ad0404f803600d4011802700161694008801701ce00fc1ff801f803e0b646c495a100b1007e7f68fdf2b42007a01ac01b0046) (q (ReplayFast.packedGroup 3 0x6c00080050005000600083b70031000600880090022000401f8025003600a401040058d52009a000c01d0022006400580490002003c2738359002500060118019002265c4a22800b00920014000801f0e721d3c19281b92932219406f9331250a005400b8057055d002e00c8011064a006c005802b001a0c3c01a402ba61e0062011c01100450066002801b003225dc01e400180020e32014c0010141008e000817280430004127401f80022caa00ec00102ad0066000838e802b000462c40138002329a007c001196100360008c5e80170004656400980020e6a003c0011931000e64b800180260004005822b0006) (ReplayFast.packedGroup 0 0x2004400340018022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38380 : (runProg 6 (evenMask 217) (s38380,get4 s38380 0) p38380).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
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
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h68 h74 h76 h82 h88 h90 h102 h104 h108 h124 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38380 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R Z6807 u68 68),(R u1 Z3 1)⟩,⟨Z962,(R Z4512 u126 126),Z7651,Z962⟩,⟨Z1813,(R (R (R Z5268 u36 36) u38 38) u102 102),Z1813,Z1813⟩,⟨(R Z2698 u124 124),(R (R Z5789 u38 38) u102 102),(R Z2698 u124 124),(R Z2698 u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z3823,(R (R Z7183 u82 82) u108 108),(R u65 Z239 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z4759 u38 38) u102 102),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2121,(R Z5375 u36 36),Z2121,Z2121⟩,⟨(R u104 Z2902 104),(R (R Z6010 u68 68) u108 108),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z512,Z4122,Z7305,Z512⟩,⟨Z1389,Z4890,Z1389,Z1389⟩,⟨Z2326,(R Z5526 u90 90),Z2326,Z2326⟩,⟨(R u127 Z3164 127),(R (R Z6363 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4282,(R (R Z7514 u24 24) u88 88),(R u15 Z732 15)⟩,⟨Z1534,(R (R Z5159 u38 38) u102 102),Z1534,Z1534⟩,⟨(R u113 Z2530 113),(R Z5661 u124 124),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,(R Z6582 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3668,(R (R Z6858 u68 68) u108 108),(R u65 Z29 65)⟩,⟨Z986,(R Z4572 u36 36),Z7720,Z986⟩,⟨Z1897,(R (R (R Z5284 u38 38) u102 102) u126 126),Z1897,Z1897⟩,⟨(R u113 Z2745 113),(R (R (R Z5805 u38 38) u102 102) u124 124),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3862,(R (R (R Z7211 u24 24) u82 82) u88 88),(R Z295 u102 102)⟩,⟨Z1181,Z4786,Z1181,Z1181⟩,⟨Z2148,(R Z5402 u126 126),Z2148,Z2148⟩,⟨Z2965,Z6079,Z2965,Z2965⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),Z4168,Z7350,(R u76 (R u74 Z603 74) 76)⟩,⟨(R u76 Z1426 76),(R Z5072 u126 126),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2351,(R (R Z5548 u36 36) u90 90),Z2351,Z2351⟩,⟨Z3203,(R (R Z6395 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z757 79),(R Z4378 u90 90),(R (R (R Z7534 u24 24) u88 88) u108 108),(R u79 Z757 79)⟩,⟨Z1606,Z5195,Z1606,Z1606⟩,⟨(R u49 Z2546 49),(R Z5704 u126 126),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3455,Z6663,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3725,Z6935,(R u1 Z90 1)⟩,⟨Z1051,(R (R Z4610 u38 38) u102 102),Z7758,Z1051⟩,⟨(R u104 Z2010 104),(R Z5317 u36 36),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z2803 u102 102) u126 126),Z5823,(R (R Z2803 u102 102) u126 126),(R (R Z2803 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z340 79),Z3885,(R Z7240 u82 82),(R u79 Z340 79)⟩,⟨(R Z1285 u90 90),(R Z4819 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2191,(R (R Z5434 u38 38) u102 102),Z2191,Z2191⟩,⟨(R (R (R Z3017 u90 90) u124 124) u126 126),(R Z6199 u82 82),(R (R (R Z3017 u90 90) u124 124) u126 126),(R (R (R Z3017 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z658 79),Z4206,(R (R Z7403 u24 24) u88 88),(R u79 Z658 79)⟩,⟨Z1490,(R (R Z5105 u36 36) u90 90),Z1490,Z1490⟩,⟨(R Z2396 u102 102),(R Z5573 u90 90),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3254 127),(R Z6475 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4420 u90 90) u126 126),(R (R (R Z7559 u24 24) u88 88) u108 108),(R u79 Z794 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5223 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),(R (R Z5721 u38 38) u102 102),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3506,(R (R Z6749 u68 68) u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3760,Z6982,(R (R Z166 u12 12) u36 36)⟩,⟨Z1082,(R Z4692 u126 126),Z7839,Z1082⟩,⟨(R u104 Z2081 104),(R Z5350 u124 124),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u127 Z2850 127),(R (R Z5962 u68 68) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4006,(R (R Z7267 u82 82) u108 108),(R u1 Z426 1)⟩,⟨(R Z1314 u10 10),(R Z4858 u126 126),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2241,Z5496,Z2241,Z2241⟩,⟨Z3087,Z6298,Z3087,Z3087⟩⟩,⟨⟨Z705,(R Z4248 u124 124),(R (R Z7497 u24 24) u88 88),Z705⟩,⟨Z1507,(R Z5138 u36 36),Z1507,Z1507⟩,⟨(R Z2479 u40 40),(R (R Z5617 u38 38) u102 102),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3273 63),Z6530,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z922,(R Z4468 u126 126),Z7593,Z922⟩,⟨Z1762,(R Z5246 u126 126),Z1762,Z1762⟩,⟨Z2665,(R (R (R Z5758 u36 36) u38 38) u102 102),Z2665,Z2665⟩,⟨Z3572,(R Z6776 u68 68),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R Z6816 u68 68),(R u1 Z9 1)⟩,⟨Z966,(R (R Z4520 u38 38) u102 102),(R Z7681 u108 108),Z966⟩,⟨(R u104 Z1845 104),(R Z5272 u36 36),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2706 49),(R (R Z5793 u38 38) u102 102),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z258,Z3829,(R (R (R Z7188 u24 24) u82 82) u88 88),Z258⟩,⟨Z1129,(R Z4770 u90 90),Z1129,Z1129⟩,⟨Z2131,(R (R Z5381 u36 36) u126 126),Z2131,Z2131⟩,⟨(R u49 Z2921 49),(R Z6018 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4134 u90 90),(R (R Z7310 u24 24) u88 88),(R u15 Z530 15)⟩,⟨Z1394,(R Z4902 u126 126),Z1394,Z1394⟩,⟨Z2330,(R (R Z5532 u36 36) u90 90),Z2330,Z2330⟩,⟨Z3182,(R (R Z6371 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z741 15),Z4302,(R (R Z7519 u24 24) u88 88),(R u15 Z741 15)⟩,⟨(R (R Z1549 u90 90) u126 126),(R (R (R Z5163 u38 38) u102 102) u124 124),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u113 Z2534 113),(R (R Z5671 u36 36) u126 126),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3372,Z6591,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,(R (R Z6877 u68 68) u108 108),(R u65 Z34 65)⟩,⟨Z1005,(R (R Z4589 u38 38) u102 102),(R Z7725 u108 108),Z1005⟩,⟨(R Z1919 u102 102),(R Z5296 u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2764,(R (R (R Z5809 u38 38) u102 102) u124 124),Z2764,Z2764⟩⟩,⟨⟨(R Z299 u102 102),Z3868,(R Z7215 u82 82),(R Z299 u102 102)⟩,⟨Z1239,(R (R Z4790 u38 38) u102 102),Z1239,Z1239⟩,⟨(R Z2162 u10 10),Z5408,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2978,Z6095,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z620 15),Z4180,Z7361,(R u15 Z620 15)⟩,⟨Z1447,(R Z5078 u36 36),Z1447,Z1447⟩,⟨Z2358,(R (R (R Z5553 u38 38) u90 90) u102 102),Z2358,Z2358⟩,⟨(R u63 Z3237 63),Z6407,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4384 u36 36) u90 90),(R (R Z7538 u24 24) u88 88),(R u15 Z766 15)⟩,⟨(R Z1630 u24 24),(R (R Z5199 u38 38) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2550 49),(R (R (R Z5708 u36 36) u38 38) u102 102),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3462,(R Z6678 u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3730,(R (R Z6949 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1058,(R (R (R Z4616 u38 38) u102 102) u124 124),(R Z7762 u108 108),Z1058⟩,⟨(R u104 Z2063 104),(R Z5328 u90 90),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u63 Z2808 63),(R Z5842 u126 126),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3943,(R Z7246 u82 82),(R u79 Z346 79)⟩,⟨Z1290,Z4831,Z1290,Z1290⟩,⟨Z2198,Z5450,Z2198,Z2198⟩,⟨(R u63 Z3037 63),(R Z6211 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z671,(R Z4216 u36 36),(R (R Z7409 u24 24) u88 88),Z671⟩,⟨Z1494,(R Z5111 u90 90),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5583 u90 90) u126 126),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),Z6490,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4432 u36 36),(R (R Z7563 u24 24) u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5228 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2622 113),Z5733,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3524,(R (R Z6753 u68 68) u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3764,Z6991,(R u1 Z200 1)⟩,⟨Z1086,(R Z4706 u126 126),(R Z7843 u108 108),Z1086⟩,⟨Z2095,Z5357,Z2095,Z2095⟩,⟨Z2860,(R (R (R Z5975 u24 24) u68 68) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4018,(R Z7282 u82 82),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1362,(R (R Z4868 u38 38) u102 102),Z1362,Z1362⟩,⟨Z2254,(R (R Z5508 u124 124) u126 126),Z2254,Z2254⟩,⟨Z3094,Z6318,Z3094,Z3094⟩⟩,⟨⟨(R u74 Z710 74),(R Z4252 u126 126),(R (R Z7501 u24 24) u88 88),(R u74 Z710 74)⟩,⟨Z1511,Z5145,Z1511,Z1511⟩,⟨(R u49 Z2509 49),(R (R Z5622 u38 38) u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3300 127),Z6546,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z934,(R (R Z4480 u38 38) u102 102),(R Z7623 u108 108),Z934⟩,⟨Z1783,Z5252,Z1783,Z1783⟩,⟨(R Z2673 u36 36),(R Z5768 u36 36),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3591,(R (R (R Z6793 u24 24) u68 68) u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R Z6829 u68 68),(R u65 Z21 65)⟩,⟨Z972,Z4538,Z7691,Z972⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z5276 u36 36) u126 126),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u113 Z2727 113),(R (R Z5797 u38 38) u102 102),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z275,Z3842,(R (R (R Z7202 u24 24) u82 82) u88 88),Z275⟩,⟨Z1167,(R Z4774 u36 36),Z1167,Z1167⟩,⟨Z2136,(R (R Z5385 u38 38) u102 102),Z2136,Z2136⟩,⟨(R u113 Z2943 113),(R Z6026 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4142,(R (R Z7318 u24 24) u88 88),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1399,Z5061,Z1399,Z1399⟩,⟨Z2341,(R Z5536 u90 90),Z2341,Z2341⟩,⟨Z3195,(R (R (R Z6382 u24 24) u88 88) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z745 79),(R Z4310 u126 126),(R (R Z7523 u24 24) u88 88),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5172,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2538 113),(R (R Z5676 u38 38) u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3380,(R Z6611 u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3699,(R Z6883 u68 68),(R u1 Z39 1)⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R Z4594 u38 38) u102 102),Z7729,(R (R Z1021 u68 68) u88 88)⟩,⟨Z1977,(R Z5302 u126 126),Z1977,Z1977⟩,⟨(R Z2777 u38 38),(R (R (R Z5813 u38 38) u102 102) u126 126),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3875,(R Z7224 u82 82),(R u15 Z309 15)⟩,⟨Z1251,Z4795,Z1251,Z1251⟩,⟨(R u74 Z2171 74),(R (R Z5417 u124 124) u126 126),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2986,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z631 15),(R Z4188 u126 126),(R Z7391 u108 108),(R u15 Z631 15)⟩,⟨Z1470,(R Z5087 u126 126),Z1470,Z1470⟩,⟨Z2367,(R (R (R (R Z5557 u38 38) u90 90) u102 102) u124 124),Z2367,Z2367⟩,⟨(R u63 Z3244 63),Z6426,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z4388 u38 38) u90 90) u102 102),(R (R Z7545 u24 24) u88 88),(R u79 Z786 79)⟩,⟨(R Z1653 u88 88),Z5205,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2570 113),(R Z5713 u36 36),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3488,Z6691,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3739,(R (R (R Z6954 u24 24) u88 88) u108 108),(R u65 Z130 65)⟩,⟨Z1069,Z4634,Z7767,Z1069⟩,⟨(R u104 Z2073 104),(R Z5333 u90 90),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u63 Z2823 63),(R Z5850 u124 124),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z364,Z3984,(R (R Z7252 u82 82) u108 108),Z364⟩,⟨Z1297,Z4843,Z1297,Z1297⟩,⟨Z2214,(R (R Z5473 u38 38) u102 102),Z2214,Z2214⟩,⟨(R u127 Z3062 127),(R Z6222 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z693 u10 10),Z4230,Z7445,(R Z693 u10 10)⟩,⟨Z1499,(R (R Z5118 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5598 u36 36),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),Z6510,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4450,Z7567,(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5234 u90 90) u126 126),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2633 113),(R Z5749 u126 126),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3538,(R (R (R Z6759 u68 68) u82 82) u108 108),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3793,(R Z7030 u108 108),(R u65 Z221 65)⟩,⟨Z1096,(R Z4718 u126 126),(R Z7847 u108 108),Z1096⟩,⟨Z2107,(R Z5363 u36 36),Z2107,Z2107⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z5990 u68 68),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z450 65),Z4032,(R (R Z7286 u82 82) u108 108),(R u65 Z450 65)⟩,⟨Z1369,(R (R Z4873 u38 38) u102 102),Z1369,Z1369⟩,⟨(R (R Z2267 u12 12) u36 36),(R (R (R Z5512 u38 38) u90 90) u102 102),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u63 Z3126 63),Z6346,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u74 Z714 74),Z4265,(R (R Z7506 u24 24) u88 88),(R u74 Z714 74)⟩,⟨Z1515,(R Z5150 u36 36),Z1515,Z1515⟩,⟨(R u49 Z2515 49),Z5640,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3320,Z6558,Z3320,Z3320⟩⟩,⟨⟨Z948,Z4492,Z7633,Z948⟩,⟨(R Z1789 u36 36),(R Z5258 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2685,(R Z5774 u36 36),Z2685,Z2685⟩,⟨Z3613,(R (R (R Z6797 u24 24) u68 68) u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R Z6838 u68 68),(R u65 Z25 65)⟩,⟨Z979,(R (R (R Z4556 u36 36) u38 38) u102 102),Z7696,Z979⟩,⟨(R Z1892 u38 38),(R (R Z5280 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2738 113),(R (R (R Z5801 u38 38) u102 102) u126 126),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z285,Z3858,(R (R (R Z7206 u24 24) u82 82) u88 88),Z285⟩,⟨(R Z1176 u88 88),Z4781,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2141,(R (R (R Z5389 u38 38) u102 102) u126 126),Z2141,Z2141⟩,⟨(R u113 Z2953 113),Z6062,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4154 u38 38) u102 102),Z7332,(R u79 Z555 79)⟩,⟨Z1407,Z5066,Z1407,Z1407⟩,⟨Z2345,(R (R (R (R Z5542 u36 36) u38 38) u90 90) u102 102),Z2345,Z2345⟩,⟨Z3199,(R (R Z6388 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4336 u38 38) u102 102),(R (R Z7528 u24 24) u88 88),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5189 u126 126),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2542 49),Z5695,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3397,Z6623,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3706,(R Z6907 u82 82),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1037,(R (R Z4604 u38 38) u102 102),Z7737,Z1037⟩,⟨(R u104 Z2004 104),(R Z5310 u124 124),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2792,Z5818,Z2792,Z2792⟩⟩,⟨⟨(R u79 Z328 79),Z3879,(R Z7234 u82 82),(R u79 Z328 79)⟩,⟨Z1274,(R Z4814 u90 90),Z1274,Z1274⟩,⟨(R u74 Z2181 74),(R Z5424 u90 90),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R (R (R Z3013 u90 90) u124 124) u126 126),(R Z6190 u82 82),(R (R (R Z3013 u90 90) u124 124) u126 126),(R (R (R Z3013 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4199 u90 90),(R (R Z7399 u24 24) u88 88),(R u79 Z647 79)⟩,⟨Z1480,(R Z5101 u126 126),Z1480,Z1480⟩,⟨Z2378,(R Z5567 u90 90),Z2378,Z2378⟩,⟨(R u127 Z3250 127),Z6443,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4406 u90 90),(R (R Z7555 u24 24) u88 88),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1659,Z5211,Z1659,Z1659⟩,⟨(R Z2593 u82 82),(R (R Z5717 u38 38) u102 102),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3495,Z6710,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3749,(R (R Z6958 u24 24) u88 88),(R Z162 u12 12)⟩,⟨Z1074,(R Z4648 u126 126),Z7795,Z1074⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5341,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u127 Z2840 127),(R Z5860 u124 124),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u104 Z383 104),Z3998,(R Z7256 u82 82),(R u104 Z383 104)⟩,⟨Z1306,(R Z4849 u36 36),Z1306,Z1306⟩,⟨(R Z2236 u108 108),(R (R Z5477 u38 38) u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3079,(R Z6230 u82 82),Z3079,Z3079⟩⟩,⟨⟨(R Z697 u10 10),Z4240,(R (R Z7492 u24 24) u88 88),(R Z697 u10 10)⟩,⟨Z1503,Z5134,Z1503,Z1503⟩,⟨Z2454,(R (R (R Z5608 u36 36) u38 38) u102 102),Z2454,Z2454⟩,⟨(R u63 Z3269 63),Z6519,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z887,Z4460,Z7584,Z887⟩,⟨Z1753,Z5240,Z1753,Z1753⟩,⟨Z2645,(R (R (R Z5754 u36 36) u38 38) u102 102),Z2645,Z2645⟩,⟨Z3543,(R (R Z6763 u68 68) u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3800,(R Z7177 u82 82),(R u65 Z232 65)⟩,⟨Z1111,(R (R Z4732 u124 124) u126 126),Z1111,Z1111⟩,⟨Z2112,Z5370,Z2112,Z2112⟩,⟨(R u104 Z2891 104),(R Z5998 u68 68),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u76 (R u74 Z496 74) 76),(R Z4042 u124 124),(R Z7290 u82 82),(R u76 (R u74 Z496 74) 76)⟩,⟨Z1376,Z4884,Z1376,Z1376⟩,⟨Z2304,(R (R Z5522 u36 36) u90 90),Z2304,Z2304⟩,⟨(R u63 Z3140 63),(R (R Z6355 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z721,Z4270,(R (R Z7510 u24 24) u88 88),Z721⟩,⟨Z1519,(R (R Z5155 u36 36) u124 124),Z1519,Z1519⟩,⟨(R u113 Z2526 113),(R Z5653 u36 36),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3326,Z6566,Z3326,Z3326⟩⟩,⟨⟨Z952,Z4504,Z7640,Z952⟩,⟨Z1799,Z5262,Z1799,Z1799⟩,⟨(R Z2694 u124 124),(R Z5783 u36 36),(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3617,(R (R (R Z6803 u24 24) u68 68) u88 88),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R Z6808 u68 68),(R u1 Z4 1)⟩,⟨Z963,(R (R Z4517 u38 38) u102 102),(R Z7673 u108 108),Z963⟩,⟨Z1814,(R Z5269 u36 36),Z1814,Z1814⟩,⟨(R Z2699 u124 124),(R (R Z5790 u38 38) u102 102),(R Z2699 u124 124),(R Z2699 u124 124)⟩⟩,⟨⟨Z244,Z3826,(R Z7185 u82 82),Z244⟩,⟨(R (R Z1125 u82 82) u88 88),Z4765,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2125,(R Z5376 u36 36),Z2125,Z2125⟩,⟨(R Z2907 u88 88),(R (R Z6011 u68 68) u108 108),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z524 15),Z4124,(R (R Z7307 u24 24) u88 88),(R u15 Z524 15)⟩,⟨Z1390,(R Z4892 u124 124),Z1390,Z1390⟩,⟨Z2327,(R Z5528 u90 90),Z2327,Z2327⟩,⟨(R u127 Z3165 127),(R (R Z6366 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4290,(R (R Z7516 u24 24) u88 88),(R u15 Z734 15)⟩,⟨Z1540,(R (R Z5160 u38 38) u102 102),Z1540,Z1540⟩,⟨(R u113 Z2531 113),(R Z5662 u126 126),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3353,(R Z6583 u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3670,(R Z6873 u68 68),(R u65 Z30 65)⟩,⟨Z990,(R Z4574 u36 36),Z7722,Z990⟩,⟨Z1912,(R Z5291 u126 126),Z1912,Z1912⟩,⟨Z2750,(R (R (R Z5806 u38 38) u102 102) u126 126),Z2750,Z2750⟩⟩,⟨⟨(R Z296 u102 102),Z3863,(R (R (R Z7212 u24 24) u82 82) u88 88),(R Z296 u102 102)⟩,⟨Z1235,Z4787,Z1235,Z1235⟩,⟨Z2150,Z5404,Z2150,Z2150⟩,⟨Z2969,(R Z6083 u108 108),Z2969,Z2969⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z4170,Z7352,(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨(R u76 Z1428 76),(R Z5074 u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2352,(R (R (R Z5550 u36 36) u90 90) u126 126),Z2352,Z2352⟩,⟨(R u63 Z3232 63),(R (R Z6398 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4381 u36 36) u90 90),(R (R Z7535 u24 24) u88 88),(R u15 Z760 15)⟩,⟨(R Z1627 u24 24),Z5196,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2547 49),(R Z5705 u124 124),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3456,Z6667,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3726,(R (R Z6946 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z1052,(R (R Z4611 u38 38) u102 102),(R Z7759 u108 108),Z1052⟩,⟨Z2029,(R (R Z5318 u38 38) u102 102),Z2029,Z2029⟩,⟨(R (R Z2804 u102 102) u126 126),Z5824,(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z341 79),Z3886,(R (R Z7243 u82 82) u108 108),(R u79 Z341 79)⟩,⟨(R Z1286 u90 90),(R (R Z4825 u90 90) u126 126),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2192,Z5439,Z2192,Z2192⟩,⟨Z3018,(R Z6202 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z659 79),Z4208,(R (R (R Z7406 u24 24) u88 88) u108 108),(R u79 Z659 79)⟩,⟨Z1491,(R (R (R Z5106 u38 38) u90 90) u102 102),Z1491,Z1491⟩,⟨(R (R Z2398 u102 102) u126 126),(R Z5574 u90 90),(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨(R u127 Z3256 127),Z6482,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z811,Z4422,(R (R (R Z7560 u24 24) u88 88) u108 108),Z811⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5224 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2608 49),(R (R Z5722 u38 38) u102 102),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3510,(R (R (R (R Z6750 u24 24) u68 68) u82 82) u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3761,(R Z6987 u108 108),(R (R Z167 u12 12) u36 36)⟩,⟨Z1083,Z4694,Z7840,Z1083⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5352,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u127 Z2852 127),(R (R Z5963 u68 68) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4013 u38 38) u102 102),(R Z7268 u82 82),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1341,(R (R (R Z4859 u36 36) u38 38) u102 102),Z1341,Z1341⟩,⟨Z2243,(R Z5504 u124 124),Z2243,Z2243⟩,⟨Z3091,Z6310,Z3091,Z3091⟩⟩,⟨⟨Z707,(R Z4249 u126 126),(R (R Z7498 u24 24) u88 88),Z707⟩,⟨Z1508,(R (R Z5139 u38 38) u102 102),Z1508,Z1508⟩,⟨(R u104 Z2494 104),(R (R Z5618 u38 38) u102 102),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3274 63),Z6534,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z924,Z4470,Z7596,Z924⟩,⟨(R Z1763 u102 102),Z5247,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2670 u36 36),(R (R (R (R Z5759 u36 36) u38 38) u102 102) u124 124),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3575,(R Z6777 u68 68),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R Z6817 u68 68),(R u1 Z18 1)⟩,⟨Z967,Z4522,Z7684,Z967⟩,⟨Z1847,(R Z5273 u36 36),Z1847,Z1847⟩,⟨(R u49 Z2707 49),(R (R (R Z5794 u38 38) u102 102) u124 124),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z261,Z3830,(R Z7191 u82 82),Z261⟩,⟨(R Z1150 u24 24),Z4771,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2133,(R (R Z5382 u38 38) u102 102),Z2133,Z2133⟩,⟨(R u49 Z2926 49),(R Z6019 u68 68),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4136 u90 90),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u15 Z531 15)⟩,⟨Z1395,Z5057,Z1395,Z1395⟩,⟨Z2331,(R (R (R Z5533 u38 38) u90 90) u102 102),Z2331,Z2331⟩,⟨Z3184,(R (R Z6378 u24 24) u88 88),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z742 79),(R Z4306 u124 124),(R (R Z7520 u24 24) u88 88),(R u79 Z742 79)⟩,⟨(R Z1550 u126 126),(R (R (R Z5164 u38 38) u102 102) u126 126),(R Z1550 u126 126),(R Z1550 u126 126)⟩,⟨(R u113 Z2535 113),(R (R Z5672 u38 38) u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3373,Z6595,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3686,(R Z6880 u68 68),Z35⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R Z4590 u38 38) u102 102),(R Z7726 u108 108),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R Z1920 u102 102),(R Z5297 u126 126),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2768,(R (R (R Z5810 u38 38) u102 102) u126 126),Z2768,Z2768⟩⟩,⟨⟨Z300,Z3871,(R Z7216 u82 82),Z300⟩,⟨Z1242,Z4791,Z1242,Z1242⟩,⟨Z2167,(R Z5411 u126 126),Z2167,Z2167⟩,⟨Z2980,(R Z6171 u82 82),Z2980,Z2980⟩⟩,⟨⟨(R u15 Z621 15),(R Z4182 u124 124),Z7375,(R u15 Z621 15)⟩,⟨Z1452,(R (R Z5079 u38 38) u102 102),Z1452,Z1452⟩,⟨Z2360,(R (R (R Z5554 u38 38) u90 90) u102 102),Z2360,Z2360⟩,⟨(R u63 Z3238 63),Z6410,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4385 u38 38) u90 90) u102 102),(R (R (R Z7541 u24 24) u88 88) u108 108),(R u15 Z767 15)⟩,⟨(R Z1631 u24 24),Z5201,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2551 49),(R Z5710 u36 36),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3463,(R Z6679 u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3732,(R (R Z6950 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1059,(R (R (R Z4618 u38 38) u102 102) u126 126),Z7763,Z1059⟩,⟨(R u104 Z2064 104),(R Z5329 u90 90),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z2811 63),Z5844,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z349,Z3978,(R Z7247 u82 82),Z349⟩,⟨Z1292,Z4832,Z1292,Z1292⟩,⟨Z2199,(R (R Z5455 u38 38) u102 102),Z2199,Z2199⟩,⟨(R u127 Z3056 127),(R (R Z6214 u82 82) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z680,(R (R Z4218 u38 38) u102 102),(R (R Z7410 u24 24) u88 88),Z680⟩,⟨Z1495,(R Z5112 u90 90),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5585 u90 90) u126 126),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),Z6494,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4434 u38 38) u102 102),(R (R Z7564 u24 24) u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1712,(R Z5229 u90 90),Z1712,Z1712⟩,⟨(R u113 Z2623 113),Z5734,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3525,(R (R Z6754 u68 68) u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3765,(R Z7027 u108 108),(R u1 Z201 1)⟩,⟨Z1093,Z4712,(R Z7844 u108 108),Z1093⟩,⟨Z2096,Z5359,Z2096,Z2096⟩,⟨(R Z2881 u24 24),(R Z5978 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z446 65),Z4022,(R (R Z7283 u82 82) u108 108),(R u65 Z446 65)⟩,⟨Z1363,(R (R Z4869 u38 38) u102 102),Z1363,Z1363⟩,⟨(R Z2263 u36 36),(R Z5509 u90 90),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3096,(R Z6330 u108 108),Z3096,Z3096⟩⟩,⟨⟨Z711,(R Z4258 u90 90),(R (R Z7502 u24 24) u88 88),Z711⟩,⟨Z1512,(R Z5146 u124 124),Z1512,Z1512⟩,⟨(R u49 Z2510 49),(R (R (R Z5623 u38 38) u102 102) u124 124),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R (R Z3316 u124 124) u126 126),Z6547,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z935,Z4482,Z7627,Z935⟩,⟨(R Z1786 u36 36),Z5253,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2679,(R Z5770 u36 36),Z2679,Z2679⟩,⟨Z3593,(R (R (R Z6794 u24 24) u68 68) u88 88),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,(R (R Z6834 u68 68) u108 108),(R u65 Z22 65)⟩,⟨Z973,(R Z4546 u124 124),(R Z7692 u108 108),Z973⟩,⟨Z1871,(R (R Z5277 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u113 Z2731 113),(R (R Z5798 u38 38) u102 102),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z276,Z3847,(R (R (R Z7203 u24 24) u82 82) u88 88),Z276⟩,⟨Z1168,(R (R Z4775 u38 38) u102 102),Z1168,Z1168⟩,⟨Z2137,(R (R Z5386 u38 38) u102 102),Z2137,Z2137⟩,⟨(R u113 Z2946 113),Z6043,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4146,(R (R Z7319 u24 24) u88 88),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1401,Z5062,Z1401,Z1401⟩,⟨Z2342,(R Z5537 u90 90),Z2342,Z2342⟩,⟨Z3196,(R (R (R Z6383 u24 24) u88 88) u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z747 79),(R Z4311 u126 126),(R (R Z7525 u24 24) u88 88),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5174,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2539 113),(R (R Z5677 u38 38) u102 102),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3392,Z6615,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3701,(R Z6901 u82 82),(R u1 Z41 1)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R Z4596 u38 38) u102 102),Z7731,(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨(R Z1999 u40 40),Z5307,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2778 u38 38),(R (R (R Z5814 u38 38) u102 102) u124 124),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u15 Z315 15),Z3876,(R Z7226 u82 82),(R u15 Z315 15)⟩,⟨Z1254,(R Z4797 u124 124),Z1254,Z1254⟩,⟨(R u74 Z2172 74),(R Z5419 u90 90),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2989,(R Z6182 u82 82),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z634 15),Z4190,Z7393,(R u15 Z634 15)⟩,⟨Z1471,(R Z5088 u90 90),Z1471,Z1471⟩,⟨(R Z2369 u38 38),(R (R (R (R Z5558 u38 38) u90 90) u102 102) u126 126),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3247 63),(R Z6430 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4392 u90 90),(R (R (R Z7552 u24 24) u88 88) u108 108),(R u79 Z787 79)⟩,⟨Z1655,(R Z5206 u124 124),Z1655,Z1655⟩,⟨(R u113 Z2572 113),(R Z5714 u36 36),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3489,Z6695,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3742,(R (R Z6955 u24 24) u88 88),(R Z139 u68 68)⟩,⟨Z1070,Z4640,Z7768,Z1070⟩,⟨(R u104 Z2074 104),(R Z5334 u90 90),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u63 Z2826 63),(R Z5851 u126 126),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z374 u24 24),Z3986,(R Z7253 u82 82),(R Z374 u24 24)⟩,⟨Z1299,Z4846,Z1299,Z1299⟩,⟨Z2229,(R (R Z5474 u38 38) u102 102),Z2229,Z2229⟩,⟨(R u127 Z3063 127),(R Z6223 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z694 u10 10),Z4232,(R (R Z7489 u24 24) u88 88),(R Z694 u10 10)⟩,⟨Z1500,Z5127,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5599 u38 38) u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),(R Z6514 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z875,Z4454,Z7577,Z875⟩,⟨(R Z1736 u36 36),Z5236,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2634 113),(R Z5751 u126 126),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3539,(R (R Z6760 u68 68) u82 82),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3794,(R Z7173 u82 82),(R u65 Z225 65)⟩,⟨(R Z1097 u24 24),(R Z4724 u124 124),(R Z7848 u108 108),(R Z1097 u24 24)⟩,⟨Z2108,(R (R Z5364 u38 38) u102 102),Z2108,Z2108⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z5991 u68 68),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z452 65),Z4034,(R Z7287 u82 82),(R u65 Z452 65)⟩,⟨Z1370,(R (R (R Z4874 u38 38) u102 102) u124 124),Z1370,Z1370⟩,⟨Z2295,(R Z5514 u90 90),Z2295,Z2295⟩,⟨(R u63 Z3127 63),(R (R Z6350 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u74 Z715 74),Z4266,(R (R (R Z7507 u24 24) u88 88) u108 108),(R u74 Z715 74)⟩,⟨Z1516,(R Z5151 u36 36),Z1516,Z1516⟩,⟨(R u49 Z2518 49),(R Z5641 u124 124),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3323,Z6559,Z3323,Z3323⟩⟩,⟨⟨Z949,Z4494,Z7637,Z949⟩,⟨Z1791,(R (R Z5259 u38 38) u102 102),Z1791,Z1791⟩,⟨Z2686,(R Z5775 u36 36),Z2686,Z2686⟩,⟨Z3614,(R (R (R Z6800 u24 24) u68 68) u88 88),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3663,(R (R Z6843 u68 68) u108 108),(R u65 Z26 65)⟩,⟨Z980,(R Z4564 u36 36),(R Z7700 u108 108),Z980⟩,⟨(R Z1893 u38 38),(R (R Z5281 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2739 113),(R (R Z5802 u38 38) u102 102),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z287,Z3859,(R (R (R Z7207 u24 24) u82 82) u88 88),Z287⟩,⟨(R Z1177 u88 88),(R Z4782 u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2142,Z5397,Z2142,Z2142⟩,⟨(R u113 Z2955 113),Z6063,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4155 u38 38) u102 102),Z7340,(R u79 Z556 79)⟩,⟨Z1409,Z5067,Z1409,Z1409⟩,⟨Z2347,(R (R Z5544 u36 36) u90 90),Z2347,Z2347⟩,⟨Z3200,(R (R Z6390 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z751 79),(R Z4372 u90 90),(R (R Z7529 u24 24) u88 88),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5192 u124 124) u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),(R Z5696 u124 124),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3399,(R Z6655 u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,(R (R Z6912 u82 82) u108 108),(R u65 Z68 65)⟩,⟨Z1038,(R (R Z4606 u38 38) u102 102),(R Z7754 u108 108),Z1038⟩,⟨(R u104 Z2006 104),(R Z5311 u126 126),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2800 u102 102) u126 126),Z5819,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z331 79),Z3880,(R Z7235 u82 82),(R u79 Z331 79)⟩,⟨Z1277,(R Z4815 u90 90),Z1277,Z1277⟩,⟨(R u74 Z2182 74),(R Z5425 u90 90),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R (R (R Z3014 u90 90) u124 124) u126 126),(R Z6194 u82 82),(R (R (R Z3014 u90 90) u124 124) u126 126),(R (R (R Z3014 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4200 u90 90),(R (R Z7400 u24 24) u88 88),(R u79 Z648 79)⟩,⟨Z1481,(R Z5102 u90 90),Z1481,Z1481⟩,⟨Z2381,(R Z5568 u90 90),Z2381,Z2381⟩,⟨(R u127 Z3251 127),Z6446,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4408 u90 90),(R (R Z7556 u24 24) u88 88),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5212 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,(R (R Z5718 u38 38) u102 102),Z2594,Z2594⟩,⟨Z3496,(R (R (R Z6717 u24 24) u68 68) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3756,Z6960,(R (R Z163 u12 12) u36 36)⟩,⟨Z1075,(R Z4668 u124 124),(R Z7833 u108 108),Z1075⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z5343 u38 38) u102 102),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u127 Z2841 127),(R Z5861 u126 126),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u104 Z394 104),Z4000,(R Z7261 u82 82),(R u104 Z394 104)⟩,⟨(R Z1309 u10 10),(R (R Z4850 u38 38) u102 102),(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨(R Z2237 u108 108),(R (R Z5478 u38 38) u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3083,(R (R Z6238 u24 24) u88 88),Z3083,Z3083⟩⟩,⟨⟨(R u74 Z702 74),Z4242,(R (R Z7493 u24 24) u88 88),(R u74 Z702 74)⟩,⟨Z1504,Z5135,Z1504,Z1504⟩,⟨(R Z2475 u40 40),(R Z5610 u36 36),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3270 63),Z6522,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z888,(R Z4462 u124 124),Z7585,Z888⟩,⟨(R Z1759 u102 102),Z5241,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2647,(R (R (R Z5755 u36 36) u38 38) u102 102),Z2647,Z2647⟩,⟨Z3560,(R (R (R Z6765 u24 24) u68 68) u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3810,(R Z7178 u82 82),(R u65 Z233 65)⟩,⟨Z1112,Z4751,Z1112,Z1112⟩,⟨Z2113,(R Z5371 u124 124),Z2113,Z2113⟩,⟨Z2896,(R Z5999 u68 68),Z2896,Z2896⟩⟩,⟨⟨(R u76 (R u74 Z498 74) 76),(R Z4044 u124 124),(R Z7291 u82 82),(R u76 (R u74 Z498 74) 76)⟩,⟨Z1381,Z4885,Z1381,Z1381⟩,⟨Z2317,(R (R (R Z5523 u38 38) u90 90) u102 102),Z2317,Z2317⟩,⟨Z3149,(R (R Z6358 u24 24) u88 88),Z3149,Z3149⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4278 u38 38) u102 102),(R (R Z7511 u24 24) u88 88),(R u15 Z726 15)⟩,⟨Z1520,(R (R Z5156 u36 36) u126 126),Z1520,Z1520⟩,⟨(R u113 Z2527 113),(R (R Z5654 u38 38) u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3327,Z6571,Z3327,Z3327⟩⟩,⟨⟨Z953,(R Z4506 u124 124),Z7642,Z953⟩,⟨Z1800,Z5264,Z1800,Z1800⟩,⟨(R Z2695 u124 124),(R (R Z5784 u36 36) u124 124),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3618,(R (R (R Z6804 u24 24) u68 68) u88 88),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R Z6814 u68 68),(R u1 Z5 1)⟩,⟨Z964,(R (R Z4518 u38 38) u102 102),Z7677,Z964⟩,⟨Z1815,(R Z5270 u36 36),Z1815,Z1815⟩,⟨Z2700,(R (R Z5791 u38 38) u102 102),Z2700,Z2700⟩⟩,⟨⟨Z247,Z3827,(R Z7186 u82 82),Z247⟩,⟨(R Z1127 u82 82),(R Z4767 u126 126),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2128,(R Z5378 u36 36),Z2128,Z2128⟩,⟨(R u49 Z2917 49),(R Z6014 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z525 15),Z4126,(R (R Z7308 u24 24) u88 88),(R u15 Z525 15)⟩,⟨Z1392,(R Z4899 u124 124),Z1392,Z1392⟩,⟨Z2328,(R Z5529 u90 90),Z2328,Z2328⟩,⟨(R u127 Z3166 127),(R (R Z6367 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4294,(R (R (R Z7517 u24 24) u88 88) u108 108),(R u15 Z735 15)⟩,⟨(R Z1547 u90 90),(R (R Z5161 u38 38) u102 102),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2532 113),(R (R (R Z5663 u36 36) u38 38) u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3357,Z6587,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3680,(R (R Z6874 u68 68) u108 108),(R u65 Z31 65)⟩,⟨(R Z992 u24 24),(R (R Z4582 u36 36) u124 124),(R Z7723 u108 108),(R Z992 u24 24)⟩,⟨Z1913,Z5292,Z1913,Z1913⟩,⟨Z2753,(R (R Z5807 u38 38) u102 102),Z2753,Z2753⟩⟩,⟨⟨(R Z297 u102 102),Z3864,(R (R (R Z7213 u24 24) u82 82) u88 88),(R Z297 u102 102)⟩,⟨Z1236,Z4788,Z1236,Z1236⟩,⟨Z2153,(R Z5406 u124 124),Z2153,Z2153⟩,⟨Z2976,Z6087,Z2976,Z2976⟩⟩,⟨⟨Z618,Z4174,(R Z7357 u108 108),Z618⟩,⟨(R u76 Z1437 76),Z5076,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2354,(R (R (R Z5551 u38 38) u90 90) u102 102),Z2354,Z2354⟩,⟨(R u63 Z3234 63),(R (R Z6399 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4382 u36 36) u90 90),(R (R Z7536 u24 24) u88 88),(R u15 Z761 15)⟩,⟨(R Z1628 u24 24),Z5197,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2548 49),(R Z5706 u126 126),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3458,Z6670,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3727,(R (R Z6947 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z1053,(R (R Z4612 u38 38) u102 102),(R Z7760 u108 108),Z1053⟩,⟨(R u104 Z2061 104),Z5323,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R Z2805 u102 102) u126 126),(R Z5833 u124 124),(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z343 79),Z3927,(R Z7244 u82 82),(R u79 Z343 79)⟩,⟨Z1287,Z4826,Z1287,Z1287⟩,⟨Z2193,Z5440,Z2193,Z2193⟩,⟨(R u63 Z3024 63),(R Z6203 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4210,(R (R Z7407 u24 24) u88 88),(R u79 Z660 79)⟩,⟨Z1492,(R Z5108 u90 90),Z1492,Z1492⟩,⟨(R (R Z2399 u102 102) u126 126),(R (R Z5576 u90 90) u126 126),(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨(R u127 Z3257 127),Z6483,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4424,(R (R Z7561 u24 24) u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5225 u36 36) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),(R (R (R Z5723 u38 38) u102 102) u124 124),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3517,(R (R Z6751 u68 68) u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3762,Z6988,(R u1 Z195 1)⟩,⟨Z1084,Z4700,Z7841,Z1084⟩,⟨Z2083,(R (R Z5354 u38 38) u102 102),Z2083,Z2083⟩,⟨Z2855,(R Z5970 u68 68),Z2855,Z2855⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4014 u38 38) u102 102),(R Z7280 u82 82),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1343,(R Z4864 u36 36),Z1343,Z1343⟩,⟨Z2245,(R Z5505 u126 126),Z2245,Z2245⟩,⟨Z3092,Z6311,Z3092,Z3092⟩⟩,⟨⟨(R u74 Z708 74),(R Z4250 u126 126),(R (R Z7499 u24 24) u88 88),(R u74 Z708 74)⟩,⟨Z1509,Z5141,Z1509,Z1509⟩,⟨(R u104 Z2495 104),(R (R Z5619 u38 38) u102 102),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3298 127),Z6535,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z925,(R Z4476 u36 36),Z7601,Z925⟩,⟨Z1765,(R Z5248 u36 36),Z1765,Z1765⟩,⟨(R Z2671 u36 36),(R (R (R (R Z5760 u36 36) u38 38) u102 102) u126 126),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3578,(R Z6778 u68 68),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R Z6826 u68 68),(R u65 Z19 65)⟩,⟨Z969,Z4530,Z7685,Z969⟩,⟨(R u104 Z1850 104),(R Z5274 u36 36),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2717 49),(R (R (R Z5795 u38 38) u102 102) u126 126),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3831,(R Z7192 u82 82),(R Z270 u38 38)⟩,⟨(R Z1153 u24 24),Z4772,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2134,(R (R Z5383 u38 38) u102 102),Z2134,Z2134⟩,⟨(R u49 Z2932 49),(R Z6022 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4138,(R (R Z7316 u24 24) u88 88),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1396,(R Z5059 u90 90),Z1396,Z1396⟩,⟨Z2339,(R Z5534 u90 90),Z2339,Z2339⟩,⟨Z3185,(R (R Z6379 u24 24) u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z743 79),(R Z4308 u124 124),(R (R Z7521 u24 24) u88 88),(R u79 Z743 79)⟩,⟨(R (R Z1551 u90 90) u126 126),Z5165,(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨(R u113 Z2536 113),(R (R Z5673 u38 38) u102 102),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3375,Z6598,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3688,(R Z6881 u68 68),(R u1 Z36 1)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R Z4591 u38 38) u102 102),Z7727,(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨(R Z1922 u102 102),Z5299,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2774 u38 38),(R (R Z5811 u38 38) u102 102),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z305 15),Z3873,(R Z7217 u82 82),(R u15 Z305 15)⟩,⟨Z1247,Z4792,Z1247,Z1247⟩,⟨(R u74 Z2169 74),(R Z5413 u124 124),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2981,(R Z6174 u82 82),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z622 15),(R Z4184 u124 124),Z7387,(R u15 Z622 15)⟩,⟨Z1467,Z5083,Z1467,Z1467⟩,⟨Z2361,(R (R (R Z5555 u38 38) u90 90) u102 102),Z2361,Z2361⟩,⟨(R u63 Z3239 63),Z6411,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4386 u38 38) u90 90) u102 102),(R (R Z7543 u24 24) u88 88),(R u15 Z768 15)⟩,⟨Z1644,Z5202,Z1644,Z1644⟩,⟨(R u113 Z2568 113),(R Z5711 u36 36),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3465,(R Z6683 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R (R Z6951 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1063,(R (R (R Z4620 u38 38) u102 102) u126 126),Z7765,Z1063⟩,⟨(R u104 Z2065 104),(R (R Z5330 u36 36) u90 90),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z2814 63),(R Z5848 u124 124),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z353,Z3980,(R Z7249 u82 82),Z353⟩,⟨Z1293,Z4835,Z1293,Z1293⟩,⟨Z2204,(R (R (R Z5464 u36 36) u38 38) u102 102),Z2204,Z2204⟩,⟨(R u127 Z3057 127),(R (R Z6215 u82 82) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z691,(R (R Z4220 u38 38) u102 102),Z7433,Z691⟩,⟨Z1496,(R (R Z5114 u90 90) u126 126),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5589 u38 38) u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),Z6495,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4436 u38 38) u102 102),(R (R Z7565 u24 24) u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5231 u90 90),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2624 113),(R Z5736 u124 124),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3528,(R (R Z6756 u68 68) u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3773,(R Z7028 u108 108),(R u1 Z211 1)⟩,⟨Z1094,(R Z4714 u124 124),(R Z7845 u108 108),Z1094⟩,⟨Z2104,(R Z5361 u124 124),Z2104,Z2104⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z5982 u68 68),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z447 65),Z4026,(R (R Z7284 u82 82) u108 108),(R u65 Z447 65)⟩,⟨Z1364,(R (R Z4871 u38 38) u102 102),Z1364,Z1364⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5510 u90 90),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3124,Z6342,Z3124,Z3124⟩⟩,⟨⟨Z712,Z4262,(R (R Z7503 u24 24) u88 88),Z712⟩,⟨Z1513,(R Z5147 u126 126),Z1513,Z1513⟩,⟨(R u49 Z2511 49),(R (R (R Z5624 u38 38) u102 102) u126 126),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3317,(R Z6551 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z940,Z4484,Z7629,Z940⟩,⟨(R Z1787 u36 36),Z5254,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2680,(R (R Z5772 u36 36) u124 124),Z2680,Z2680⟩,⟨Z3594,(R (R (R Z6795 u24 24) u68 68) u88 88),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R Z6835 u68 68),(R u65 Z23 65)⟩,⟨Z974,(R Z4550 u126 126),Z7693,Z974⟩,⟨Z1885,(R (R Z5278 u38 38) u102 102),Z1885,Z1885⟩,⟨(R u113 Z2732 113),(R (R Z5799 u38 38) u102 102),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z281,Z3848,(R (R (R Z7204 u24 24) u82 82) u88 88),Z281⟩,⟨Z1171,Z4778,Z1171,Z1171⟩,⟨Z2138,(R (R Z5387 u38 38) u102 102),Z2138,Z2138⟩,⟨(R u113 Z2947 113),(R (R Z6046 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4150 u36 36),Z7321,(R u79 Z550 79)⟩,⟨Z1403,(R Z5063 u36 36),Z1403,Z1403⟩,⟨Z2343,(R Z5538 u90 90),Z2343,Z2343⟩,⟨Z3197,(R (R Z6386 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z748 79),(R Z4312 u126 126),(R (R (R Z7526 u24 24) u88 88) u108 108),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5175,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),(R (R (R Z5678 u38 38) u102 102) u124 124),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3393,Z6619,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3703,(R (R (R Z6903 u24 24) u82 82) u88 88),(R u1 Z42 1)⟩,⟨Z1023,(R (R Z4600 u38 38) u102 102),Z7732,Z1023⟩,⟨(R Z2001 u40 40),(R Z5308 u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2779 u38 38),(R (R (R Z5815 u38 38) u102 102) u126 126),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u15 Z318 15),Z3877,(R Z7227 u82 82),(R u15 Z318 15)⟩,⟨Z1260,(R Z4798 u126 126),Z1260,Z1260⟩,⟨Z2179,(R Z5420 u90 90),Z2179,Z2179⟩,⟨Z2990,(R Z6186 u82 82),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z645 79),(R Z4197 u90 90),Z7395,(R u79 Z645 79)⟩,⟨Z1478,(R (R Z5093 u38 38) u102 102),Z1478,Z1478⟩,⟨Z2371,(R Z5559 u90 90),Z2371,Z2371⟩,⟨(R u127 Z3248 127),Z6438,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4396 u90 90),(R (R Z7553 u24 24) u88 88),(R u79 Z788 79)⟩,⟨(R Z1656 u88 88),(R Z5207 u126 126),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2573 113),(R (R Z5715 u36 36) u124 124),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3491,Z6703,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z147,Z3745,(R (R Z6956 u24 24) u88 88),Z147⟩,⟨Z1071,(R Z4644 u124 124),(R Z7787 u108 108),Z1071⟩,⟨(R u104 Z2075 104),(R Z5336 u90 90),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u127 Z2834 127),(R (R Z5852 u124 124) u126 126),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z3994 u90 90),(R Z7254 u82 82),(R (R Z377 u24 24) u40 40)⟩,⟨Z1301,(R Z4847 u124 124),Z1301,Z1301⟩,⟨Z2230,(R (R Z5475 u38 38) u102 102),Z2230,Z2230⟩,⟨(R Z3068 u124 124),(R Z6226 u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z695,Z4234,(R (R Z7490 u24 24) u88 88),Z695⟩,⟨Z1501,(R Z5128 u36 36),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5601,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),(R Z6515 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z885,Z4456,Z7580,Z885⟩,⟨(R Z1737 u38 38),(R Z5237 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2635 113),(R (R Z5752 u124 124) u126 126),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3540,(R (R Z6761 u68 68) u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3797,(R (R (R Z7174 u24 24) u82 82) u88 88),(R u65 Z226 65)⟩,⟨(R Z1100 u24 24),(R Z4728 u126 126),Z7850,(R Z1100 u24 24)⟩,⟨Z2109,Z5366,Z2109,Z2109⟩,⟨Z2886,(R Z5994 u68 68),Z2886,Z2886⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z4036,(R Z7288 u82 82),(R u76 (R u74 Z486 74) 76)⟩,⟨Z1371,(R (R (R Z4875 u38 38) u102 102) u126 126),Z1371,Z1371⟩,⟨Z2300,(R Z5515 u90 90),Z2300,Z2300⟩,⟨(R u63 Z3128 63),(R (R Z6351 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u74 Z716 74),Z4267,(R (R Z7508 u24 24) u88 88),(R u74 Z716 74)⟩,⟨Z1517,(R Z5152 u36 36),Z1517,Z1517⟩,⟨(R u49 Z2524 49),(R Z5650 u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,Z6562,Z3324,Z3324⟩⟩,⟨⟨Z950,Z4496,(R Z7638 u108 108),Z950⟩,⟨Z1796,Z5260,Z1796,Z1796⟩,⟨Z2689,(R (R Z5777 u36 36) u124 124),Z2689,Z2689⟩,⟨Z3615,(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3665,(R Z6844 u68 68),(R u65 Z27 65)⟩,⟨Z984,(R Z4566 u36 36),Z7711,Z984⟩,⟨(R Z1894 u38 38),(R (R Z5282 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2743 113),(R (R Z5803 u38 38) u102 102),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z290,Z3860,(R (R (R Z7209 u24 24) u82 82) u88 88),Z290⟩,⟨(R Z1179 u88 88),(R Z4783 u126 126),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2144,Z5399,Z2144,Z2144⟩,⟨(R u113 Z2956 113),Z6067,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4156 u38 38) u102 102),Z7342,(R u79 Z557 79)⟩,⟨Z1412,Z5069,Z1412,Z1412⟩,⟨Z2348,(R (R Z5545 u36 36) u90 90),Z2348,Z2348⟩,⟨Z3201,(R (R Z6391 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z752 79),(R Z4374 u90 90),(R (R Z7530 u24 24) u88 88),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5193,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),(R Z5697 u126 126),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3451,Z6659,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3713,Z6917,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1046,(R (R Z4608 u38 38) u102 102),Z7755,Z1046⟩,⟨(R u104 Z2007 104),(R (R Z5312 u124 124) u126 126),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2801 u126 126),(R Z5821 u124 124),(R Z2801 u126 126),(R Z2801 u126 126)⟩⟩,⟨⟨(R u79 Z334 79),Z3881,(R Z7237 u82 82),(R u79 Z334 79)⟩,⟨(R Z1282 u90 90),(R (R Z4816 u36 36) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2183 u108 108),(R Z5427 u90 90),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z6195 u82 82),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z656 79),Z4202,(R (R Z7401 u24 24) u88 88),(R u79 Z656 79)⟩,⟨Z1482,(R Z5103 u90 90),Z1482,Z1482⟩,⟨Z2387,(R Z5569 u90 90),Z2387,Z2387⟩,⟨(R u127 Z3252 127),Z6455,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4412 u90 90),(R (R (R Z7557 u24 24) u88 88) u108 108),(R u79 Z792 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5213 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2595 49),(R (R Z5719 u38 38) u102 102),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3498,(R Z6721 u68 68),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3758,(R Z6977 u108 108),(R Z164 u36 36)⟩,⟨Z1076,(R Z4672 u126 126),(R Z7835 u108 108),Z1076⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5345,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u127 Z2846 127),(R (R Z5872 u124 124) u126 126),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4002,(R Z7262 u82 82),(R (R Z400 u68 68) u88 88)⟩,⟨(R Z1311 u10 10),Z4852,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R Z2238 u108 108),(R (R (R Z5479 u38 38) u102 102) u124 124),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3085,(R (R Z6294 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u74 Z703 74),Z4244,(R (R Z7495 u24 24) u88 88),(R u74 Z703 74)⟩,⟨Z1505,(R Z5136 u124 124),Z1505,Z1505⟩,⟨Z2477,(R Z5611 u36 36),Z2477,Z2477⟩,⟨(R u63 Z3271 63),Z6523,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z889,(R Z4464 u124 124),Z7587,Z889⟩,⟨(R Z1760 u102 102),Z5243,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2652,(R (R (R Z5756 u36 36) u38 38) u102 102),Z2652,Z2652⟩,⟨Z3563,(R Z6767 u68 68),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3813,(R Z7179 u82 82),(R u65 Z237 65)⟩,⟨Z1122,(R Z4754 u90 90),Z1122,Z1122⟩,⟨Z2115,(R Z5372 u126 126),Z2115,Z2115⟩,⟨(R u104 Z2897 104),(R Z6006 u68 68),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u76 (R u74 Z500 74) 76),(R Z4046 u126 126),(R Z7292 u82 82),(R u76 (R u74 Z500 74) 76)⟩,⟨Z1382,(R Z4887 u124 124),Z1382,Z1382⟩,⟨Z2318,(R Z5524 u90 90),Z2318,Z2318⟩,⟨(R u127 Z3162 127),(R (R Z6359 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4279 u38 38) u102 102),(R (R Z7512 u24 24) u88 88),(R u15 Z730 15)⟩,⟨Z1528,(R (R Z5157 u38 38) u102 102),Z1528,Z1528⟩,⟨(R u113 Z2528 113),Z5659,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3328,Z6578,Z3328,Z3328⟩⟩,⟨⟨Z960,(R Z4508 u124 124),Z7646,Z960⟩,⟨Z1809,(R Z5266 u124 124),Z1809,Z1809⟩,⟨Z2696,(R (R Z5785 u36 36) u126 126),Z2696,Z2696⟩,⟨Z3619,(R (R (R Z6805 u24 24) u68 68) u88 88),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3637,(R Z6815 u68 68),(R u1 Z8 1)⟩,⟨Z965,(R (R Z4519 u38 38) u102 102),(R Z7680 u108 108),Z965⟩,⟨Z1817,(R Z5271 u36 36),Z1817,Z1817⟩,⟨(R u49 Z2701 49),(R (R Z5792 u38 38) u102 102),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z249,Z3828,(R Z7187 u82 82),Z249⟩,⟨(R (R Z1128 u82 82) u88 88),Z4768,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2130,(R (R Z5380 u36 36) u124 124),Z2130,Z2130⟩,⟨(R u49 Z2920 49),(R Z6015 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z529 15),Z4128,(R (R Z7309 u24 24) u88 88),(R u15 Z529 15)⟩,⟨Z1393,(R Z4901 u124 124),Z1393,Z1393⟩,⟨Z2329,(R (R Z5531 u90 90) u126 126),Z2329,Z2329⟩,⟨(R Z3175 u126 126),(R (R Z6370 u24 24) u88 88),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z739 15),Z4298,(R (R Z7518 u24 24) u88 88),(R u15 Z739 15)⟩,⟨(R (R Z1548 u90 90) u126 126),(R (R Z5162 u38 38) u102 102),(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨(R u113 Z2533 113),(R (R Z5670 u36 36) u124 124),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3359,Z6590,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3682,(R (R Z6876 u68 68) u108 108),(R u65 Z32 65)⟩,⟨(R Z995 u24 24),(R (R Z4586 u36 36) u126 126),(R Z7724 u108 108),(R Z995 u24 24)⟩,⟨(R Z1918 u102 102),Z5294,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2755,(R (R Z5808 u38 38) u102 102),Z2755,Z2755⟩⟩,⟨⟨(R Z298 u102 102),Z3866,(R (R (R Z7214 u24 24) u82 82) u88 88),(R Z298 u102 102)⟩,⟨Z1238,(R Z4789 u36 36),Z1238,Z1238⟩,⟨(R Z2159 u10 10),(R Z5407 u126 126),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2977,Z6091,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z619 15),Z4176,Z7360,(R u15 Z619 15)⟩,⟨(R (R Z1442 u90 90) u124 124),Z5077,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2355,(R (R (R Z5552 u38 38) u90 90) u102 102),Z2355,Z2355⟩,⟨(R u63 Z3235 63),Z6406,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4383 u36 36) u90 90),(R (R Z7537 u24 24) u88 88),(R u15 Z762 15)⟩,⟨Z1629,(R Z5198 u36 36),Z1629,Z1629⟩,⟨(R u49 Z2549 49),(R (R Z5707 u124 124) u126 126),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3460,(R Z6675 u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3729,(R (R Z6948 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z1057,(R (R (R Z4613 u38 38) u102 102) u124 124),(R Z7761 u108 108),Z1057⟩,⟨(R u104 Z2062 104),(R Z5327 u90 90),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2806,(R (R Z5837 u124 124) u126 126),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z3938 u38 38) u102 102),(R Z7245 u82 82),(R u79 Z344 79)⟩,⟨Z1289,(R (R Z4829 u38 38) u102 102),Z1289,Z1289⟩,⟨Z2197,(R (R Z5445 u38 38) u102 102),Z2197,Z2197⟩,⟨(R u63 Z3025 63),(R Z6210 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z669,(R Z4214 u36 36),(R (R Z7408 u24 24) u88 88),Z669⟩,⟨Z1493,(R Z5109 u90 90),Z1493,Z1493⟩,⟨(R (R Z2400 u102 102) u126 126),(R Z5577 u90 90),(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨(R u127 Z3259 127),Z6487,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4426,(R (R Z7562 u24 24) u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5226 u38 38) u90 90) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2621 113),(R (R (R Z5724 u38 38) u102 102) u126 126),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3521,(R (R Z6752 u68 68) u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3763,Z6990,(R u1 Z199 1)⟩,⟨Z1085,(R Z4704 u124 124),Z7842,Z1085⟩,⟨Z2084,Z5356,Z2084,Z2084⟩,⟨Z2859,(R (R (R Z5974 u24 24) u68 68) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R Z4016 u38 38) u102 102),(R Z7281 u82 82),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1361,(R (R Z4866 u36 36) u124 124),Z1361,Z1361⟩,⟨Z2248,(R Z5506 u124 124),Z2248,Z2248⟩,⟨Z3093,Z6315,Z3093,Z3093⟩⟩,⟨⟨(R u74 Z709 74),(R Z4251 u126 126),(R (R Z7500 u24 24) u88 88),(R u74 Z709 74)⟩,⟨Z1510,Z5144,Z1510,Z1510⟩,⟨(R Z2503 u108 108),(R (R Z5621 u38 38) u102 102),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3299 127),Z6539,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z926,(R (R Z4478 u38 38) u102 102),Z7602,Z926⟩,⟨Z1782,(R (R Z5249 u38 38) u102 102),Z1782,Z1782⟩,⟨(R Z2672 u36 36),(R (R Z5766 u36 36) u124 124),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3589,(R (R (R Z6779 u24 24) u68 68) u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R Z6828 u68 68),(R u65 Z20 65)⟩,⟨Z970,Z4534,Z7687,Z970⟩,⟨(R u104 Z1856 104),(R (R Z5275 u36 36) u124 124),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2719 49),(R (R Z5796 u38 38) u102 102),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3832,(R Z7198 u82 82),(R Z272 u38 38)⟩,⟨(R Z1154 u24 24),Z4773,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2135,(R (R Z5384 u38 38) u102 102),Z2135,Z2135⟩,⟨(R u113 Z2940 113),(R Z6023 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4140,(R (R Z7317 u24 24) u88 88),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1398,Z5060,Z1398,Z1398⟩,⟨Z2340,(R Z5535 u90 90),Z2340,Z2340⟩,⟨Z3194,(R (R (R Z6381 u24 24) u88 88) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z744 79),(R Z4309 u126 126),(R (R Z7522 u24 24) u88 88),(R u79 Z744 79)⟩,⟨(R (R Z1552 u90 90) u126 126),(R Z5170 u124 124),(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨(R u113 Z2537 113),(R (R Z5674 u38 38) u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3378,Z6607,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3697,(R Z6882 u68 68),(R u1 Z38 1)⟩,⟨(R (R Z1020 u68 68) u82 82),(R (R Z4592 u38 38) u102 102),Z7728,(R (R Z1020 u68 68) u82 82)⟩,⟨Z1923,(R Z5301 u124 124),Z1923,Z1923⟩,⟨(R Z2776 u38 38),(R (R (R Z5812 u38 38) u102 102) u124 124),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u15 Z308 15),Z3874,(R Z7223 u82 82),(R u15 Z308 15)⟩,⟨Z1248,Z4793,Z1248,Z1248⟩,⟨Z2170,(R Z5414 u126 126),Z2170,Z2170⟩,⟨Z2984,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u15 Z630 15),(R Z4186 u126 126),(R Z7388 u108 108),(R u15 Z630 15)⟩,⟨Z1469,Z5084,Z1469,Z1469⟩,⟨Z2364,(R (R (R Z5556 u38 38) u90 90) u102 102),Z2364,Z2364⟩,⟨(R u63 Z3241 63),Z6414,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R (R Z4387 u38 38) u90 90) u102 102),(R (R Z7544 u24 24) u88 88),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1645,Z5204,Z1645,Z1645⟩,⟨(R u113 Z2569 113),(R Z5712 u36 36),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3467,(R Z6686 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3735,(R (R Z6953 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1065,Z4628,Z7766,Z1065⟩,⟨(R u104 Z2066 104),(R (R (R Z5331 u38 38) u90 90) u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z2815 63),(R Z5849 u126 126),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z354,Z3982,(R Z7251 u82 82),Z354⟩,⟨Z1295,Z4842,Z1295,Z1295⟩,⟨Z2210,(R Z5466 u36 36),Z2210,Z2210⟩,⟨(R u127 Z3061 127),(R Z6219 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z692 u10 10),Z4224,Z7442,(R Z692 u10 10)⟩,⟨Z1497,(R Z5117 u36 36),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5595,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,Z6498,Z3264,Z3264⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4442,(R (R Z7566 u24 24) u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5232 u90 90),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2632 113),(R Z5737 u126 126),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3536,(R (R Z6758 u68 68) u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3774,(R Z7029 u108 108),(R u1 Z213 1)⟩,⟨Z1095,(R Z4716 u124 124),(R Z7846 u108 108),Z1095⟩,⟨Z2105,(R Z5362 u126 126),Z2105,Z2105⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z5986 u68 68),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z449 65),Z4030,(R (R Z7285 u82 82) u108 108),(R u65 Z449 65)⟩,⟨Z1366,(R (R Z4872 u38 38) u102 102),Z1366,Z1366⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R Z5511 u36 36) u90 90),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u63 Z3125 63),Z6343,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z713,Z4264,(R (R Z7504 u24 24) u88 88),Z713⟩,⟨Z1514,(R (R (R Z5148 u36 36) u38 38) u102 102),Z1514,Z1514⟩,⟨(R u49 Z2514 49),(R Z5636 u124 124),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,Z6555,Z3318,Z3318⟩⟩,⟨⟨Z941,Z4490,Z7631,Z941⟩,⟨(R Z1788 u36 36),(R Z5256 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2683,(R (R Z5773 u36 36) u126 126),Z2683,Z2683⟩,⟨Z3595,(R (R (R Z6796 u24 24) u68 68) u88 88),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R Z6836 u68 68),(R u65 Z24 65)⟩,⟨Z978,(R (R (R Z4554 u36 36) u38 38) u102 102),Z7694,Z978⟩,⟨Z1886,(R (R Z5279 u38 38) u102 102),Z1886,Z1886⟩,⟨(R u113 Z2733 113),(R (R (R Z5800 u38 38) u102 102) u124 124),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z284,Z3854,(R (R (R Z7205 u24 24) u82 82) u88 88),Z284⟩,⟨Z1174,Z4780,Z1174,Z1174⟩,⟨Z2139,(R (R (R Z5388 u38 38) u102 102) u124 124),Z2139,Z2139⟩,⟨(R u113 Z2952 113),(R (R Z6047 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4153 u38 38) u102 102),Z7331,(R u79 Z551 79)⟩,⟨Z1405,(R (R Z5064 u38 38) u102 102),Z1405,Z1405⟩,⟨Z2344,(R (R Z5541 u90 90) u126 126),Z2344,Z2344⟩,⟨Z3198,(R (R Z6387 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4334 u38 38) u102 102),(R (R Z7527 u24 24) u88 88),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5176 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,(R (R (R Z5679 u38 38) u102 102) u126 126),Z2541,Z2541⟩,⟨Z3395,Z6622,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3704,(R Z6906 u82 82),(R u1 Z45 1)⟩,⟨Z1025,(R (R Z4602 u38 38) u102 102),Z7733,Z1025⟩,⟨(R Z2002 u40 40),(R Z5309 u126 126),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2783,(R (R (R (R Z5816 u38 38) u102 102) u124 124) u126 126),Z2783,Z2783⟩⟩,⟨⟨(R u15 Z320 15),Z3878,(R (R Z7233 u82 82) u108 108),(R u15 Z320 15)⟩,⟨Z1273,(R (R Z4804 u38 38) u102 102),Z1273,Z1273⟩,⟨(R u74 Z2180 74),(R (R (R Z5422 u38 38) u90 90) u102 102),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R Z3012 u124 124) u126 126),(R Z6187 u82 82),(R (R Z3012 u124 124) u126 126),(R (R Z3012 u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4198 u90 90),Z7396,(R u79 Z646 79)⟩,⟨Z1479,(R Z5100 u124 124),Z1479,Z1479⟩,⟨Z2375,(R Z5566 u90 90),Z2375,Z2375⟩,⟨(R u127 Z3249 127),Z6442,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4400 u90 90),(R (R Z7554 u24 24) u88 88),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1657 u88 88),(R Z5208 u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2575 113),(R (R Z5716 u36 36) u126 126),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3493,Z6706,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z153,Z3746,(R (R Z6957 u24 24) u88 88),Z153⟩,⟨Z1072,(R Z4646 u126 126),Z7793,Z1072⟩,⟨(R u104 Z2076 104),(R (R Z5339 u90 90) u126 126),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2837 127),Z5853,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z3996 u90 90),(R Z7255 u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨Z1303,(R Z4848 u126 126),Z1303,Z1303⟩,⟨Z2235,(R (R Z5476 u38 38) u102 102),Z2235,Z2235⟩,⟨Z3073,(R Z6227 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R Z696 u10 10),Z4238,(R (R Z7491 u24 24) u88 88),(R Z696 u10 10)⟩,⟨Z1502,(R (R Z5129 u38 38) u102 102),Z1502,Z1502⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5606 u124 124),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),Z6518,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z886,Z4458,(R Z7583 u108 108),Z886⟩,⟨Z1752,(R (R Z5238 u38 38) u102 102),Z1752,Z1752⟩,⟨(R u113 Z2636 113),(R (R (R Z5753 u36 36) u38 38) u102 102),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3542,(R (R Z6762 u68 68) u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3799,(R Z7176 u82 82),(R u65 Z227 65)⟩,⟨Z1110,(R (R Z4730 u124 124) u126 126),Z7852,Z1110⟩,⟨Z2110,Z5369,Z2110,Z2110⟩,⟨(R u104 Z2888 104),(R Z5995 u68 68),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u76 (R u74 Z489 74) 76),Z4038,(R Z7289 u82 82),(R u76 (R u74 Z489 74) 76)⟩,⟨Z1375,Z4883,Z1375,Z1375⟩,⟨Z2303,(R Z5521 u90 90),Z2303,Z2303⟩,⟨(R u63 Z3137 63),(R (R Z6354 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z717,Z4268,(R (R Z7509 u24 24) u88 88),Z717⟩,⟨Z1518,(R Z5153 u36 36),Z1518,Z1518⟩,⟨(R u113 Z2525 113),(R Z5651 u126 126),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3325,Z6563,Z3325,Z3325⟩⟩,⟨⟨Z951,Z4498,Z7639,Z951⟩,⟨Z1798,Z5261,Z1798,Z1798⟩,⟨Z2692,(R Z5779 u36 36),Z2692,Z2692⟩,⟨Z3616,(R (R (R Z6802 u24 24) u68 68) u88 88),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3666,(R Z6847 u68 68),(R u65 Z28 65)⟩,⟨Z985,(R Z4568 u36 36),(R Z7718 u108 108),Z985⟩,⟨(R Z1896 u38 38),(R (R (R Z5283 u38 38) u102 102) u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2744 113),(R (R Z5804 u38 38) u102 102),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z294,Z3861,(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),Z294⟩,⟨(R Z1180 u88 88),(R Z4785 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2147,(R Z5401 u124 124),Z2147,Z2147⟩,⟨(R u113 Z2958 113),Z6071,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z4158,Z7343,(R u76 (R u74 Z594 74) 76)⟩,⟨Z1425,(R Z5071 u124 124),Z1425,Z1425⟩,⟨Z2349,(R (R Z5547 u36 36) u90 90),Z2349,Z2349⟩,⟨Z3202,(R (R Z6394 u24 24) u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z754 79),(R Z4376 u90 90),(R (R Z7531 u24 24) u88 88),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5194 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2545 49),(R Z5700 u124 124),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3452,Z6662,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3719,(R (R Z6932 u24 24) u88 88),Z88⟩,⟨Z1048,(R (R Z4609 u38 38) u102 102),Z7757,Z1048⟩,⟨(R u104 Z2009 104),(R Z5313 u90 90),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2802 u102 102),(R Z5822 u126 126),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u79 Z335 79),Z3884,(R Z7238 u82 82),(R u79 Z335 79)⟩,⟨(R Z1283 u90 90),(R (R (R Z4817 u38 38) u90 90) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2189,(R (R Z5430 u90 90) u126 126),Z2189,Z2189⟩,⟨(R (R Z3016 u90 90) u126 126),(R Z6198 u82 82),(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z657 79),Z4204,(R (R Z7402 u24 24) u88 88),(R u79 Z657 79)⟩,⟨Z1483,(R Z5104 u90 90),Z1483,Z1483⟩,⟨(R (R Z2395 u102 102) u126 126),(R (R Z5571 u90 90) u126 126),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u127 Z3253 127),(R Z6474 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4418 u90 90) u126 126),(R (R (R Z7558 u24 24) u88 88) u108 108),(R u79 Z793 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5222 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),(R (R Z5720 u38 38) u102 102),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3505,(R (R Z6748 u68 68) u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3759,Z6981,(R (R Z165 u12 12) u36 36)⟩,⟨Z1081,(R Z4688 u124 124),(R Z7836 u108 108),Z1081⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5348,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z2847 127),(R Z5955 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4004,(R Z7263 u82 82),(R u1 Z424 1)⟩,⟨(R Z1313 u10 10),Z4855,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R Z2240 u108 108),(R (R (R Z5480 u38 38) u102 102) u126 126),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3086,(R (R Z6295 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u74 Z704 74),(R Z4246 u124 124),(R (R (R Z7496 u24 24) u88 88) u108 108),(R u74 Z704 74)⟩,⟨Z1506,(R Z5137 u126 126),Z1506,Z1506⟩,⟨(R Z2478 u40 40),(R (R Z5615 u36 36) u124 124),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3272 63),Z6527,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z917,(R Z4466 u126 126),(R Z7592 u108 108),Z917⟩,⟨(R Z1761 u102 102),(R Z5245 u124 124),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2658,(R (R (R Z5757 u36 36) u38 38) u102 102),Z2658,Z2658⟩,⟨Z3566,(R Z6768 u68 68),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3817,(R Z7182 u82 82),(R u65 Z238 65)⟩,⟨(R (R Z1123 u82 82) u88 88),Z4757,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2116,(R (R (R Z5373 u36 36) u38 38) u102 102),Z2116,Z2116⟩,⟨(R u104 Z2899 104),(R Z6007 u68 68),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R (R u74 Z510 74) u90 90),(R Z4048 u126 126),Z7296,(R (R u74 Z510 74) u90 90)⟩,⟨Z1388,(R Z4888 u126 126),Z1388,Z1388⟩,⟨Z2319,(R Z5525 u90 90),Z2319,Z2319⟩,⟨(R u127 Z3163 127),(R (R Z6362 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4280 u38 38) u102 102),(R (R Z7513 u24 24) u88 88),(R u15 Z731 15)⟩,⟨Z1529,(R (R Z5158 u38 38) u102 102),Z1529,Z1529⟩,⟨(R u113 Z2529 113),Z5660,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3351,Z6579,Z3351,Z3351⟩⟩,⟨⟨Z961,(R Z4510 u126 126),(R Z7647 u108 108),Z961⟩,⟨Z1812,(R Z5267 u126 126),Z1812,Z1812⟩,⟨(R Z2697 u124 124),(R (R (R Z5788 u36 36) u124 124) u126 126),(R Z2697 u124 124),(R Z2697 u124 124)⟩,⟨Z3620,(R Z6806 u68 68),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38380 ok38380)
