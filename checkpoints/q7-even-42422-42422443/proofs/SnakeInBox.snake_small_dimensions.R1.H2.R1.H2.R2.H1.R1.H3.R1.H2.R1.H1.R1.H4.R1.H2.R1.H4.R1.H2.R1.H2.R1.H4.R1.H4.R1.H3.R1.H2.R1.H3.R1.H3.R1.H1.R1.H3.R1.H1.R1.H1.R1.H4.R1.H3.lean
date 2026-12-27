import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s24647 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 783705503086870544) (lf 90117) (lf 90117)) (node (lf 1053944579064422538) (lf 109956800512044) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 925773) (lf 107764957872184) (lf 925773) (lf 925773)) (node (lf 7986667575) (lf 107756703383590) (lf 7986667575) (lf 7986667575))) (node (node (lf 112709673787531) (lf 8855301925681393827856) (lf 112709673787531) (lf 112709673787531)) (node (lf 8120705081) (lf 1116992771199762486) (lf 8120705081) (lf 8120705081)) (node (lf 5973401685) (lf 76968364179464) (lf 5973401685) (lf 5973401685)) (node (lf 1153060609204125884) (lf 103361341259832) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 85771907383428) (lf 927841584031383576) (lf 85771907383428) (lf 85771907383428)) (node (lf 565315) (lf 8855419052257054507084) (lf 565315) (lf 565315)) (node (lf 121510666272924) (lf 120953527566344) (lf 121510666272924) (lf 121510666272924)) (node (lf 3408153) (lf 990899677141106756) (lf 3408153) (lf 3408153))) (node (node (lf 103914654638221) (lf 7527091322972686172188) (lf 103914654638221) (lf 103914654638221)) (node (lf 99739700883462732043010058) (lf 1004411577950584844) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68727060930605) (lf 882786895388786708) (lf 68727060930605) (lf 68727060930605)) (lf 3391829))) (node (node (node (lf 1409359877) (lf 7084252365015470014480) (lf 1409359877) (lf 1409359877)) (node (lf 1581231) (lf 1080983764853276716) (lf 1581231) (lf 1581231)) (node (lf 133605361344659) (lf 1004413780195098684) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528305946681) (lf 118754504278054) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9731956875) (lf 7896134284241535614992) (lf 9731956875) (lf 9731956875)) (node (lf 9224227823600260169882) (lf 9150566947541339553850) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136354006221000) (lf 990873288056143880) (lf 136354006221000) (lf 136354006221000)) (node (lf 2023663) (lf 990907372917112888) (lf 2023663) (lf 2023663))) (node (node (lf 31337759285257) (lf 1080969471201902616) (lf 31337759285257) (lf 31337759285257)) (node (lf 8412634141899923931268) (lf 981902372551442516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 846753699786440716) (lf 1892581) (lf 1892581)) (node (lf 3326247) (lf 990910672525819992) (lf 3326247) (lf 3326247))) (node (node (lf 221207) (lf 900805693018800156) (lf 221207) (lf 221207)) (node (lf 5167996997) (lf 1004411578487455764) (lf 5167996997) (lf 5167996997)) (node (lf 16040943791) (lf 9002812830075578630164) (lf 16040943791) (lf 16040943791)) (lf 3539297))) (node (node (node (lf 13355835527) (lf 79170474704912) (lf 13355835527) (lf 13355835527)) (node (lf 133053122240658) (lf 927837186387722286) (lf 133053122240658) (lf 133053122240658)) (node (lf 51133264076869) (lf 1004418178912763974) (lf 51133264076869) (lf 51133264076869)) (node (lf 8255266907) (lf 7305793452179133595690) (lf 8255266907) (lf 8255266907))) (node (node (lf 87970662170764) (lf 9298275985030361579536) (lf 87970662170764) (lf 87970662170764)) (node (lf 68723839311917) (lf 963875879145603136) (lf 68723839311917) (lf 68723839311917)) (node (lf 138003542139091) (lf 97863514603528) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056833) (lf 8117450201319434911804) (lf 1056833) (lf 1056833))) (node (node (lf 10537361547) (lf 113255335444504) (lf 10537361547) (lf 10537361547)) (node (lf 8486466154191170060422) (lf 105012755791880) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547845) (lf 76973062160396) (lf 16443547845) (lf 16443547845)) (lf 3391803)) (node (node (lf 1826959) (lf 1116978477548601372) (lf 1826959) (lf 1826959)) (node (lf 59929625468997) (lf 122609103093798) (lf 59929625468997) (lf 59929625468997)) (node (lf 8255332435) (lf 9002857866071852417044) (lf 8255332435) (lf 8255332435)) (lf 3482023))) (node (node (node (lf 11476787339) (lf 7600878292670588829712) (lf 11476787339) (lf 11476787339)) (node (lf 1387172460931465236) (lf 9150449851752004452406) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 12617969311018801217558) (lf 122609640243282) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 68727329235005) (lf 7305793456577180106802) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 7748434236364146507923) (lf 112155286667288) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516155) (lf 1135017065582329928) (lf 516155) (lf 516155)) (node (lf 51133398294557) (lf 945863679390810120) (lf 51133398294557) (lf 51133398294557)) (node (lf 3293443) (lf 8117459212916736180292) (lf 3293443) (lf 3293443))) (node (node (lf 51131384569869) (lf 1117024657037197336) (lf 51131384569869) (lf 51131384569869)) (node (lf 57729259970569) (lf 122610042732552) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196226605860044872) (lf 891789699013197836) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3162439)) (node (node (lf 319523) (lf 1116992771199516716) (lf 319523) (lf 319523)) (node (lf 7449731147) (lf 1004423674591936554) (lf 7449731147) (lf 7449731147)) (node (lf 8389599349) (lf 945837292856688660) (lf 8389599349) (lf 8389599349)) (lf 3539325)))) (node (node (node (node (lf 286739) (lf 900799095143333904) (lf 286739) (lf 286739)) (node (lf 59927477723149) (lf 112155823800364) (lf 59927477723149) (lf 59927477723149)) (node (lf 925713) (lf 122609640030264) (lf 925713) (lf 925713)) (node (lf 16712130743) (lf 6979780646) (lf 16712130743) (lf 16712130743))) (node (node (lf 112710479126669) (lf 7600959357463881646096) (lf 112710479126669) (lf 112710479126669)) (node (lf 94905178124558541550665754) (lf 9298239977124063477814) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901719) (lf 882782497342062600) (lf 8120901719) (lf 8120901719)) (node (lf 1007735) (lf 945863679390810168) (lf 1007735) (lf 1007735))) (node (node (lf 5838675991) (lf 1116992771199516696) (lf 5838675991) (lf 5838675991)) (node (lf 1614019) (lf 9298276018015710412876) (lf 1614019) (lf 1614019)) (node (lf 1827031) (lf 134148204101640) (lf 1827031) (lf 1827031)) (node (lf 3375389) (lf 1098986069003403332) (lf 3375389) (lf 3375389))) (node (node (lf 121506572181645) (lf 8855274910680699322396) (lf 121506572181645) (lf 121506572181645)) (node (lf 129206509478091) (lf 105012756545548) (lf 129206509478091) (lf 129206509478091)) (node (lf 110016824881924623630630988) (lf 1098959680723795988) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3424599))) (node (node (node (lf 4630683653) (lf 702640712344371216) (lf 4630683653) (lf 4630683653)) (node (lf 1581201) (lf 1135043453861691436) (lf 1581201) (lf 1581201)) (node (lf 1089990970752647314) (lf 122608163848252) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 113643749955258445145505848) (lf 6936777505910978658346) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 13892706443) (lf 9298086833846011674640) (lf 13892706443) (lf 13892706443)) (node (lf 35738222026781) (lf 7896107289032050409536) (lf 35738222026781) (lf 35738222026781)) (node (lf 16644776136) (lf 3758407688) (lf 16644776136) (lf 16644776136)) (node (lf 1958079) (lf 990910671452045368) (lf 1958079) (lf 1958079))) (node (node (lf 84626873552489231146975240) (lf 927851479636181016) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 98531217785703672605851654) (lf 1117012562409111636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 1098955282677284876) (lf 1925351) (lf 1925351)) (node (lf 3391789) (lf 1098997064119713880) (lf 3391789) (lf 3391789))) (node (node (lf 1319067) (lf 918820091528314908) (lf 1319067) (lf 1319067)) (node (lf 51132458688581) (lf 1004423673115541524) (lf 51132458688581) (lf 51132458688581)) (node (lf 8855513644349823500462) (lf 972858889278521364) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309923))) (node (node (node (lf 9739988966106397196292) (lf 1134986279256424464) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3825623061) (lf 1116988373153251374) (lf 3825623061) (lf 3825623061)) (node (lf 48933972254741) (lf 1099000917913403462) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980599003) (lf 891806191687614506) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570207763) (lf 900805692213133336) (lf 5570207763) (lf 5570207763)) (node (lf 8389107741) (lf 9298140903429819285568) (lf 8389107741) (lf 8389107741)) (node (lf 138003407855771) (lf 107756703383560) (lf 138003407855771) (lf 138003407855771)) (node (lf 17249018097) (lf 7969885255928744820796) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698111123) (lf 1117005965339246616) (lf 14698111123) (lf 14698111123)) (node (lf 57729259987013) (lf 105014769303560) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986815079) (lf 7969840193544191967244) (lf 7986815079) (lf 7986815079)) (lf 3408193)) (node (node (lf 4362346525) (lf 9298140883638609985564) (lf 4362346525) (lf 4362346525)) (node (lf 121509793849541) (lf 14966128678) (lf 121509793849541) (lf 121509793849541)) (node (lf 16443662547) (lf 7969876226739257507860) (lf 16443662547) (lf 16443662547)) (lf 3375481))) (node (node (node (lf 13624500363) (lf 8855256889685120040976) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407757334) (lf 9150485880549023481910) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415315) (lf 1098997064119550015) (lf 135804250415315) (lf 135804250415315)) (node (lf 114852675792889672121417788) (lf 891810589734125618) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1946329107) (lf 131948911886360) (lf 1946329107) (lf 1946329107)) (node (lf 1564859) (lf 9298276015816687157320) (lf 1564859) (lf 1564859)) (node (lf 6241820701) (lf 107759387836424) (lf 6241820701) (lf 6241820701)) (node (lf 3178761) (lf 7969903274725300846660) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280076) (lf 900805692213264412) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57730333745161) (lf 12818677768) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742763) (lf 8117513225325939146764) (lf 7315742763) (lf 7315742763)) (lf 3342663)) (node (node (lf 1867908) (lf 102260219002924) (lf 1867908) (lf 1867908)) (node (lf 113813078204559) (lf 122607492333618) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434676557187077582389332) (lf 9002983966861419020308) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 963849490866044944) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 1080977167783411756) (lf 1433647) (lf 1433647)) (node (lf 47834460741651) (lf 122610311200824) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577781943) (lf 103361072824358) (lf 16577781943) (lf 16577781943))) (node (node (lf 918813498284261508) (lf 9150485859658302554128) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 138001394393267) (lf 8855301948771138011194) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901717) (lf 76972793364488) (lf 8120901717) (lf 8120901717)) (node (lf 2105591) (lf 107759387836472) (lf 2105591) (lf 2105591))) (node (node (lf 12282159251) (lf 918836583665713176) (lf 12282159251) (lf 12282159251)) (node (lf 1613893) (lf 1117005965339295822) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 6936642381429482881036) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 1098987168515031110) (lf 3359007) (lf 3359007))) (node (node (lf 8117288054694580748428) (lf 7527136358968959959068) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 129207314800843) (lf 105013292875796) (lf 129207314800843) (lf 129207314800843)) (node (lf 110016824881924623227781164) (lf 7231889370199221420052) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3490139))) (node (node (node (lf 1220741) (lf 9297861653864642740240) (lf 1220741) (lf 1220741)) (node (lf 1466419) (lf 9297978763947629002798) (lf 1466419) (lf 1466419)) (node (lf 64327403610195) (lf 1004418178778546244) (lf 64327403610195) (lf 64327403610195)) (node (lf 140754200477940) (lf 972870983906426922) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 7600842263877932630150) (lf 1116971880478834704) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8389107771) (lf 918839882737614912) (lf 8389107771) (lf 8389107771)) (node (lf 51133398278171) (lf 882798990016725000) (lf 51133398278171) (lf 51133398278171)) (node (lf 8658067569) (lf 120953527566392) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269787) (lf 1117002666804314136) (lf 1269787) (lf 1269787)) (node (lf 113812943986823) (lf 1135043453861691476) (lf 113812943986823) (lf 113812943986823)) (node (lf 1089999768121016514) (lf 801717703244398604) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3162419) (lf 134148204101736) (lf 3162419) (lf 3162419))) (node (node (lf 1826977) (lf 9150503880653881835548) (lf 1826977) (lf 1826977)) (node (lf 51132458688525) (lf 1099000914557960212) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211049) (lf 1098959680723943444) (lf 7584211049) (lf 7584211049)) (lf 3260777))) (node (node (node (lf 1138699) (lf 7527055287578597376016) (lf 1138699) (lf 1138699)) (node (lf 7852154901) (lf 9150666020136072118318) (lf 7852154901) (lf 7852154901)) (node (lf 64327672045589) (lf 122609103339594) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846250203) (lf 1098971775352274986) (lf 16846250203) (lf 16846250203))) (node (node (lf 10403094675) (lf 963856087935844376) (lf 10403094675) (lf 10403094675)) (node (lf 139100906021021) (lf 918844280784126024) (lf 139100906021021) (lf 139100906021021)) (node (lf 9224371956933029609626) (lf 134148203675656) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162371) (lf 8117540273311982485564) (lf 3162371) (lf 3162371))) (node (node (lf 8043618171440365453450) (lf 131948912214040) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4899528713) (lf 12818251784) (lf 4899528713) (lf 4899528713)) (node (lf 16040911047) (lf 7305793435686459179020) (lf 16040911047) (lf 16040911047)) (lf 3522881)) (node (node (lf 270361) (lf 900815587817930796) (lf 270361) (lf 270361)) (node (lf 120960038027460) (lf 122606955462698) (lf 120960038027460) (lf 120960038027460)) (node (lf 16846315731) (lf 9002893894868871446548) (lf 16846315731) (lf 16846315731)) (lf 3539321))) (node (node (node (lf 42334217707533) (lf 8855274904083629555728) (lf 42334217707533) (lf 42334217707533)) (node (lf 135252682399894) (lf 8855355989767643299894) (lf 135252682399894) (lf 135252682399894)) (node (lf 118211661586583) (lf 1098999268176199772) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719069) (lf 1098976173398753330) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 46730922074117) (lf 900815587817930776) (lf 46730922074117) (lf 46730922074117)) (node (lf 11806208975238779568160) (lf 9150512914241415659596) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 51132995575837) (lf 108858899480584) (lf 51132995575837) (lf 51132995575837)) (node (lf 3326217) (lf 8117513256112264724548) (lf 3326217) (lf 3326217))) (node (node (lf 103914386186389) (lf 963856087935975452) (lf 103914386186389) (lf 103914386186389)) (node (lf 13490503876) (lf 1004384090159480844) (lf 13490503876) (lf 13490503876)) (node (lf 16040943819) (lf 972854492574449676) (lf 16040943819) (lf 16040943819)) (lf 3260747)) (node (node (lf 32438747504683) (lf 900825483422728236) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978770998018190) (lf 1004418177570586674) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1135043461982863588) (lf 81371109064724) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 837769590745808950)))) (node (node (node (node (lf 1204363) (lf 1134986279256260624) (lf 1204363) (lf 1204363)) (node (lf 11745452175) (lf 131948912214060) (lf 11745452175) (lf 11745452175)) (node (lf 102158438020455122562727954) (lf 14966161464) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528440393833) (lf 1098986069003108390) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3154255887) (lf 7896125277042280857616) (lf 3154255887) (lf 3154255887)) (node (lf 7010609527555859234970) (lf 8855337977568157040698) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973286937) (lf 846758097832804360) (lf 5973286937) (lf 5973286937)) (node (lf 2056439) (lf 990902974870536248) (lf 2056439) (lf 2056439))) (node (node (lf 14429905047) (lf 918839882200645656) (lf 14429905047) (lf 14429905047)) (node (lf 97926681115941660810297348) (lf 9298140911126400680014) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843811) (lf 8117234002149041668108) (lf 843811) (lf 843811)) (node (lf 3490079) (lf 990907373722501202) (lf 3490079) (lf 3490079))) (node (node (lf 8117414157133615890572) (lf 9150449837458353291292) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8634004080183119200394) (lf 122605479067668) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194347) (lf 7231925398996240449556) (lf 16175194347) (lf 16175194347)) (lf 3408225))) (node (node (node (lf 1543577607) (lf 864770297587662864) (lf 1543577607) (lf 1543577607)) (node (lf 102816619585683) (lf 900815588623450158) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995624981) (lf 122608700686404) (lf 51132995624981) (lf 51132995624981)) (node (lf 140754200461528) (lf 1098971775351849002) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 18143082815497) (lf 8855419019271705673744) (lf 18143082815497) (lf 18143082815497)) (node (lf 4362575917) (lf 927847081992372288) (lf 4362575917) (lf 4362575917)) (node (lf 12765561280206010400794) (lf 93465736462344) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1056889) (lf 134148204101688) (lf 1056889) (lf 1056889))) (node (node (lf 6107144219) (lf 981896874993221656) (lf 6107144219) (lf 6107144219)) (node (lf 118211393151111) (lf 122605479125012) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047258181) (lf 909804095509299212) (lf 7047258181) (lf 7047258181)) (lf 3359031)) (node (node (lf 1826971) (lf 8855364982673246896156) (lf 1826971) (lf 1826971)) (node (lf 5167947789) (lf 14965735462) (lf 5167947789) (lf 5167947789)) (node (lf 17181843694) (lf 7969840197942238478356) (lf 17181843694) (lf 17181843694)) (lf 3244397))) (node (node (node (lf 9597722763) (lf 9150368766067990708240) (lf 9597722763) (lf 9597722763)) (node (lf 7852236821) (lf 7527136373262611120182) (lf 7852236821) (lf 7852236821)) (node (lf 102762974726248130400518164) (lf 1099000918181838922) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727732084845) (lf 1098976173398360114) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14161207443) (lf 1134992876326060056) (lf 14161207443) (lf 14161207443)) (node (lf 1135012671898730652) (lf 9150512912042392404040) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6241869901) (lf 103361072824328) (lf 6241869901) (lf 6241869901)) (node (lf 3227907) (lf 990895279094595644) (lf 3227907) (lf 3227907))) (node (node (lf 51129505521677) (lf 1117010363385823256) (lf 51129505521677) (lf 51129505521677)) (node (lf 7047028805) (lf 107764957872136) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642313) (lf 8117450174931155845132) (lf 66528037642313) (lf 66528037642313)) (lf 3227973)) (node (node (lf 10805813393) (lf 1135002771930857516) (lf 10805813393) (lf 10805813393)) (node (lf 990904631520952460) (lf 1004411579963850794) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727597867123) (lf 909808495837659156) (lf 68727597867123) (lf 68727597867123)) (lf 3391869))) (node (node (node (lf 81000834017453136398098442) (lf 7600923328666862616592) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 35737953558553) (lf 8855364996966898057270) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798002144061571222) (lf 134153237332072) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153060609606975676) (lf 945859281344233528) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 85771907383428) (lf 1116988373152940056) (lf 85771907383428) (lf 85771907383428)) (node (lf 11806492703664705568800) (lf 1080976068271833164) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 121510733389981) (lf 1098993765584617480) (lf 121510733389981) (lf 121510733389981)) (node (lf 3326221) (lf 8117540277710028996676) (lf 3326221) (lf 3326221))) (node (node (lf 121508719730843) (lf 1134992876326191132) (lf 121508719730843) (lf 121508719730843)) (node (lf 1663051) (lf 122604942196748) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 1098955282677825548) (lf 15772246187) (lf 15772246187)) (lf 3244369)) (node (node (lf 102266259726474) (lf 1080969471201902636) (lf 102266259726474) (lf 102266259726474)) (node (lf 925775) (lf 122607492726834) (lf 925775) (lf 925775)) (node (lf 138555110105316) (lf 990885382684229670) (lf 138555110105316) (lf 138555110105316)) (lf 136347495596067))))) (node (node (node (node (node (lf 90119) (lf 819734300642705424) (lf 90119) (lf 90119)) (node (lf 33538124898317) (lf 1080973869248479276) (lf 33538124898317) (lf 33538124898317)) (node (lf 630801) (lf 122608700391480) (lf 630801) (lf 630801)) (node (lf 16712130803) (lf 111055640920102) (lf 16712130803) (lf 16712130803))) (node (node (lf 112710479093899) (lf 9150449830861283524624) (lf 112710479093899) (lf 112710479093899)) (node (lf 8120639513) (lf 8855401025763917086774) (lf 8120639513) (lf 8120639513)) (node (lf 66526426882133) (lf 801717702841434120) (lf 66526426882133) (lf 66526426882133)) (node (lf 1056891) (lf 1098981670956531768) (lf 1056891) (lf 1056891))) (node (node (lf 10470203524) (lf 100061195714584) (lf 10470203524) (lf 10470203524)) (node (lf 581699) (lf 9298140910026889052236) (lf 581699) (lf 581699)) (node (lf 138553297944732) (lf 1098999263142838280) (lf 138553297944732) (lf 138553297944732)) (node (lf 3424537) (lf 990899677409542212) (lf 3424537) (lf 3424537))) (node (node (lf 121506840682637) (lf 9150404801462079504412) (lf 121506840682637) (lf 121506840682637)) (node (lf 99740291179273090748661770) (lf 1004418175020449804) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129722466349) (lf 945837291111497748) (lf 62129722466349) (lf 62129722466349)) (lf 3424597))) (node (node (node (lf 4630585349) (lf 7379400270195359711248) (lf 4630585349) (lf 4630585349)) (node (lf 1433745) (lf 1135026961187029036) (lf 1433745) (lf 1433745)) (node (lf 1089990970954113218) (lf 1004423675799896124) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66527500640313) (lf 120953527566374) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9731956871) (lf 8043708236831480463376) (lf 9731956871) (lf 9731956871)) (node (lf 1548349) (lf 9298239979323086733370) (lf 1548349) (lf 1548349)) (node (lf 14564376776) (lf 81370839941128) (lf 14564376776) (lf 14564376776)) (node (lf 2023647) (lf 115455700910136) (lf 2023647) (lf 2023647))) (node (node (lf 48929945329673) (lf 1116998268757737496) (lf 48929945329673) (lf 48929945329673)) (node (lf 1026930679425286276) (lf 1080981565829988436) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925349) (lf 972854491231862796) (lf 1925349) (lf 1925349)) (node (lf 3162411) (lf 9003002018643323879512) (lf 3162411) (lf 3162411))) (node (node (lf 221199) (lf 8855337961075482624028) (lf 221199) (lf 221199)) (node (lf 6241755211) (lf 1004413777510744084) (lf 6241755211) (lf 6241755211)) (node (lf 16040911055) (lf 846758097833099284) (lf 16040911055) (lf 16040911055)) (lf 3162467))) (node (node (node (lf 13355901063) (lf 963849490866208784) (lf 13355901063) (lf 13355901063)) (node (lf 133053390676114) (lf 963865983540953134) (lf 133053390676114) (lf 133053390676114)) (node (lf 64327672078421) (lf 1004421477447696454) (lf 64327672078421) (lf 64327672078421)) (node (lf 8255135803) (lf 7748515309948968140842) (lf 8255135803) (lf 8255135803))) (node (node (lf 1204243) (lf 85764859985944) (lf 1204243) (lf 1204243)) (node (lf 68723839311901) (lf 1080969471202066496) (lf 68723839311901) (lf 68723839311901)) (node (lf 138003542139083) (lf 97863783038984) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249050873) (lf 882808888037507132) (lf 17249050873) (lf 17249050873))) (node (node (lf 12550643867) (lf 963883575726948376) (lf 12550643867) (lf 12550643867)) (node (lf 8486466157489704943750) (lf 122604941836296) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2007269) (lf 1098955282677432332) (lf 2007269) (lf 2007269)) (lf 3473723)) (node (node (lf 8191210140627507527822) (lf 1134992876326518812) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51132458639373) (lf 122609640030246) (lf 51132458639373) (lf 51132458639373)) (node (lf 7718199347) (lf 7305793440084505690132) (lf 7718199347) (lf 7718199347)) (lf 3506545))) (node (node (node (lf 13624270987) (lf 819734302656217104) (lf 13624270987) (lf 13624270987)) (node (lf 1499191) (lf 7600959378354602573878) (lf 1499191) (lf 1499191)) (node (lf 12618104419557713788950) (lf 1099000918718709842) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 68726792364093) (lf 7969876243231931924530) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1220629) (lf 113254932512792) (lf 1220629) (lf 1220629)) (node (lf 516151) (lf 9150548940839411433544) (lf 516151) (lf 516151)) (node (lf 68725718605853) (lf 972885277557686280) (lf 68725718605853) (lf 68725718605853)) (node (lf 3318163) (lf 891820485338775620) (lf 3318163) (lf 3318163))) (node (node (lf 85835946946058649289785356) (lf 1135039055815114776) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 7047159881) (lf 122610311200776) (lf 7047159881) (lf 7047159881)) (node (lf 13282196226605860028488) (lf 7969903243938975268876) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3211591)) (node (node (lf 352291) (lf 864793387331960876) (lf 352291) (lf 352291)) (node (lf 5302214671) (lf 122606955855914) (lf 5302214671) (lf 5302214671)) (node (lf 8121131093) (lf 9002956945263654748180) (lf 8121131093) (lf 8121131093)) (lf 3359103)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918813493921251344) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351112876580225036) (lf 1080976068271767596) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 12396716463577138528272) (lf 118760074313784) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16577880279) (lf 7248216102) (lf 16577880279) (lf 16577880279))) (node (node (lf 112710479093893) (lf 900799095949033488) (lf 112710479093893) (lf 112710479093893)) (node (lf 94905178124558541550600218) (lf 9298276005921082507318) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973401625) (lf 891789696731021320) (lf 5973401625) (lf 5973401625)) (node (lf 1007727) (lf 972885277557686328) (lf 1007727) (lf 1007727))) (node (node (lf 3691175955) (lf 1135007169977434136) (lf 3691175955) (lf 3691175955)) (node (lf 1630403) (lf 963883575726997582) (lf 1630403) (lf 1630403)) (node (lf 1827023) (lf 666609713215078412) (lf 1827023) (lf 1827023)) (node (lf 3391773) (lf 1098986069003436100) (lf 3391773) (lf 3391773))) (node (node (lf 121508719730837) (lf 9150422815860589019164) (lf 121508719730837) (lf 121508719730837)) (node (lf 113813212455051) (lf 122604942589964) (lf 113813212455051) (lf 113813212455051)) (node (lf 110016382146554406048989228) (lf 6567806583544469602324) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3490135))) (node (node (node (lf 10000375941) (lf 7895909104260166680592) (lf 10000375941) (lf 10000375941)) (node (lf 1974465) (lf 6863008546213539004462) (lf 1974465) (lf 1974465)) (node (lf 8929206034056095482002) (lf 1099000917242314812) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554777) (lf 846770192461004842) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 11745222791) (lf 963849490866536464) (lf 11745222791) (lf 11745222791)) (node (lf 68723839311931) (lf 8855337980866691924032) (lf 68723839311931) (lf 68723839311931)) (node (lf 1794139) (lf 103358119854088) (lf 1794139) (lf 1794139)) (node (lf 9445859000902036996286) (lf 118754235842616) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 84628054144109948558278664) (lf 109956800512024) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 98531217821732469624815622) (lf 1135026961187029076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 765688906225369100) (lf 1990887) (lf 1990887)) (node (lf 3457325) (lf 120953527664732) (lf 3457325) (lf 3457325))) (node (node (lf 1319063) (lf 7896125283639350624284) (lf 1319063) (lf 1319063)) (node (lf 59928551710789) (lf 105013293416468) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974385) (lf 990873288056438804) (lf 1974385) (lf 1974385)) (lf 3178857))) (node (node (node (lf 9740205138888510980100) (lf 6862972500923845558288) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7852204083) (lf 1135002771931168814) (lf 7852204083) (lf 7852204083)) (node (lf 64327403610133) (lf 945866985240674378) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980598971) (lf 972870985248866346) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570256915) (lf 918820090991050776) (lf 5570256915) (lf 5570256915)) (node (lf 68723570745373) (lf 9150666030031676768320) (lf 68723570745373) (lf 68723570745373)) (node (lf 9224371956933029675210) (lf 118753161838600) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018049) (lf 891816087292264508) (lf 17249018049) (lf 17249018049))) (node (node (lf 12550627467) (lf 1135020364117164056) (lf 12550627467) (lf 12550627467)) (node (lf 40136939708425) (lf 122606955347976) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 846753702739410956) (lf 7047274567) (lf 7047274567)) (lf 3440961)) (node (node (lf 270365) (lf 9298239962830412316700) (lf 270365) (lf 270365)) (node (lf 112713566560397) (lf 14966161446) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662515) (lf 8117450179329202356244) (lf 16443662515) (lf 16443662515)) (lf 3424633))) (node (node (node (lf 1155085) (lf 9150404794865009737744) (lf 1155085) (lf 1155085)) (node (lf 104465887019158) (lf 7600977392753112088630) (lf 104465887019158) (lf 104465887019158)) (node (lf 119311441748119) (lf 1099000919121363032) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852675792886373586534460) (lf 9002956961756329164850) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 46731190509587) (lf 136347495268376) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564855) (lf 927853679062138956) (lf 1564855) (lf 1564855)) (node (lf 8389369933) (lf 1098986069003108360) (lf 8389369933) (lf 8389369933)) (node (lf 3211529) (lf 8117477227315245695044) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663780156267462668) (lf 918820090991181852) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 119310502125765) (lf 14966161416) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449960523) (lf 9002956940865608237068) (lf 7449960523) (lf 7449960523)) (lf 3162443)) (node (node (lf 10847144907794593103878) (lf 1080966172666970156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1071978770998051014) (lf 1004406082942500914) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104933028083) (lf 990873288862040084) (lf 139104933028083) (lf 139104933028083)) (lf 100060054863916)))) (node (node (node (node (lf 1597573) (lf 981863889643962384) (lf 1597573) (lf 1597573)) (node (lf 11142112669538808283150) (lf 1117005965339246636) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 63228026216531) (lf 12818645048) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577650871) (lf 103361341259814) (lf 16577650871) (lf 16577650871))) (node (node (lf 918820095555379338) (lf 9298059812248247402512) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 103916399583387) (lf 9150449853951027707962) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973385241) (lf 76973061799944) (lf 5973385241) (lf 5973385241)) (node (lf 2105583) (lf 1098986069003108408) (lf 2105583) (lf 2105583))) (node (node (lf 14429642899) (lf 1080966172666970136) (lf 14429642899) (lf 14429642899)) (node (lf 97926681115943860034904130) (lf 1135020364117213262) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 876645) (lf 7231790286609372577804) (lf 876645) (lf 876645)) (node (lf 3408159) (lf 972888577434910794) (lf 3408159) (lf 3408159))) (node (node (lf 8117414157133615939732) (lf 7600923335263932383260) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 120410416439435) (lf 122605478920212) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 8117333085738890510356) (lf 1957999) (lf 1957999)) (lf 3244381))) (node (node (node (lf 13221666949) (lf 783705503087034384) (lf 13221666949) (lf 13221666949)) (node (lf 3959873587) (lf 7084387489496965791790) (lf 3959873587) (lf 3959873587)) (node (lf 48933972369429) (lf 1004421477313478724) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153058410315284696) (lf 990885382684344362) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1187857) (lf 1134986279256752144) (lf 1187857) (lf 1187857)) (node (lf 33539064438813) (lf 8855355995265201438784) (lf 33539064438813) (lf 33539064438813)) (node (lf 67626206978123) (lf 891806189405683720) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056893) (lf 1098999263142838328) (lf 1056893) (lf 1056893))) (node (node (lf 1946378259) (lf 927853678659469336) (lf 1946378259) (lf 1946378259)) (node (lf 127008023060679) (lf 9150666042126304673878) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 6936777489418304241676) (lf 1876069) (lf 1876069)) (lf 3375413)) (node (node (lf 1269911) (lf 9298077833243826683932) (lf 1269911) (lf 1269911)) (node (lf 59928551710733) (lf 105015306240038) (lf 59928551710733) (lf 59928551710733)) (node (lf 70926084186217) (lf 7231970434992514236436) (lf 70926084186217) (lf 70926084186217)) (lf 3309929))) (node (node (node (lf 2885787659) (lf 783705505637187600) (lf 2885787659) (lf 2885787659)) (node (lf 4094107669) (lf 9298239972726016966702) (lf 4094107669) (lf 4094107669)) (node (lf 64327135043605) (lf 111063493083210) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250171) (lf 846774590507515954) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013707411) (lf 981870486713761816) (lf 12013707411) (lf 12013707411)) (node (lf 139101174472861) (lf 8855355999663247949896) (lf 139101174472861) (lf 139101174472861)) (node (lf 9224371956382669815962) (lf 882808885621522440) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3187075) (lf 972880880585080892) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 136347495596056) (lf 1286173) (lf 1286173)) (node (lf 57730333745223) (lf 14965735432) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 7453367388276404027404) (lf 16577781959) (lf 16577781959)) (lf 3547567)) (node (node (lf 4362346513) (lf 963865983540641836) (lf 4362346513) (lf 4362346513)) (node (lf 990904631520952460) (lf 1004406082405629994) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16846315699) (lf 8117459186528457113620) (lf 16846315699) (lf 16846315699)) (lf 3187075))) (node (node (node (lf 42334217805837) (lf 9297996761853464100880) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362543159) (lf 9150503894947532996662) (lf 4362543159) (lf 4362543159)) (node (lf 135804116066455) (lf 1099000919389798492) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719037) (lf 1098976173398786098) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5704458261) (lf 918829986595848216) (lf 5704458261) (lf 5704458261)) (node (lf 11806492703664705601592) (lf 9298086866831360507980) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 68725718556701) (lf 1098987168514752520) (lf 68725718556701) (lf 68725718556701)) (node (lf 3178765) (lf 945863680867319876) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230805) (lf 981870486713892892) (lf 121506572230805) (lf 121506572230805)) (node (lf 118760746303684) (lf 122604942049292) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040943787) (lf 990868891083964428) (lf 16040943787) (lf 16040943787)) (lf 3293515)) (node (node (lf 90068884532266470469812234) (lf 918839882200645676) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 647245) (lf 990896933328093234) (lf 647245) (lf 647245)) (node (lf 138555110105330) (lf 1098959680724336660) (lf 138555110105330) (lf 138555110105330)) (lf 1135019264605519907)))) (node (node (node (node (lf 873778601320824964) (lf 702640709660016656) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 16040452267) (lf 136347495596076) (lf 16040452267) (lf 16040452267)) (node (lf 133605361377491) (lf 134153237332024) (lf 133605361377491) (lf 133605361377491)) (node (lf 70926621122665) (lf 972886377069330470) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5301723147) (lf 8855355968876922372112) (lf 5301723147) (lf 5301723147)) (node (lf 9224227824150620029098) (lf 9298077849736501100602) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120901657) (lf 882786895388639240) (lf 8120901657) (lf 8120901657)) (node (lf 2056431) (lf 111057922768952) (lf 2056431) (lf 2056431))) (node (node (lf 963870385950048390) (lf 927847081589604376) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926681115943859833552900) (lf 9150666037728258162766) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942187) (lf 666609717912698892) (lf 942187) (lf 942187)) (node (lf 3522847) (lf 9003002015344788996178) (lf 3522847) (lf 3522847))) (node (node (lf 270363) (lf 9298023790048298139676) (lf 270363) (lf 270363)) (node (lf 8634058123378647646346) (lf 1004406080929234964) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194343) (lf 7748434233061047418900) (lf 16175194343) (lf 16175194343)) (lf 3440993))) (node (node (node (lf 2617319431) (lf 900799095143497744) (lf 2617319431) (lf 2617319431)) (node (lf 133603213598867) (lf 8855337970971087274030) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135158341) (lf 122608700719172) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615731) (lf 7969840210036866383914) (lf 8389615731) (lf 8389615731))) (node (node (lf 1140957193) (lf 9298140877041540218896) (lf 1140957193) (lf 1140957193)) (node (lf 4362575901) (lf 8855365002464456196160) (lf 4362575901) (lf 4362575901)) (node (lf 12765696388745191374874) (lf 846774590507466760) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 8658034753) (lf 7453367414664683094076) (lf 8658034753) (lf 8658034753))) (node (node (lf 3959644171) (lf 1080976068271767576) (lf 3959644171) (lf 3959644171)) (node (lf 8486466157489772093634) (lf 14965792806) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852630117) (lf 972854491232010252) (lf 7852630117) (lf 7852630117)) (lf 3424567)) (node (node (lf 1237135) (lf 963856087936303132) (lf 1237135) (lf 1237135)) (node (lf 7315628109) (lf 105015977410598) (lf 7315628109) (lf 7315628109)) (node (lf 1990771) (lf 8117414150532183326740) (lf 1990771) (lf 1990771)) (lf 3309933))) (node (node (node (lf 10403029131) (lf 9297942718657935556624) (lf 10403029131) (lf 10403029131)) (node (lf 1387141674337452052) (lf 7600923349557583544374) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 1761367) (lf 1004421478253002834) (lf 1761367) (lf 1761367)) (node (lf 68727732019261) (lf 7969840214434912895026) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12013756563) (lf 100059182366744) (lf 12013756563) (lf 12013756563)) (node (lf 138551150198940) (lf 963880277192114248) (lf 138551150198940) (lf 138551150198940)) (node (lf 8389369947) (lf 103361341259784) (lf 8389369947) (lf 8389369947)) (node (lf 3252619) (lf 103361341620284) (lf 3252619) (lf 3252619))) (node (node (lf 33537050976269) (lf 1135024762163740696) (lf 33537050976269) (lf 33537050976269)) (node (lf 4899512329) (lf 122609103093768) (lf 4899512329) (lf 4899512329)) (node (lf 108807751488355205487820872) (lf 882782499758440460) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3260741)) (node (node (lf 12953329821) (lf 864791188308672556) (lf 12953329821) (lf 12953329821)) (node (lf 120960037978252) (lf 945860936517435434) (lf 120960037978252) (lf 120960037978252)) (node (lf 66528306159701) (lf 7969939277134040809492) (lf 66528306159701) (lf 66528306159701)) (lf 3416479))) (node (node (node (lf 81000834017453136196747268) (lf 864770298930003984) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 66524816023607) (lf 9150512902146787754038) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798002144061472918) (lf 134155384815720) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513900345000124) (lf 972880879511109688) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85771907383428) (lf 864791188308672536) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559201) (lf 1117004865827668044) (lf 12953559201) (lf 12953559201)) (node (lf 139103053766813) (lf 990910671452045320) (lf 139103053766813) (lf 139103053766813)) (node (lf 3277077) (lf 972885278631592004) (lf 3277077) (lf 3277077))) (node (node (lf 88521223348365) (lf 783712102706954268) (lf 88521223348365) (lf 88521223348365)) (node (lf 50033081294923) (lf 1004406080392364044) (lf 50033081294923) (lf 50033081294923)) (node (lf 1126030764498567338) (lf 1098955282677858316) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3162451)) (node (node (lf 128655344124075) (lf 1116998268757737516) (lf 128655344124075) (lf 128655344124075)) (node (lf 647185) (lf 105015306715186) (lf 647185) (lf 647185)) (node (lf 2023543) (lf 846774590507466790) (lf 2023543) (lf 2023543)) (lf 1117024657037197347))))) (node (node (node (node (node (lf 155655) (lf 837748699420622864) (lf 155655) (lf 155655)) (node (lf 59927477723179) (lf 1117002666804314156) (lf 59927477723179) (lf 59927477723179)) (node (lf 925769) (lf 122609103093816) (lf 925769) (lf 925769)) (node (lf 16712130791) (lf 118753161838630) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321394720901) (lf 9298023783451228373008) (lf 86321394720901) (lf 86321394720901)) (node (lf 66524816023577) (lf 8855419040162426601526) (lf 66524816023577) (lf 66524816023577)) (node (lf 48934106603545) (lf 76969572139016) (lf 48934106603545) (lf 48934106603545)) (node (lf 1056887) (lf 891820483057057848) (lf 1056887) (lf 1056887))) (node (node (lf 1237015) (lf 963870381587218456) (lf 1237015) (lf 1237015)) (node (lf 614467) (lf 9150666036628746534988) (lf 614467) (lf 614467)) (node (lf 138553297830044) (lf 7248609288) (lf 138553297830044) (lf 138553297830044)) (node (lf 3490073) (lf 9003002007648207601732) (lf 3490073) (lf 3490073))) (node (node (lf 121508719763613) (lf 7084387479601361141788) (lf 121508719763613) (lf 121508719763613)) (node (lf 99740291233316286277107722) (lf 1004421473555382284) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68726792429613) (lf 990873288056291348) (lf 68726792429613) (lf 68726792429613)) (lf 3359063))) (node (node (node (lf 1409392645) (lf 7526974222785304559632) (lf 1409392645) (lf 1409392645)) (node (lf 1974447) (lf 1117024657037197356) (lf 1974447) (lf 1974447)) (node (lf 981902380672499858) (lf 122608163815484) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 113643749955258445950943320) (lf 7248609318) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 13892722831) (lf 8855364976076177129488) (lf 13892722831) (lf 13892722831)) (node (lf 4362575931) (lf 7527172407557188288576) (lf 4362575931) (lf 4362575931)) (node (lf 16644776150) (lf 81371108376584) (lf 16644776150) (lf 16644776150)) (node (lf 2023615) (lf 115455969345592) (lf 2023615) (lf 2023615))) (node (node (lf 48932092846101) (lf 1135012667535654936) (lf 48932092846101) (lf 48932092846101)) (node (lf 1026932878448541828) (lf 1117010363385823316) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990885) (lf 76972793577484) (lf 1990885) (lf 1990885)) (node (lf 3309867) (lf 118754504409176) (lf 3309867) (lf 3309867))) (node (node (lf 516111) (lf 9298059818845317169180) (lf 516111) (lf 516111)) (node (lf 7315497035) (lf 1004418175557320724) (lf 7315497035) (lf 7315497035)) (node (lf 16040911023) (lf 882786895388934164) (lf 16040911023) (lf 16040911023)) (lf 3195235))) (node (node (node (lf 108861718642823) (lf 1080943082922672144) (lf 108861718642823) (lf 108861718642823)) (node (lf 1089973376620322962) (lf 981880382318870574) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 51133264076821) (lf 122608834904134) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980599027) (lf 882798992432857130) (lf 16980599027) (lf 16980599027))) (node (node (lf 1543675923) (lf 819740897712504856) (lf 1543675923) (lf 1543675923)) (node (lf 4094009373) (lf 1116998268757901376) (lf 4094009373) (lf 4094009373)) (node (lf 121510733373595) (lf 1098976173398310920) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249050865) (lf 882808888305942588) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698127515) (lf 981897974504865816) (lf 14698127515) (lf 14698127515)) (node (lf 1646665) (lf 122605478772744) (lf 1646665) (lf 1646665)) (node (lf 1876165) (lf 7231970430594467725324) (lf 1876165) (lf 1876165)) (lf 3350935)) (node (node (lf 2214830105) (lf 8855401011470265925660) (lf 2214830105) (lf 2214830105)) (node (lf 59928551661581) (lf 122610042732582) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896691) (lf 7453367392674450538516) (lf 16577896691) (lf 16577896691)) (lf 3277173))) (node (node (node (lf 11476885643) (lf 7896026197850478526480) (lf 11476885643) (lf 11476885643)) (node (lf 31339772796967) (lf 900819986669961270) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104419557713690646) (lf 1004423677678944344) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 114852675792889672658419804) (lf 882803390479368242) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1677893651) (lf 5637505048) (lf 1677893651) (lf 1677893651)) (node (lf 516143) (lf 9150666034429723279432) (lf 516143) (lf 516143)) (node (lf 6241820749) (lf 990899676335603720) (lf 6241820749) (lf 6241820749)) (node (lf 3326211) (lf 891820485607211076) (lf 3326211) (lf 3326211))) (node (node (lf 85837127537679366701088780) (lf 819740897712635932) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 5973286921) (lf 12818645000) (lf 5973286921) (lf 5973286921)) (node (lf 1925227) (lf 8117477196528920117260) (lf 1925227) (lf 1925227)) (lf 3260743)) (node (node (lf 417827) (lf 900822184887795756) (lf 417827) (lf 417827)) (node (lf 12322920480632667160590) (lf 105014769844266) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389566565) (lf 8117540251321749930004) (lf 8389566565) (lf 8389566565)) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 927820693310210064) (lf 1106053) (lf 1106053)) (node (lf 11068532865973856059404) (lf 1117004865827602476) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1728595) (lf 122610042732600) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 882808885621522470) (lf 16577880247) (lf 16577880247))) (node (node (lf 702640716170477700) (lf 8043681215233716191248) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103916399648939) (lf 7527136375461634375738) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526426882073) (lf 972854491231649800) (lf 66526426882073) (lf 66526426882073)) (node (lf 14093889000144529899582) (lf 990899676335603768) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 5838659603) (lf 864793387331960856) (lf 5838659603) (lf 5838659603)) (node (lf 1663171) (lf 981897974504915022) (lf 1663171) (lf 1663171)) (node (lf 761945) (lf 6567707499954620760076) (lf 761945) (lf 761945)) (node (lf 3490077) (lf 972886378143219782) (lf 3490077) (lf 3490077))) (node (node (lf 121508719730829) (lf 9297996768450533867548) (lf 121508719730829) (lf 121508719730829)) (node (lf 129207314784459) (lf 122604942622732) (lf 129207314784459) (lf 129207314784459)) (node (lf 110016824881924623630434348) (lf 765693304271880212) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3359067))) (node (node (node (lf 1155205) (lf 8043483056850111528976) (lf 1155205) (lf 1155205)) (node (lf 1974417) (lf 7084369475098456277038) (lf 1974417) (lf 1974417)) (node (lf 51133264076883) (lf 909834889686761540) (lf 51133264076883) (lf 51133264076883)) (node (lf 141303956283609) (lf 882798990016839722) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 13892706439) (lf 981863889644453904) (lf 13892706439) (lf 13892706439)) (node (lf 4094124077) (lf 9150485886046581620800) (lf 4094124077) (lf 4094124077)) (node (lf 51133398278219) (lf 7248068616) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105473) (lf 118754504278072) (lf 2105473) (lf 2105473))) (node (node (lf 84628054252200188107210772) (lf 963880277192015896) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 118211393167559) (lf 1117024657037197396) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990891) (lf 7969759128750899150860) (lf 1990891) (lf 1990891)) (node (lf 3359023) (lf 1098999263142936668) (lf 3359023) (lf 3359023))) (node (node (lf 1319055) (lf 8043699236229295472668) (lf 1319055) (lf 1319055)) (node (lf 42336231399437) (lf 122605479460884) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856946281) (lf 81370840236052) (lf 62129856946281) (lf 62129856946281)) (lf 3211625))) (node (node (node (lf 9740205143286557491204) (lf 7084333429808762830864) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4094058517) (lf 8855401021365870575662) (lf 4094058517) (lf 4094058517)) (node (lf 64327672045637) (lf 1004418179181199434) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315739) (lf 93465736970282) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570453523) (lf 927827290380009496) (lf 5570453523) (lf 5570453523)) (node (lf 106115557187741) (lf 9298239982621621616704) (lf 106115557187741) (lf 106115557187741)) (node (lf 8191345281055680184474) (lf 6979780616) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17248952513) (lf 909830485801779260) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698111115) (lf 117653516222488) (lf 14698111115) (lf 14698111115)) (node (lf 5973286983) (lf 105015306240008) (lf 5973286983) (lf 5973286983)) (node (lf 7047274535) (lf 846753703007846412) (lf 7047274535) (lf 7047274535)) (lf 3473729)) (node (node (lf 2214797329) (lf 9298275991627431346204) (lf 2214797329) (lf 2214797329)) (node (lf 121509793849485) (lf 134153237332006) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577880275) (lf 882786897804951572) (lf 16577880275) (lf 16577880275)) (lf 3449251))) (node (node (node (lf 24740152582149) (lf 7379535378184181071888) (lf 24740152582149) (lf 24740152582149)) (node (lf 135252682399922) (lf 918834385179476022) (lf 135252682399922) (lf 135252682399922)) (node (lf 135804250415303) (lf 122610311299164) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067245789) (lf 972875383026942002) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1946361877) (lf 819750793317302296) (lf 1946361877) (lf 1946361877)) (node (lf 1564847) (lf 8043708269816829296716) (lf 1564847) (lf 1564847)) (node (lf 6241755165) (lf 972886377069330440) (lf 6241755165) (lf 6241755165)) (node (lf 3227913) (lf 909834884116725828) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663781805736230924) (lf 927827290380140572) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 118760746303684) (lf 134153237331976) (lf 118760746303684) (lf 118760746303684)) (node (lf 8255266891) (lf 8117540246923703418892) (lf 8255266891) (lf 8255266891)) (lf 3195211)) (node (node (lf 10847144912192639614982) (lf 1116994970222805036) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 999912930287337614) (lf 882810542271004722) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104933028069) (lf 990873289130475540) (lf 139104933028069) (lf 139104933028069)) (lf 131948911886371)))) (node (node (node (node (lf 1138823) (lf 1080943082922508304) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594852366) (lf 117653516222508) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63228026183699) (lf 14966128696) (lf 63228026183699) (lf 63228026183699)) (node (lf 9150697582724241866934) (lf 1098981670956531750) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 918820095354028164) (lf 7600977371862391160848) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 138001394393259) (lf 9298023806540972556346) (lf 138001394393259) (lf 138001394393259)) (node (lf 66526426865689) (lf 1098955282677071880) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105567) (lf 108858631045176) (lf 2105567) (lf 2105567))) (node (node (lf 12282159239) (lf 1135009369000722456) (lf 12282159239) (lf 12282159239)) (node (lf 97926090784102505085681668) (lf 8855401038958056620110) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 876647) (lf 7748299120674179547148) (lf 876647) (lf 876647)) (node (lf 3440927) (lf 8117540285406610391122) (lf 3440927) (lf 3440927))) (node (node (lf 8117414157133615939724) (lf 864776895999770652) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8634058124478226456770) (lf 1004396185324437524) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584210991) (lf 801722101290909716) (lf 7584210991) (lf 7584210991)) (lf 3318163))) (node (node (node (lf 1613957) (lf 819734300642869264) (lf 1613957) (lf 1613957)) (node (lf 3959840787) (lf 8855274920576303972398) (lf 3959840787) (lf 3959840787)) (node (lf 51132995625029) (lf 1004423676336767044) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905708437720) (lf 93465468141610) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 9346855575561) (lf 8855401004873196158992) (lf 9346855575561) (lf 9346855575561)) (node (lf 68723570860077) (lf 9150503900445091135552) (lf 68723570860077) (lf 68723570860077)) (node (lf 51133398212635) (lf 972870983906312200) (lf 51133398212635) (lf 51133398212635)) (node (lf 8658067521) (lf 7248609336) (lf 8658067521) (lf 8658067521))) (node (node (lf 1946378251) (lf 112155823800344) (lf 1946378251) (lf 1946378251)) (node (lf 118210990497927) (lf 9298239994716249522262) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315726437) (lf 846753699786588172) (lf 7315726437) (lf 7315726437)) (lf 3391797)) (node (node (lf 1269903) (lf 927827290783072284) (lf 1269903) (lf 1269903)) (node (lf 6241755205) (lf 122607492284454) (lf 6241755205) (lf 6241755205)) (node (lf 7584194665) (lf 7453331363877431509012) (lf 7584194665) (lf 7584194665)) (lf 3342697))) (node (node (node (lf 5033271307) (lf 8043564121643404345360) (lf 5033271307) (lf 5033271307)) (node (lf 7852236857) (lf 9150422830154240180278) (lf 7852236857) (lf 7852236857)) (node (lf 102762974726248130400632900) (lf 122609103372362) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846119099) (lf 972875381952938034) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161191059) (lf 1080949679992307736) (lf 14161191059) (lf 14161191059)) (node (lf 105565801365660) (lf 9150503904843137646664) (lf 105565801365660) (lf 105565801365660)) (node (lf 1810525) (lf 972880879511109640) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 972880880853516348) (lf 3195139) (lf 3195139))) (node (node (lf 51129237069837) (lf 138546787287064) (lf 51129237069837) (lf 51129237069837)) (node (lf 57729259986953) (lf 105015977410568) (lf 57729259986953) (lf 57729259986953)) (node (lf 135255904018630) (lf 7748515293456293724172) (lf 135255904018630) (lf 135255904018630)) (lf 3178821)) (node (node (lf 270353) (lf 981880382318559276) (lf 270353) (lf 270353)) (node (lf 112713499443340) (lf 882810541734133802) (lf 112713499443340) (lf 112713499443340)) (node (lf 16309182643) (lf 891794097059708948) (lf 16309182643) (lf 16309182643)) (lf 3219847))) (node (node (node (lf 81000833945388945089052676) (lf 7379562399781945344016) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3825655833) (lf 9298077847537477845046) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571270) (lf 12818677864) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664395965) (lf 882808885621522488) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5704491029) (lf 95663149137944) (lf 5704491029) (lf 5704491029)) (node (lf 96718788228421268288241696) (lf 963882476215369804) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 105181121517887267174711324) (lf 972892974139195400) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3244301) (lf 945863681135755332) (lf 3244301) (lf 3244301))) (node (node (lf 103914386186381) (lf 1080949679992438812) (lf 103914386186381) (lf 103914386186381)) (node (lf 14497161414) (lf 1004400582834143244) (lf 14497161414) (lf 14497161414)) (node (lf 16846250187) (lf 9003001976861882023948) (lf 16846250187) (lf 16846250187)) (lf 3490127)) (node (node (lf 102816082649227) (lf 927847081589604396) (lf 102816082649227) (lf 102816082649227)) (node (lf 5302231057) (lf 1004423675128807474) (lf 5302231057) (lf 5302231057)) (node (lf 136355885498596) (lf 1098959680724369428) (lf 136355885498596) (lf 136355885498596)) (lf 113255335444515)))) (node (node (node (node (lf 1089541) (lf 6420169578360718196752) (lf 1089541) (lf 1089541)) (node (lf 16040452239) (lf 138546787287084) (lf 16040452239) (lf 16040452239)) (node (lf 120410953375891) (lf 134155384815672) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528306077785) (lf 1098993765584617510) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5301723143) (lf 9150503874056812068880) (lf 5301723143) (lf 5301723143)) (node (lf 9224227824150620029082) (lf 1080966172667183162) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526426767385) (lf 891794094777597960) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056415) (lf 1098989367538040888) (lf 2056415) (lf 2056415))) (node (node (lf 31337759301653) (lf 105558753935384) (lf 31337759301653) (lf 31337759301653)) (node (lf 125907840344261) (lf 9298239990318203011150) (lf 125907840344261) (lf 125907840344261)) (node (lf 876579) (lf 9002677717688710758412) (lf 876579) (lf 876579)) (node (lf 3162407) (lf 1098993765584797778) (lf 3162407) (lf 3162407))) (node (node (lf 270359) (lf 7527172387765978988572) (lf 270359) (lf 270359)) (node (lf 8634058124478159274122) (lf 882810540257738772) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194319) (lf 7969795161945964691476) (lf 16175194319) (lf 16175194319)) (lf 3490145))) (node (node (node (lf 4764803079) (lf 918813493921415184) (lf 4764803079) (lf 4764803079)) (node (lf 102266796662930) (lf 7600977388355065577518) (lf 102266796662930) (lf 102266796662930)) (node (lf 46734814781461) (lf 1098986074036666436) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615707) (lf 846770195413827626) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956877) (lf 9150666003643397701648) (lf 9731956877) (lf 9731956877)) (node (lf 8389140541) (lf 9150512907644345892928) (lf 8389140541) (lf 8389140541)) (node (lf 12765696388745191309338) (lf 882803388063301640) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1056881) (lf 7748515319844572790844) (lf 1056881) (lf 1056881))) (node (node (lf 6107389979) (lf 1117004865827602456) (lf 6107389979) (lf 6107389979)) (node (lf 7896134315035445444742) (lf 122609103093823) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315693637) (lf 990868890009927692) (lf 7315693637) (lf 7315693637)) (lf 3506487)) (node (node (lf 1826967) (lf 981870486714220572) (lf 1826967) (lf 1826967)) (node (lf 6241755149) (lf 122608700391462) (lf 6241755149) (lf 6241755149)) (node (lf 7852679251) (lf 846758100785922068) (lf 7852679251) (lf 7852679251)) (lf 3342701))) (node (node (node (lf 11476770955) (lf 7084369458605781860368) (lf 11476770955) (lf 11476770955)) (node (lf 1387172460931514418) (lf 864791189650931766) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 48934106587207) (lf 1004423677276291154) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329366109) (lf 846774593728774194) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161240211) (lf 105557411594264) (lf 14161240211) (lf 14161240211)) (node (lf 138551351550108) (lf 1080973869248577608) (lf 138551351550108) (lf 138551351550108)) (node (lf 6241869853) (lf 1098981670956531720) (lf 6241869853) (lf 6241869853)) (node (lf 3260675) (lf 1098981670956924988) (lf 3260675) (lf 3260675))) (node (node (lf 51129237020685) (lf 1080983764853276696) (lf 51129237020685) (lf 51129237020685)) (node (lf 57730333745221) (lf 115461539381256) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282160193960349040712) (lf 882782500026875916) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3293509)) (node (node (lf 12953329809) (lf 900819985864507436) (lf 12953329809) (lf 12953329809)) (node (lf 1695823) (lf 1004418177033715754) (lf 1695823) (lf 1695823)) (node (lf 68727329415253) (lf 8117513229723985657876) (lf 68727329415253) (lf 68727329415253)) (lf 3473789))) (node (node (node (lf 81000834017453136398098436) (lf 7896071233846752313360) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 66524279136281) (lf 9298086854736732602422) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798001593970114710) (lf 134155384815724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606779068) (lf 990895278289027128) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10470203538) (lf 900819985864507416) (lf 10470203538) (lf 10470203538)) (node (lf 17248559293) (lf 1135019264605585484) (lf 17248559293) (lf 17248559293)) (node (lf 139103053652125) (lf 118754235842568) (lf 139103053652125) (lf 139103053652125)) (node (lf 3326229) (lf 972885278900027460) (lf 3326229) (lf 3326229))) (node (node (lf 103914654638229) (lf 8855220867485170778140) (lf 103914654638229) (lf 103914654638229)) (node (lf 58829979639883) (lf 882810539720867852) (lf 58829979639883) (lf 58829979639883)) (node (lf 68726792478765) (lf 81367618863124) (lf 68726792478765) (lf 68726792478765)) (lf 3227987)) (node (node (lf 128654538793098) (lf 1135012667535654956) (lf 128654538793098) (lf 128654538793098)) (node (lf 7583948817) (lf 1099000916571226162) (lf 7583948817) (lf 7583948817)) (node (lf 8121147479) (lf 1098976173398310950) (lf 8121147479) (lf 8121147479)) (lf 702640708586242064))))) (node (node (node (node (node (lf 155659) (lf 864770297587499024) (lf 155659) (lf 155659)) (node (lf 59926403964941) (lf 927853678659469356) (lf 59926403964941) (lf 59926403964941)) (node (lf 598033) (lf 115461539381304) (lf 598033) (lf 598033)) (node (lf 16712130775) (lf 120952453529638) (lf 16712130775) (lf 16712130775))) (node (node (lf 112709673787525) (lf 7527172381168909221904) (lf 112709673787525) (lf 112709673787525)) (node (lf 1531963) (lf 9150666024534118629430) (lf 1531963) (lf 1531963)) (node (lf 5973401673) (lf 846753699786227720) (lf 5973401673) (lf 5973401673)) (node (lf 1056831) (lf 909834881834975288) (lf 1056831) (lf 1056831))) (node (node (lf 3691192343) (lf 1080963973643681816) (lf 3691192343) (lf 3691192343)) (node (lf 680003) (lf 9298239989218691383372) (lf 680003) (lf 680003)) (node (lf 1827035) (lf 134148204068872) (lf 1827035) (lf 1827035)) (node (lf 3522841) (lf 107759388131396) (lf 3522841) (lf 3522841))) (node (node (lf 103914386137229) (lf 837755298235498524) (lf 103914386137229) (lf 103914386137229)) (node (lf 120410416455883) (lf 1004423672578670604) (lf 120410416455883) (lf 120410416455883)) (node (lf 68726792233005) (lf 81371108524052) (lf 68726792233005) (lf 68726792233005)) (lf 3408215))) (node (node (node (lf 4630618117) (lf 7600761199080276983824) (lf 4630618117) (lf 4630618117)) (node (lf 12953444497) (lf 1135039055815114796) (lf 12953444497) (lf 12953444497)) (node (lf 1089988771729391762) (lf 105015977803836) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 113643749955258445950812216) (lf 134148204101670) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 11745222795) (lf 9150512881256066826256) (lf 11745222795) (lf 11745222795)) (node (lf 35738222026797) (lf 7600959383852160712768) (lf 35738222026797) (lf 35738222026797)) (node (lf 136354006221000) (lf 1098959680723648520) (lf 136354006221000) (lf 136354006221000)) (node (lf 1958111) (lf 1098993765584617528) (lf 1958111) (lf 1958111))) (node (node (lf 48932092846089) (lf 918844280247222296) (lf 48932092846089) (lf 48932092846089)) (node (lf 1630279) (lf 1080983764853276756) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 76973062012940) (lf 1876163) (lf 1876163)) (node (lf 3375405) (lf 1098997064119681112) (lf 3375405) (lf 3375405))) (node (node (lf 10551816850932691550222) (lf 7600977378459460927516) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 5167996941) (lf 1004421474092253204) (lf 5167996941) (lf 5167996941)) (node (lf 16040714415) (lf 945837291111645204) (lf 16040714415) (lf 16040714415)) (lf 3228003))) (node (node (node (lf 40133852274697) (lf 1116971880478507024) (lf 40133852274697) (lf 40133852274697)) (node (lf 4094107699) (lf 1080959575597416494) (lf 4094107699) (lf 4094107699)) (node (lf 64327403610181) (lf 122608834936902) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980599019) (lf 9002893906963499352106) (lf 16980599019) (lf 16980599019))) (node (node (lf 3422724115) (lf 864776894657298456) (lf 3422724115) (lf 3422724115)) (node (lf 8389107757) (lf 1135012667535818816) (lf 8389107757) (lf 8389107757)) (node (lf 138003407855819) (lf 103358120001544) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050817) (lf 9002893916859104002108) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550627475) (lf 1080977167783411736) (lf 12550627475) (lf 12550627475)) (node (lf 4899528773) (lf 14965587976) (lf 4899528773) (lf 4899528773)) (node (lf 1892455) (lf 7453331359479384997900) (lf 1892455) (lf 1892455)) (lf 3375425)) (node (node (lf 2214830097) (lf 8855419025868775440412) (lf 2214830097) (lf 2214830097)) (node (lf 59929625468941) (lf 122610311200806) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846332147) (lf 7748515297854340235284) (lf 16846332147) (lf 16846332147)) (lf 3252619))) (node (node (node (lf 13624369291) (lf 8043600150440423374864) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407855638) (lf 8855337975369133785142) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 122610042863704) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672658288700) (lf 9002893911361545863218) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 46730922074131) (lf 117653515894808) (lf 46730922074131) (lf 46730922074131)) (node (lf 1581247) (lf 9298239987019668127816) (lf 1581247) (lf 1581247)) (node (lf 8389369941) (lf 107759119400968) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 9002902928456405270596) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280084) (lf 864776894657429532) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7047028745) (lf 14966128648) (lf 7047028745) (lf 7047028745)) (node (lf 7315742795) (lf 909804097791148044) (lf 7315742795) (lf 7315742795)) (lf 3293511)) (node (node (lf 1876101) (lf 918836583665713196) (lf 1876101) (lf 1876101)) (node (lf 131405532717255) (lf 1099000916034355242) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389566549) (lf 972858890620960788) (lf 8389566549) (lf 8389566549)) (lf 3506559)))) (node (node (node (node (lf 1138821) (lf 79170474541072) (lf 1138821) (lf 1138821)) (node (lf 1351139265865949196) (lf 1135019264605519916) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 50033618231379) (lf 120959097602104) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781975) (lf 972880879511109670) (lf 16577781975) (lf 16577781975))) (node (node (lf 7526974222789667537028) (lf 8855337954478412857360) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103916399648923) (lf 864793388674187322) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973385289) (lf 990868890009567240) (lf 5973385289) (lf 5973385289)) (node (lf 2105595) (lf 107759119401016) (lf 2105595) (lf 2105595))) (node (node (lf 5838921751) (lf 900822184887795736) (lf 5838921751) (lf 5838921751)) (node (lf 1728707) (lf 1080977167783460942) (lf 1728707) (lf 1728707)) (node (lf 1585337443753328672) (lf 666609714423037964) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3522845) (lf 108858899759174) (lf 3522845) (lf 3522845))) (node (node (lf 6936696433977169445004) (lf 7379562406379015110684) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 120410282221707) (lf 1099000914021089292) (lf 120410282221707) (lf 120410282221707)) (node (lf 110016824868412175078228012) (lf 6936741465019331723284) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3391835))) (node (node (node (lf 13221601413) (lf 8855139796094808195088) (lf 13221601413) (lf 13221601413)) (node (lf 131954281660560) (lf 8855256906177794457646) (lf 131954281660560) (lf 131954281660560)) (node (lf 48933972369477) (lf 1004413780731969604) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153058410315284696) (lf 909820588183715882) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 13892968591) (lf 1080943082922999824) (lf 13892968591) (lf 13892968591)) (node (lf 4094124061) (lf 7600977398250670227520) (lf 4094124061) (lf 4094124061)) (node (lf 67626206978131) (lf 93462246801416) (lf 67626206978131) (lf 67626206978131)) (node (lf 8658067577) (lf 1098997064119550008) (lf 8658067577) (lf 8658067577))) (node (node (lf 84628054252200188107210760) (lf 1080973869248479256) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 127007486189767) (lf 1135039055815114836) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990851) (lf 9002776796880513089548) (lf 1990851) (lf 1990851)) (node (lf 3457327) (lf 1098999263142969436) (lf 3457327) (lf 3457327))) (node (node (lf 1564833) (lf 8855355975473992138780) (lf 1564833) (lf 1564833)) (node (lf 59929625469003) (lf 122605479493652) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211053) (lf 81371108671508) (lf 7584211053) (lf 7584211053)) (lf 3228009))) (node (node (node (lf 9740205143287027277828) (lf 7379481334988652527632) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 7852236851) (lf 9298122879135705120814) (lf 7852236851) (lf 7852236851)) (node (lf 51132995510293) (lf 1004423676739420234) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315707) (lf 1098971775352242218) (lf 16846315707) (lf 16846315707))) (node (node (lf 10134659219) (lf 85767544340504) (lf 10134659219) (lf 10134659219)) (node (lf 139101174472891) (lf 7600977402648716738632) (lf 139101174472891) (lf 139101174472891)) (node (lf 9224371956933029675162) (lf 7248216072) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1157563659344281792) (lf 909830486070214716) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 14698373275) (lf 119852807913496) (lf 14698373275) (lf 14698373275)) (node (lf 7047028807) (lf 122607492284424) (lf 7047028807) (lf 7047028807)) (node (lf 6912794663) (lf 9002857861673805905932) (lf 6912794663) (lf 6912794663)) (lf 3506497)) (node (node (lf 4362346521) (lf 819750793317302316) (lf 4362346521) (lf 4362346521)) (node (lf 121509793800333) (lf 134155384815654) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880243) (lf 882786898073387028) (lf 16577880243) (lf 16577880243)) (lf 3506553))) (node (node (node (lf 24740957921293) (lf 837748701165731856) (lf 24740957921293) (lf 24740957921293)) (node (lf 1107989974220161174) (lf 7896125297933001785398) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 119311441649815) (lf 122610311331932) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067245757) (lf 990889781804892210) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 46731190542357) (lf 837765192095219736) (lf 46731190542357) (lf 46731190542357)) (node (lf 1581121) (lf 8855365009061525962828) (lf 1581121) (lf 1581121)) (node (lf 8389369885) (lf 108858631045128) (lf 8389369885) (lf 8389369885)) (node (lf 3293449) (lf 7969939303522319876164) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 85767544471580) (lf 86322065875085) (lf 86322065875085)) (node (lf 118760746303684) (lf 134155384815624) (lf 118760746303684) (lf 118760746303684)) (node (lf 7181262891) (lf 972854492306014220) (lf 7181262891) (lf 7181262891)) (lf 3244363)) (node (node (lf 1400875) (lf 1135009369000722476) (lf 1400875) (lf 1400875)) (node (lf 1071978770998050958) (lf 1004410480989077554) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135043461982863588) (lf 9003001981259928535060) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 131948912074796)))) (node (node (node (node (lf 1204359) (lf 1116971880478343184) (lf 1204359) (lf 1204359)) (node (lf 11142328850567594819598) (lf 119852807913516) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020456222141603906) (lf 12818677816) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2039929) (lf 945863679390810150) (lf 2039929) (lf 2039929))) (node (node (lf 918820095555379332) (lf 918813494458548240) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 138001260109995) (lf 900822185693216826) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901705) (lf 81367618715656) (lf 8120901705) (lf 8120901705)) (node (lf 2105535) (lf 972888576092618808) (lf 2105535) (lf 2105535))) (node (node (lf 14429642887) (lf 900825483422728216) (lf 14429642887) (lf 14429642887)) (node (lf 97926681079912863791333380) (lf 8855419053356566134862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843843) (lf 7969660049559096819724) (lf 843843) (lf 843843)) (node (lf 3473695) (lf 9002984000946279481426) (lf 3473695) (lf 3473695))) (node (node (lf 8117414155484147122316) (lf 8855301932278463594524) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8043708269824413548682) (lf 1004400583371014164) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449731119) (lf 6936777493816350752788) (lf 7449731119) (lf 7449731119)) (lf 3375457))) (node (node (node (lf 1006706695) (lf 837748699420786704) (lf 1006706695) (lf 1006706695)) (node (lf 92487031319406406267060242) (lf 864786791604420654) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 64327672045651) (lf 107764958167108) (lf 64327672045651) (lf 64327672045651)) (node (lf 140754200477912) (lf 93465736577066) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1140973581) (lf 9298122862643030704144) (lf 1140973581) (lf 1140973581)) (node (lf 68723570860061) (lf 9298077853035035983936) (lf 68723570860061) (lf 68723570860061)) (node (lf 12765696388745191374922) (lf 93465468026888) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 8658034801) (lf 134148204068920) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959660571) (lf 963882476215304216) (lf 3959660571) (lf 3959660571)) (node (lf 127008023109831) (lf 9298276025712291807322) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852597349) (lf 882782497342423052) (lf 7852597349) (lf 7852597349)) (lf 3424565)) (node (node (lf 1564827) (lf 8043708243428550230044) (lf 1564827) (lf 1564827)) (node (lf 7315497029) (lf 12818251814) (lf 7315497029) (lf 7315497029)) (node (lf 13577380161132323242088) (lf 7748479269057321205780) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3178861))) (node (node (node (lf 5033517067) (lf 8855220860888101011472) (lf 5033517067) (lf 5033517067)) (node (lf 7852204053) (lf 7379562420672666271798) (lf 7852204053) (lf 7852204053)) (node (lf 102762974726248130400632852) (lf 1098989372571549770) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2072701) (lf 97863514652722) (lf 2072701) (lf 2072701))) (node (node (lf 12013723795) (lf 1116978477548142616) (lf 12013723795) (lf 12013723795)) (node (lf 138551351550138) (lf 8855365006862502707272) (lf 138551351550138) (lf 138551351550138)) (node (lf 6241869909) (lf 990895278289027080) (lf 6241869909) (lf 6241869909)) (node (lf 3219847) (lf 9002983988851651575868) (lf 3219847) (lf 3219847))) (node (node (lf 18143888187405) (lf 1080981565829988376) (lf 18143888187405) (lf 18143888187405)) (node (lf 5973286981) (lf 122608163454984) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642343) (lf 7969876222341210996748) (lf 66528037642343) (lf 66528037642343)) (lf 3195205)) (node (node (lf 532513) (lf 1080959575597105196) (lf 532513) (lf 532513)) (node (lf 120960038027404) (lf 1004410480452206634) (lf 120960038027404) (lf 120960038027404)) (node (lf 2007157) (lf 8117477200926966628372) (lf 2007157) (lf 2007157)) (lf 3375485))) (node (node (node (lf 81000834017446539126980612) (lf 7527136352371890192400) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8120639543) (lf 927841584434233398) (lf 8120639543) (lf 8120639543)) (node (lf 8191327264458147414166) (lf 14966161512) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153060609606975708) (lf 909830483788398648) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 83418980732527781374738436) (lf 1080959575597105176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11806492703664705601568) (lf 981896874993287244) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 139103053766861) (lf 990907372917112840) (lf 139103053766861) (lf 139103053766861)) (node (lf 3293453) (lf 9002956971651933814852) (lf 3293453) (lf 3293453))) (node (node (lf 121506572230797) (lf 1116978477548273692) (lf 121506572230797) (lf 121506572230797)) (node (lf 14497161412) (lf 105012756152332) (lf 14497161412) (lf 14497161412)) (node (lf 16846250155) (lf 76973062553612) (lf 16846250155) (lf 16846250155)) (lf 3211601)) (node (node (lf 129205167055019) (lf 105558753935404) (lf 129205167055019) (lf 129205167055019)) (node (lf 647241) (lf 105015306682418) (lf 647241) (lf 647241)) (node (lf 138554908754148) (lf 93462246801446) (lf 138554908754148) (lf 138554908754148)) (lf 1080977167783411747)))) (node (node (node (node (lf 872488965) (lf 6862891436130552741904) (lf 872488965) (lf 872488965)) (node (lf 1071961176664260750) (lf 1080981565829988396) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605092909203) (lf 882810542942093372) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528306077753) (lf 118754235842598) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5301985295) (lf 927820693713305616) (lf 5301985295) (lf 5301985295)) (node (lf 9224227824150619963546) (lf 1135009369000935482) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136903762043081) (lf 945837291111350280) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056383) (lf 972892974139195448) (lf 2056383) (lf 2056383))) (node (node (lf 31337759301641) (lf 963875879145439256) (lf 31337759301641) (lf 31337759301641)) (node (lf 112713432342661) (lf 9298276019115222040654) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 76969572352012) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309863) (lf 990910672257384536) (lf 3309863) (lf 3309863))) (node (node (lf 270351) (lf 7600959364060951412764) (lf 270351) (lf 270351)) (node (lf 1679437) (lf 1004410478975811604) (lf 1679437) (lf 1679437)) (node (lf 16040943823) (lf 801722104780570644) (lf 16040943823) (lf 16040943823)) (lf 3514795))) (node (node (node (lf 4765048839) (lf 927820693310373904) (lf 4765048839) (lf 4765048839)) (node (lf 133053390700723) (lf 918829987132964910) (lf 133053390700723) (lf 133053390700723)) (node (lf 64327135158293) (lf 1099000917779185732) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615675) (lf 9002857878166480322602) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805715085) (lf 9298239956233342550032) (lf 10805715085) (lf 10805715085)) (node (lf 35738221912093) (lf 9298086860234290741312) (lf 35738221912093) (lf 35738221912093)) (node (lf 121510733439179) (lf 891810587452260360) (lf 121510733439179) (lf 121510733439179)) (node (lf 8657969217) (lf 7969876248729490063420) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361555) (lf 1135019264605519896) (lf 10537361555) (lf 10537361555)) (node (lf 8486430125394151096454) (lf 122609640030271) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564549) (lf 76972793724940) (lf 7852564549) (lf 7852564549)) (lf 3359035)) (node (node (lf 1564815) (lf 1080949679992766492) (lf 1564815) (lf 1564815)) (node (lf 7315496973) (lf 122608834625574) (lf 7315496973) (lf 7315496973)) (node (lf 7852679219) (lf 846758101054357524) (lf 7852679219) (lf 7852679219)) (lf 3285391))) (node (node (node (lf 13624254603) (lf 7527091316375616405520) (lf 13624254603) (lf 13624254603)) (node (lf 11363716799950966112276) (lf 8855301946572114755638) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 12618104419557713788998) (lf 122609640210514) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 68727329366077) (lf 9002857882564526833714) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161436819) (lf 109955994976280) (lf 14161436819) (lf 14161436819)) (node (lf 532543) (lf 1117002666804412488) (lf 532543) (lf 532543)) (node (lf 68725718605909) (lf 891820483057057800) (lf 68725718605909) (lf 68725718605909)) (node (lf 3285391) (lf 7969885260326791331908) (lf 3285391) (lf 3285391))) (node (node (lf 51131384569877) (lf 1135026961187029016) (lf 51131384569877) (lf 51131384569877)) (node (lf 48933166948361) (lf 122609640030216) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282196222757368004680) (lf 9002893890470824935436) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3342661)) (node (node (lf 105563922071696) (lf 1080963973643681836) (lf 105563922071696) (lf 105563922071696)) (node (lf 5302214727) (lf 1004421475568648234) (lf 5302214727) (lf 5302214727)) (node (lf 68727597867093) (lf 945837292588253204) (lf 68727597867093) (lf 68727597867093)) (lf 3506557))) (node (node (node (lf 86321394720907) (lf 8043645186436697161744) (lf 86321394720907) (lf 86321394720907)) (node (lf 4362543129) (lf 1080963973643927606) (lf 4362543129) (lf 4362543129)) (node (lf 1777753) (lf 666609712007053320) (lf 1777753) (lf 1777753)) (node (lf 1139548161054572732) (lf 103361072824376) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10000416900) (lf 918834384642424856) (lf 10000416900) (lf 10000416900)) (node (lf 1153027620231151776) (lf 8855401037858544992332) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 138553297944780) (lf 118754504278024) (lf 138553297944780) (lf 138553297944780)) (node (lf 3375385) (lf 9002983993249698086980) (lf 3375385) (lf 3375385))) (node (node (lf 121506840682645) (lf 7084369465202851627036) (lf 121506840682645) (lf 121506840682645)) (node (lf 58829979607051) (lf 1004410478438940684) (lf 58829979607051) (lf 58829979607051)) (node (lf 68727060930637) (lf 846758097832951828) (lf 68727060930637) (lf 68727060930637)) (lf 3277139)) (node (node (lf 128655344099466) (lf 918844280247222316) (lf 128655344099466) (lf 128655344099466)) (node (lf 630857) (lf 122608163455032) (lf 630857) (lf 630857)) (node (lf 8121147447) (lf 103358120001574) (lf 8121147447) (lf 8121147447)) (lf 79167790186512))))))
set_option maxRecDepth 524288 in
private def p24647 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc961e483249fd300d41924fe78a1212927f2c5070a12108a549c2b3057e2a4a7f1c30f01aa109a67bc64b053933d667a8cf7086633ea67ac445087233d27f0c6c705fd3f7e18784269fbb1ecc377c7950ddd3f6e04c82169faf076416884fd1fad0a7e174829e9fb30ba4325829e9faf050c0ca4fd58af201a40ff4fd38d5e17843334fd18a8607a27e7c5390abd3f362d285a10a610c5618083149f93078c02981f29dbf3f2477d83551dbd3e0e1038f829f930d841a58f0c9acb35947e48d59075635ca7e4cd651f920ea46ae4fcb86c214e418c4fc9875e35966b38d650782354a775c3b9074e3baa379c56903c6014c7d581f30efe1bca7e3c6990d1e18da7e2c6b10ccd3f0e17485c70b960a827e0c3b1075a3c0a7dec0271f793efe17485c70b960a6a7dec53d06353e0e1e2853d0ad20c040f18053004e07cc7c1831a8ebb1e543ae45f18a8617c27ddc02d03d13ee633a85f28dfb1d1437e4fb799ee340c21d8ce49f6b0f041e18c929f6703d40b34fb18922143a17bc6b305be075c16082f69f5f0c041db853d062d3eae0298faa9f53191c36186aa9f470c2c285850906851cc63e987309f4302940604f9f81be10aa133c2e304cd1b5e36b87569f23120424589348e470b7c3914f8f80460c5a7c6c30b008202bc1a14f8b80be0e5a7c3c14502820e5a7bec5091eae006c09f81c29ee710241fc88949edb1d1c396c7e50e593aa60d781bf018139563cc870b8fb61c2a323c6470c8a14c204bc5710b51024e049800f012d38c602f83988fab192427d867c87df142c05783ee8f73017c1cd47ad8e9e1e763cf879c8e47075c17c471d8c8604f4144465385d2194c2cc86aa8dd7175406f82408333171429886050be9065e0cb81a903311b6e28f8fa30b1d0cae2a7803f06551b5e3ea86ea80a3014475546d38056061c07c45d98bc2023e2f18ae080a3332c2a28e8b06c2023c0288e97060a14cc75683ab062e1d6436d87b90ace176438e85888bb314cc2a18eaf1996023c0288e971d5a15147458361060a0eac18b87550da61e8c3ab86d70f5a38140f0854d1f4217642af46398c961aaa31ac6390d2218d238ece311d5a332c2a28e8b06c2023c0288e97060a14cc1d583170eaa1b4c3d1871d0a863abc29287231c0a155c01d81ed1f42098c2df8f9f04823952718c1e11c091c8e2998ccb011e014474b83050a8a3a2c1b08ead07560c5c3ab86d70f5a3e2c2af408f8046023a028c0510602023a028c051011f1514745405180a2332c2a18eaf0a66149c29183610e461d5c3ac86d70db61eb43dc808f1d5238c41cd839f1d5a19742da8f6d0b1138c604785431d5e38c4665836106223aa47578ead0cba0ddc2da8ae115ba1b143bbc6490ced023e2a18eaf1c62014466583610e461d5c36b87770dd61d54369877b06223df425584bf1ee63a7c6d485bd083200140618f8706ee2b441dc8d3b0056062404780b300953e1e27c8f85806204027bec0511996149c291839b073a0e7c1e683dd1d5a34ec05d85b5081538c6229844d087636a47548e9f01aa3e12391c5330a4e148c18b8319073e113421d8f8f0735014666585431d5e14cc00c805f1a76007c2a28e8b06020d840288f7d06323e447c28ea880a33ab43aa86d30f461c8c2a28e8b0602017c69d80691c623e1c0f180510032150c75785691f523e3472a4fad8cba0f1c2c74fab803e0efc05d80769f5314940f98fa7850e090a7c8c3c307523e427c2c5270a4a10ec7c24fa58a3e3e8e3db87d30f453e8618285670a3d3e7e2de85bf1d3e037c72a4f9d8ace162a7cdc29303853e6618b858f1f2f1d647cac7c70f713e4e2da855c9f073e0c3914f919d2e017c69d4f7f9efe3a2a7c7cea9097e3a7a7c6c1e50a6616fc28f8f8b8a9a38127c4c613023209ba7c3c2071d593e1674f84bf08511dae3b58f838fa61d527c0c5b50b153dfe1ac8eaa9efb0c047be8da90032003c1898317089a009c7548d3b031203ea7bec53f0052114c18d4f7b8a5e14947bcc3cf06493dde309811908f13dd60e581a70a1e1c443f287969ee712ac25f8e9f060e16f406484188df71efc37d4321805e0c827b7c7050f3e1f3a081c649099d03f6081801101f9164602e808c8b1b0c347b745138b22144c2c64f719ed603e27b7c57900d20e627b6c5150ab93dae06880cf03853d8e2af86819ec61c721f7c5a707dd19fe33f868f0d011c8628583ee8dcf1b9c39047678f2a1d9a7b4c7d30ed53d9e18483248ec31b4c3b04f658ec23d8e3e987aa9ebb0c247ae477f8fa61c8a36fc6df0efd3d862a583289ebf1b5c3d647638dae1d8a191c30906453d762a083248ee7034c08046e38dc61dca7adc7d30e393d6606a81009eaf044c08b801a9eab0454088801a9ea719240a284ce94c3141c1c383ee834b06940d1863f051619a439f87e50fad248e16f82f68bf3034c12045f38bf214942f949099212248c141827711f5248e4848a6104ea248a484c28104e609fc4844f518926124424089589e9f0ab45474f4d81a63d2e2e582409e9305040a2839a9e8f3d1c74d83c51d0d3d1e1d983ad1d213d161e28eba9e87113421a8ea69e831a5c347814305393cfe73f85b51d013cf620488869e77100c4474f33805e3cca79cc02b02013cde21784411bb93cd679a8d7107863c8279ac3c5078235b2799c3cb0649) (q (ReplayFast.packedGroup 6 0x9aa38ec2330e39424627381d121214256069823ca127046423d509189263eae2878fab0ccd06960f881a4a11f1804133508d84961c721c7c38f029a1342845c3870d1e1a4c844c4d1036a1c82550c63f0c7a2a8281bd03702d1421e015808c8e4b06d426841f38df21d7a099c1f300761b8439240e981d204ca842c55f21073d7c3ab508183b23e8283fc493201541f676b8db908a63afa83dcfab0a1d41e615f9064a0ef1c0c3a582e2a0eb15e439050738aa60d02815c649205541c63858168a0df148c29685f4a07707f40fc8579207541b619883f0a0d71a6c2dc506981de0592833c78f0f314196491816920c71c343a750618a8617d282fc0851ef904fe09f814100354176083812ea0b717247f1505982863f6282bc5410be9415634886990cf91ef637c87bca0a7182c35545cf8b9e1aaa828c5970429413e01881e8a0670b0c819504d924619a43df8748851707c4145504b8c9241260a2902aa08f07640448fa0a08b3d5413850438caa134a099c13302cd4106300810f08c940fe1bc83d6a07b1494120423b8c9e051c11d82a0a077053c26850398e161c4a81bc70f0fc140d609e8643051508e611c826aa0671ad44915031828a1342817c1b5018112f609c84e30c7a12f2816c7450fbd40ae1c384d08faf0e1c1f741a58c7e19a40d287d70e5a0852814c387204f053c32a84d0a04b0cb41f65023865a0fc4350847aa043072480fc6bf12453fc6491820f0e561d327edc6c112453f2e72a81689f83017c04a47058e0a1d3a7dec1390c7a3fe23e1c79d0f85085e2cb82169f6318f425d4fad8a1e19a47d5c7bf0f313e6604481909f1f1d7438c4f6187b60f541c385028fd31b8438c47a7834e1e9a3f3c59d0b711f96196847a8fc71acc277850e8fb7037c2ea82428fb3003400b81008fa70c047cc47cd9c2e3fc23e3c6b91f611f1629d8fac8f830ecc7e046f3840e1bca3cfc3c51f790c960118fca861b0c34192479585ca3f6a3c8c3011f1d1d4e1038faa85f30c0c7b042e385be0be210ac2e5042907ce0f181f284d30b8c13441ed83c207b20f5c1e103d5085e172821684270b941094383860a0e0a11bc1e5046d0bd616f82f485e70b7c17942f185be0bc218bc301062d0c4e180831286370c0418d432986060ca220bc307082d1c563a987148ea31d4c3a847078ea61c1a0d3c79f034d1c363cf870c8eeb1e7c3ba47458f3e1e42382c79f0e09002e3a2800a8df31d1437c46f18e8a1bc2370c7950dc11bde3ca86f68e5f1f04397472b8f821caa3c1c7cd0f051cde3e687368f131f343c447bf8fb61f623c7c7db0f1d1e063ed87808e831f6c3a047358fb61cd2394c7db0e511e963f287a48dcb1f94372478d8fca1e323c2c7e50f091cfe3f2873e8e731f9439c47a98f7e1f123c9c7c70f251de63e387788edf1f1c3b746f58f8e1bd238dc7d30e351b463e986d08ef71f4c3bd468d8fd21a323d3c7e70d191e963f1868c8a3f1e9c28f47a38f4a147a38dc7a30a3d1c663d4851e834f1c640d347178e2e069a38ac71b034d1c4638a81a68dcb1c440d3400b8dca002a370c6e100151b7636e800a8db31b6400546d58daa002a368c6d1001540761ed839aa03700cc7b3428985c20a22145c2e105150e061828380870b0c141c24419860e106279bc4491e6d402e0eb900a8207141c0814fe185ce3f827bcc3091ef13fa61848fe899ef0ba467b4fd781123f5a80cc6c10e453e1e1868f869f170c347c54f9f8baa3e7a3dcc30d0f711c76170871c9c630c34718432b86060caa7bdc02f1ef50c8618483209ea713ec7a9421f85da087a799c30d1e65132e28384ca873b0c341ce4397861a0e5a1cac30d07290fb628583ec87d7142c1f543f18a160fc2136c2eb04d909c6175827088470c3c21142a185d20a8214dc2e905350a66174829888570c3c2154425861e10921a0c30b068111f6284847c88f7142423d44798a1211e2135c2eb04d509be175826e86870c2c1a1433f86160cfa19dc30b06750cf6185833c87330c341cc439b861a0e6a214c30f085111d6284847488ef142423b42ff85ce0bfa269c50709a5133e28384ce899b141c26644d18a0e13427a4c30d1e913f961878fe49eef14247bb4f8985d63e2280bc0331eb940560c580fca02704b43cd87038f9a1c0a70ccd1f1c16081c6fb47138e26069a3c5c79f0f151cee3e6873a9b03360470c50118432403e03081fc814f02ac053801aa01b39547f9431986020c62805c6c10a1d3dce2008f729c2f385c218844b088e371a70bce17087e10ec6e44e179bb6114c7774d838c9213ec33d4427861e109a6c0cd811b06114c70b4d81887e10ec6c05009857e401e2748feaa00b07241549003826e059a800c43f1de13ffe229843f1de53ff60ce84629ff71ae424884e91fe6072c3d081670e1f1d4c3874feb83ae3faa7fcc40f0975128628484a09fef166c2cc85309feb1e6c3e5c7cd0f953fce0e584e90a1d335e66b8ff302be058463f4ff39942056c6474cd79932321c0ae8cd69fe3374477f84331ded3fbe6f78f05087a3c6a4f6c6910d3219da213c5d5084d262e4f6899913160a9c4bb4e1d8a12183c199847a9c33362470e843d1c313fb65d88c63087a30fa213c0df084d3fae360850f0f5a248a549c30d0af214c24f6ca9313f60aa44f64f79805e3de214ec2e90539) (ReplayFast.packedGroup 6 0x19e28c7c5070a160e5c1ca800f0a463d9a8bbd177075631428c5c3f307f224ea466c9330802251a04ec8cf0d4e1a54285918b175a027427e85b9231a45d461c83c918a2463c07a88cca31f0f7c622894309020fe41fb8c6706d624ba8c6c50b12820fe44a8409d8a16252c353869507f216e44b1409b81360274368518b9286141c8b88c5f2316257c2078954a317233c27e80fca313150c7dd5187851a0b5a8c2c69d0d2a19da8c1c5090a0e142c19d833d0a5200541ce5181a1ea19da8bfc3c3063545ee06980fe91a7003c1ce48cf919e1a7434a867718da234c636850722f542f685e84dd09de257a8bdc95f09ce253a469c4db09ae2552467cc6d119e234c8bcc54322f1234e28390bd0a863eec5c5815d209e2eb2467cc6d22f6141c2a18fbb171603f45d6815d11a6135c467517d9f0a2fe28bdc69d0d2a19f4169917b0bda45e687a9178a2f730540de86a304e224228bcc1b103723eec0c85051813e41424a1c5090a16250c8bc83fb045a20428bcc5090a16250c1fc89569edb027c2cb8f6ca2ef141c2858f8b17160f1463b517588a610f463d916f18bd45ce37a86ec892f125c633836716c1035606a842aa2e31424283916a9f0b034c7c2516f8b923f928b6c18f0a0145ae06a8424a2d30c3c7cf51678c2e3f9a8b2c3611685458e359866aa2c3270c8afc4db1379432e32a814f053d413635a863d2099432627385df0f8e3fd4313499fa19643244cf50bda17a234a8aec6c90c6d18e63628638a2b70c4c8acd0830ab940be0d4902ea23f01541d8911ea2af1a842dc4fa59f4a3e028a9c40d09aa454a8aac6490995454e26584ad07622bda8a8c49b1269453e2bc839a9f030efc7c0514d877e02ec03e514b80aa0ecc03b5149828a134a8a3c4a90c0e128a8a2c54d007607aa8a1c28d04850e0e02a8567070545062a58355007a0ca23b2c4190eca0be27e4c569040e3f2289fc64b0cf144f62a690a0a277152c1aa855e9f270d9c7c9438387660e0a89cc3c5062d42fe30990bea26f0ddc19d50658392419289ac265182d44ce06685c308311f463e8875105c543c606a90f08dcf1b9c3af513185d20bac897c23d047e44b6008912b8a4a07a24c5c61f131544a600880190121449e00a8090a24b004400c8094a24700ec1ad910ea1f30ba417590f8809300ec0908048a2430bac17490948f8b15a43e2511f895a0e1288ec359062d446e0258fdd0ab9446688c8023003e2df288ccb59004e2d02873c6a90d2e439a88bc54b0ab944562e48fdea227295c13e8aaca223014c02a8bd5220230b2887c02306321b5c025510d80461d7c3ab86f11ebe013413e8fcea2170d847e74f6f9ede04b2884c4bf0845441e01e804ca20b003400b80fea20714a42a38e3107ba0ca2880c2e905da08062bc8069040143fe2b4871aa1fb15bc1c150fb927a43de539827904fa2ad23b2c6df0ec943b6401827b100d3de630b84a8979b15047bc4bbb959609f452f4bb785d20bb48754bb38a8a3eea5c8d0f717222edc5d98bba976f43dc1748697035e06dc17586a505ce43b45e68bb705aa24240c886750c612f3634f82e90d2e0b9c7dd82d50a86063433b4bb385d20bac12c824d179a2ecc87cc5cb047d43de87a8bcd05d60ba484a8bb321ee43e417482e705a943e687a82eb05d242545d9869f0d2e0b9c87c818b0cee0b5a87ccbcd21ef093c5dd50f580623f42879c05300f543c60c48f38a1df16d42b150ed85d20b9c16b50eb80ba07e2874c3490a963f3a873c5b921cb0bb4173822ea1c7035407f50e19212437e34b86a50c61433624690cca1bb437420483f91111437644783fb15ad436e20f847c8b9f174c2e750d980c601641ea50d7811207640ca50d58076008c02686d70629434e2fe810903a204b437f878508ca0c9c1b850d1829e19542674fab8d663eaa867c0a10146006a866c1090bfa118a471c3f911c5432e20283f7137143261fc89a2a16b072c09c84dd1f973f2c287426984fa041c2ff82688c4342d475a86211e6142d630e86231d712b8e85a8953091e24c24acc95915c5431e0af81611a2d431651184dd12f1430e26d84ef12e5256624c8958a183160433550bf823211f285ec4db11b104be0e8812e95c742f4571849b125942f6244848b1261256624b848712b13bae2fe862681bb3bac6b240d981ba03640e14f139e2635c41d68efca17713ac27684d9139142e685c84eb09de232a85cc93f09da236279acf351df142de24c849315bd42d624b8491125542ce27584ed09ca270a537c107021229ba7e2c63d09be3f12858c1cf057a1ad413f82f4a15f0ba40a181c2a0db02b42ce906ca15b050c14f438d828a0e3426850ab836a0c9c1f48461081a1332854c4e709263faa853c6bd0b0218f426d8668a0eb07f42cf9074914f229c45e83fb1635229e20483f9114d42962d380af07e1423e087908ea06b0a9c0f89034a03f05f47b5474d806603fa393c7410e91067e2ca82a703e20834393872b0e5a1d3410a819f203d3db67b68214a0b30b4482c4fdb83ae3f6a825c4f720952b6656c88a707ee224256cc40707f62b62851c3f308060ffc4444cf7828633da39ec5cb0be9069e0878601034e1cf41335099a132052411e50a1807607b284cc6eb213208fa84fc57703fd427607681c502cd426e31e8668a133174c26750978222))) (q (q (ReplayFast.packedGroup 6 0x32e1e18027086a447c3b5831a816b45c45af40378c2e43a2002caff15e6002404e91710a2a00146268c6300aa15ac2b68b5f22e202ec1e1844d000e009c29c831b0ebe1be405c83610eae3d7c59f807502aa442c88786190c3600e43d3400786c214e401b80b4800b146c28a8aff15e600241e18027013a14e4035843506361d543bd80d5167a31645ad84b12266105c20c8007000a032c1c081a7178102d605a910e81730f0c0138159017201d20d3c3610eaa3d6c1e18027227a07ac4dd910d013e069a1c0c5070a160e02258c361167a0f0c0138539086a0c6c3ab8f5f0eaa3d6c28a864109622f0401d913d03d643542af910f0aba17fc2ca81070c3602d405c87a6896b1c1c346438187a62bb206acaf30ace31f428d8af315fe035400484350786009c04e853906361d543bd84ad0832105c0618f6900aa0e0453b856f0eae3d7c3ad87a90ebe1be42b2851500d61b7c2f4866122162d3c5ab8b4b096a0a3400781fe8dbf187c30b847f0a12129c1e9850721a624e225ac0f902a60fec03a4009a2e202746178c3f186214dc2de843716c212d42568305223e1dc437186df0e32002420c4b618a9a2ef24ddc159017226ec03a44b58ace30ea06acaff15e6027434a86a30c5e03546178c3f1866187422184b3095a45c461844b38a0e2ca224bc4b509661e9a06ac6a315e61a543178aff013a14e45fc80d517c618745e28b610076125c05d910e81ab0274635835d004e14e45fc917f18b21d7c37886a30d2a18bc5f18c1501aa14ac612849b220e2dba612c5090a1644dc6244c1598d614242838c63164312b42448b2097f311342208c6a97c72f8c62c8c6b088245c42838c6317e312b459440d58a12141c06a4be3804e14e434e86950a0e11348bf875b0f5245c459484db09ba17a459889c10b7616fc2de867b05a203c45f84bad8a120d142534aff989e2eb48b88c5d013a1a9c34a85090a0e31bc1d985b90b6a2c0457f840f15f12f262a68bc695e743d45794bad80d60f5a5c5c4ad16cf07040d885070a162c341fd80c111592bce8b7806b038206c40dc850717522e8c0c88ba5095a2bcc5a280c1017620b2579cba3175245bc5d2806b0d3a13a41eb915294ef12b4899430d8b9603c6069824281cf172c8a1409d861a319c63d8a77184a039c0788c390a822f345c58c77041202740198323068a03f40a98bc916ce00ec00f80bb229a26ee8b9804a813b2e2c1868c6714ee3094073916f18be027428481b103722eb40c7815b086626ea415cbcd036206e4283901722d90c3607380f1187215048b78c5f038214240d8850b09460dac5f18b67188a2eb4019882b18da2f341868b8b0182314405d83df1142227a415c0f11872039c5f18bad202e0e7c28484a306d6311453b8c250a8245bc62f869d0d2a13544158f3318ee19f4628866307be2bca415c4d501ce2d9c53b8c2522de317c0e08509036206e42838b8b032a030405d8161105620b4207882894ef039c0788c390a8245bc62f830717c62eb4019832301fe03f41a280c301a6061c5fc8b8b03ca2d9c00f8c1518ce0dac62280bb007a012c37486d100aa014c53b4c15982a31ee2868c6c982b039c28386750a06062c5d68be3813a2d9c0908c1481e3039c078917518f503c65f180f098f743d45d64be38a7a31da4ddc48b137529de5f18c50865300fc2a7832881e3039c04e8c1501e206f4351850b179209c45b381210076443c5d683fb1e9a46a453b40f18a120d148ca84a318cd039e078839f01ce30e48bb8c7681cf03c40738b8b077e31da579c5070a162c6457984ad07963142078d17d187203c4073d1ad18da039c63d86a70d3a1a542858c770cee16e432e8b1307f22cba078c0f116ce2e2c8be8c3901ce07040d880c101761a9c34a83f90b7222ba3b7c5090a0e10947f280170a563e8a078cb67171645f461c80e7038206c428580c10176227a073c30918f602742848507232e2eb4078843f089611440738c5f18ce31b47cf8fe5084a128c5fc85251ef600441b58c7703ca0c345c58c4516ce3144181803d00aa0f7c36c876f0705465e63d81c10a1206c48b88c5f086e10c46368c67094646b41b58b8b018231145b380bb11420f7c8cd8c5091431424283850b1142103c451517d98f6465c8d88029175a009c5c58c7b182a09548d5917ca36331ec8d8825718292f8e8d08be2a36302748d886171fce126c63351b1975a31ec8d885bd0a7e0c6c3ad87a90bd246cc6368c770cbe4054612517d849645f28d9c65d18ed46c663d85090a0e317c1878f9f17f245c41288baca35f404c287519788a610ec8cb8baca35b1a7434a8507079e13fc280818d0cf146ae0c38c24a35309945fc51a781760f7c45151a5806a07a23e2c2070f89468e28389c309ba2caa8d0c5070a16467e0348579073946762e58242a3370f248c75193817620a28c8c6750a05250e32b8502919f0054046409d928607040d885072326317c04e8b8b01822d9c05d8813081e203a04ed19318be141c467809d0cae140c8c883cf0312466c61c843d1759464e7f285092325466e3538695233316e48c65197a2e2317a8cac35f16cd027604e9191919e250c2848507232224e449a840f18be3f948c9c42722e217245fc8bad04a231ea8c8c50709fe140463b869d0d2a45dc61c918f18a20ecc5c5818d179a) (ReplayFast.packedGroup 6 0x3c48b8851b0a3e027400280b5076203c40f28077234243d45f38535004e0f141ae83170eae3d7c30e90ee80ef027405a8535004e0f1400283b101e207941ae83170eb23e543af86f90eaa1dfc180851b08fe135434a86a30a0e078c02982070ad243d42ab8fc900ee1f4c879858b0e3618bc1708287154204dc15b81c70b5a16cc2a481670e1e1a3228dc1e522e214d48d0851b0b7615ac01383c506ba0c5c3aa877f0a3a16f42e190f517fa2f9c0698fa71f91147629a8027078a0c5c3ac8f9523422f741038f8083cb45c48d081e50ad615b428e8bdc8adb46842de90f50a3a2f9a2b5d1710d3a06e461885bd0b8630fc5f78415053e0c320f2d1710a6a46840f2851f97ae2d8461881e3040e15a41838fa483cb468428e8bdf22ce079228ec3c5004e14d488e807b8ad2081c02983c5004e01ea0f2c53503ca43d45f344b5a1063f3a0f2d17117ba0c04283843b0f3e1d6c3d485e90cae197c281818b17a503c61d8809d0a6a468425a80f117c22f5c180917117ba10d43cf875b0eae1ea47af851d0b7a079228ed1a1013a15b47e790e9068a460c5ec41e58cba17a2078c3b1013a45c428e81e5013a0ec48b8851d0ada14d42b5851f0b7643d463184350b863e0c5fe828701e115b604e854d21ea2f3a28fc3c5004e0c042b4820703c6147c38d86db0dea1d5487984f30f3d15ae87a8c728a3b15a40f185350a3a0c042b58bc918ba10ec2de8f8f0f3d14762b4820703c614d46188b610ada30d225ac3b1013a14d48d084b522e243d428e8bd718622d8461a8c3f03c6081c2b4856d860e0f1c32e85bd0db5147630b91a1175a14745f3861f17a114762b48207078a009c29a83170a3a1d6225ad1a1013a12d430e8bdf186631942b5c301089a1f147cb879e896b468404e84b517be30cc6358207004e0f142b583450692460c621456b8ad2185c29a87d30aae195c2dd85f0896b02743118c11013a468487a84b48aaf15a40f1853506020c5c3aa87590e363e542ab858a896b0f1c29a8c3f17ce009c1ae8317040e15a43af87d30df243cc0a984b48acb16d459740b5813a2ebc05a85370ad902d60028baf0a0e142c05a83950a46413a05ac0b5073e02740028baf0aca15ac18b83b1187515ae5d785650eae3d7c2b5855f1832187c2b6d0f518f915ae2a68bca8acb0d148c1834f188d14767ca8f80896b141c86144b38032003c08044178a12141c20b44b187be0ca203dc50700f5125e29a8f9288330d843c8407b8ebe1d6437c8f9500f6163c0a98942882f22bc45c840f116902d600f8b6a800f44ac1204005800a001c05a9015185200c47e88c7d04aa306220ac18b0a0e4642085c361221902d60039171013a14d420a80b521ea3164602904f0c3e15146178b5b02160d8484244158766001c035809d0d4e070434a81b10a1616d42dc83b107aa2bbc1fd80c111350ec601983818a8a07a218dc54d0ab9079687a8c3e82b3318c30f8c0882ab0d14251410b989a30bc5ad8c59060e10ec19240c383ae1b0417187ad2015001e04e8ba3000e030c5cf8539004e0eb41a483170eaa1d841ef91411689032e283882b0cea13fa061c305013a035435386950a12141c28583a707be0d3c0618baf0b7214d42b385b507062b5c3fb8b17162a1db47b486e3063a3d7c3db8719161e156c2c485bb0826176c30b86571fca17bc6f140c3968a01ac0e081b10a1602ec0608894800f2e8c04e8ba1000e2ebc5c98b450076007c3b78ba503c2015418280d50a6a159c06187ab1f25030e36884150e3502e61b08b44800f2d14035809d0d4e070434a81b10a0e03045d785b9017616d445c400580d602740d881b915e600145d48ba3167206445d8830500aa0ec429b8007173e009c226917f0eaa1d7c3ab8f5b1ed21bc437c8f5f018611fc06a80cb070a14742b5856d17262d1401d836101721b447e7804d03da042c30c861f0c3612d409640cb8a12141c2568ba5061e3e7c0658b9681ab15345c940cb84962e62061cbb117522e7c226809d0d2a1a8c2838ba70c5e18740618b28800f2ec404e86950d46001c5d3862f0c3a110c25980c389ba2702003c007174a12b403581c10362141c0618b4501820d9c06a40c380d607040d885070a160dac5d08b450182469a003c30900aa0c1428485071f3e2e5c7f2842503ca14ac06180171f462d145d0801f07be00f436a876322810016579806b038206c4283850b15fe00148b88007019605541c0836b018205646208b5f07be02ec44f84d7114505665798aff000a001c06581550702056421b831a87031424251431b80d607040d8836b189203045b781a787be02ec450415995e62bfc00384ad00d62d9a0aad1710d2a1a8c317850d0a0e31ac62d843717e1032e57f8af3000e45c48b380ca81ab02ec44640cb8a12141c0658c6b18c610b459040cb80d6027430e8c5b086e2e2a004c0090c3e1874606400998d6188c60e4007a2e2313462c843700d61a7434a83bd0cee31541eb865d15f9001657f8af300d6027434e869522e200241808539004e0f0c0028007189a316421a85bd06361d5405a871b0cee0f6462a865d0fe502d62a68bc0800f0f0c04e8539060245c402a80cb167e318c05a844d06c20c9400387550ebe1d5c7ad8f690df23d7c1c280b91786153401d913d03d643542af855d0bfe1654083861b092d)) (q (ReplayFast.packedGroup 6 0x5541a9850901e20c3c5e1845d15b50c3e2848507061d105e28485070192031c5e1916917690df60148076861f0c3c7cf916f176a09445e74005800a0554193847f06d900160028b730a1a2f1c5e691ac800b2f2c00280f1082e2f040aa850906fa45bc5e1854908ba16d4591437d82aa11fc34a86a30a1618bc1be83df1621105e0aa847f064e105c8cd836c882f14345e3437d979e18745e240f181e20df420b8c3f08961054619441788a6112420a8c6a86fb155c0788155087a10cc61983270a120dc425140f18a8a03c20d3c4450872316a078c15506fa069c2a4916f038206c45a38bc3087216d45e38bcd018203c45b9437d806a0c8c0aa8327082a0dd20d3c1c1036245bc1be8c6f179a466c5c68b6b18c2315406081a686fb45bc21c8c6082ab055419ec535179505565df8077168e1424285876f17860c1c0aa8bcf0a860df420b800d006a0cf45de83450941105e03b8155179e150c1be876f17860c1c5a38417177a0d84250c3250eae3d7c2508fe7168e0d8404d86171f9d12865a38bc502460ddc4954417968e1a9c34a832306d62f14091919886fb1dbc5e1851b087a2f1420b8bbc82ab1dbc5e18077087e1dbc5e1830702aa185c30e855a82ab0c2c28c85d7168e026c34a86a306fa18bc0aa855f0f661d741928bbd0a8a105e01a841682ab14240aa437d968e026c1be855f068a0da42508bc486fb142c588850716521fe45a3809b0f561ecc3d8871b0eba1ea41be83250bd22f045de84db23362f1a28dc44b086615aa28cc5090a0e16f42df8bc31f3e2ed204dc54d01362d1a28bc18701f9026e04d851b08fe153434a86a3177218dc093862312a5026e03b854d177204842a6856d179e2f142b78b6106c2008c59d85110a2e1464283850b22de3f9c5e18617087a032418c8941129e1d543af875701361bf43788f5f01ee01342b1813909ba00e435e8f748adf15345dc856d179e15048d2456d84ae01da2b5c557179d156e7f38bc48aaf45bc5e145498d4e1a542dc451f8eb214767ca85888a37153428e8bcf22de146c5e1842f16c1147622580768a3715348b78bc3086610b40028bc9179a2dca20ac6950a121a8c31884a486f73d6c374431381a607ae01580fe82b300ec2af868103d5040602e81fc81ab2c342738b188197141c28583cb1f1501de0809189013a00245d8853701aa040403b86950d4618c4065839f079e2e7c5d783590a362d12065cbb11732187c283850b1f162e8c065818d0a01032e5d78bb10d3a1a54283850b173619e432f8b1f166e0dec584400980ee04040c485070a02027403b8101019645c434a86a3073e0f3c20a835921ea18c400481591832318463e861f087612d41894009813a040403b841506b21a9c34a85b90d4618c47f386950d4618c40808077079e027400483770b6a2b920acc6a70d2a16e404e85090a16151c2a58fe7226e0db40ac451b8f22420c7c944158d4e1a542dc83cf079a027406591710d46142c61d8b61180630c461785b5060e159c87a8631187e187c2de87fb16361c6c1fb87ab0ab5032e29a85390a6e30ec63e83cf019505666238c49188616d430e8ae4820301dc0028b71013a06f434a86a316f209c45b984150c622e3c0ac861f170210545c79171170600c428d8a8104ca2dd40698101031609545bd451b887610c45bf8b850a8a105e1b58322882b10547a68b7b048e2dd20accb79013a45c45c186950d4618c45c7861f082e11740ac4417a2e22e0c2848b25086205667f38b8480f7078c29a90fe80ef1a7434a8077230201dc002807b02b22e1c5c6865d21ea2e3a0acc1bd0d4609c4018869503623f448278525082e00c40ac441785fe105c63e8c730cc630aa20bc51b0cba19845c684171851146e5c38c6f0cbe308c20bc18705b901ee03b8031000a027434a86a31fa218c403d8c731822187c60881bd0d4609c45e38a8b04ca2fd40f2c0d3207a413a03dc6950d4600c47e88631013a06f403d904f0a6614942a2827102b22e345c78b7f16e62d0c1e091650a9a00ec3c88b790c3e443454541598d3a06e40c382dd05b608a4843859100320904150407b8d2a1a8c0188fd10c6202740f2807b082e45c428e851b02b2135c598451b813a06e4283850b095a146c6158c210c3e3e2c58f90d707f6230228dc09d0d4e1a5428f8c7d18b2468428d8be68a3f187c21b8b308a3b2ffc604851d095a301228ecc19013a1a9c34a91a117a2146e2dc82050b6a289a20bc1b10d2a0bfc0188fd10a0e2cdc564917102b2105c60e84371655105e283828512bd01ee0d8869505fe00c47e8850700f6105c4e48b3715920afc28d8bfe882f01ec0d8869505fe105c60c8bff040a2f448d08c05095a45c4604441789ba105a28dc61f1855105e283899b139a0a1485e41e5836206e42838b8f16f2065430f8b3709ba273205cc27f016b04b438282f480ef2ea45d780771762197434e86950cee027435180b509ae2e64318861f166102d65d8809d0d2a1a8c2838b990c62187c59b407b8a0e431203bc00523122dc2002c005013a02d403b81e523422e5429a919b173e009c1e280b900f60c5a0f2c077000a46845ca80b5175207945d887c50f761bdc3a98b4483cb027405a807700d61a9c0e08695036245bc5d285b9168a03042da80f18176105a03bc09d016a14d400291a10762) (ReplayFast.packedGroup 6 0x5b615d8bd320c605b2564cac907f210045574c258a7a1f4a611c571073117c62e585f09843016c02c81c298331aa43538be3201e3e6a60ac00d001e02c2604c041067d30162b981fc97f308cc8474bf580ca070a4a6c48912992fc6006801501292f9e31f82b50ec52ea62f086b917512f8e2b981fa97c31e2c3a74bb9821217f424ac49505062ee25efc5f31e512f761fc892897b300b42c84bb5976a06840778ffa97af09f424d81d10d72278c15c874b0ded278e08385ff13c5276e13a89da97971acc5e54bd383920aec17a4ba189ce2e8259ec281167916a6295852d0b512e4e08385ff1725059e35980ed09de059a5e8c18b0ced2f3e09b82af1f652f2e0e8849301e6139c8d74bc9865a11d25e2c1d10c392f0e2b9810082cf0714287879b0f321c0c385816702592ea65d4850e88bb168c22e47a79d9e1e9c7624bc19bc210bc6e740b584fe02d25dfc2c912cd2ef67568e8b078a34ea05ac1cf01692ee607985e3172502d607682bb016927764f8827913b901e613d8078976b124c0e880ef20263fca5d8c643027a12ea5d7c07d11ca03d44614bad8162070a5d4c79b0f321f2c3df86270d123f4a5d3c2d10cf12ba61e38d56811f023c5744b098bc62c225d1c1370e160d4a3a0c7410e252e8615e87ac88ab115420690be973f0a0414188dc9737074430e85df0d121d8a5ccc4fd0cf92e5e077816a972b13ec8184b939ede189a51ec3fb080628f2335c6b9058e161c2f084eb0cd52e3e3cd878308ad2e2e00c801701612e1e83d9162821f043c2314b8581da03cc4df407d81da01f25c0c40907f220fa5bdc6930d4218c25bcc2cf04852dd635984e70a1d2dce2078462950f0a1413c8a8696e307642b54b6b89de0b0c3d64589803205042c44b1b89a2132c0a48fde960b2c6c1f98b0496cf1c142ad4b618bfa11925adc10702592d5e2458b2296973dac08d4b47865a16a25a2c0db03852d0e7a38d411a6e0eac69c4b3f8cc6197c7594b3d85761eb259dc11904e12ce61ad8d04966f3414783834b1e1d281606d8a0496671e3c3a44b31827240dc84d412981da04a20b5c16b033605b2594c13701ea3fea0b3c1a102cd2c864b0848b16652b564938aa5050a2b5258fcaab14ce09e44974b19831a0b7258acb15050609dc4014b1590d609d440b4b1196220a0c13b890696232a1c13a8960959724841418aca961b3ad466783611d21257e02d895e961706341e84aff95f2160457e4af38b022ada571c4f70ced2a06540896109262cb2564cab307e62aea36bc14f0541013e36b804e954300ec3e946818a9a4514340855c914b22941f9889a95170fec55d4a838212041c5414a81893612444a84a778bfe1872514ccf31a0e0d246754a1b808611bc1a04a05851e090a4f7c49909362b923afc75f15c5278e381873b0f96186c09682510c4d27362c180731a3527066e6856f1be526ee079887a919f003446749419282278413989fa92bf05d4046432b8e3e1d9c195494f940a0a144f84943852607fa4a0c2770502276a460c0f30259228609681a102c522561aa83611dc91eb680587ad0ded20ae7ee804a8ff7187c79447f9943a178450d47f781f21fd600c808c88570364215407d81e625ba03cc5ff0c51000603e800100f11f4e01187d28fe70fec50847d380961f1636b87908f770f3471847b78eba10623d8c7b1057a0a944f747b193c60ac44fe47a99a8e0eac6a247a7875a35323d1c05d01211e7e15589f28f27179c2f18a288eff035c120477d853e42b40a580948ef7008c1b0803b228a1dc61bd804a8edf07640c7476da2b20c5a373c6e722891dae2b8901c88f7182c23d44f5886a13d230ec6af0c391da635890c08ec71acc84845578396155a19ec4dd067918e617486388ebf126c85b475b89c23ef238dc11504e11c6615f90208e1f182c86d438d89f20e32383c1c920651bf627b902a8df313e4824432586020c9237bc6c105e5002607180088dc7141c7a946df85ae1b6e16e81430541106629c84188dab00bc1e58fc08a5f12fc1cd447b8a5e3d5c00d833508f51a3626b907e8c830e2c05483ec8c5f184c849461d8922432230dc5ff04cd18662df90dc8bdf051426745e99dbe33b41a38ce28bb706cc0d581908b8715c41ce45bf880e10141fb88a48b7701040e145ad87fe101c1fb88948b1f101c20283ff1135162607f81908adf11342298dea86a30d442c4856f069e339a2c4c58906a30d6c1a845898ade337a1a8c36706a23b8a2b7c359068e33ba2b6c5cf048515ae28580a50385156e0e7812c8aaf1374287430f89120c3a27ac3a9095a29dc27a87930ef9146e28d80f501da247228dc8c701e6265228cc40f09c23772250c57900d213f427d839a88bb167c298441783961b0483c441580ce13141cd44138d261a6c33b437f8d8618ba1bec1db05fd0cf609c833c86a7072c0b3433d839605a2187c6b91dd505562a28fe881e3136c49f40cb89ba22b201bc4db2099002e58783fb115d001603b80f102aa002c5de834906fa14e418c87571ebe00145e280371fcd002e1878bc3082e03c40aa8b470042032c5e0833d0015032e5a380e3038206c40dc919b01962f1c0c88b73018205748c9400b807a0c0c04d85090a0e142c1ef87f516162c348a084130ed21d8c005837f0f450c3e0028bc522de1052002c077000a)))) (q (q (ReplayFast.packedGroup 6 0x26a42778afc8f0f2d8c03b80210f1e027404d87871822048402686f10f6a125c6374b87806a3f3a01fc1e1007d1e3e01d8bc68f0f02741b38b628e671acc5c342898512368421d8d9a8513114c21e8e6a84bb09dc119863f0bc20a24399825c85131ce439f82888d0b1a14341840f08c612ec3c78786a0870bb42d286aa9f97072c7e5414d829a410a835c68f20d5421623384a4a1073e2406f8f76a0ff0cb41b84475865a11d283dc5c70b9217ba834c14f206e109c8345079829e41a632a829c8fc31f843a8892282db09fc0b647e58c0e127c3f2505b84522092824c5a3066e0fc2821c149003511d623b847503761a841f842f5a0c60bd281ec3eb07da1a840dd847c8e4b0fac1f6869b0e4940de0a790428c9b19343288530a06b02941f84f6580660c8a722c02d011939062ce8dd98d9216e263dc05f01212b3e02c805f0e410c26184831d18f51de63bc87ae8217153401d875502163d6c8504381806a0e0232cc65921460fec5674cb18bd617b422e4c0d85d618243554c0b80d2453a56fc6070c611e967208e4506aa32c23b2c295213d1d662e7823e811f023c2f385e115bd1c166f68dcf075237622e6c5d10b9a1aaa332cafd0bc22bea314c7790eb117162e385c50d5505a60e382cb00de05a22e0c5430bed16c632582a089bf18f426f8664895f0b044914217813e085a16fcc0d1816070a064c6c103ae0b8c3a587cb0bfa18a480581090e0a156414285fd0d82075c16f83f90b62030c171874b0e8e1c0c3c487a50ab62d8486685c1095e032401e87648e0b0a1438242f98e961e245b083fb222e3d9417c50338c0a180c298412d8d82075483b812ca0571b0c810d1470c613abe74f8eaf08763a2a80ec5fd091a18a2809c607065a1f940dd83f08e0b04bc3829018a01704242fe86bb05c61d2c38187890f96156c866843f0c4d2d86084848d16c13fee1178fc1815e169c7e04fe98e0a386a3e8c6b905021f441874fe7865a4292289c2852031000628987bd00013f962a986aa9f9f15141914fc98dc6192482d86769e3b10d42268f1c9f830fbc7ea821e9f3f0ac415e8a8e83a7074c4914f4f9e0210e477949f78b92108a4f4c9f705720a944f449f79e9e27da74acf9f1e110cee19d834100821c82598c1c7059601bc5984005800a02724e3c6bd0d662b321a7c4e909ae271a1a3c34f1d1e0d1c74a40498042012259dc60916752e563248b949f7b184c59d470f82261c3a1c6c651071933de1688cf69aa713540614d39877e0e9469c43a7874e0edc1df83a51aa53d467a883b7077e34da7a8ce9107723502592c6b90a1d28561d28e86929b3d44592849b12992396472848b14293e9e240849311cd3bb61e68fc09dbf281c1fc8a0a9acf27cc76f896a874f359c1d383b91dd9359e6ae83a11acd3e9620283ff07ee2bba317c32d0c5d3e8e3e68e17089210bc6f14d55887e35527cfcf1d087a37ca7cdc3930a012d5e5ab89510902255a5abc49316ad38be2b385691c5d3e5623380e09f2732141b08d369f1f2f744974c8b99160d246484f1186c20d2c7884de19bc22b4a02bc05721f93e0e21984451e3537762258443086237727c0ccf313f133e6226843519f11fa601d8770807f00fc3f44f7b95f20fe45754f759b4a36c421d8da69edf3dbc229843d1d4d3dbe749843f1d11327e7b78c9b193e10ec6534f6f9ede114c21e8cf89edf33ac21f8ce0984b0edc6124ad787e62b5a7a9cdcd06b6328a6b2cd6519620d6465b4d6586ce3592480c90119b20d64669490186ce0d6c76145d584f6240204bc3e7012d013e3c88023009d037e2ea80de9e8f119c2514f338e5a4142787c4dd15ed3b9620083f313713a1613e8a5a98b735041d38e9a869f0d641a78e84972709f45c9498398b6260a3a1d03503e21d0c39790509dc726a424988ca9dbf0aa415f89e699e733cc4ba82a71311316e1428c5a9c6307c4828494f929e237a70ecddd0876372a1a9c13909ba0d4a70dc6bf05c537861fc8ace94cf09ec14288fe94c7299c1fc8a629ac30d2c6b04d6586b63912553cd65080a0fe45534d6595560fdc55d4aa59aca10145524d6595660ffc5554d47838a41a2592cb250916254a68dc38707d933ce15f82a913d5021e04080871ea9311e0d581bb01812d1e1b88c4f06ed260e4c1827911ad2c166238b048c3715445a342898c36068414447c18bbe12442738faa81bb359406e87c1078e0f0c7764cef87f62a9a676c2c9110931f601f81ec98f738742984c77865a11f2639c2af0562266a636ce751d020eac73b416d81da05b259ec4e9167931ae19690be98cf1efc3324c6398c62202632c18103bd318e2008876910f0a0c48b40df81be10a2441c88711060a0c403488784fe0a0440b4659a14616b444346258f4a19643124c618812100c559486b90d643b4142827d10b921ae441881704f221aa62fc2bd057620c219cc339008922860e280ed11413176198804498b7231c13d88c497bb10145ee4aa588022a92590cb21093612244ab4c5988ce0dc2628c5510685313e19684a4989302941f64c4788020fe45784c4581460112621c90704f624825ddca87177530e60eb81cb03a2231a61ac019048530ce00a800d1eaa0112617c24d1cb130ae7418da304a2394a4aac5e30bc2255239ac7350e91263615282bb057a2632614c54d1c35) (q (ReplayFast.packedGroup 6 0x2b400d47c183aa1f023ddd0d10f7640da2b1c0f304fe12140848b6705e1020604080c08ac300cc871432b865631f2288c5630a2215827f2c5511fc93f4e24185fd09ae103c7fe87c6924b0b1c7e9401380262492326c0130c990536009814ca0bf004c82f413f802604fa819c0132065411600990449963004c65840878026021a619c01318651176009845ca19b004c8674fcd80263f327fbc0131fed3ea60098fa89efb004c7be419980260662323c0130c8d3d560098f549eaf004c7ab401b8026006a298c0130a61230624988c0882f137420b4df9840e37e2809d11107a90c5601383149833181c24f915c8cb306dc8664443839643f2218c443086116b62d686588ba3127c8094573843615ca260c5d10981271e36089c6814f004c05349e384ee278a4c1c2ef130505b60e7816c8ae715cc60c4bb58d722ed20b3c2c902cd3e0e2258f8298bb02b462e40798d7601e2888c3db09f20e72887c4fd07ad435e86b8089205d405e1cf8197032a3d2406e90170cfd44360528720a217138c84e510784da09ac34881ab05fd44067c484a4a19312445ba4ba98b620b523b3c6c50b711bbe24d8ba887eb004c8178085027d0ca62d38c2284cb0d2c29f80230076099463e871f0ece1bbc3ae832900960fd418b50038916400a7d1c62b0c5a1aaa28ac5150a3d3bc6227843d1d41385e20484011079337e30285548f9b385c3e68fa321910d362f483570699110615e89b2807f153c01f434d86ca0d3466f4431888e10c4778442d888611042168ef68cd313bc33450ffa05e063a7f4c1cf1fd2156a87ec4e9179d015e7b480569c930d8472450f98c1209c20b1c6e50e12058a879c6b30a1d43be166837ca1db182431847c580461f125e2c5ff17893b3e2ff827b0c4d386e76283a11d9d2f1613e8bc49aeb073c70d4d699ab235a421d8d7486a703b41a950e98d72155a86ec2bd05021bda801c1090ab50ade15b9002a1b70a6414d81a90d1e0bfa633cc670f3143562198ef0a1a710b46e34bed85862fb27e7cfcf088e10bc75350638586427483190b08ccf18f435a8666a0cb01bc83250cd83721aaa789c60904d93ba60a182989c7f38fc7454d639e26358c77483b31aad358e1d583c51ac53e5e08584188a4f18248ae40138a4e004c0f4458b8a7a081c2c58f970f211f163e2804c98fb153c63e50c99bd210f478b50c58c62430e34c86789f4711fc7d141a5856a06923adc4ef03961acc240875b20ce143a860c2c51f6510460ed82d31fc10436086841108c542f678c843d1bd53be678a8ef908763c8a770c3551dc142de2ce83ea9e5f46743ed80db020539be6f68e6f04a23cba367c62d0d9d3a8e32484288c5318a42054c539b5a3a3c21e8ea2937b136427684e513790eb61e283ad18a5428e36184a30c6d2eb66108baca137179c249909aa1431024416509f857e20c284dc4e70e65424e5c280f511a942464df8ac316d62cba847c6c30c6d41f625f85028fe71fcc422505389ee040a52fca5f04ea414a83bc48117412d2e35086930c6d24962f585ed0a611fee3fd8f24921b1b2c5a542b1924a0ac4486505d893623a2829c2731241408e83e90231b66111c6e050238892112c763501d8d8e44fa7e7ce8908623a4a52fc90704fe297a7bac5770539154e2a9860706853a7e1dc8027062d28ae5158d7714560edc6ad4e6b8c0e11e271fc3b71d590cce05280a107310c2e1858333022611e420f85309b53009c6d0c5390a9a1db248ecb631239366e1fd894698e716746284c6f89fa0f6a25ac361096a1062624c32d20692e7675c8b9d1a85130e2ba84c3073530f6034857903f930de2e68428985b12fc2144b998d8e0b4c5cc4c1f8a4614b42fb498d84f241724c2c98d18e62612608c5c90bed30062849052848b173c1224bf59ed603fa1b7c0a520460cb4623836f07963122466cbbb12c11e068c588cc88b3143c22c87810f312fb635a813909c641925eac32d18912f4601d853906c2443a5e3c5210a5617da5cec2071c712df676e82071c7d0976158825c96c72d8c114880e96c708ac204895096b307e40308bf49697182431b44c18982108a5a2cdaf087a3a42584cf6f1ee9199633285e716112a6e06f90be94ab0a0413f893c9467073c83b4a2d877a0eec6ae4a2b87720efc78349cf923209d452c48ef9696070a0f9c3b9004e0c5c0f9807491db0edc5b142ab91da283c15589e691db0b041538a9a8fe314f429c853f1e611fae7458e9f087a36a2370c3bf076e355a34fc5830b0e2cba11ac2eb02222d140f6c60904dd031e06388ed17da30048c4824b1879031e5c88c370a9a23b45f68c0104ca2d6401d81ed0e3e1a7c0f082eb16fa446488880c7046a1b8418287eb185a07c48808bd4846b23b411a8bec818f2df48889119172230dc2a688ed17da30041328b59007607b438f81e105d21a5c17586a50fe21b840638b9d21ea30f4318861f14a923b65158c008d3f2e4434f82e90d2e0bac17682e7180223bc5158bed04ca28b44e782a7183e23b487a82d717a20b52476cb5918020bac1768b9d024223b2515d0f9224230f412b8b9c91df300417482eb05da0b9c5158a3304f223ba5e0c27911d12d8e1dc83b51ae50be65e0844908663bd2097c49b080e1d2c3e587890e060a1420486b916c2042480e830f025e14dc01e82f88f1f) (ReplayFast.packedGroup 6 0x379e1b88377093e31426f1c6c30d2935466a88d5b06aa32226eac44f136d371e4db84531fdd370e070801a9ad721ec407827910c53006600860f0a61345677f8e8b0496398a560d02109510f7e1ef891d09162b02557c3fb155d0f7e24983de99e3074484d437b83aa1f04344861c809b0dec0264cef805a1e8a456c8ad09ae136c4594cb783a2201a659c01316f53276176892b1f192fbe1fc889e824b2fbc652812519fd1fee31087fa98ab37c46e78361194910f621e84531ad531362e68c4381b23f7a539cd131a3a10ec68a4a5994e609f452c4c41830a077a61fd0a5233d30de282907d07a930c6618844f08a23a4a618ce8d08a63aca610c44d1b553076495833e982330446e68ca306963752608cc1106c20d2464e4c1199360d546e14c0d8c22183429848a59ee62292601d1290122046c34e45758aea0aa2452c40311492ffe00c811a96b316f40be817116b10a4e14981c2966f06d40dd80a71f2a3e32239c04308e52a464cb82b31521225630f8ec68f5f2cdc44a8ce9069233c23d2c7a50f5e392465947af86920d2c65b451d8a3a1eba5fecf931a7d2fd61b8846f06ed2e0e1b8908506ed02362c683a680b7016c0464b5f97062d7a5f7c1270242379a5f5cebb1d8236cc2568ebc97d31b0c33c4bbb8d8205b2314c53d076e18a43c84bad836a06b40c94ba58d321a3c3184b6f830605dc0e149c396de0b0415f89c297070b0484f4b6f958e0b2c4ca4b5f90420b2c4424b598236070a5a9c5c50a611db629c876c969f14e48ac8e9e962700ec2a6911a80af008c02586e90742015a581c69d01212c06069801a88c302fc05e81c288bf1e6c3cb87890f1a117c2308689034212ea57ec54118212bc657880f301ea1ff2578c80f01da20a24c9c6470ced260e4c18992829b053426741af836e06bc0c84aeb880a2baa466cbbb1886233253dcabd04f229ea575c3f714f1173e2e782408cb315d41ce44c989921962268ccef10e9052e32684d0828f052c0a3801a88e711cc8394a7384f20a145394adb8bce12442738f228db74334060429b8db60a6a55ac1d90a152a4e54983d49553029c10f4a55836a3e1c7a4859f07e111e623c811301fd26de4db8a551bc611346e34a55886a10dc6e849b79c3a37ba16fc2df018526d603281c2935b076c0a182cd031d24b61cc83970aea133a2ddc607093e18da002c0050b7524ae0028fe491df00147d14759800a1d6244ec005175920b60028c368f0f001447746ab800a2fd2353c00516b1091600282448d4700148214235800a08d22b6c0050ad91a760028c208b9b00142e645c5800a171234ac0051819194e0028f708c73001431c45cf800a173a2dec005203d142e00290ae81b3001406c4509800a3ea2283c0050ca50bd60028f6a8553001435541c3800a070a0e4c1c905520bd4802442b800a173421543df8902247a1d1c3ef20e90b7e85d89ac838330f481340c9850a03220decaf107f622720dcc481092624b20d8caa90916245a0d3cadb091624aa080c10101ab148c7dd407b8b7a01ea04ec52b0be901de00c81fe800b01dc35186950c62001428481c1037a06c40dc894d094a0b7a03bc00500ee0e8c5f4409b848200447e840778136093403b409b800a2ffc03b809d000a094460e80d50f0e19d42838fb909fe185c1cf809b000a2d4c25a8381180500264018273100d001600280770492095c004809d0a12141c0d38bfd22d20e047f68c3f064a2dba0d3c0770492094c0d3432582160c920d3c543013a03543c38507034e185c1d18beb0cea13fc1cf809b07022fbc25a8b4e8747150c35181bd04e2172c191c241002207a20d3c0d50f0e3ee42fa85cb17d5035603b81a7136a03543538767231a142c076869d1709069e0d3843900ed069e52a916f01aa069c618844f0645069e52a916f01aa069c191c0fd1749069e52a854101aa26dc8b783a3034e2d7c4168b83079600bc626832307be0dac620482d838206c4283806b02ba02ec06084d71059295657589b581aa29544da91a294ab135c28384e909ce27224dbca5509c2141c28584e9136d2956283850b09ae26da4dac0d50a0e13bc8af469d87f226d206aca55074613540dc81b100120644044869d0d2a19dc06a4a5589aa45e2511c00f003203fa05cc1cf0171285e50e84db142d22ee27384d71445035628580d509ae136c58983fb11650356283850b115a0fec06a48ad915a139c45d47418e820a2a2a4ca55156a0a0c48c43a38a920e8a2d6c22d0b592bb67c8893709262bd2575c4d523090e8e1d185070a162bf41fc8aed09ae2baa57ec3a30a0e2c0426b8af895ef2bdc27384d7160503c60788938935b31544d984db13592bde57e84db15ed315626e84ef160512b6256843915ed30ee61d84e91e1d30ee4d684d713512dfe4d383f9135d0e8e5bf83a2971b003489343a387760e8c62a4b7f8a0e142c7c5918f171a30ec1e38b7e971b0f041e18b8c8cd312447f946018d620b2c2c08668821f180408748f991f223d424d8a4891f3124424988f8a217053c32a90cb053a30f43759036a1fb0854345828aa19f0d041a84ffd8c922b8a319c6070c6502e608480b89f4f04e48854f6d9bca3cdc6e54c7d83e23db2598c4f9028a31f2472cfa711c916ee02185ba89c7138c5984f99829e19548688427053931f60ec8f9896cf))) (q (q (ReplayFast.packedGroup 6 0xb4546436998da31ec546435f86be3a3c1b48cc886bf0d741af8ccc9adf3a341d78e86955f3f3c7574a3d8b9a108a0dcca3d155d069e0dc81a6942b369c50a8e9083f70bf40fd82a89aaf0cd402248e391c623a2691c39f0121036606c81c2889736346d2844b1d2532367af85b50a211ede6468d6f1aae348c29c8e4a8ef745143bd871f00e21eda725c10b0f2138ee2d3912a99fb181c1a04ce39c7633f41ac8ce29c770d9c1ad8efa977b332c7558e8b06c22ef47028eab1a7636a47454d2d9a5a38ec72582031da938ee10482071c7534b66968d71040a352265accff191a081c65a512b815e087a893c4d51fd524a61fd89288c2b0aa4495861492b30dcc4ac51218a7214f475a5087804600a464b4d8d888e11246d84d2b9b5e36341038d0e8f5f1ebc6958d4089673ce425980d1019e11848434af395e62aca86ac05d0129434e2a684b4980b086c6024fed85723faa06dc0db053d3ea606b82429edb1b2c1be4f3788ba0faa4e4c4e909ce27226e4c3b91d89111679b8dc9088a434a6e4cf3721aa3db26accdc91bb610d46f2499f928e03b44cf4cf39daa16d47694a2d856a3ea2476c8ed145928f620183f310f128b65168f03077e3562507cfcd043d214651e885093cf33cc454c3f9081222a23cfc9e7141e1e7c7f6511f81ea03cc465511d98e616e2220c441156e0b244c8444185761102689d11d1ab2057c689511d82c2056c6e54c518b4e314225cc1390971419619783890a6140060d99064830b06140bc81c29b370fdc508480d901a10246cd4f81830205d40e14dd585d6035c84b45a9953612922b6c2430b5215b2679c8bf07f62c72548c3f31421035e06b900086db11c4235836c936f33cc5488f80905b20b44db84511ba90f6633686490cb20f62616c66f0bed1326297852d1859036626480d89f27036c06b8f93047d43662b8839a93831b0c318456f938215bc86c511b92360fe44904f8f8026140a7b9caa704fe251a2bac5f70b5217122b8c5710ae9107620e8e6a97bb19642e18694928f3e3c5ee83f7128d2bbe25f842491373dcc44d83fb15dd37867d28de0901b20541fc880ca22f445c42051199016102449d456f938215bc2278f2c9fbf35b40ad8de48f9b3f7c3e64a939846130c15446638a52148c2968a928003198c0b08000934b13a427389a49c2f385c505511788122862889c4351e2d444644b840915f126e64dc83fb105d43ee22e83f0a1b33c242288f00a0bb417451250658356063a5a7c359169d23060e888c09d471914751458b878a162a241c1cf09053b3e7c68bbe8d771aec7674081814202023f1c1cb0fc508e608882388cd31ae4334500b897e0f24291839b003214942144c35851a14942918c3503fd162e2b4858a8907120c805448d857e4192064c48d01913f2627d8fc88fa3075c3e84aaf955e21da85dd0d9016102361cf808c8dc31b8477e83b91ae1369e1db83a11d3510ce6d38da508663a22857d0bb215d369e21784491b4d316e62d83d4a1ef04dc84e4ef79eaa09ba6eac4391baa3bda85dc3b507763a42562c28315893fbe140827f12a5108613f8930877b10847f783bd1a6d23f6139827f11f93a661d58e98a1673a041db8e74a15f3ac41db8e8ca003036c0e14f9d877e367a3ded14b0f7a3e725bbcc17018e0f145bb4fef88423a326e3c4e7156d26ce0e88918905b3fbc6e39001136d1e3e859878e81b30364416478f8f1e139c27489b2a0e713ac2728ac6973f181c84749fb973e23ac13f89fa94270a145094c0198020aa25dfd073177e27f284fc6c50cf9426e03f8085003542164f98a0f16d625aa55ac2dd156a0b5a83ec1d901120302839c2bd057625e2179c6bb05e5417e1db83bf1a89410e18e837097532ea416e5021810e09c280fd0d1084e1b5a802c17508c135864958d609fdb238450789f3215228222b1c1cf0ac53f9629b8b129f73334c73a81211b650fd61fa81929f5b13bc4d04fa98d663eb27d1c089187740bc6a84295a05e3aa47d08294937b26f461d4087810e311a7cacbf50949183e2528376846f13bc39940cd819a08da2aac60f0aa910861da83b91a79040e21081029f270ba40e14d65802619e2354c901040a359234bc6970d5216e24e4c4d713913d167a2836706b63a3a7c8c69122ad18a61ad86289e8b33241ac8ccc9c6f454457d4d398a520d0a695cd2b040a34d262dc39d098a0f6a181ce911a6e081c716403f860600fa3d4cd3918b50ece1d987a8991707e45ff86a687670ecc7a247af8f5e08241018e368f5f3a041038e2a8f4b322c3d282070f5d2a367408d35078a39d24c2cf9113090aae1558a8d056a2ada7c8c2bf05960acc54a4a698d8a19e213dca69126223f413d89169f1b0ae416282c7133529a68898279050a29a2533d0fb14b2299c48c4a5994b243da4a1c06512853e2e09084531a071144672470f8242340c2278cea88f715ec298430b88f60c2c3874f718b8a17d27b5c7cd16c53d2632782a085270a4c3534f0f80fe417a0fdc57703f51b5e32a86d6980706046014ec78d9616ea760c69d01292ffe00a8bfe852b00141a141fb852a07ea75ec5cd1fbd0e2e1c587208ddf07443774e6383f207ec007852303d139265c2909312a1387636590ec9ac300141a04d5183b2064258dcb1b0845322e6a88c8b06c235826f7cbf50385) (ReplayFast.packedGroup 6 0x1b242a1862b1fa2141c00781fd1f8617da078d18900c9019e33788ee80cb2dec6ec4015800e069c03280150b361b242d5879f0bda3eec5de83bd0c5619b45bb82a8802b01941cf80070d9208b41b4822b044a00545a183bd187a1ebc3d8910b09fd00561cf8093225200b48c4809115be437c00a805f02360b7c1d44065800e185c0d385ab0eda08ac25680f10b361e7c8c485ed21ea2ef40f480670c5623bc00786390a1219b466f80650d5a0f646b340f18b5612b41158225000e03c422082ab02861edc34d859916f642b414e81fd00323d2a078c5ab095a08ac003822d0f6e16745bd91890a8603c41ed83d503d20b6427c800f0b851ede6ec80068edb1db4063459b8b32166c659479f974a29a23b6cb9116a2434c60946ad865e0cdc25146618126024400a8c028be30b04854458d956e29d413c893e8b172cfc75c86611d6115ce1fd8abe89a31acc63390f2898b277446f406780ce2c341048bfc80cf019c1048d8c895b39fc73a8cc706c2369a253c81b07f625b2056c117015912360ea90f288430f14672435f895a0a04210433991b609dc47540ad815a0ce216ccc5f19da20820d8cc311b4a30846d84007800e12a41af81b105b2001c0d3822b04f63ef4253848d0dc22b52246c00705b206c4115827b1f7a129c4a78225034e1232256c887155912361cf87b7045a0f5461e8cb50176220a0d8c007095206c41afc1a719c506c616c8007045609ec016822d1f2241140d8859d159d0b6600381a70b560b642548bbc80cf019c69f42d9800e069c16c84a91efd0b7e0c1869c85b3001c0d3802d095208b42d58ccb1c0a3a2c755879f0046153402f8d230ed906f6031839a837341ac1a887e7183906c62688ad9050a24a440440f19e8a03c403380bb199236a46544067990a34dc01180671a3d03c666680bb1a7d019e2a68d3f0eda34da003c0670456001c1bb822d0d59019e003835f1ea1001e115800706be0ddc1b880f10a9208946278377045a019a078c0f106e20ddc115800706be06e4627822d02d20c0c2d5834520d606f416c86570d8a06c42dc90f50316104a16cc34505ae0a6c2f8858a837b0d142d582dd0cae03f40d8d08719de36342b481b083730dc41bb8c4f044a0ddc1158007045a0d7c033c3db18820dc434b80670d8a0b742528bf5066a42ec0c240f184560d7c078854907aa089461e40f186e21a5c1bb822b000e0d7c11680f1189e13140b440f186e20ddc62781ef1f2241ac34b822b000e0a8c1af81a7045a13142c68225091a1b1416c82d7051a09b442881b9037a075c17880c30e8e1354396903120a203c45eb8a6a85b3141416f82d8891b0dc4835869706ee08b42dc848d180a2f8c62081df001e0054168903102fa3f4488e84670cca3a746d88eb3095a3a9a262c37707b60f546208c3d233e131410c889c891b16e42cc89430ae62fd45a24065832e43d433f400786be08b41bb8371045608940038065189e12342a486ad92be35ba246cf510f5e05a650383fb107901960328377068a0f6c25284fd1f7a242483590ad0b561ebc3d8891e80cb0dc41bb8c4f06ee069c03286ad0d8a05a424689830a0a23b24c1ca6712bf3ef4252448d9ea21ebc8424169845a077c1b88f910d2e0ddc0d383db09aa257c0b48005217622720b4cc39026206cc138894110d6143c3cc870b07f6260c2468169157d257e11687af018627d41fd883880cb08b40ef8f910d2e16e42cc806500ce152447683a7082a2a4c5a280631bdd019e2dc859907aa257c0338c5a92bf0dc434b822d168a00145fa90bb038501962dc8599045a077c835869706ee0d142d58f510f5e247c5df8a690a8617d425281e91f7e2fd40078c151ace316c0e14007844a08ac1b8837706be30f41d383d512be001c2a48c4f0d8a30f41ea83a7068a16ac6d382ab1e820194632c03122f501960d3822d032e135406181b8800f089483585b9180a2f8c00780150032019488e829d1f7a001a4afc37106ee313c1af8225187a0f541d3822b068a069c2a48225187a08b42d58da712be1b14155850505bf409c16f81b892bf41ac2dc8c05001e3f445348440913b3e540e14259849e09646ca435f845a00b41af895f04563194112869706e231cc66880050d3a070c44e809107d20f42668cf9506ed31ce1168c65005a257c1b88005031a33445fa8c730ece0b7271aca671adf100c435435f86ee0d7c252822b1f7a24221afc35f0c1d0ea61d48d6f07823a62677ce351c5a33bc6fb4d8d9d6a3a447058cefa10e36821afc22b044a0d7a1d4ce911d620ea474d479f9d56332c7028e8b1d5a3a5c011854d07561db21afc02d068a08b42d583770d2e41ac1b88bf5066a119c1968cd1027e363444e8cef06be060c8568da7213e0aae155879e9b4f39fc6638e751bfe008c6d04d8d845a00b434b8cd120d642ec0418f7d03060f442f780d5073933460ef8da6968b16e41b8800518e5145618b85150ed9162e3328eb91c723a4c668858b1a85247e6638e751d0234d42c58e2a8a3f07540e587fc890f2d1475241b18a7a147c7d741a788fe08ac0d38d8d0ebe457429386071c6e06c424c8487123d38de47e8499090e2416139890486bf3d4450a802d18f5069e6c6835f08fe38dc8ae8607034d38de6c6875e9b4f1a747224d8d88fe0dda636ce370926124449e436986d2)) (q (ReplayFast.packedGroup 6 0x25e476790a88a4f25a45bb84071781117e5f7896b0a4e0e1c4b986cd182a25d435e8409103640d462488c3064e25c40e8848b0a1e117c207896e8d9b2fbc4b5838712e60f241e5896f12ca0dac81a881b081225d46ec87670fce25dc4bc86cd0c7a3b3c3e0496592de230c2498d6d1e4233ec78f80bb0b6a2f92293d10d07d6206c19381d5080e10244b48975065a30544b8836b12de1d9c240897921e61e6c3c4904112ca230c5b0852712ed3056116881b080e230c4b4822d094e0dc41968971045a129c2ce822b12ce206c6ec8977025f04bc2894c0389aa16745fe8c01870e0f4c8448915063a19325fec97309ae25ba5f7c40108062f964ba8bc1845a206a575c0c31555277613685cb0a611d963b289dc9367075c4d94ae993f208b45e089de94c708b44a38aa704f22bac53143c187823cd23a0c3b7182d0f061e08ae91df90f0e17080990e810f061e183c11ae111be2378042967f13f40cb4af39406102441d454f8a9e30a478640a9836a02a22c3caf30b0e2cfa5dfce130ef63b124fac9f507f227e25dec4fd0cfd2c360258fdd227527fe04484b28aef15dc0fe45518aa22c344ff415d82ba431c7ef415d9b7235240ae8ed096ef2ddc4b44b81880a26ba4cfc22d133d2dde202897496cf0afc5644b0d8802280a19ac33516192bfe0ec90fe8aa30ffc57f40978aa2025a57fc4051415010e021811a8d3f1a7c57f4b458b6a2c4a59fc58315992ce680086a72002142a0e0c1c10dad0dfe303837e961b3d5c62243338146029469c833295b300847f24ad7894a316425448e3845a238a56ac46b1885153e2a5854f1c3d1dc63b8913c905720ac2af4ad3840608245f24ac7a19a22723f5c3f3161d10ce21987ea9573403c7ba86a684cb3b5c7648cd51cb639ec75f82651c1d2ab631a908f0bed2a7e01d8cc695372a6c7c44a959f2e384a549cb391e0d2a4673c8e83087639d2547d0cb083a140a545c5411ec929ee55c83f9158529ce7468ef11b5527c666e8cc7049632ea04ec521013920f641e847c931f268c200899c8f4f1fc43d38f090a763c1a3d3c5350a6e3c2a328c65112d20aec4f8465185720b144c744cb899633041ac8cbc89970d9c1ad8e6487670ecc3d341ffa1a23f540ff865109951cd6793824f1cd9173e76f8401152103860eb85ce815306ec07080a885e31cd41784a69a0be37246a643ab87820eac6eb4827904e10245454851a0e6214455845cf83aa32da11ec23d0b9d03e60b880f8945b18fc51646a38c221a8a1f8c00d002e0fc22eac5d51235295e21c8e8891fb04fc6e148879da6153470747f381fe438c4c2442f885e221a197c32f21f5136626c84eb16551ec63f98a7a8ddf0a0c37746af9f4a23f2222c47f0889120e1428482847f08fc3d841038292040a19bc5a3066d12be35a84ae883b0b3c80e411382261072312c6af0c490c2e292830a80af0d6c02b43f583b20fd2387cf8b0e1d28a63618d64941b0d6c61249c993924582005c00b08122fba4dcc3f10715052e0a585251fc51fce1428e8487e30cc41f8436397021fca0b0c9b908120d8a0afc99502c2057c687436386c626e2503c34f09d2135c85049e184e206ec10f49dd980a0aa24dad07f094908fe15c82ad058e2a5206dc24101b608fa4cacda31cfa057469a4985819e11f24c1cf431d25254e204881a912b2254761407780ee0aa24a7ce1708061004422494398c2318a28fc1d10a3d24a6015912901fd20f6348883c923f220c2018548922f045462e47b78f6e3eda2ccc599185506fe0d681be922b0cbc2d183ea8b1f117439043658b1e0d92234cde51e4610fc78a414ba2d605140a540d988d611a406c43f181520fc211ec2e904790e2e00d80a90715209e413888086930d2465f487990f20d641ad8d0680830104058436586ca100479d46278d72189a47ecde108022b5a475ca8f055e26520a5cfe322d614ac0a548a5914a226a46fc1b5035a063a137ca2301fe3d54069826e86af0d5c671487999d60d9c78442b185620a9415e8914904f0fe420488788aab0f9c1b840a981522d9a1b2c58f1e7a2b4a1b1c3f9104d0cde19b855486af0d941ab836319cd22760bf81730385174e84a85f90ba642b22e6c5cd1fc510be78e889c885b10b4217489d9de610dc78448879e5a3c0421d8f188f6f33e4670843719d510c67cf8ac7054a2a7a216c42d086211343db4431885a444c77f442f9df210c4782842f1e3521462728dc6899b0514266483d8d321a843528c008feb3e4c12047b7886e3bba3cfc4090902124c4084339867209d414189e08edb3ed467483c719111ab6506828311c118e612b8244852f3a547ff8ddf08763732122ca291e223b9c1aa8f0880ef15dc14b8077048910f6539843d1aaa357a302c3b7074a3aea0dfc1b5037e35822ccc59904ae092c6cb45999b82092472f45078052008c64c44ad89d2030a220c06113690f6679c836980221fd216fc953050224720dcc28f04d5069e2138b08802b005c05880d6800f001c0d38015000e08ac0dc42d9930a1ec2155c60519f906e636485b90fce1a5c5bd854303d200346f381b9044b23f448b827514ad00560038015034f182478986c90c6243e4088919d00ca03c62e585c080cb166c31c4015802a0894115800700ca166c6ec4065800e069c2d580f1177a019416e82d70286) (ReplayFast.packedGroup 6 0x297c02bc4050449012e02b804b05d60b9c5a880c7121206bc8c490de835f0ba417586a505ce0b5448482d712d206ba02bc00700ae43940358ea8818f0bac17390f521c1015e00390e5018e44c41768b8917ee015c8c48bab04a231e2176c0b3172200ec17582e70a720d8410087d30c2e24243a042018076008c29c854d06c220aa025c931000e4394059820105ce0bac0258b511186031c89885b505d9012e0598b910a9a031c29c82eb05ce008c01d83610fa6012c37887b50abe185c4a0874085db2e442a6853905d60b9c5b48c1710120d844a086170e3908060638b91040244c41768b691012008c01d83610ee10bb629c8b9105d20bb42fc8b4116aa43ac1028b48840314e45c88201041217e45aa420185d20bb4613883f15a608041d6493198ea031c5c8800716ca4394494c03b0166283241fcb9116d23e5c60b4809972244d45fd47f788ce44523f9c205041234ba3f5c48916491ef601690d48e6b16d405d87bc8e4f0d846d046b183b6063a1aec35d1f06114421c8f168d2f0d6c6ad465d86aa00f4586443b9ea60d9c21d46479faa30f483c8c3e8c470d6c3c845f98076008c1b08b130b061f4a2f4cca51986094468445cf91be2ce20fdcbe303f505be03f816f1eaa11822e1c22905a91386323867c89b30e7c0aa44c9a0163d9c0078011099105a62e7822d02d10c2e27d80de836b14b418540f9836a03e2253c4e1094d0f1e27284d880030f1c00045b38aee40ea299c4e70a65145629a85148a8315047b841fb85ce07ea2b2c1d91e1d12ce02b84b28a9f11146ac40018412000225bc63d09b612da29fc387221914ce0e8849321e513d620087ea82bf057c4ca8d3d02b636aa23cc40514bd069635881a488ef10146cd443b99460d6464d442d9012102449743d988122aaa1dacbe11ae90e861d086bf0d6a2c1a1d0cab30d622ada1aecf8308d1049e6538df306ba0ed46f48db10c6a188c0938931076a0e841bb435d876a37a41d08dd106ba37ca1dacdf31bea0e846e883b7194e11fc6c4803b004614f420c83610a9a1d546d087d30f8a12d47ad85b3039a2e4c89e43a1994e37d46f985351766347400f8367017616d45898d8886e72b3c45243418702001a132c0bb154107ae0da81ad032106267ab883c82f71a6c2f785c2822b045413540cf904e279c1608362815702ac4c18eb2815702ac750843b1d1902ae7a184371d11010e827852300862f640bd805703d6404417a404380860f640c380ab044205ec7b6837d0d22015c0158a230d56441425284a901620cb43f940aba1ea0e04827852507b2001c11780cf1c7606240c3867f02f605bc0a9852300ae00ac8718341002e00140558aa918661a6c5bd85f90ba617bc484823f073a162c13243418056438c87a8381209e0f64003822f019e024471d8189030e19fc291801b1602425c774823f068224245d283a0868319fc2c58a911cfe159474042659cfa39e473a8e5309ea39da067c17b00ae00ac02c86aa808724a487a83d90312061c021904f0a420e04015839f0c6a01448bd90e3220a10b416f837d0d22033c23c83770681033e2a783730bd214cc0288d1504ca0d7c39a910722b6102458a404380561fdc23f90f5125218d4041838100560ed423f8f551eae033c0218958876b020c0c4847f209e148c1c0802b21c625343af847708f20cb434c83a18bde0c961ce83d080af0ed480a83b503120e0406390f5172200ac02b8c1b18f22db47768f970742315a02bcbb7064a0ed40c48381018e1a5c87a8b9105d60b9c015843b21be439477680b321e2301c5ae8c4b17b6233401d83f900ad0c961da83250702031c29f81890d2e43d417482e721be4394059872716ca2d544c58b50864b0e0406390f51722306c63c832516d90ed61c09131018e1a5c87a90e501660ed46388bf30496303a1dacb910cba20fc5b68c79076a3e5a41fc53f089a1c9c1258b4c8e4f448c5c8465d9722306c5a88c13089a2f422c5c58b1d0639f432e8e808e3b3d8c89e43f38e4e1c720b4c16908060fcc41f45d38286174c14c496f96160f52149cef51e1610fc6e741b7965e102445940f9836606dc14940d181a203e205cc2b9017125b654f8dfe8b2b08b43c08ac9050a2c12221c493201a110a0d2c5950b0206924b5c22d223525a633a89c088832ffc220477981a61b6c0be877288171de420549678c1227024b2ce71198a0e047338e591ce60edc7cb8dfc906b1ffc13a883492a702ec5a2432187960c82461c22d15d1066615488ef20de066212cc259185e36c2460c47f2106253216fc2df1fde2b1244cc6912185225e203889690ef25342528050813b02742a18b5288db11b46b047059376201a2b1c5290a4641bc4c943af912e2264405856310ed0eae38283ab1b960ebc6e2481b941e08ba3f3cad503851b365d286768b47104411743078dd6434484c407b860e01ea293c3670d01129e09c8ff888bf117c4ba86cd12a5117e11685a30a4e2fbc60a84a712d60c7c22f906d07160da460147c1820e09d446046cd8a4e25bc11689750b462fbc1fc896b12da117c05284d714c225ca2d1c8c30d9a168c4ba46cd845a167425345a38812206c116897516ee0fe45f7896d12d6029411489670b4625dc24d82850192030c4b8832d1a362ff22d1c22d12ea0fe44b682290b3e168c4b789671966))))) (q (q (q (ReplayFast.packedGroup 6 0x97c4d38e411361097e11683fb1049090e2138fbd0dd508ce7c3892c844f023c5328a970466259210ece471c8610fc6c8409b81da0aec03d40179dca2dfa003c5cb000e005c2f6809b0c122ab200bc5cb20c1001e00384a9000e026c59d84a2800f46240038675045a026c2e58a05043a0c341218f2f1aa2004400c801704be175411386750ce612942b186130c3628e2113c22705a9097e33a86730cde1a5465885651bce0f5c7ae421d800e311c04d90f90b9619d416882cf187203f414682a30462175c2ea836b07b623b42a4825f043a1524695421d8cea172c2ea836b07b623b4168911f05a219d42e585d506d60f6c47682e2800f0e048c4809b0cea19cc33785cb07b6150c0f4801116f2150c0f4801101ce003c2e58a05000e3ef4117881b222a327435190a5043a24b423d425f88be23844f980ed05e2097a04dc5cb0135166e46b8281118d16261b887f706ed1596339866f0d2a32c45ee43b3843207e21cbc54300ca1cf217cc0bd0ac901962f685eb00ca1a8417c8aac80cb019433783b302fa05c488286c314721a5416885ed072e181c3c39033037615ec10c86a6872f0194169866f0cea0be48c48a39076605f40b886c30c0e3f247c886950b12166c511839707b60dd4545459b800a154a2c4c17102fa181c26183e9000a2502261d03509850ece8c482f900ca28e47c883b287bf0f7c13f835d09022412219c38106ed0ece33a838107b60ddc61d836485f3019433785eb0bda23bc7e691890bda413c032866f11de166c2d18675187507de007858880cb17ac2f686c305f2192c82c81f70c5606640328fcd180a2f0c2d18a2303b2173a0fbd18905f233dc82c864b03ee3d345118c051bc507de17c81430ede1b0c82c85ed211e2d2c81981f70b72168a17cc6c30faa17ac2f686170822462487a819711be2cfc26a8a3f14822e7c84789f70c120e04003881b1faa253c17c8d63105627a451e843285f32bb45ab83b30b060be44f44a41a31243d457f4a3f8d8617b42f58411231243d40cb866d03323f347fb8aff045d28f67f689ce947319cc33782a8946f2c0477b46cd8d861b323a0c741080e2bca519c64b174d283e212912d0845225e1ff88969403081c72e49a5934a3eb457046c98d9217ac2f68ff70b7125ee013853d2271240e0528565210123e65768c1918d923d60a182cd0325130e852822e85331a6c2618720847f0a6411f48538b3a174235fc6bf016a214c20483fb148e390452046bf92f61afc4bd890311f223d45008a49016a214c20183fb147e29042ce8767025e030c5258a4309b60cb45228387216d28064bd8a4911ea0a1435f497b948e02d42048852920728e405a840710a51afe1158a36816b088c05a436f8b6a14521aec27f04e6240a171c55d135102d6507822d148e02d42008a3e816b280451c88f506ba09fc1ae822d148e1afc47a81cf05c61d2c381836f1486042424590030186038c26a8fa3016a25ea1b7c22d148e127c1b783f91481283e1ae822d148e1afc47a81cf14920a145078a3305c61d3c3ce88f901920fe45218a41014a411c1968d1b12f643a45224a33947e08b42008a46941f28e4500c22d080a291a234c2af21ed0d761148223146d058e0b1835d1bba049a21bc5a5043d058e1ae8469024e10dc6ed411f823e04840b149ff81da01ea0b7c3b9076e349a025c04b02dd27260258b708883012c220409d809602720ccc04b033111b6025846c9377012c4ff476580961d922e7c04b0b9d26860258ab8932b012c563499380962b524c6c04b19151986025866080ef012c03b40d9809603622e6c04b0b992276025889c80cf012c033498b809628f24c1c04b16dd25e60258b028a83012c2a04615809618524bbc04b1d7925d60258fa892e7012c86c40d78096035a0c2c04b03091596025856492e3012c621495980963e022b8c04b0ae1253602590049293012c760494180962d62498c04b1839118602584608857012c215400580960012495c04b125523be02588ee8eb3012c3ac478780961e1a355c04b0d551a9e02586a68d3b012c34e45c5809617122b5c04b0ad5194e02586528b7b012c2de45098096142217ac04b05e90aa602582a88387012c0e148878096313220bc139082d20fe4458a0100de26823f3c04b0fcd20ae7698cd51d7e221c25a454f8a9e10cc0908cf490130dac1e847f39392137427484ef165515b612489648777113c1dd4103803241bc2fa810307390056025856d003200523dac7b514051f4e16280f500f51ed603789a28d5f073c4c6424f8096441405886aa849b093412781268b5b16b435741c5838a2d6a3d8c55d0ee303f403d458f84e623fa2bac27f139d15760a980ed223e24d229dc1090d82122c05a4527809615d2224d0650b1d111e2238449024d13261a290ce889b0f2c63d43bb889a049a03dcdbf0e3a0e7c1df83a5076e0eec6888db51b6636ec2648bcd193236dc093853b1afe36f42da83670a9a149c2ae82110f5630f403d8d8e8e3b0e046d98c990e3a36f23a0caf3080a211238ecda31f2e35fa378c7f31ca2080c6bd402b806600ac1ed41b9836606e2352c54d0e3917e627a8f7a8bab415c1b843ad9466156a176c5b506350bae3d885d512910ba65338e35080208b4466404b85d22ecc02542e99d52439a173c5ff0c4d06be27e8192818f) (q (ReplayFast.packedGroup 6 0x1bec48c86dd033e07bc37d89190b8624fc178893b1fb610243a4880b0f021ca40ec80a5018201ac47085810419067e3ae81d9033e0bc449d83f91f4224ca0cfc2f11276170c49f863305e224ec0cf83f91265067e03586fb136624642e1893f05e224ec33b88f30812202c0ec808500fe029447082c1033e12bc48887490a161efc7aa90a71272432c36b818d060d19de111875c8c67160447045c38b86249c17884051275170e178893b0c66170c49e88e105e224ec37d89190cee043c38c874f0f3a19a449a46d9821e03f436c46fb85e208a488c4677822a170c37d867705a2107433f891918da354a37dc6fb0bae04542e1893d0fa224dc63690190e961f2c17886bb0f0223fc38fc917120519de37d811520321d24394891105e20a943c081d912223e8403588e1044623cc0f8820a8b8719dc38f85c3122119de178810f0eba19dc49a822912320aec8038aed0f0232c42e846778eba08a4087891911c20afc2e189110c961b0c33b84d51fd611fc31a475d85e2446238fc64b05a201945f445c385e224ec2e186338812202a2e1c9350b8601943618633045224641528feb09aa135c3bb89388c670194361847f0c662bb237dc2291231170e087828705e224ec47082b30812202c2e187b1021d1676021807a85e308ac37d8919126a23e4178893f09ce1b747f542f185e21bec47c893512320454087900911c10bc6116880b07f624cc2ce876712321c7c17880c28e3f31b457686fb045a202c1fd885312650bc6178893e8df708b44058407124d1b7616088e08db315742b145ad8b5a40d41b2405d80320174554443f887e21aa2f7c3fd1295163e565827f05022582225c9cf0aea163a19fc8d704fe266218dc44b00a105362f787d902990c5607e81d90d55097e396873f04bd0c0619f849f06850bae304904481ef04247f4404785d60fe446640258602009436c86dd0da21bd437d875500ea03dc0238314862f0d84011853d0e3e3d6c3ae87ab062e160c18d47e18fc20d14114822b0e811f8620387e104fe10143fb47e1893210143f087f793f208b441c47e1974221041168a1889f72ebc27d46b589520142333c6b50fc2199a3c9c7930ff11f0e1c48f368f6701ac81f472f8b96001c2fb47178e2e1cbc10a474d8812268a389cb1508122c420cbc19719ae043a375c35104491b862048ae48b6f1af428787c30b6d1b560b08363057e209a362c4a90ebe014235bc0fd0a36158a351cbaf01fa158a24bc09517fe252220cc5f3098d0c8612a8253024d01466658eab1c0a01443518eac80a33a5c2a68ead092e1a9c3d98d3b0eba01447458e3f08310146028843306411a9e00f853506ce254a351c3a50a9a125c3d9875d08320e04745461b94e63bc452b45d582e205f40e145cf89f207022dccb850ee11646069874c8af701fc7aa895883ff29bc1d64181929a06044bc406980d207fc605444d9176285a017c02f089915ae1b48591155115961ea83a7021d158e2b183811b49158e1888dad1b5e36941db85b51afa325c84387268a83076c47a44fb81fa049a263c5e7024d120e07980f51191057e0af810e88f70a0c55e443f87f60baa0bcc27311b5045608a806502f23e444e04179822a01945d2817917d10c360848b7282f3104408a806512ce297c06a86c315be05e4151840908020eba06ac11500ca035427d86cc81ab0454032896716f605e4208830d221a420406a87b8861b0c3452f43919fd62b22186c4010f022b241fc827914d50b7e032902a83ef246c13a8a5a82f313f408a80650d990456186811509fa05e404580831eaa07dc82a89ed03fb001c13541f78116020c8224179822a05e427e89ed0d421a442a083da82f30c3408a84fd02f209c40d581f682f30c3408a84fd04e2411401885da822b104448f830d082207642a489fb044605e4837811505be13ec1c888c1087e07f451185ce887f257c69642dfa312405a08ac675000e04520bcc41105be152427281d9045a0c3421f82a308f613ec0c6817911823fac24184a5023215ac564448387021b8223dc9ed03b21c6c08881f7087230ea21fc67f061a0e4444c871b15fe288c21cc031146d0e460bb808500fe3d542304115861a04540ec826b212e06cc84d81910e9a23b2088c94d0222426a186c41112110bc6273893484bf04dc0f890fc825b41c4389410f84be2644465810f025a26ac24189a884bf416c204825e825b04b44ce8407170208b4412425f845626ba096c10f04be2094178899111960a1424d840901860fec4d789a7065a42dc186812d13010c36196859d0c2642fc4de878f098e1b14154412d84be20941788991021e232c289874b0f960a1424d80c3020e1aec096845113510bc611589af061a097e087822d135e1adc465861703a2005c24d832d0452264414280c30a261d2c4f18981217e26a44de80fd0bc603cc20d85d5024d043e12f89af1dc6102441283911322232c12f89af05e2260413c8d75080a26743a58789020e26c40618fe9002e043c5a5837518920c9c82089aa821f127c4d489ab0872043a178c2f10723097c4d78229061b102441242f19dc60bc44c889b11196097c4d78b81131e127c4d489ab021209fc0798fe885e33b8c4d8825f135e005c2048b81131e209430482231696423c1bb910d08be1b5461e82dd1a590b8e1c8857a84bf) (ReplayFast.packedGroup 6 0x59e05a82110066059c2d9901e82cf2b0c26a84f909ee270c5ab8fea813f08a404f845103920f34623844909f213dc25f909108fe39ac540409f9432027c27c84f708a5027e1148ac3016a129c587809f02ce409c4df89b7153a3f6c12f874688a708a44a889bf165e03f416e83b883930db40b38b0f04522b0c36089bf12a202d407e8e49177609fc6508ded17a607243a386f31e65114626a8167071b08a4228416783b241f40448b31071a02040dd83db02ce158418e836b10791146561895101fa39241bfc27f0ac50db619683870e49074624f8ac312a2074413f805083a32544089c47f03a22a045ab849915ba18d42eb837f165e14341b6800b0bf208a41bb907d15860c7c01990cd0582044c3338b2686db181c3f28bc915fa0db21bfc06506fd11264a8822904fe2b0a211c27f12a1023e241808f024d10661ad826487cb15bc1228c1108a6114477082451a0630421e9c65708310ee616489fe876b1b0c86243ad81fa2bc42b140c981920d0457c436184fe2eec28688a0819303242d59110842f0a0c2b140c9819208a41d6819f15f62ac414286d881930eb457d82291562067c1168af906c22b442fc80c921022bd403f80851eae085a1d6c22d0bf20eb41b08ad12102076405282291562067c1168af902aa0ddc1b8847f093e0c9c1988af5213608d45368279076a41021d6c22915620d84568819f021e05541bb849f0a762bd21b0c361080a2be21b0c22d112d0cae19586f11a9d0d2e141805086931e4c27d432b8de22df2186c30d06923302186c34b06c239a2184c4f300de2e5a170c4db09190af62f38be684d310042c742658772099210ac407080a20520dac6cb15bd03fe07f87cc83470b7436f917b1f45059e18f81b5061104d624f863481d305a45b38016819727048a3863480fb08a44844079819620a2019c07d141600cc50c84f102a60af4114807d129d00ce22f807913f20cac22f8033144a01e44fc81db0d9623a450c85e705fe43bc15189eb0c7e1d8a03cc07904fe23a203cc07d141601e43d840338066287c2fe88e90212074435c8495143101f650c807d0d7223a40e880331772287a03ec033143e23a42458109144a09a436583ad08be03a4513813513d60b3c03e84d509ee286451081390d0a3fcc3cd87970f121e34186407d8c96117c4748033143e19ec2f58a1900fa03f47cc84230a32288209aca25075a117c09b82e104d200cc50f88e903a204241578229044221144eb8a19013213a481c8fb2826707442878e5508d103a651283ad08be09a40198a1f11d2122c3f184ef0f321c2c23489eb0066287c474848b0fc61e6438587970e5a1e6c38184ef0d96074408487ef0fda03b428582c902ce4274095816b144203a413a81a3026a007c32a89df0d2a08a4110859316f621144eb82150bae04cc2b48732875b09a436583ad21de27aa1d6c26911d20f9451383d30c7e0eb413a89df1c3a28642eb876287cb104413443d384d20a8c7b643ad8066287c474810917962862134c9f911d209a413f87b084d30eb415183d30fee288413486c300ca360a1d6c9f90d8223a40e889230e9e1e741d68a210d1a28621d6c9f90066287c474848b1fd613541e986c102120eb4134c269144d0eb608a904b075a0d8c0718fa287a7117c15e84e914310af64fc8033143e23a424585c31fd509be22490fa806700cc474426989ce2862019c2bd144a0a0c1348033129e0d8c1968a190fb20f4c137837087a7139c26b8a2720962882137c3110fb21ec44fc826f06571044513426f857a28940e8826900660d8c1968a190f8e1e6c3c1905d178a177c22a89de84d31fac019c033045227e210bd04717aa0cb452a89c880f3139450c4033857a289482e80b30a261d2c381873b0f9611dc1a2807913be184c14287b109aa1d1c396874f0eea1f6422d822313ae1c7c5088169042e165c04f80891f460cac1f2826f06f200cc1e94079850a041c03c86bb0d5e09a456c855a88ef11dc3ec42bd8fb20af42a8847788ee280a3fbc4d714311fae50184071089154615e874088ef11dc8238550857b28642dd86c30d96289c4fc82bd2151071613e81c48fb31a8c13a8fbd13bd1ec60618a19092623a22e1c5c313f1166617d822e84b309642cc479592ae256c2c088e68d3f1a7c50c869f143a15fc504477784421afa311cd5f192a35e46a18d290216188a3b6c81510321ffc40281a5100104b609b812c8ebb08ac2048e488c0b181470d47078e0e2ccc25e44a7870e2f52099c79502660852186c4a70d120c32393c5f312c913360aa837088431db464784211a0112262448eeb1fea1faa0a5c14b09991bee00283008dc309541258e29140234ca36ec24b1985188631087fb00a119de1ac83b71b4118ce1258c828c1737fc73f8cc70d4e3a022e1c2bb0572117a285c2c91f4d0c36242830c822f045c6ab443580461c9a1d9c699086909661908258865f148419741b58c1606d202ec00f00b9018603083b281ab08b406a40f9835203e21bac1bb06e911b613a819e866b003419a444f9342070a21ac69108d90cbe295832e81b3036444343758356264a183c6e111210bc61788deb1b9a10d46ef42f19e9e113c85e42c38e421a6c818419f85e224ec2e1893f0df624640cf810f21720b0c7f584050f0211fc4938375065a2bb20cfc5c3127e))) (q (q (ReplayFast.packedGroup 6 0x33641db853d0072384401d82650f8a352c090859c807300e426c82f680730bdc0248039170d01260aa82f680730d1417b80391a96336405983cb079e3b3476c8e7f1376384403d80490dd21d842588ecb06d6143476940399cfe336400f80b3062a01ec18b8e3d1c22088c76d81e10076012461e86e90dda3b347b486f5060a159c1c18055070a01d401c86d107c20f8c09c815701d609cc35f4317862a01ec73f8cd90166384402486ed0dea1d4c76d431587620bde66c8edb1d860d6c29e83b701662a8470842e1818627f2062c1b1222a044201cc039018a1b42161c3172289047608e809da0de0272047c5f3011d09ce1728716849f288c127425f957e29f413c894a842b0854216425b8cc6404a113c5f3044d085e789910083f73ef42138f1281a700c47c280d3132907b62ef8fc482db124c0b641d380620c520e8c97b0f2232120e6c49315d507262208764838f0b342e940fb81f63d644c284a480f308a403c41af96f62b7c2e641a380621de20d0c057118506462e285c082db139c2f38b8f0a65059e07984c682970e040a580fd06fa1a445119105045208ac31a803121c628dc3898aae8297408c190831a80ef086c03b4145828a231c13988c4828b09fc13a897e825f166c141833e82570ca404b412980660fe44fa8a1311c5047e6588508823b19c42f9411380be3912088c61b0ac504164ac89830cfd02d66588a3880f302dc0258617020a147c414807911662bc405a81131156044408c800b080a1f94445411389de0bbc48e810909161f8c3cd87990e061e2438587bf108204ac0b586010ed2160400f86890d1617942db865d08c901e603c82cf020a20a407e8af100f60b1442040798eee0414025821110de20a436580fd15e20abc03d8841080207c406481110c1207ec87685eb0cea001c51c8d9303da2d2c03c81b306ea414a088c2ef123a218c13a83ac820b02dc02586cb1082088487784110d7e21bc45981a508021354456800b080a032437c838711163f1c4048724816f102402540b5859220a2025c081137e012c457803300de02d456182bf0d82044c0e940b5823a2cbc0888081137e012c457803300de071c094895104421afc17280990806101c0648add1d8e04145918109011203f416280b700f6047c16780b4825325440408b84823b02044df804b115e00cc0378657059613bc203811d15ba2b0c08287e30f321c2c3ae816a82232cb4040811082271d2c3a787030e1a0d844a8411192a203f47248216820b2a047638b568103012c4578105165e04bc561800b0806101c0648add12a205140408b230226030c26a81288103012c457840715ba100c0648081001604bc5618105165e04242458111028a400c07180c309aa136c5d681a3164d05162118ac28223012c45786ff0e061e143cd811105c22c9a097c04b115e100c0648081020a00cc4a881131eda2cbc359804b115e0754596812f09aa13e42878b270f3218f43df8924825f2cb44a88b2f0be60a0c2c541058822012c457840715ba04544a8800b158608bc80c81130e961e2402588af1fce42945918327025e41045968a7f00ca259a040c04b0016020459782d305a23fea040c95101020a8c0258ac3022622bc2038add08060324005803305ee07243a584d509b61e24593836d070e1c9459182c3021242aa040c2a3009622bc2038add0806032400582cd006625440828777153a18fc0ed804b115e07541e18131027a2c9c27c836d070e052c04081908253136c1b68b26823b2cbc27786b3009622bc0ea89512162418c0b6827f0e96068405d8703025102de4a8804b115e075409586ff0e021c0c385800b0f361d2c3c2804b115e07540888b2705c22cbc08e89bf0aae137409c868702ca02dc372411d822a40645618b9903b60b4c34d8b3f07e2022c09f81ae82231e6c02588af03aa1f5c1c386bf05ca026438881310dfa2cbc3f1848d137e1354161836d0e4a42ac591410592a20414083810914fe2c8c7c4862f065a1f942d4809f89f20db2040c081013e13540c686ef1eda2cb204fc21121d62a7402588af013e2c9c37c8387122a193418e83d0813f18fc0f881cd09b604f46c98e33023a0f0a040c0c90096100c457404b84520e3404f8951158609fc01982b90dee05143a58b2f0e76012c36180651466259c54e8a7f03a22fe4591404b9586254413f8033071a027c04080c9165a2a045eb80c314fe13d426a9081122e0214025811107e905161c680810192254416084eb02261eb205ac1371539027e56e808107fe0322044c0fd1c92158a040c229158602d40198081013e022406a8fd72096406454e8c7d161d022604f81d9011202040a284f9032a00cc4a88ac3039e2cbc257816705ad068e1c382c282cf1d2c39b81d90112051427c819505462cc407180b5042225442e7823104fe096a04fc0810066254456181cf137e027c59784af0e9e1e740d187e2813f2b0c01989bf057e020405a89510c9213dc1c78fdb0e8e1cb412f8b0f1c620fdc54e8add013e059a12fc4f720520b542dc41a392a22d5c24c809f15b902060198ac312a22c9c04089bf057e3f6c3a7870d06a5020612f808903b22c9c0198ac3016a02047d081a3161e1d0c54e425f80662b0c4a884d509fa2cbc16081c982263faa0d1c08918760f5c015839d0cb215e486b90590345) (ReplayFast.packedGroup 6 0x2d3c1898c8681a71644060c03919b60e046698507017f055c65540bd8842065a051c30d1cca39841aa8cbc8143020c0ef869c812f32441048d04811b23c40f8890e808f011c497808d0112025c365804b082243bc05e8ae6811b011c025892f0926014404b8aab039a12b427389a305be2b9a023c04b125e124c05189a3008e028455540478146268c497804715ce023454c8137009613a42218469055e1a0c38482210e7e280c1458a3a811b268c49782cf011a16e2023c92f0096028c29987990e16268c497804b0592011c11487b5111d028e49780970096045457380a30d9643bc05eca03057a2a62051c92f04fe2aaa050d0090065025e572892f050624bc4f786b4811b0b14019405799ee0b441cb867e809f103425c404789e62e5a022cccf0b6a3332011c22d0251000e023808d045a000c8c4802d017a02fc28b822904463eec08085250fea008c02282d51752051c0568117012d0116082807f1ead008e111800302023eec1c08517017a00b48c48047011a008c08a818d0d9a21da011c0bf0a4a1fd4290822900d6195c15182d51752125c32581310366051c1cf8045009e1b0c3668b7b09aa3bb4011404f80fa21da011c22d0c2a0cec30b8635068a11fc011814514be1af47e540238f4e158c08581a31c5e028a001c0a103ba07640d68047011a08b4151838105aa0a1c1118003004601f452f86c300ae10042dd844b03a604d41ed83d50cea30f4027843d043a0a4c3798c9e814716d428885350a390286060822901463e84023808d05460e0400180d500fa0b54361864b014206e41bb83711bce066406941b992621baa050c5210a862b7c06984c906e20892023c229011a011c8c48967017a00b42bd822d17660b540dc8461010e3d5402f80a10b1e10042a440a1942a1b62023cc47008e07f40464047811a08b4151838112ce3ef4001858f080a011a046c1e5205e311c0e88229045a2ad41c082dd05ae06b405180a1014a080c00881e704aa242411f808d0dbe3d242fb8ba4811b023412d844a847f056c11f4255988e3ef413890f90c220a54264837106bd08fe48482410c6a2dec295852d0602404c1b885ac84070294050838103d24334291823920260e641d3844a83cb08a401680bd03ca02f4016918903a208a416e82230af604044848ba50dbd07461c0822905460744001cf45000607ce7488d37199238043538e8e83a308a401680bd03a207960f482dd156a14942bd877e83a308a4059851703ca07447488eb51c162f4466741e5a3122c640d841d18a2e158c1169189009616d40d1ce5704a23ada085cf4502de3a4204bcaa7045a251c4cf837e804708b41148023005200cc1118311188e27ec87c810b098a0dc40d080a5065e025c200844a812f420411683d507b6025c1c4853f1ec23e3c1da41a1845a27d413f88e28217311c1148023005227ec87c83450341008e1148311188e008c08590f50a863f4421d801102b60924265415b8e7a43e47a5410b8452008c18888790216068c12b843a82170d14623822d04d6031a069c5530c61008e1888c4701a6008c87c80478c1e0d7a011c2250622034c1bb8047094a311c18883770216008c09ac35d123a09d452e410b814a18ac05a8ab4808f088c188837708fe0a8c817822d008e042c01185431fa218ac316872f001e1d9429380d51751042e11685f914f6449c1ed40d3845a3ef4112837706e20cb424f804680470c443d3810b202a034c0118fbd026a2e0c13d4135826a2dec31a8a6308ce40d2085c31107b623b40cf870f02160c142ba410b86220eec2b78d851f2e3282069c3110f4e088c1518c47045a135480a84470046109c135804f074e0f540cf8a5916f644341c8404f884e13048178c3d221212fc57782a10a5a0064297839d208e0b52011c311087a360464f829702163a7a001c31122423d440b781d10eae3d7c0018ccd05da32a2001c3111ea244840b781d10eae3d7c11680b300462834550804f0006382468f81f30b6a18a428a8511176a126c1ee8b6b14f500a6188822301a60d1411f815b0a7200a47a8816f041216d464284351a3d05be0598ccf1542382a0adc311016628ac0b78d051c4a35dc55082030fe2393487a8c3d15fe37c40ad856482df02cc29e82091a4a2a84648402981a60d1411f816f005232041048cac8053088c0698345047e05bc01490f5060a079412a86dd1a11095629c8311076e0824319862280530c4457f82550412055c0148c7e84ab3294649820302b632e461e856482df02cc011816f040201d430b826300f905be29c8311016605bc027812105ee43d412a826485ef361c1048d0a84cb389c1048622847f0c4405982f714d20c5429c823f1f2e013c0ca81210c3e1c7487a8e14847f336c6558c87004f009c0ab41958a723e5c3c88e13191a1d5a069c311188e08b4069890105ee14e40ca835f21f229a458f85b5152a336a0caccc71a6a09946ff40d3862e1ebc069865106220d6c1ac86a91a09034e8178c4703b21dbc0ca811501a608fa18bc223062240bc6238c3d074e0f5418b810f03b21dbc0ca80d3089d0c5e1ea822d057e2a9218ac60b1a690c160188c4722f609aa139c2bf00e63fc20f0c4870b6a314a0abc5b50ced03ae8c48b7a80eb1fa489e40558e9a208a01cc38100710126041837280733b6c7618e7f1202)) (q (ReplayFast.packedGroup 6 0xc02a40498006012210ac0030429093e001824e8013000c004430780060c1a1d8c003140d044e0018112875f000c3894041800601021d6c00307590e9e001843e874b000c3b64391800620fa1c7c0030b31033e00180ce871b000c5c5402f800600ba1c4c0030da90e16001856a8707000c3a0401580060052021c003008506de00181b686ff000c38243758006168a1b9c003075d0da6001883481c3000c0704365800619821b1c003104d0d86001894e86bb000c88b435b8006250a1aac00306c90d4e001880c867f000c3cf433b80060da219ac0030a3d0cce0018b8c865f000c4674329800622a2193c00313cd0c6e001889a862f000c452416180060582005c00300150c4e0018d6a861b000c722430580062f6217cc00316bd016e001805a85ef000c57842ed800622b2171c0030f450b7e001836285af000c89442d180063fea164c00311050af60018b148533000c2df429580061862149c003114d024600180908127000c04940b1800602c2117c003045d077e00181de8517000c407427b80062052139c003109509be001884084d3000c424426580061ffa131c003108d097e001887084b7000c41b4255800621ca11fc00310d908d60018804845b000c42a422980062072112c0031065088e001885a843b000c426420580062182101c00311450806001881883fb000c44541f7800621d20f9c00311250796001883a83bb000c44641d9800622220e9c003109d07460018864839f000c44f41a3800620a20d0c00310c5066600188b0832f000c43d4195800622d20c9c003110105be001885e82d3000c433413f80062162095c003108504a60018810823f000c40141178006205a085c00310b90416001882081d7000c41740e98006207a06bc0030ff903560018822818f000c45e40b3800621a2052c003117d02560018856810f000c4034085800621f203fc003106101f600188b680eb000c4424029800622e2011c00310250066001887e802f0de425b400380ea008c00183ff008d000e011839f045208b400c8003005a005c01487bd012a017c567869b0efa01d44db83810c0901d620080228053021c00b832d0662029400c8029004608b40ec909b1baa01f403a8401164101d600b8087065a00a4094401780520064011839f045208b45828595002e01fc03a812880ff01fc0424017845a008c1cf822900522c1435c87811592073c2ca8169003200b40018095002e03a402f8273074a39da043c023073e1332042c33505f101d6011839f045a126c3c0402980ea076400c807f010a008c1cf84cd045a000c0aa8377093e00a4199812b05d6021c198909b027e1e1c06b8193053223bc12c408787323e1c29486fa8053008c1cf8155045228540cc8029003101d600c8023073e08a4116912517e2000c016801b00be055430280e9005303ac88640198006088c011822d003201d43d48c3d010d0066014800f00321b6c0ec8023073e031c0598f5d022d02ce014800f00321b6c0ec80c700460e7c1d38f9b11d900a600180b3018e008c1cf822915fe066401485451ea1031e011839f02d208a4116801701d201cc0cc8d348167000c1118023073e029484090750166031c0aa88ec818f02941978023073e140414c80c70b3e0b8a063ca290a0902ce11180a520ea008c1168075010f1ebc0224075804608a40cb4045880200ca014c023073e406c7a8402380060114014802301aa08a4116844b14be435c82384f907f213540d081f7026a097c0eb82c10b0217c48268944808b008c1148029045a011486b904709f2135403a89fb0b1e23041fc8fed08f625aa03ac08721f1011601181d9045200a42a481990c120294840871b046a426a011c075008a008c11480290166152481088990c1a184c82b860e8167259c2f6860904e23eec6234075808a008c114802900ea05bc05286090d8618c485185ed2092047a022c229005201140118229005208b40a289090896297c1da86c30bd60fe409a85ed0b7613a405981a103ee0afc1ef8fea816702941374045845a031a011c10b0c2e008c1ee8045017e00e41b380b30b6a185c082410b821601f4014416f845a163c202835e821701141148029045a00e4085858f0b6a05bc30f85f31db905be11682290b1e00e42da810587020412085c04502dd02ce059840b0a21008e02280290216098c0b7802280eb08b47b94023817e00e41b38229045a02cc011858f138e16d40ca8d4d003e01d47094195817e08a461c806b096601ec0908ff112d505be3048617017e00e41b3802920423c4c0ca8155033e3e147dc410b845200a40d08145026a03f43e9404584523b3a014c381005208b400180450066042c111816f1cea08140808e2c82df042c0228029045a00cc0d18223040a05bc0808cae82df24a40808df6808b01140b7810b9d224484085416f8b6a07447474029845a08a47a2800303e64484014816f006601142da81d1925238220e6c6bd09d240345cb41b9859a3d0487741a3800602fc8598dff00723cfc21a4199845a1e0413f8ac8832f08b4134413181861ada094c4a500a1045e31a8b7b06d640d2082c003016600e405f8e1304023b12069c583019103062c08046817f0e04669803919b602fc28380c121ea27c2023c341008d030606080390b6a336a060c0c1007232ac2a680d319a6) (ReplayFast.packedGroup 6 0x57e1de815e830f185c2f9408b86a609fc1b1402f855e0da2009c411005e0a94009402f89420e7418b84a120b22ef427e84c3082627b40c3802f011608bc1b88fbb13c20ddc10f8521225e2cda009c4c309420e741198543002508ce02f802f05ae162411944c389420e741c08c6f062d128625080571fa90e7671d822e8207001c252401387020f4402f8007098614b42e4839d0f76040c83d82d51e72004a261c0070be90f761978c5107090e661ee82cb07311306075858100fd120620a806f090112e602584858b0206da240c8d90b02111a20ac2010b0209ea060c0c103e5034e069804a87ef084411741f383e60f2620480468733101c1cc40f781e609fc24280f6873710241124399880a02921c9c40909610a9633a8671072613dc152800720de150c12381e907ce234a1cac48101110abe2048032854b0e4c1e4835109fa0f3433a8371008e001c2a185f50b9612a4323875f054a34b467989e5055e117a1c9c395000e41bc338867507260e640aa82470aaa0d521c9c393062d0e56003906f0a8619d420a839b0f720e5433880070a0217d42e28a230b4e1ac4117434186820fda009c341002502061a0808082170d0408540b7868202da129c34104a501161a0804480ab0d0402a40498682012210ac341042912de1a086ce860f0d0418343b186820ec21d7c341075d012e1a0804a81130d0404444b586821e52259c3410d3d0e961a083a480670d0401940cf8682033a258c3410b1d12be1a08e4888f30d0423c438986820e22256c3410a4d0e0e1a08382802b0d0400a43a186820e820dbc341036d0dd61a0837486c70d041b1436186820d821aec34106b90f761a083dc86ab0d041aa435386820d4a253c3410b0d0c9e1a0832686370d0418d431786820c5a0b0c34102c1002e1a0800a892f0d0452f42df86820b7a168c34105a112561a08a80869f0d041a7448986822d5a243c341150d120e1a08a8289030d04588429986820a6214ac34105290a4e1a08292845f0d04117427b868209ea12fc34104bd11ee1a0898888ef0d044894469868223da230c341162d116e1a08aba88ab0d0453c445386822582228c341149906561a0819483270d040c940eb868203aa227c341132d112e1a0895688930d04483444786822352222c34114a1031e1a080c681670d0405940a58682029204ac3410129110e1a08a7088830d0451a443f868225f221ec34112b910d61a08a2e885b0d045424429868224821e0c34113890efe1a089ca876f0d044b143b586822b321c7c34116690d6e1a08b1c86470d0454442f186822a8a15dc34114a500a61a0802885533d5413542a5806a150c7df85f4849b01d44fe806f1335091e2e2809d006a1702115ce4f040e3cc20e1c5e3049a25920aec78f20620f1a0abc2dd1d9e02fa0a8cfbd074d02f6604821e80c7018c0204027804e0e046644027999e0c446548ccd1992009c021908702ad009e6548ccd190a009c66440018a6a007c18a820900021a9c1df8e0307920552000c31501761a9c2da80011c0d02d61a0835a8163001c3618ae28137001c31a4085800e1b32032c409001100d61da80078bda001c0f4401386a6058404d8362800f02141158011006a00c401680070c0e18ac88a84450a9e0f041ed819e800f1b0c31b802d006a02141ed80bd016a28e4337800f0d9202142f58c23000e2c6c24f8294800f0194042802d017a00d405a800f1472308c06e810f001a17ac2f68fcd0162001c01880110d921b0c8aa822f071e09b42ae82cf02a2070c2378c11137a004a05ec6c3010a17b42f5800f002200d4018802d02ba18ac27085470456019430b867d0c9210a41788247017a25cc06e84b5021e344c5f54247810a00d401683da82bb021411580650d8619f47518445078205741ed810e810b17ac2f682a5010a19d4115806501fa01ec84980fd00f6102417b4085810a17ac2f682471fee11740328160810b17ac2f682471fee117416282de8033021400c42478cda08ac03286c3055223bc30380fd048e01442b180f5076d091e33686c300ca03f42f682a90c0e23bc34a822b0bd6091c191425385ee1024849424784a6091c16282bb076f120424988d08647019407e86c30cda0aa430388ef0d2a17ac2f68253048e239415dc3231b3908ae11586c3057601e434a8065026a0eb4204876700950aee2f685eb08ba3fdc00542a59fee1d9a115c2a500f308ac03c42a58c9619bc03280fd05760a9403d82f7081241ac02542bb81fa0eda152c2a50576261a211c6b9091105b6079816c878f0f1c57b41818302024a050c0a1183d0ffe29183fe88430b4c36387d48207040c2f943bf877e1cd2205cc0d13b90ffe29687c2871b221c1c6897687bb10141ee43f780662624037825e87eb049c1258d9887e3102412a43e3839608da042c40f0109077e0d88fe3015505f617d817d03bd0f8620481d287bf12e400c43dd880e03aa1ecc40909ba0772085c3d903ed0026004827f04ea042a1cbc39719ed020631a849f0d962dec2b180811ede119c261829481030204202840903f900f62e38ba48027185c6e98dcb194237ac6f6803d0a9614e42af84b50f560e7c1d583c50ec215c468c910300250f3e2e38c2c87970b9404c87148787256419743bb8b0229d21dbc51b11d601ea050c06520dd000e00180a080ab)))) (q (q (ReplayFast.packedGroup 6 0x854058843d01ae122424687990e16094c0b540d7870e0cb481e83eb0836410c22e40b18066012c03983b7009e111c00b821501621acc165806f09c61d6c85a84b51d8e1252058c017006601cc1db804f088e0d4c0378023033e08bc21487d717da10f2027c08700e60edc019804f045e10a41608feb06a6085424484950b4e1742027c073076e013c36580b10c7e43bc23b40b1809601cc1db85e700660b1c00b81d5010e3eac244848f1d8e011a043c073076e139c025407386a60854039844709860dd2039c023033e00cc02780350546001c10a80df087a005c0a9806f082e0cf42148709059e1cfc07e8089095e11dc8468126809f012c04f84528047100c00bc0170162008c280807280470a2c08c80e3010e03d40588023002e035c13d8353042a0454100803505463f6c7f5874f08fe0cfc3a283ed009e11d208ac6570e0e2fb428187b281c7038c13240f58162008c00b84dd01ad038e00b80d7039602c401184dd04f61af409c828b01c6155c3cc870b2181038e10a827b067e1244763811680e7099400b80d704f6067c04980730b0613b46b940b181c608043248265002e035c13d828b05ee03f407a81170162067c04989cc81c7099400b80d7058a072c13d858108020d4c10a819f070e0a2c17b80fd0bce0f4c11b83ed067d038617b877081bf13dc1a9908b0291005e06f82210232037c3658215002e0db410090ef01c60e9206fc215002e0db41328201058e037c0434017823209ec35e8023002e080408a8007006a1b0c51982a305a608d404389670e460fcc08f4017802e195c070401780460a2c1a984db0c7a046410a827b0d7a179c26f87df0e8a005c094833f081e13440cd8fb08233045c04f828a81c7139c14540df845e037c14540e1882a099206fc27b09ce3fac1a982151fce0cfa04fc5e30c2e046404f80df01c21034213813d01c6052c204844a8297178c04f80df01c2103430b8119084e04f407181d50bfa108c201861d0812135c0cf8311076d038e0718128827b092408a872681c717f413d84910c4e1f3c200879d0f16067c7e984630622067430e820081c3037c24886b9027a03840ea81c70812143c37184d70879038604f85e3025203843e8808681c3027c094827b027a037c30b84a50232038c24886b90bc6038477587cf0f163f4c01184110be6080479481630afe13e40cf40e181c6185c08a80e0827b037c30b809f094a12442f1879b0f2e1f2c09e8409025217f418781150be608047948c69046504f606f8617013e129408c80e30bc6112c1878115096203862f983811ed5027e07a839d013e03841a98215065a004c81e40e1813e037c0708057061633da070c09f01be04542068119092204f40a5840901c20dfc25580c3062213940cf414b822a124413d84290806030c0cf84d7062104f621080e103aa102421e847709ae2ec483387c681c3185c11a8023027a135c32184bb0f1a1e5c15287c681bf03d41ce409f81ea037c270835301be085419680e1013e100c0cf40e18bc6124406f81c70f361f2c26c8a9b02c9037e07086170be60464071820102961e643df80df06a6085407a80d7013e067c335826481bf09ec06f8023038607b20a5c20109ce03d406b827b01c2103430b85f30232038c24890f303360d4c10a8401033e027c06f802303863ec481681ec81c3185c08c80e301ea12442f1814b02ca09dc17387cf0f3a071c13d820101ae097453b823501c20d4c10a84010a8226b4196819f079a40f20e3c1d5081243241db4165823e1024224414ba17e3ddc254832d06a5046624885e302ca13c40a580e10f8e1e6c3d087830f961d4422b84d9081a071c08c820121ba021a08cc6170462437447d84290c2604647bb84a907fa31dc48d4231876e13cc48541c78296059430b81c709d6185c0b2814b038e13c407087c70f421d4486e84090851071e1008087059241dc094414b8bc6185c0b285f30922052c13d8201038e1294794858104c9071e0b2814b0402178c30b85f3024e288c07e849109ea047c15e825d0bfe0b9c53b82350f9206741668143038e1ce4133823106a6085414e8fe70aed13d608c861306a608543178c770ac22b5a0a5c4f10922178c0ea87c70f361e0c3e5845709b21034204844906a60854635816508120edc2f186170be6049c252814b202a2b6a0a5c61702ca17cc252814a80833ddc3098119217e12a444e8c77008113ce7bb8613023212a463b85ee89e30594273820109d710241db416581ea059426b84e5033e0c441ce44e18812111a1cec4470812035a188c353209613820b2c5e30c2e0594152c21503aa038419a827b073a10040cf4165842a0d4c24886b90c2e11641888b4681eb124435c85e30c2e054c07a81cb09d219a407e812708b21e6c3cc85f306221e0c3858457179e10341a9821502ca26d46f2416582a60a940b2819f0a02100c200903704bd05960e584f707aa01ac0b2813909c3008c204843c89b309dc17344cd806a0b4c22f404f86f2013a1b6c013172905261c386fd1ffa13dc8aa814906da4452264c0071ff9131e2048496898b43e47898c652001130e00983ee882703c478943ed8fca06ec8124017893e1f9423a832d0376103400b83ec873b0b4c5cc84fd177a1914009905707a108ce2da85af0c4901368a2803b0099087e06283a90191) (q (ReplayFast.packedGroup 6 0x10c037844e808701541a282111a9a34842c28680805b0ed400ec27f009d00160218fcd005a001402a8345042207a40ab82dd1f1a413c00e803900f6008409082490b9601346fd4043805a001410d800300aa0d14108854303ce0b74010832b0ee61b82016c0050b421694659839305910016002821b0b4e1a8400187af005a25a433a8b9d0526178c005402d8436000c16e87ae800b0e042d3800307b60c5a001c02d000a024c186805507020dc41ee8bf50442000a002c04307de088402a805900ca017c0c18177000a0174048808280cb010c02e8059005a0192048c49f02a101961c0805506e20f4416b82e30666025c053843706023ef41744021864200e405f807b0042048412b804d1c29010e05483cd07020154016837102260174021809107ce0cc471d838b1faa150411c8065092d0246089805500260d4c193800b044217c41b1405d80ba02441e680a88123016402e83ef09aa11fc11080c306c5020e1a185211f75017e1c0837080bb01641c0805d0d421a4c2d3808315ae42bc021811101920f4402f817b0225020e8c4863080bb0e0402a80430ac6009c010802d00ba0e1404883d1002646240d8804b090a020a04bc2d705c60ccc6288aa881070154013834504223a447058eb50a721b9c18c4059886601561c0808106ae015202bc49d00a101561108047081207dc02383f903b238ec0578055057e0b0415380d503e608fc25081f507450156023805703ee00dc30b835f20320fe40ec8e3b03de1d243df8729041a0d543eb805503ba429c0f940578182042c041820906aa015601b861706be0bcc3a7879d012e015402b82d10529015603580370c2e0d7c179874f0f3a025c1eb8c390146011c02c83d900a9028e023803708121f1c0fe4097806e135427e8c390f8e0e42041c355052a042c0608e3b07de1f5c25083c903ba105c06a40819ef200de5c380370106028c0218097231203fc31a822f005a2dec1c2818d017a01741758ac1094602042038312817b0f947a3882c814700dc1ab80e7010602f40518097006e0b4414680f881cf0a6401b40bd810608bc01b8e3b0531028e0418097045e03fc01b904f21ea14845bd80a3017a1e92051d04f0a4643d461a90111e26405404282dd0b7a17542378347048a092c0514083812e03fc01b86cb05f6020c5c390f500622e940da8351037e1aaa041cb870106025c07f86cb006e46242a18fd10022045c073919d1e96056c3d28291121a24ac50d4117806e03e621d84cb04923d12041c0ff012e1b2c3188603036a2e9431a82fb006e088404183b3055606fc23980f9140a0f0c7a28115024e31541258d0d040e362a08ac2570ad9020e0418346812f2e1c01b80ff012e3db401a83991201025e01b8115170e240408b8a93012e082434b411792020d9c08b820906b2322208bc35919d1045607f8115231218d208ac4a3006e0e047a280ff167611e205ece3b017903fe01b840501fd040602d89ac81ff101c06340cb9c16036c75a4037860e00dc00380ca81b708bc108854d02b100de14a81f30182011c06d822f015e169c1aa810b0812298416081d7006e077206dc0ff134a036c1aa839f0182040207fc0db06aa0e7c0608101044207cc02383e1034a045402d80fe822b0d545c38f6082033db45c384a90ebe1b1477e8e2119fe3e5c79240db81b60d5207fc409047d036e06d80c1044207cc1c083070bc203fc26a89a507b64624024862081ff0bf415181f30182011c8b187df0fba1d14395820f00d60f541bc83870812011c0e981dd034a12f411f90ef01a903d67118f2b1d623c0c7cb8d0081b70d5406d82db0702016c7b040db85fa08840f98047059a0e0406d80490792074c11f81a509aa0f6c1aa40db8c6a2d2c0c840d7845635e2054c05f005a024202cc355070e0a52011c023033d0126016918900b22dec0548049012102a6043918900b22dec5d282fd036a08840c681db0702010c03c882d141e1be41c640838c723042031c96f06e20fa40314059894a021c016918900b6063417e808f00b210440418467075e0e04021805b03620d1c1b882268107021c016918900b6010c1c081db031a07a417e808f00b2035c0418f5712b2148c0ba88fd0152001423e8699099e0c9206bc18d0702010c1b280910302017c235882d01920eac1d482570279016620881db0702010c7c482a904da425c041805900be1a643509031085620b410f84b301922d8c1d581210bd1023e4af912e810f076c021805b06fa1a44347802d03d24624110852504b204044ba80db00b2411202dc0f5059a0cbc02d802d028d016e07a82cd00b60cec18291890d9638745d28b7b047a0a8202dc0f500b60b3419d86d280e7035c252405b81ea00b40f48525059a0c3402c805b05f6044c0478381010e0b3c03987e7206e129428187f31f7a20b41ca87f5036e1604737408f8866021c07a82cd059e12a436282fb06760bbc016830d03d20e0434e8525022a24747b580ff011e11c41a6411580e604941ab80c081eb03d40a190ef04421a3c080829e81eb0cec182802d21b6016c14f86990d1e193c17f81ab04e20902043c0870be5038e00b80df8812013a058c409077d021e36382cf0c9619e41cb82cf1fc206a41828fd880e717cc1a4404f80e60edc019804f088e0b2c00b806f010e012c011819f06a6) (ReplayFast.packedGroup 6 0x41e483480771879004600d800d007e1b1c00a804f009601e4042803b070203f403c86c700d6109c0088a0f00ca132425f8b430db101ae584801112ce44bc032403b8d7a11fc19a84d50a1e1e6439480fd006a0a8c035838101260cec2648425193e3604204803b05ee083c50685b51b99013e01f801b0205005600d84a5009e01b401f86c70036003403c8035000e0bec07980fd0112049c125822116f60e3400a828907020fd2036c03f0d8e006c0068fc1009600d400382fb16f643b407e80890eb226340328acf061900fe00d800d08fe129403c8335044200fc03884e900da0aec052838f009e0bc4172809900de0424159812c80db01b415983f080e302c403f406d8d7a13a47f9840901c61e6412a80ef174500fe110833516ea139c3cc8729007e28b40368071059633c40714071881203a2036c34108f60b2c107403f866a2dd43cc87290e161e5c396879b0f121e8427386cb0b0216142be804f00e601c42eb85dd0cbe18c470e85fb090601d4260847b078210fc1e581f108ca043404c82130276082c036803e80eb2e5c07782b7068101ce2c0863f0cb611ec184825e80e313447d5858105960ad423d4069859e00d2031c50300c62a3a033d0cb00c730f4834404b894a006e006804b02c2018c075801b0806043a031c00d00960584200810f00370cb432083ff015a0cdc1b8831d063e14c40c4841f0035012e071849f001a11fc7de804b00c60e5435e8ff30f361e64381870b0f82019a025c47f093e072c0068fbd009603bc27487c70f361e64381870b038a019c059806f08060fec6a3844308aa04e4039842c80cf10247de840102de019c1fc820480cf13a47de81cb093e01cc0b481392181012e7de804b0812068413e83ac80c7012c204819880bb00344af83a68017002c00b404980b2033a011c049001a018c011805908fe0554005805d10a223b418b800d045e015406480590742127c23f8e3b07de01a40fd827f01e607fa02ec05d1ae601c407a4063801a016423f84d502aa012430b8023001601740318071016a3fac05a82a3098a0b042c680c280c708bc02a8345192635dc6938d5d0a72036a02ec023094e034c0618feb0be209e415184c50b1a160c1914049801a0064011400d84420204006804903b63db41be869100ba063c0188063049d01760d98141028609c40fc83af0f5d0036166800d00230884731400d84420034166804900b20e04008803700ba0a0c033804f0ab2255406b4067806e07cc06085e1011a394202ec037173a3d142ec4011801a0e043d3804900ba062c00880651c32009c5ce83030ac610641288d3080cb0454093824b1a1a362c1038d9e80c70e044da4011859a44bc7de80110949017600882cd011e017402481db04d606ec2ed80310d5501760248011001a01641c083af173a0ef41ed866480230d141c0800d059a0bf402481db00b2185c7638b7b0c6238745d280790c0644bc00881df00ba05c48278031035e44143c38523029a018c3db842f0f4e008c13a81bd078e1a9406e80f51bf235a202ec1eb01b220b2008d0150022008c07981670ac6049c13a824b14ea3e746864011873e13e44c58297193e36045848f97022a0fd2006c2fd0092016411090f507023f442a1800d002201742f98ec70826445408d84ad00f206441e785552292017c0c2806309fd017e1ed80c502ba037423680f50776110a02ec059030e00da02cc37500aa004c1f78317002613f41c083d08033002c2048018809b42941b583da80330064005822f00aa12947f383fb08b500a6009910e8033002c11784a508fe012c2f880191f7a121a00cd00900aa030c1fd84d71fce11840b0836d06b5002e117805508fe002c0c98019018e0a1406184a500b23f9c2f8900909ae0584052836d00510066360847f093e012c0ca80f30171002e117805508fe0064026800b0be20174252805f1fce0ca202fc22f00aa3fb426b83f91fce05841b6820280bb002c026822f00aa11fc24f805d000e09fc07980f712ce3fa408381d080bb08bc02a849f009a002c2f880f700f9002e0268019045e015423f8fed0572100402c81a300160dcc1f787d700260bb2026c197003204141178055009a16041638cf0809b01d400983ef06c5006635e822f00aa11fc02681971fe61e5c3c684e906c602d41f78fe70fae0de400c83de809b11fc804804c80b33f9c005404d82a60afc38c80090e920fe439481cf045e38ec0f7820a80130024026806f002d0136035822f00aa11fc02680eb020a05840d18feb0b4e0162026c009045e11fc03880b7021e231c2048feb02c21f5c1a74009809a01bc00483ac809b08bc002800900d6015423f804d01d604140b081a30186016620084d507623004087404d801202ec0134009845e001400e801f05aa002413a827f0c9601bc4bf8de3025d0026164800900ce259a021c219006205f4329401f8006084401c80bf0086007c1c08bbe803f02fc00180390086007c02a8345042214d41c080590ef6036c026889521ea3ee202cc381000600e405f8043003e007432b8055068a38341e2836e808701541a282111a9a348429a802d8b6a1a0200ec00304220e040ab82dd1f1a00e400e8d4d1a420b0c6a2401d803a0b747c6803902ae0e041088bbf0b02093413f8480803b0b747c6803902ae000c016801d0326))) (q (q (ReplayFast.packedGroup 6 0x3b1c09580790212059c5e5841306d1001615781e50fc2005a001c0010cae00641dc845f06fa04040438691200217cc12c8271225d0006000838106ee0042000c00b0002008c0018007231217cc002802906c1001e00589fb0702006412c824316120d72000c381001600641fb8023068a127c00180350026462431680f10b82104c123803d0012001c14d800080270084009835c8013002413f81788027069c12c40018ac6004c07980008027158c2188a8d0025000615880008027009c715896d002634d47dc81e301da039402980248003009c01c80131a6a000474040078436001a009c02700723a045468e7512da006a001c02f045e10cc0018013000900be1c0822f0866006400180330062127c01d835d005e0d8416f81e10fae283a018c43300060e045a382de80470e0c005c0030015007e1c0801f00060dda00fc407079100760288123004d001e117803f0046007c167801d0082001a00ec031004600fc02d82cd050e0a8c19a801d0d7e0d1435984e701e614cc24985e702da33c407e85630f361e647d5845904ea1cdc385863b00862e5c68b800308bd010e4bd875504c21cc4066401d803a185c01b87e113a100fe01f822f0086007432b8f6d008a13bc0248ec70d7e019c281804b0596038c00184931da1012e4e9875b13a9012600e8617006e27442038224808b10fc2048228808700fc117801f000e01a4020c409044500fe1178023804600c600b840908d1008e018801f0046001e30b82bb000e00cc01b80030c69008e00f86170062008c35e803f006e010404284cd13a2135424c81328083007c30b803713b100fe35e8023007e021404d84d508fe003c09984cc807f3b1c0188a4f091600fc486805104ea28c201fc00f13b100c60118031003a185c01b80030c6a175c5f386be80630e6c019801d0c2e00dc7638003121a114421a848b04ea0142011c2730812110200fc0230812111400f822e805703b4141802c803f007c00e802308120aea00fc0230056126c1418411003e03b4016c0510032158a011c13f003a088c35f80950922008c10e8281005a08a420280c303a6135c1b6822c805b124459e4023844a008c20e82cf072e08a416280e0804709cc1568b29082208a200ec01d027e08941178023012a160432b85e1058e00b41f18228805b00345ef40238936005a00ec01d0812008a015c09f0d7d008e234828300660b1c1bd86be803f102421f401d8812111200dc5350f89006600c90f50035006600a8019045e03f4001801d0f26004e00983ef05bd007600a8019045e03f48828a23000611fc00f802f06c20b7c1ae83ef0fae179c009844d05c1006e00a8019220a288c001801d003600bc00fc6090871006e00d8032803b000c01989fb0035006607e801918ca06e200cc0150006011451182210032129407e8411002a000c3c985f30066006c19c86ad1f121f6c8bd80410055006e75b85b51d71006607e9105144600547b690150032182451b800300560d8200cc0fd1eda405403c8015000600c41c090f521c600bc05540158952185c01b838280230e0c005c055045d00264ed88dc800b000c351800313f6001c4b3802e8007003c11782110006008c002800b003a009c008800901760be2008c3451a7e347c6a08d430a6e00b2005c0050046003c23f800b12ce1b3401a84d5054604c40048145092e04d40e680e28017003c005801901bd0016007801b000e12947de8023003e08bc002801500060e0408e89090021006e011800f05ba3e3400d40238086008c01f847f1aa5008e007822f0006008c02184f9002a00fc2b1802700b20d14024849f141e012c2a184b701e217dc01e85c504361b7c3d7404b8c2e0e043d38f6f0972032a024c381001e26d41b14043801e08bc0018049004500fe007822f0016016400a8211068a00fc010854301422f1c20584c6807f08bc0058059098e00ee7de8217094a461c078860916f6278200ac00f045e000c87a8031002a008c01d803f02e605fc0c5804318ca01745d2829d0d560184370832a807f00ec007822f00060054011804d011500ee01d800f045e000c00a8023007e01261c083da807f062c18a403b801e08bc0018015004600c401d817f007e010e05785a705ea26e201fc00f0092005201dc00f045e000c011800b00b2013415c82c70ae50056018800f21ea00ec00d803f045e00ec001801d1f0a006c16c9079002900fe0078035113203ec252832d071100ee7c28031045e0b7406882d5008616c200dc0090035007e117800505ba19cc04e401b845e000c00f8d34802b140c3f98d3d1d620824004401187b6057a007c01b094a004402d801b001a1b2c03c8069002a0bec01d80f1002201a400a800d0036016c365807905f600ec31580fd042e072436b85030b820e047e88191007a08ec007876b00bd00ee07e803f070218c45d28b7b0c06012c281814f186e00ea025c82d036225c44c580650432070201fc0fd084e0a3c148803b070220b201dc5050a06134c1c3832702ce0d4a00ac01100d2006c006801500760884031403b8022006c7cc801500f21b2c02d82ff174a2dec0d4829f053a262c1108c3d07ae31940aa882c802b004403486cb0036003431582ff035206ac0d690f9002a140c07890db053a1a6c110801100b630f41eb815511da1c8418d4015a196) (ReplayFast.packedGroup 2 0x1600182af070600040718ec7121a04ac1b4848b003a00b2001c001055e11fc0028263000609a4208845f0056038a001c2af000a098c071800305060a8c5cd826e800b000423f8033055e1af40028269006a02142668069054613540e5825b0a1e04dc3cc870b1f6601e2002c00100320abc32b800501c6)) (q (ReplayFast.packedGroup 1 0xc0038036801b001400b800100060034002847f006e00ac20280d48017003c21940098506015a002c01f00070abc001800504c6001e071849b0695) (ReplayFast.packedGroup 0 0x2000c0058003000e011c01b8005002a002400b4007801a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24647 : (runProg 6 (evenMask 217) (s24647,get4 s24647 0) p24647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h48 h68 h76 h82 h84 h86 h88 h90 h104 h106 h112 h116 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s24647 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4736 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1075 u81 81),(R (R Z5375 u86 86) u106 106),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z6454 u92 92),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u63 Z3037 63),(R (R Z7333 u83 83) u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z277,Z4856,Z277,Z277⟩,⟨(R u26 Z1407 26),(R Z5636 u106 106),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u48 Z2243 48),(R (R Z6715 u68 68) u83 83),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3229 u118 118),(R (R Z7641 u92 92) u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4983 u76 76),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5808,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R Z6879 u68 68) u118 118),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3433,(R Z7763 u116 116),Z3433,Z3433⟩⟩,⟨⟨Z711,Z5118,Z711,Z711⟩,⟨Z1893,Z6068,Z1893,Z1893⟩,⟨Z2768,(R Z7058 u83 83),Z2768,Z2768⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4757,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5409 u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2128,Z6504,Z2128,Z2128⟩,⟨Z3087,(R (R Z7390 u83 83) u118 118),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z328 79),Z4877,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1499,Z5700,Z1499,Z1499⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6744 u68 68),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 Z3257 127),(R Z7674 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z579,(R Z5009 u76 76),Z579,Z579⟩,⟨Z1761,(R Z5838 u106 106),Z1761,Z1761⟩,⟨(R u113 Z2525 113),(R Z6921 u83 83),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3506,(R Z7844 u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z731 15),(R Z5150 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 Z1925 40),Z6136,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u127 Z2847 127),Z7106,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4792 u86 86) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5481 u106 106),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2147,Z6580,Z2147,Z2147⟩,⟨(R u63 Z3138 63),Z7444,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4903,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1515,(R Z5732 u106 106),Z1515,Z1515⟩,⟨Z2327,(R (R Z6815 u68 68) u116 116),Z2327,Z2327⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7693,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5029 u76 76) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1815,(R Z5954 u68 68),Z1815,Z1815⟩,⟨(R u113 Z2575 113),(R (R Z6980 u92 92) u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3591⟩,⟨⟨(R u79 Z755 79),(R Z5176 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1941,(R Z6264 u83 83),Z1941,Z1941⟩,⟨(R u49 Z2929 49),Z7127,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4830,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 (R Z1313 u18 18) 26),Z5606,(R u26 (R Z1313 u18 18) 26),(R u26 (R Z1313 u18 18) 26)⟩,⟨(R Z2211 u47 47),(R Z6668 u118 118),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3196,Z7588,Z3196,Z3196⟩⟩,⟨⟨Z455,(R (R Z4943 u76 76) u86 86),Z455,Z455⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5773 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2355,(R Z6842 u68 68),Z2355,Z2355⟩,⟨Z3325,Z7737,Z3325,Z3325⟩⟩,⟨⟨Z691,(R Z5054 u76 76),Z691,Z691⟩,⟨Z1834,(R Z6012 u68 68),Z1834,Z1834⟩,⟨(R Z2672 u20 20),(R Z7006 u116 116),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3642⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5350 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1980 40),Z6336,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u26 Z2978 26),(R Z7161 u118 118),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4741 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1096,(R (R Z5383 u86 86) u106 106),Z1096,Z1096⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z6472 u92 92),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u127 Z3051 127),(R (R (R Z7340 u83 83) u92 92) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z288,Z4860,Z288,Z288⟩,⟨Z1470,Z5651,Z1470,Z1470⟩,⟨(R u48 Z2248 48),(R Z6721 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 Z3237 63),(R Z7646 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4989 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5816,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6883 u68 68) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3451,(R Z7767 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z715,Z5135,Z715,Z715⟩,⟨Z1900,(R Z6090 u116 116),Z1900,Z1900⟩,⟨Z2774,(R Z7067 u83 83),Z2774,Z2774⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4761 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5417 u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2134 u106 106),(R Z6528 u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3096,Z7412,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z341 79),Z4882,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1503,Z5711,Z1503,Z1503⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z6767 u68 68) u83 83) u92 92),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3261 127),(R Z7678 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z586,(R Z5013 u76 76),Z586,Z586⟩,⟨Z1788,(R Z5845 u106 106),Z1788,Z1788⟩,⟨(R u113 Z2530 113),(R Z6931 u83 83),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3528,(R Z7848 u118 118),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z742 79),(R Z5158 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1929,Z6156,Z1929,Z1929⟩,⟨Z2855,(R Z7113 u92 92),Z2855,Z2855⟩,Z3773⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4798 u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u26 Z1291 26),(R Z5492 u106 106),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2151,Z6600,Z2151,Z2151⟩,⟨(R u127 Z3153 127),(R Z7458 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4911 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1519 26),Z5746,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2340,(R (R Z6819 u68 68) u92 92),Z2340,Z2340⟩,⟨(R u127 Z3295 127),Z7700,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5034 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1821,(R Z5970 u68 68),Z1821,Z1821⟩,⟨(R u49 Z2596 49),Z6987,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3615⟩,⟨⟨(R u15 Z761 15),Z5186,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1955,(R (R Z6284 u83 83) u116 116),Z1955,Z1955⟩,⟨(R u113 Z2946 113),Z7132,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4835,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1366,Z5615,Z1366,Z1366⟩,⟨Z2218,Z6685,Z2218,Z2218⟩,⟨Z3201,(R Z7602 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z4949 u76 76) u86 86),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5788,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u48 Z2361 48),(R (R Z6846 u68 68) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3351,Z7743,Z3351,Z3351⟩⟩,⟨⟨Z695,(R Z5078 u86 86),Z695,Z695⟩,⟨Z1838,(R (R Z6022 u68 68) u118 118),Z1838,Z1838⟩,⟨(R u49 Z2707 49),Z7023,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3651⟩,⟨⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R Z5356 u86 86) u106 106),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨Z2016,(R Z6404 u92 92),Z2016,Z2016⟩,⟨Z2986,Z7166,Z2986,Z2986⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4745 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,(R Z5394 u86 86),Z1129,Z1129⟩,⟨Z2087,(R Z6480 u92 92),Z2087,Z2087⟩,⟨(R u127 Z3062 127),(R (R Z7350 u83 83) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z296 u86 86),Z4866,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1480,Z5660,Z1480,Z1480⟩,⟨(R u48 Z2254 48),(R (R Z6728 u68 68) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3249 127),(R (R Z7650 u92 92) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4993 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1712,(R Z5821 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2509 49),Z6890,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3460,(R Z7795 u116 116),Z3460,Z3460⟩⟩,⟨⟨Z719,Z5139,Z719,Z719⟩,⟨Z1911,(R Z6106 u83 83),Z1911,Z1911⟩,⟨Z2779,Z7072,Z2779,Z2779⟩,Z3739⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4767,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1235,Z5442,Z1235,Z1235⟩,⟨Z2139,Z6548,Z2139,Z2139⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7429 u92 92),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z349,(R Z4887 u106 106),Z349,Z349⟩,⟨(R u26 Z1507 26),(R Z5718 u106 106),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2302,(R Z6783 u68 68),Z2302,Z2302⟩,⟨(R u63 Z3266 63),(R (R Z7683 u92 92) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z618,(R Z5019 u76 76),Z618,Z618⟩,⟨Z1798,(R Z5852 u106 106),Z1798,Z1798⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6959 u92 92),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3553,(R (R Z7852 u116 116) u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z746 79),Z5163,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1933,Z6168,Z1933,Z1933⟩,⟨(R u40 Z2865 40),(R Z7117 u92 92),(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3797⟩⟩,⟨⟨⟨Z194,Z4804,Z194,Z194⟩,⟨(R u26 Z1298 26),Z5506,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2155,(R Z6620 u116 116),Z2155,Z2155⟩,⟨(R u127 Z3164 127),(R Z7488 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4915 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1536,(R Z5754 u106 106),Z1536,Z1536⟩,⟨Z2345,(R (R Z6828 u68 68) u92 92),Z2345,Z2345⟩,⟨Z3317,Z7723,Z3317,Z3317⟩⟩,⟨⟨Z669,(R (R Z5039 u76 76) u106 106),Z669,Z669⟩,⟨(R u40 Z1825 40),(R (R Z5982 u68 68) u92 92),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2632 113),Z6992,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3619⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z5317 u86 86),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6304 u92 92),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2955 113),Z7136,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3864⟩⟩,⟨⟨⟨Z263,Z4846,Z263,Z263⟩,⟨(R (R Z1392 u83 83) u92 92),Z5622,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2230,Z6698,Z2230,Z2230⟩,⟨Z3215,(R Z7631 u116 116),Z3215,Z3215⟩⟩,⟨⟨Z474,(R Z4956 u76 76),Z474,Z474⟩,⟨(R Z1627 u24 24),Z5794,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2366,(R (R Z6854 u68 68) u118 118),Z2366,Z2366⟩,⟨Z3359,Z7755,Z3359,Z3359⟩⟩,⟨⟨Z703,(R Z5082 u86 86),Z703,Z703⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z6032,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2738 113),(R Z7029 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3666⟩,⟨⟨Z1025,(R Z5363 u86 86),Z1025,Z1025⟩,⟨(R Z2028 u104 104),Z6428,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3013 u90 90),(R (R Z7170 u116 116) u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4423⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4750 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1158 88),(R (R Z5400 u86 86) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2108,(R (R Z6488 u92 92) u118 118),Z2108,Z2108⟩,⟨Z3073,(R Z7361 u83 83),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z308 15),Z4870,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1494,Z5669,Z1494,Z1494⟩,⟨(R u48 Z2260 48),(R Z6737 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 Z3253 127),(R Z7663 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z5003 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1736,Z5831,Z1736,Z1736⟩,⟨(R u49 Z2517 49),Z6897,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3465,(R Z7837 u116 116),Z3465,Z3465⟩⟩,⟨⟨Z723,Z5146,Z723,Z723⟩,⟨Z1920,(R Z6124 u92 92),Z1920,Z1920⟩,⟨(R u127 Z2834 127),Z7097,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4788 u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1273,(R Z5466 u106 106),Z1273,Z1273⟩,⟨Z2143,(R Z6560 u116 116),Z2143,Z2143⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z7433 u92 92),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z364,Z4895,Z364,Z364⟩,⟨(R u26 Z1511 26),(R Z5725 u106 106),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R Z2317 u47 47),(R (R Z6791 u68 68) u118 118),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z7687 u92 92) u118 118),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z5024 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1809,Z5882,Z1809,Z1809⟩,⟨(R u49 Z2544 49),(R Z6974 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3572⟩,⟨⟨(R u79 Z750 79),Z5169,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1937 40),(R (R Z6248 u83 83) u92 92),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),Z7123,(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4811,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1307 26),Z5599,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2162,Z6628,Z2162,Z2162⟩,⟨Z3182,(R Z7577 u92 92),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z447 65),(R Z4920 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1550 u86 86),Z5766,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u48 Z2350 48),(R (R Z6836 u68 68) u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3321,(R Z7727 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z686,(R Z5045 u76 76),Z686,Z686⟩,⟨(R u40 Z1830 40),(R Z5990 u68 68),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2664,Z6997,Z2664,Z2664⟩,Z3635⟩,⟨⟨(R u79 Z786 79),(R Z5326 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1975 u118 118),Z6316,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2966,(R Z7150 u118 118),Z2966,Z2966⟩,Z3874⟩⟩,⟨⟨⟨Z271,Z4851,Z271,Z271⟩,⟨Z1400,Z5629,Z1400,Z1400⟩,⟨Z2238,(R Z6706 u116 116),Z2238,Z2238⟩,⟨(R Z3225 u118 118),(R Z7637 u92 92),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4964 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1631 u24 24),(R Z5799 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2383,(R Z6873 u68 68),Z2383,Z2383⟩,⟨Z3380,Z7759,Z3380,Z3380⟩⟩,⟨⟨Z707,(R Z5087 u86 86),Z707,Z707⟩,⟨Z1871,(R Z6056 u92 92),Z1871,Z1871⟩,⟨(R u113 Z2745 113),(R Z7035 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3691⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R Z5370 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z6440 u116 116),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7303 u83 83),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,(R Z4665 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4738 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1084,(R Z5379 u86 86),Z1084,Z1084⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z6456 u92 92),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u127 Z3045 127),(R (R Z7335 u83 83) u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z282,Z4857,Z282,Z282⟩,⟨(R u26 Z1410 26),Z5640,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2245,(R Z6718 u68 68),Z2245,Z2245⟩,⟨(R u63 Z3232 63),(R Z7642 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R Z4984 u76 76) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5810,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6880 u68 68),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3434,(R Z7764 u118 118),Z3434,Z3434⟩⟩,⟨⟨Z712,Z5125,Z712,Z712⟩,⟨Z1894,Z6080,Z1894,Z1894⟩,⟨Z2769,(R Z7062 u83 83),Z2769,Z2769⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4758,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5411 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2130 u106 106),Z6520,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3091,(R (R Z7393 u83 83) u118 118),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z331 79),Z4878,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1500,Z5706,Z1500,Z1500⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z6745 u68 68) u116 116),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3258 127),(R (R Z7675 u92 92) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z580,(R Z5010 u76 76),Z580,Z580⟩,⟨(R Z1762 u106 106),(R Z5840 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2526 113),(R Z6927 u83 83),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3517,Z7845,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z732 15),Z5154,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u40 Z1926 40),Z6140,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u127 Z2849 127),(R Z7107 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4793 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5488 u106 106),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2148,Z6584,Z2148,Z2148⟩,⟨(R u63 Z3140 63),Z7447,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z406,(R (R Z4905 u76 76) u86 86),Z406,Z406⟩,⟨Z1516,(R Z5735 u106 106),Z1516,Z1516⟩,⟨Z2329,(R (R Z6816 u68 68) u118 118),Z2329,Z2329⟩,⟨(R u127 Z3291 127),(R Z7694 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z5030 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1817,(R Z5956 u68 68),Z1817,Z1817⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6981 u92 92),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3594⟩,⟨⟨(R u79 Z757 79),(R Z5177 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1942,(R Z6272 u83 83),Z1942,Z1942⟩,⟨(R u49 Z2932 49),Z7128,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4831 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1341,Z5609,Z1341,Z1341⟩,⟨(R Z2212 u47 47),Z6672,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3197,Z7592,Z3197,Z3197⟩⟩,⟨⟨Z459,(R (R Z4944 u76 76) u86 86),Z459,Z459⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5777,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2358,(R Z6843 u68 68),Z2358,Z2358⟩,⟨Z3326,(R Z7738 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z692,(R Z5055 u76 76),Z692,Z692⟩,⟨(R u40 Z1835 40),(R Z6016 u68 68),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2673 u20 20),Z7011,(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3644⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5352 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1981 40),(R Z6340 u116 116),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u26 Z2981 26),Z7162,(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4742 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z5387 u86 86),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R u40 Z2053 40),(R Z6474 u92 92),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u127 Z3056 127),(R (R (R Z7341 u83 83) u92 92) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z291,(R Z4861 u106 106),Z291,Z291⟩,⟨Z1471,Z5652,Z1471,Z1471⟩,⟨(R u48 Z2249 48),(R Z6722 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u63 Z3238 63),(R Z7647 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4990 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5817 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6885 u83 83),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3452,(R Z7768 u118 118),Z3452,Z3452⟩⟩,⟨⟨Z716,Z5136,Z716,Z716⟩,⟨Z1901,(R Z6092 u116 116),Z1901,Z1901⟩,⟨Z2776,Z7069,Z2776,Z2776⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4762,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5431,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2135,Z6532,Z2135,Z2135⟩,⟨Z3100,(R Z7423 u92 92),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z343 79),(R Z4883 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1504,Z5714,Z1504,Z1504⟩,⟨Z2295,(R (R Z6768 u68 68) u83 83),Z2295,Z2295⟩,⟨(R u127 Z3263 127),(R (R Z7679 u92 92) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z587,(R (R Z5014 u76 76) u106 106),Z587,Z587⟩,⟨Z1789,(R Z5846 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2531 113),(R Z6934 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3531,(R (R Z7849 u116 116) u118 118),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z743 79),Z5159,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1930,(R Z6158 u116 116),Z1930,Z1930⟩,⟨Z2859,(R Z7114 u92 92),Z2859,Z2859⟩,Z3793⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4801,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u26 Z1292 26),(R Z5493 u106 106),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2152,Z6606,Z2152,Z2152⟩,⟨(R u127 Z3154 127),(R Z7481 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4912 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1520,Z5750,Z1520,Z1520⟩,⟨Z2342,(R (R Z6824 u68 68) u92 92),Z2342,Z2342⟩,⟨(R u127 Z3297 127),(R Z7702 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5035 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1822,(R Z5972 u68 68),Z1822,Z1822⟩,⟨(R u49 Z2597 49),(R Z6989 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3616⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5191,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1957,(R (R Z6288 u83 83) u118 118),Z1957,Z1957⟩,⟨(R u113 Z2947 113),Z7133,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3860⟩⟩,⟨⟨⟨Z247,Z4836,Z247,Z247⟩,⟨(R (R Z1388 u83 83) u92 92),Z5617,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2219,Z6688,Z2219,Z2219⟩,⟨Z3203,Z7622,Z3203,Z3203⟩⟩,⟨⟨Z466,(R (R Z4950 u76 76) u86 86),Z466,Z466⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5789 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u48 Z2362 48),(R Z6847 u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3352,Z7744,Z3352,Z3352⟩⟩,⟨⟨Z696,(R Z5079 u86 86),Z696,Z696⟩,⟨Z1846,(R (R Z6024 u68 68) u118 118),Z1846,Z1846⟩,⟨(R u49 Z2712 49),Z7026,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3661⟩,⟨⟨(R Z940 u20 20),(R Z5360 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2024 u104 104),Z6408,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2992,(R Z7167 u116 116),Z2992,Z2992⟩,(R Z4263 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4746 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1150 u24 24),(R Z5395 u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2095,(R (R Z6482 u92 92) u116 116),Z2095,Z2095⟩,⟨(R u127 Z3063 127),(R (R Z7351 u83 83) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z297 u86 86),Z4867,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1481,Z5661,Z1481,Z1481⟩,⟨(R u48 Z2255 48),(R (R Z6729 u68 68) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u127 Z3250 127),(R Z7651 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4999 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1733,(R Z5822 u106 106),Z1733,Z1733⟩,⟨(R u49 Z2510 49),Z6891,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3462,(R Z7810 u118 118),Z3462,Z3462⟩⟩,⟨⟨Z720,Z5140,Z720,Z720⟩,⟨Z1912,(R Z6108 u83 83),Z1912,Z1912⟩,⟨Z2806,Z7078,Z2806,Z2806⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4784 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1236 26),Z5443,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2140,Z6552,Z2140,Z2140⟩,⟨(R Z3120 u92 92),(R Z7430 u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z353,(R Z4888 u106 106),Z353,Z353⟩,⟨Z1508,Z5722,Z1508,Z1508⟩,⟨Z2303,(R Z6784 u68 68),Z2303,Z2303⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7684 u92 92),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z5021 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1799,Z5860,Z1799,Z1799⟩,⟨Z2541,Z6960,Z2541,Z2541⟩,Z3563⟩,⟨⟨(R u79 Z747 79),Z5164,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1934,(R Z6242 u83 83),Z1934,Z1934⟩,⟨Z2870,Z7118,Z2870,Z2870⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4806 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1300 26),Z5507,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2156,(R Z6622 u118 118),Z2156,Z2156⟩,⟨(R u127 Z3165 127),(R Z7567 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4916 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1542,Z5758,Z1542,Z1542⟩,⟨Z2347,(R Z6829 u68 68),Z2347,Z2347⟩,⟨Z3318,(R Z7724 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z671,(R (R Z5040 u76 76) u106 106),Z671,Z671⟩,⟨Z1826,(R (R Z5984 u68 68) u92 92),Z1826,Z1826⟩,⟨(R u113 Z2634 113),Z6993,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3620⟩,⟨⟨(R u15 Z766 15),(R Z5321 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1972 u104 104),Z6308,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2956 113),Z7141,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3866⟩⟩,⟨⟨⟨Z267,Z4848,Z267,Z267⟩,⟨(R u26 Z1395 26),Z5623,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2235,Z6700,Z2235,Z2235⟩,⟨Z3216,(R Z7632 u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u26 Z475 26),(R Z4957 u76 76),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1628 u24 24),Z5795,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2367,(R Z6855 u68 68),Z2367,Z2367⟩,⟨Z3372,(R Z7756 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z704,(R Z5083 u86 86),Z704,Z704⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z6040 u83 83),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u113 Z2739 113),(R Z7032 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3668⟩,⟨⟨Z1048,(R Z5364 u86 86),Z1048,Z1048⟩,⟨(R u48 (R u40 Z2032 40) 48),Z6434,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7171 u116 116),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z4617⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4752 u86 86),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u88 Z1159 88),(R (R Z5401 u86 86) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2121,(R Z6490 u92 92),Z2121,Z2121⟩,⟨Z3082,(R Z7365 u83 83),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z315 15),Z4873,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1495,Z5679,Z1495,Z1495⟩,⟨(R u48 Z2261 48),(R Z6738 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3254 127),(R (R Z7665 u92 92) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z5004 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1737,Z5835,Z1737,Z1737⟩,⟨(R u49 Z2518 49),(R Z6899 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3467,Z7839,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z726 15),Z5147,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1922,Z6128,Z1922,Z1922⟩,⟨(R u127 Z2837 127),Z7101,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4789 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1280,Z5470,Z1280,Z1280⟩,⟨Z2144,(R Z6564 u118 118),Z2144,Z2144⟩,⟨(R u63 Z3125 63),Z7439,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u40 Z366 40),Z4897,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u26 Z1512 26),Z5729,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2318 u47 47),(R Z6807 u68 68),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3271 63),Z7689,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z5026 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1812,(R Z5890 u83 83),Z1812,Z1812⟩,⟨(R u49 Z2546 49),(R Z6977 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3575⟩,⟨⟨(R u79 Z751 79),(R Z5172 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1938 40),(R Z6250 u83 83),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2912,Z7124,Z2912,Z2912⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4812,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 (R Z1309 u18 18) 26),Z5600,(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨Z2189,Z6656,Z2189,Z2189⟩,⟨Z3186,Z7583,Z3186,Z3186⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4939 u76 76) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5768 u106 106),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u48 Z2351 48),(R (R Z6837 u68 68) u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3322,(R (R Z7730 u116 116) u118 118),Z3322,Z3322⟩⟩,⟨⟨Z688,(R Z5046 u76 76),Z688,Z688⟩,⟨(R u40 Z1831 40),(R Z6000 u68 68),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2668,(R Z6998 u116 116),Z2668,Z2668⟩,Z3637⟩,⟨⟨(R u79 Z787 79),(R Z5341 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6326,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2968,Z7158,Z2968,Z2968⟩,Z3875⟩⟩,⟨⟨⟨Z272,(R Z4852 u106 106),Z272,Z272⟩,⟨Z1401,Z5630,Z1401,Z1401⟩,⟨Z2240,(R Z6708 u116 116),Z2240,Z2240⟩,⟨Z3226,(R Z7638 u92 92),Z3226,Z3226⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4980 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u88 Z1646 88),(R Z5800 u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2384,(R Z6874 u68 68),Z2384,Z2384⟩,⟨Z3417,(R Z7760 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z708,(R Z5095 u106 106),Z708,Z708⟩,⟨Z1873,Z6060,Z1873,Z1873⟩,⟨(R Z2750 u118 118),(R Z7036 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3697⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R Z5371 u86 86),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z6442 u118 118),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨Z3018,(R Z7321 u83 83),Z3018,Z3018⟩,Z4721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4739 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1085,(R Z5380 u86 86),Z1085,Z1085⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z6464 u92 92),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u127 Z3049 127),(R (R Z7338 u83 83) u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z284,Z4858,Z284,Z284⟩,⟨Z1413,Z5644,Z1413,Z1413⟩,⟨Z2246,(R (R Z6719 u68 68) u92 92),Z2246,Z2246⟩,⟨(R u63 Z3233 63),(R Z7643 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z512,(R Z4985 u76 76),Z512,Z512⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5814,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R (R Z6881 u68 68) u116 116) u118 118),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3437,Z7765,Z3437,Z3437⟩⟩,⟨⟨Z713,Z5127,Z713,Z713⟩,⟨Z1896,Z6084,Z1896,Z1896⟩,⟨Z2771,(R Z7064 u83 83),Z2771,Z2771⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4759,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5415 u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2131 u106 106),(R Z6524 u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3092,(R (R (R Z7395 u83 83) u116 116) u118 118),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z335 79),Z4880,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1501 26),Z5708,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R Z6746 u68 68) u118 118),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3259 127),(R (R Z7676 u92 92) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z581,(R Z5011 u76 76),Z581,Z581⟩,⟨(R Z1763 u106 106),(R Z5841 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2527 113),(R (R Z6929 u83 83) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3524,(R (R Z7846 u116 116) u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z738 15),Z5156,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u40 Z1927 40),Z6148,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u127 Z2850 127),(R Z7108 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3767⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z4796 u86 86),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R Z1287 u81 81),(R Z5489 u106 106),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2149,(R Z6592 u116 116),Z2149,Z2149⟩,⟨(R u127 Z3151 127),(R Z7450 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4908 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u26 Z1517 26),(R Z5736 u106 106),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2330,(R Z6817 u68 68),Z2330,Z2330⟩,⟨(R u127 Z3292 127),(R Z7695 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z5031 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1818,(R Z5960 u68 68),Z1818,Z1818⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6982,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3613⟩,⟨⟨(R u15 Z759 15),Z5180,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1943,(R Z6276 u83 83),Z1943,Z1943⟩,⟨(R u113 Z2940 113),Z7129,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4832,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1343,(R Z5610 u106 106),Z1343,Z1343⟩,⟨(R Z2214 u47 47),Z6676,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3198,(R Z7594 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u26 Z462 26),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5786,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u48 Z2359 48),(R Z6844 u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3327,(R Z7739 u118 118),Z3327,Z3327⟩⟩,⟨⟨Z693,(R Z5075 u86 86),Z693,Z693⟩,⟨(R u40 Z1836 40),(R (R Z6018 u68 68) u116 116),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2700,Z7012,Z2700,Z2700⟩,Z3647⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5353 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2003 u47 47),(R Z6342 u118 118),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u26 Z2983 26),Z7163,(R u26 Z2983 26),(R u26 Z2983 26)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4743 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1100 u24 24),(R Z5388 u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2083,(R Z6476 u92 92),Z2083,Z2083⟩,⟨(R u127 Z3057 127),(R Z7343 u83 83),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4863,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1478,Z5654,Z1478,Z1478⟩,⟨Z2252,(R Z6726 u68 68),Z2252,Z2252⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7648 u92 92),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4991 u76 76),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5818 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6888,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3456,(R Z7788 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z717,Z5137,Z717,Z717⟩,⟨Z1905,(R Z6096 u118 118),Z1905,Z1905⟩,⟨Z2777,(R Z7070 u92 92),Z2777,Z2777⟩,Z3733⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4763,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5432,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2137,Z6538,Z2137,Z2137⟩,⟨Z3109,(R Z7424 u92 92),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z344 79),(R Z4884 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1505 26),Z5715,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2300,(R (R (R Z6777 u68 68) u83 83) u118 118),Z2300,Z2300⟩,⟨Z3264,(R (R Z7680 u92 92) u118 118),Z3264,Z3264⟩⟩,⟨⟨Z588,(R Z5015 u76 76),Z588,Z588⟩,⟨Z1796,(R Z5850 u106 106),Z1796,Z1796⟩,⟨(R u113 Z2534 113),Z6941,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3536,(R Z7850 u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z744 79),Z5160,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1931,(R Z6160 u116 116),Z1931,Z1931⟩,⟨Z2860,(R (R Z7115 u92 92) u116 116),Z2860,Z2860⟩,Z3794⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4802,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u26 Z1294 26),Z5496,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2153,Z6608,Z2153,Z2153⟩,⟨(R u127 Z3162 127),(R (R Z7486 u116 116) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4913 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1529,Z5751,Z1529,Z1529⟩,⟨Z2343,(R (R (R Z6826 u68 68) u92 92) u116 116),Z2343,Z2343⟩,⟨(R u127 Z3299 127),(R Z7709 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5036 u76 76) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u40 Z1823 40),(R Z5978 u68 68),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2598 49),(R Z6990 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3617⟩,⟨⟨(R u15 Z763 15),Z5192,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1959,(R Z6290 u83 83),Z1959,Z1959⟩,⟨(R u113 Z2952 113),(R Z7134 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3861⟩⟩,⟨⟨⟨Z259,Z4839,Z259,Z259⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5618 u106 106),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2223,(R Z6692 u116 116),Z2223,Z2223⟩,⟨Z3209,(R Z7624 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u26 Z471 26),(R Z4953 u76 76),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5791,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u48 Z2363 48),(R Z6851 u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3353,(R Z7746 u118 118),Z3353,Z3353⟩⟩,⟨⟨Z697,(R Z5080 u86 86),Z697,Z697⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6026 u68 68),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2717 49),Z7027,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3663⟩,⟨⟨(R Z941 u20 20),(R Z5361 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2025 u104 104),Z6410,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3002,(R Z7168 u118 118),Z3002,Z3002⟩,(R Z4301 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4748 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1153 u24 24),(R (R Z5397 u86 86) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2102,(R (R Z6484 u92 92) u116 116),Z2102,Z2102⟩,⟨Z3068,(R Z7352 u83 83),Z3068,Z3068⟩⟩,⟨⟨(R Z298 u86 86),Z4868,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1482,Z5662,Z1482,Z1482⟩,⟨Z2258,(R Z6730 u68 68),Z2258,Z2258⟩,⟨(R u127 Z3251 127),(R (R Z7657 u92 92) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z5001 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1734,Z5825,Z1734,Z1734⟩,⟨(R u49 Z2514 49),Z6895,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3463,Z7833,Z3463,Z3463⟩⟩,⟨⟨Z721,(R Z5141 u106 106),Z721,Z721⟩,⟨Z1918,Z6112,Z1918,Z1918⟩,⟨(R u63 Z2815 63),(R Z7095 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3756⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4786 u86 86),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u26 Z1241 26),Z5451,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2141,Z6556,Z2141,Z2141⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R Z7431 u92 92) u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z354,Z4891,Z354,Z354⟩,⟨Z1509,Z5723,Z1509,Z1509⟩,⟨Z2304,(R Z6788 u68 68),Z2304,Z2304⟩,⟨(R u63 Z3268 63),(R (R (R Z7685 u92 92) u116 116) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5022 u76 76) u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1800,Z5861,Z1800,Z1800⟩,⟨(R u49 Z2542 49),(R Z6971 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3564⟩,⟨⟨(R u79 Z748 79),(R Z5165 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1935 40),(R Z6244 u83 83),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u40 Z2871 40),Z7120,(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4808,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1301 26),Z5596,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2157,(R Z6624 u118 118),Z2157,Z2157⟩,⟨(R u127 Z3166 127),(R Z7573 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4918 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5759,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2348,(R Z6834 u68 68),Z2348,Z2348⟩,⟨Z3319,(R Z7725 u118 118),Z3319,Z3319⟩⟩,⟨⟨Z680,(R (R Z5041 u76 76) u106 106),Z680,Z680⟩,⟨Z1828,(R Z5986 u68 68),Z1828,Z1828⟩,⟨(R (R Z2645 u83 83) u116 116),Z6995,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3632⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5322 u86 86),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6310,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u113 Z2958 113),(R Z7142 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3868⟩⟩,⟨⟨⟨Z269,Z4849,Z269,Z269⟩,⟨(R u26 Z1397 26),Z5624,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2236,(R (R Z6702 u116 116) u118 118),Z2236,Z2236⟩,⟨Z3222,(R Z7633 u92 92),Z3222,Z3222⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4959 u76 76) u106 106),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1629,(R Z5796 u106 106),Z1629,Z1629⟩,⟨Z2373,(R Z6869 u68 68),Z2373,Z2373⟩,⟨Z3375,(R Z7757 u118 118),Z3375,Z3375⟩⟩,⟨⟨Z705,(R Z5085 u86 86),Z705,Z705⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z6052,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2743 113),Z7033,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3686⟩,⟨⟨Z1063,(R Z5365 u86 86),Z1063,Z1063⟩,⟨(R u40 Z2034 40),Z6436,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7172 u118 118),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,(R Z4621 u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4753,Z35,Z35⟩,⟨(R u88 Z1165 88),(R (R Z5402 u86 86) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2122,(R Z6492 u92 92),Z2122,Z2122⟩,⟨Z3085,(R Z7387 u83 83),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z318 15),Z4874,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1496,(R Z5690 u106 106),Z1496,Z1496⟩,⟨Z2262,(R Z6739 u68 68),Z2262,Z2262⟩,⟨(R u127 Z3255 127),(R Z7666 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z568,(R (R Z5005 u76 76) u106 106),Z568,Z568⟩,⟨Z1750,Z5836,Z1750,Z1750⟩,⟨(R u49 Z2520 49),Z6900,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3498,(R Z7841 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z727 15),Z5148,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1923,Z6130,Z1923,Z1923⟩,⟨(R u127 Z2840 127),Z7102,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4790 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5473,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2145,Z6566,Z2145,Z2145⟩,⟨(R u63 Z3127 63),(R Z7441 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4901,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u26 Z1513 26),Z5730,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R Z2319 u47 47),(R Z6808 u68 68),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7691,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z5027 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1813,Z5922,Z1813,Z1813⟩,⟨(R u49 Z2547 49),(R Z6978 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3578⟩,⟨⟨(R u79 Z753 79),(R Z5173 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1939 40),(R Z6256 u83 83),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u49 Z2920 49),(R Z7125 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4827,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 (R Z1310 u18 18) 26),(R Z5601 u106 106),(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨Z2191,Z6660,Z2191,Z2191⟩,⟨Z3194,(R Z7586 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4941 u76 76) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5771 u106 106),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u48 Z2352 48),(R Z6838 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3323,(R Z7732 u118 118),Z3323,Z3323⟩⟩,⟨⟨Z689,(R Z5048 u76 76),Z689,Z689⟩,⟨Z1832,(R Z6006 u68 68),Z1832,Z1832⟩,⟨(R Z2670 u20 20),(R Z6999 u118 118),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3639⟩,⟨⟨(R u79 Z792 79),(R Z5342 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1977,Z6328,Z1977,Z1977⟩,⟨Z2971,Z7159,Z2971,Z2971⟩,Z3877⟩⟩,⟨⟨⟨Z273,Z4853,Z273,Z273⟩,⟨Z1404,Z5631,Z1404,Z1404⟩,⟨Z2241,(R Z6712 u118 118),Z2241,Z2241⟩,⟨(R Z3227 u118 118),(R Z7639 u92 92),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4981 u76 76),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u88 Z1647 88),(R Z5801 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2394,(R (R Z6875 u68 68) u116 116),Z2394,Z2394⟩,⟨Z3420,(R Z7761 u118 118),Z3420,Z3420⟩⟩,⟨⟨Z709,Z5099,Z709,Z709⟩,⟨Z1885,Z6062,Z1885,Z1885⟩,⟨Z2762,(R (R Z7056 u83 83) u92 92),Z2762,Z2762⟩,Z3701⟩,⟨⟨(R (R Z1072 u81 81) u86 86),(R Z5372 u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u40 Z2040 40),Z6448,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3024 63),(R Z7331 u83 83),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4733 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4740 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1086,(R Z5382 u86 86),Z1086,Z1086⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z6470 u92 92),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u127 Z3050 127),(R (R Z7339 u83 83) u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z286,Z4859,Z286,Z286⟩,⟨Z1447,Z5650,Z1447,Z1447⟩,⟨(R u48 Z2247 48),(R Z6720 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u63 Z3236 63),(R Z7644 u92 92),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4988 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5815,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6882 u68 68) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3439,(R (R Z7766 u116 116) u118 118),Z3439,Z3439⟩⟩,⟨⟨Z714,(R Z5131 u106 106),Z714,Z714⟩,⟨Z1899,Z6088,Z1899,Z1899⟩,⟨Z2773,(R (R Z7066 u83 83) u118 118),Z2773,Z2773⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4760,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1216 88),(R Z5416 u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2133 u106 106),(R Z6526 u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3094,(R (R Z7397 u83 83) u118 118),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z340 79),Z4881,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1502,Z5709,Z1502,Z1502⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6747 u68 68),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u127 Z3260 127),(R Z7677 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z585,(R Z5012 u76 76),Z585,Z585⟩,⟨Z1765,(R Z5844 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2528 113),(R (R Z6930 u83 83) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3527,(R Z7847 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5157,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u40 Z1928 40),Z6152,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u127 Z2852 127),(R Z7112 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3769⟩⟩,⟨⟨⟨Z159,(R Z4797 u86 86),Z159,Z159⟩,⟨(R u26 Z1289 26),(R Z5491 u106 106),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2150,(R Z6596 u118 118),Z2150,Z2150⟩,⟨(R u127 Z3152 127),Z7452,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4910 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1518 26),(R Z5737 u106 106),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2338,(R (R Z6818 u68 68) u92 92),Z2338,Z2338⟩,⟨(R u127 Z3294 127),Z7696,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z5033 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u40 Z1819 40),(R (R Z5968 u68 68) u83 83),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2594,Z6984,Z2594,Z2594⟩,Z3614⟩,⟨⟨(R u15 Z760 15),Z5184,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1944,(R Z6280 u83 83),Z1944,Z1944⟩,⟨(R u113 Z2943 113),Z7131,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4833,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1364,Z5614,Z1364,Z1364⟩,⟨Z2217,(R Z6680 u116 116),Z2217,Z2217⟩,⟨Z3200,Z7596,Z3200,Z3200⟩⟩,⟨⟨Z463,(R (R Z4946 u76 76) u86 86),Z463,Z463⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5787,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u48 Z2360 48),(R (R Z6845 u68 68) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3328,Z7740,Z3328,Z3328⟩⟩,⟨⟨Z694,(R Z5077 u86 86),Z694,Z694⟩,⟨(R u40 Z1837 40),(R (R Z6020 u68 68) u116 116),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2706 49),(R Z7014 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3649⟩,⟨⟨(R u84 (R u82 Z906 82) 84),(R Z5354 u86 86),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z2015,Z6348,Z2015,Z2015⟩,⟨(R u26 Z2984 26),(R Z7165 u118 118),(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4744 u76 76) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5389 u86 86),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2084,(R Z6478 u92 92),Z2084,Z2084⟩,⟨(R u127 Z3061 127),(R Z7348 u83 83),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z295,Z4865,Z295,Z295⟩,⟨Z1479,(R Z5656 u106 106),Z1479,Z1479⟩,⟨(R u48 Z2253 48),(R Z6727 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3248 127),(R (R Z7649 u92 92) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4992 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5820 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6889 u92 92),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3458,(R (R Z7794 u116 116) u118 118),Z3458,Z3458⟩⟩,⟨⟨Z718,Z5138,Z718,Z718⟩,⟨Z1906,Z6100,Z1906,Z1906⟩,⟨Z2778,Z7071,Z2778,Z2778⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4765,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5440,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2138,Z6540,Z2138,Z2138⟩,⟨(R Z3118 u116 116),(R Z7426 u92 92),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4886 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1506 26),Z5717,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2301,(R (R Z6781 u68 68) u92 92),Z2301,Z2301⟩,⟨(R u63 Z3265 63),(R Z7681 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z590,(R Z5018 u76 76),Z590,Z590⟩,⟨Z1797,(R Z5851 u106 106),Z1797,Z1797⟩,⟨(R u113 Z2537 113),Z6945,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3540,(R Z7851 u118 118),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z745 79),Z5162,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1932,(R Z6164 u118 118),Z1932,Z1932⟩,⟨(R u40 Z2862 40),(R (R Z7116 u92 92) u118 118),(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3795⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4803,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u26 Z1295 26),Z5498,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2154,Z6616,Z2154,Z2154⟩,⟨(R u127 Z3163 127),(R Z7487 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4914 u76 76) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1530,Z5753,Z1530,Z1530⟩,⟨Z2344,(R (R (R Z6827 u68 68) u92 92) u118 118),Z2344,Z2344⟩,⟨(R Z3316 u112 112),(R Z7710 u118 118),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5037 u76 76) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u40 Z1824 40),(R Z5980 u68 68),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2610 49),Z6991,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3618⟩,⟨⟨(R u15 Z764 15),(R Z5314 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1968,(R Z6292 u83 83),Z1968,Z1968⟩,⟨(R u113 Z2953 113),(R Z7135 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3863⟩⟩,⟨⟨⟨Z261,(R Z4842 u106 106),Z261,Z261⟩,⟨(R Z1390 u92 92),Z5619,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2224,(R Z6696 u118 118),Z2224,Z2224⟩,⟨Z3210,(R Z7628 u118 118),Z3210,Z3210⟩⟩,⟨⟨Z472,(R Z4954 u76 76),Z472,Z472⟩,⟨Z1606,Z5793,Z1606,Z1606⟩,⟨(R u48 Z2364 48),(R (R Z6853 u68 68) u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3357,Z7754,Z3357,Z3357⟩⟩,⟨⟨Z702,(R (R Z5081 u86 86) u106 106),Z702,Z702⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6028 u68 68),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2719 49),(R Z7028 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3665⟩,⟨⟨Z1023,(R Z5362 u86 86),Z1023,Z1023⟩,⟨(R Z2027 u104 104),Z6412,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3012 u106 106),Z7169,(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R Z4303 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4749 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1154 u24 24),(R (R Z5398 u86 86) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2104,(R (R Z6486 u92 92) u118 118),Z2104,Z2104⟩,⟨Z3071,(R Z7356 u83 83),Z3071,Z3071⟩⟩,⟨⟨(R Z299 u86 86),(R Z4869 u106 106),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1491,(R Z5665 u106 106),Z1491,Z1491⟩,⟨(R u48 Z2259 48),(R (R Z6736 u68 68) u92 92),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3252 127),(R Z7662 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z5002 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1735,Z5829,Z1735,Z1735⟩,⟨(R u49 Z2516 49),Z6896,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3464,Z7836,Z3464,Z3464⟩⟩,⟨⟨Z722,Z5145,Z722,Z722⟩,⟨Z1919,Z6120,Z1919,Z1919⟩,⟨(R u63 Z2826 63),Z7096,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4787 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1261,(R Z5457 u106 106),Z1261,Z1261⟩,⟨Z2142,(R Z6558 u116 116),Z2142,Z2142⟩,⟨(R (R Z3122 u92 92) u116 116),(R (R Z7432 u92 92) u118 118),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u40 Z357 40),Z4893,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1510,Z5724,Z1510,Z1510⟩,⟨(R Z2316 u47 47),(R (R Z6790 u68 68) u116 116),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u63 Z3269 63),(R (R Z7686 u92 92) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z5023 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1808,Z5868,Z1808,Z1808⟩,⟨(R u49 Z2543 49),(R Z6972 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3566⟩,⟨⟨(R u79 Z749 79),Z5167,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z1936 40),(R (R Z6246 u83 83) u92 92),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z2881 u24 24),Z7122,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4810,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1304 26),Z5598,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2159,Z6626,Z2159,Z2159⟩,⟨Z3177,(R (R Z7575 u92 92) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z446 65),(R Z4919 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1548 u86 86) u90 90),Z5765,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u48 Z2349 48),(R Z6835 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3320,Z7726,Z3320,Z3320⟩⟩,⟨⟨Z682,(R Z5044 u76 76),Z682,Z682⟩,⟨(R u40 Z1829 40),(R Z5988 u68 68),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2652,Z6996,Z2652,Z2652⟩,Z3633⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5324 u86 86),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6312,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2965,Z7148,Z2965,Z2965⟩,Z3873⟩⟩,⟨⟨⟨Z270,Z4850,Z270,Z270⟩,⟨(R u26 Z1398 26),(R Z5625 u106 106),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2237,(R (R Z6704 u116 116) u118 118),Z2237,Z2237⟩,⟨(R Z3224 u118 118),(R Z7635 u92 92),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z481,(R Z4963 u76 76),Z481,Z481⟩,⟨(R Z1630 u24 24),(R Z5797 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2382,(R Z6870 u68 68),Z2382,Z2382⟩,⟨Z3378,Z7758,Z3378,Z3378⟩⟩,⟨⟨Z706,(R Z5086 u86 86),Z706,Z706⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z6054 u92 92),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2744 113),(R (R Z7034 u116 116) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3690⟩,⟨⟨Z1064,(R (R Z5366 u86 86) u106 106),Z1064,Z1064⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z6438 u116 116),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7295 u83 83) u92 92),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z4637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1181 u83 83),(R Z5405 u86 86),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2125,Z6494,Z2125,Z2125⟩,⟨Z3086,(R (R Z7389 u83 83) u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z320 15),(R Z4876 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1497,(R Z5692 u106 106),Z1497,Z1497⟩,⟨Z2276,(R Z6742 u68 68),Z2276,Z2276⟩,⟨(R u127 Z3256 127),(R Z7673 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z573,(R Z5006 u76 76),Z573,Z573⟩,⟨Z1751,Z5837,Z1751,Z1751⟩,⟨(R u49 Z2524 49),(R (R Z6920 u83 83) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3505,(R Z7843 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z728 15),Z5149,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1924,Z6132,Z1924,Z1924⟩,⟨(R u127 Z2846 127),(R Z7105 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4791 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5474 u106 106),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2146,Z6568,Z2146,Z2146⟩,⟨(R u63 Z3128 63),Z7443,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4902,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1514,Z5731,Z1514,Z1514⟩,⟨Z2326,(R Z6809 u68 68),Z2326,Z2326⟩,⟨(R u63 Z3273 63),Z7692,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z5028 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1814,Z5930,Z1814,Z1814⟩,⟨(R u49 Z2549 49),(R (R Z6979 u92 92) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3589⟩,⟨⟨(R u79 Z754 79),(R Z5175 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z1940 40),(R Z6260 u83 83),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u49 Z2921 49),(R Z7126 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4829,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1311 26),Z5605,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2210 u47 47),(R Z6664 u116 116),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3195,Z7587,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4942 u76 76) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5772 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2354,(R Z6839 u68 68),Z2354,Z2354⟩,⟨Z3324,Z7736,Z3324,Z3324⟩⟩,⟨⟨Z690,(R Z5050 u76 76),Z690,Z690⟩,⟨Z1833,(R Z6008 u68 68),Z1833,Z1833⟩,⟨(R Z2671 u20 20),Z7000,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3641⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5349 u86 86),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u40 Z1978 40),Z6332,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2977,(R Z7160 u116 116),Z2977,Z2977⟩,Z3878⟩⟩,⟨⟨⟨Z275,Z4854,Z275,Z275⟩,⟨(R u26 Z1406 26),(R Z5635 u106 106),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2242,(R Z6713 u68 68),Z2242,Z2242⟩,⟨(R Z3228 u118 118),(R (R Z7640 u92 92) u116 116),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4982 u76 76),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R Z1655 u92 92),Z5804,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z6876 u68 68) u118 118),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3432,Z7762,Z3432,Z3432⟩⟩,⟨⟨Z710,Z5116,Z710,Z710⟩,⟨Z1891,Z6064,Z1891,Z1891⟩,⟨Z2767,(R Z7057 u83 83),Z2767,Z2767⟩,Z3703⟩,⟨⟨(R (R Z1074 u81 81) u86 86),(R Z5373 u86 86),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z6452 u92 92),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u63 Z3025 63),(R (R Z7332 u83 83) u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4735 u76 76) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24647 ok24647)
