import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s36539 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522841) (lf 57349) (lf 57349)) (node (lf 26940786647049) (lf 1135024766928781398) (lf 26940786647049) (lf 26940786647049)) (node (lf 1925315) (lf 8265042170506912530496) (lf 1925315) (lf 1925315)) (node (lf 136905372803303) (lf 8560027921910960783380) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10134659219) (lf 3490121) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622121) (lf 756691601501437980) (lf 35737416622121) (lf 35737416622121)) (node (lf 48934106603593) (lf 999897533499818004) (lf 48934106603593) (lf 48934106603593)) (node (lf 9372026984762097385646) (lf 1062934181703188506) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 101715631349897) (lf 3383707) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526441) (lf 1080973869248479260) (lf 12953526441) (lf 12953526441)) (node (lf 12839492374438441811996) (lf 15570231400) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1040503) (lf 11408900138) (lf 1040503) (lf 1040503))) (node (node (lf 18144022470681) (lf 1144021519011135528) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114325179) (lf 8855301938875533361192) (lf 17114325179) (lf 17114325179)) (node (lf 64328477483045) (lf 7969885227341442498568) (lf 64328477483045) (lf 64328477483045)) (node (lf 17114816751) (lf 8560262131081817030716) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 2483200005) (lf 3260709) (lf 2483200005) (lf 2483200005)) (node (lf 828755251310133384) (lf 1144040762276560998) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5839167571) (lf 8855464086054305038408) (lf 5839167571) (lf 5839167571)) (node (lf 9150666052579048063176) (lf 122055723565076) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 83418980840616371454885892) (lf 3277145) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33538930286629) (lf 837761893560287260) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287234073) (lf 12013797408) (lf 53332287234073) (lf 53332287234073)) (node (lf 16175194349) (lf 108862389141536) (lf 16175194349) (lf 16175194349))) (node (node (lf 102815008776339) (lf 1008913529116033048) (lf 102815008776339) (lf 102815008776339)) (node (lf 138001260044443) (lf 1117015860944044060) (lf 138001260044443) (lf 138001260044443)) (node (lf 1576329145255452702) (lf 1062968271328608344) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 16712016089) (lf 8560181056392919564330) (lf 16712016089) (lf 16712016089))) (node (node (lf 123705863954585) (lf 900827139937992756) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953559201) (lf 8855401018067335692328) (lf 12953559201) (lf 12953559201)) (node (lf 1099008067021611172) (lf 693632413309550606) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 17114734785) (lf 15972810832) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 1122313) (lf 3260721) (lf 1122313) (lf 1122313)) (node (lf 15772115115) (lf 7379409281792660979736) (lf 15772115115) (lf 15772115115)) (node (lf 12544308438262711230484) (lf 8855473108646722584676) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 68727060930661) (lf 720660608143589402) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10671562903) (lf 3457383) (lf 10671562903) (lf 10671562903)) (node (lf 516119) (lf 963865983540641820) (lf 516119) (lf 516119)) (node (lf 136904298930389) (lf 1112518861741981738) (lf 136904298930389) (lf 136904298930389)) (node (lf 2007219) (lf 8560280130087163756576) (lf 2007219) (lf 2007219))) (node (node (lf 51131384569877) (lf 123158389325852) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810909) (lf 7379454321087469649950) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690051161) (lf 6272631650169745866760) (lf 53332690051161) (lf 53332690051161)) (node (lf 16846119099) (lf 14764703792) (lf 16846119099) (lf 16846119099))) (node (node (lf 15235113123) (lf 900827140743299136) (lf 15235113123) (lf 15235113123)) (node (lf 8486466157489772093634) (lf 7084387489496965791790) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 131407143526567) (lf 103363622961166) (lf 131407143526567) (lf 131407143526567)) (node (lf 1144050660901912768) (lf 972886377069412422) (lf 1144050660901912768) (lf 1144050660901912768)))) (node (node (node (lf 1171471) (lf 3277117) (lf 1171471) (lf 1171471)) (node (lf 26941189316623) (lf 7896107267041817853976) (lf 26941189316623) (lf 26941189316623)) (node (lf 103367511432038939215151126) (lf 135799215882254) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1648379043718676526) (lf 8560136011600552755226) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 48930482233353) (lf 3252619) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076653869361316282518) (lf 954865381221548060) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832853203) (lf 13288128563) (lf 14832853203) (lf 14832853203)) (node (lf 8389566517) (lf 7305757420083579682852) (lf 8389566517) (lf 8389566517))) (node (node (lf 105014166282383) (lf 1116999920575774750) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 9298059819944828796958) (lf 1564735) (lf 1564735)) (node (lf 15101305049) (lf 990866690986606600) (lf 15101305049) (lf 15101305049)) (node (lf 16980549869) (lf 999920069864292400) (lf 16980549869) (lf 16980549869))) (node (node (lf 1368103) (lf 1117002671837872200) (lf 1368103) (lf 1368103)) (node (lf 12101532535098123534344) (lf 9297996781644673400884) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 66527500754985) (lf 972855590743834638) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326217) (lf 1062971565098647632) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286727) (lf 3277083) (lf 286727) (lf 286727)) (node (lf 57728185999369) (lf 1080987068958376032) (lf 57728185999369) (lf 57728185999369)) (node (lf 893009) (lf 7896161336625625464904) (lf 893009) (lf 893009)) (node (lf 136904835915945) (lf 9932505108) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14161240211) (lf 3244369) (lf 14161240211) (lf 14161240211)) (node (lf 1369129474381430824) (lf 864777994168942620) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 66526963769431) (lf 98416625844250) (lf 66526963769431) (lf 66526963769431)) (node (lf 62129856946257) (lf 8707854079378573721626) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 6789122479188201341064) (lf 3506559) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622825) (lf 963886874261880860) (lf 16711622825) (lf 16711622825)) (node (lf 1135030266232520916) (lf 15838666860) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2089207) (lf 7305757423382114566186) (lf 2089207) (lf 2089207))) (node (node (lf 53330676293663) (lf 900827139535339566) (lf 53330676293663) (lf 53330676293663)) (node (lf 1581121) (lf 8412616109902717845544) (lf 1581121) (lf 1581121)) (node (lf 13134604255219359170596) (lf 999873890375827464) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 17114718399) (lf 13288210502) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 2617319431) (lf 3457321) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962468488) (lf 1135043458626453624) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14698602707) (lf 9150620998433449492552) (lf 14698602707) (lf 14698602707)) (node (lf 9150666052578913616040) (lf 8191246162823429537812) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 117110136283283) (lf 3244383) (lf 117110136283283) (lf 117110136283283)) (node (lf 93091568007182266614972436) (lf 963862685005709340) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103972048137830297584074776) (lf 1112511164489383968) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1007733) (lf 122056528871456) (lf 1007733) (lf 1007733))) (node (node (lf 119859250970779) (lf 1116999920173121560) (lf 119859250970779) (lf 119859250970779)) (node (lf 9224218816401005428890) (lf 1117018059967332380) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025097375) (lf 6936615357632695353352) (lf 123710025097375) (lf 123710025097375)) (node (lf 2056315) (lf 1044928579018293290) (lf 2056315) (lf 2056315))) (node (node (lf 15100813465) (lf 1035935128759353396) (lf 15100813465) (lf 15100813465)) (node (lf 1728707) (lf 9150593959243499175976) (lf 1728707) (lf 1728707)) (node (lf 61029942616135) (lf 6936714440123032567822) (lf 61029942616135) (lf 61029942616135)) (node (lf 16980582593) (lf 129756868477016) (lf 16980582593) (lf 16980582593)))) (node (node (node (lf 9740205152082650513412) (lf 3424565) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15906201765) (lf 9297870665461944008728) (lf 15906201765) (lf 15906201765)) (node (lf 121510599237781) (lf 9372026978707803340900) (lf 121510599237781) (lf 121510599237781)) (node (lf 16980484331) (lf 7305649328194964455450) (lf 16980484331) (lf 16980484331))) (node (node (lf 14429642899) (lf 3342701) (lf 14429642899) (lf 14429642899)) (node (lf 1515687) (lf 1135002771930857500) (lf 1515687) (lf 1515687)) (node (lf 136903762026649) (lf 12013142064) (lf 136903762026649) (lf 136903762026649)) (node (lf 2056403) (lf 8707908125872637149216) (lf 2056403) (lf 2056403))) (node (node (lf 52229017165851) (lf 136352529055772) (lf 52229017165851) (lf 52229017165851)) (node (lf 11658900736126696718364) (lf 8412526032412612132894) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 53332690018337) (lf 738665111048454152) (lf 53332690018337) (lf 53332690018337)) (node (lf 68727329366077) (lf 15972810800) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10773132748219717271556) (lf 1026927930309902400) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8486466157489704943750) (lf 7896107279136445759534) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394278) (lf 108861181181966) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3219847) (lf 8560262136579375169606) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1215997190170861574) (lf 3408193) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 91277957943850287122169894) (lf 9371846792941266337816) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122610110881991) (lf 98415820800014) (lf 122610110881991) (lf 122610110881991)) (node (lf 140203907735783) (lf 120956614574106) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 84628054252200188107210760) (lf 3449251) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3825639449) (lf 1080966172666970140) (lf 3825639449) (lf 3825639449)) (node (lf 16846151899) (lf 2023504) (lf 16846151899) (lf 16846151899)) (node (lf 16980582645) (lf 120957285662756) (lf 16980582645) (lf 16980582645))) (node (node (lf 105014032031887) (lf 878300894658461736) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523358271) (lf 9298239963929923944478) (lf 8523358271) (lf 8523358271)) (node (lf 1013431976714764448) (lf 1071931485487235080) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 16980484285) (lf 1062977062656868400) (lf 16980484285) (lf 16980484285))) (node (node (lf 11342766243) (lf 1008922877850550356) (lf 11342766243) (lf 11342766243)) (node (lf 128106595147913) (lf 8855464075059188760628) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129454227497) (lf 8560262105793049591822) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260687) (lf 8191345279398627213400) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1335431) (lf 3211553) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678582280) (lf 1035953271707844708) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 13893165199) (lf 8265105225299742343240) (lf 13893165199) (lf 13893165199)) (node (lf 132506789388457) (lf 1044916484390125588) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 46732801122323) (lf 3375445) (lf 46732801122323) (lf 46732801122323)) (node (lf 434227) (lf 1008893184392282140) (lf 434227) (lf 434227)) (node (lf 66526426882073) (lf 98416626106394) (lf 66526426882073) (lf 66526426882073)) (node (lf 62129856716849) (lf 738678305187987488) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7969822190145161576584) (lf 878294296514854936) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33539064422427) (lf 1117009263874179100) (lf 33539064422427) (lf 33539064422427)) (node (lf 138553499295956) (lf 16577839214) (lf 138553499295956) (lf 138553499295956)) (node (lf 13872496543863466164312) (lf 120957688315946) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 53330676293657) (lf 1026927929101942830) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738221944865) (lf 9298059825442386935848) (lf 35738221944865) (lf 35738221944865)) (node (lf 134706081112293) (lf 8560262102494514708488) (lf 134706081112293) (lf 134706081112293)) (node (lf 17114833145) (lf 127556637229126) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 10134560903) (lf 3244331) (lf 10134560903) (lf 10134560903)) (node (lf 163830319898658) (lf 783709901133414424) (lf 163830319898658) (lf 163830319898658)) (node (lf 1744981) (lf 9372062992111659581512) (lf 1744981) (lf 1744981)) (node (lf 15906726059) (lf 999880487445594132) (lf 15906726059) (lf 15906726059))) (node (node (lf 954862087250813074) (lf 3342687) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 6936804533563976614036) (lf 1080956277062172700) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441764505) (lf 16577232932) (lf 119311441764505) (lf 119311441764505)) (node (lf 1007699) (lf 891800692518862880) (lf 1007699) (lf 1007699))) (node (node (lf 33537319477275) (lf 107213658325020) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738222026781) (lf 1117019159478976540) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202699579551) (lf 8191020976244990836744) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114833147) (lf 8191345254109859774506) (lf 17114833147) (lf 17114833147))) (node (node (lf 2617548835) (lf 1144021519816441908) (lf 2617548835) (lf 2617548835)) (node (lf 1468229559387750471) (lf 9150611973642008690728) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 61029808136231) (lf 7969732108252646506510) (lf 61029808136231) (lf 61029808136231)) (node (lf 16712081633) (lf 129757136912476) (lf 16712081633) (lf 16712081633)))) (node (node (node (lf 10268778631) (lf 3408183) (lf 10268778631) (lf 10268778631)) (node (lf 1548453) (lf 8855247886883911794712) (lf 1548453) (lf 1548453)) (node (lf 990910679573217428) (lf 12013600776) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16980484325) (lf 8707628899397204787226) (lf 16980484325) (lf 16980484325))) (node (node (lf 7895918115861830975622) (lf 3285391) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466535) (lf 963869282075574300) (lf 1466535) (lf 1466535)) (node (lf 136903761928345) (lf 135804584968240) (lf 136903761928345) (lf 136903761928345)) (node (lf 9224480056518695862450) (lf 11006246948) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52229017165839) (lf 878297595452440606) (lf 52229017165839) (lf 52229017165839)) (node (lf 12685107381) (lf 7379562407478526738462) (lf 12685107381) (lf 12685107381)) (node (lf 53332555735073) (lf 8707601867903835865096) (lf 53332555735073) (lf 53332555735073)) (node (lf 14020088513050675216444) (lf 999907975236206640) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10773348927599102173188) (lf 1135014321366990912) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 44535120453641) (lf 9150485876150976970798) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129454243941) (lf 122055320911886) (lf 62129454243941) (lf 62129454243941)) (node (lf 3514795) (lf 8707863110767084290118) (lf 3514795) (lf 3514795)))) (node (node (node (lf 927837191354310790) (lf 3547567) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 131403384971407) (lf 8265105198911463276568) (lf 131403384971407) (lf 131403384971407)) (node (lf 122609976533143) (lf 1062947927880466446) (lf 122609976533143) (lf 122609976533143)) (node (lf 140203773485287) (lf 130852219371546) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 119307817394327) (lf 3187075) (lf 119307817394327) (lf 119307817394327)) (node (lf 8120705081) (lf 1008911876090232860) (lf 8120705081) (lf 8120705081)) (node (lf 9224371956933029675162) (lf 16577658968) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549861) (lf 130852890460196) (lf 16980549861) (lf 16980549861))) (node (node (lf 122608365592719) (lf 954870334661230632) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341871) (lf 6862999535715749363752) (lf 8523341871) (lf 8523341871)) (node (lf 15369789603) (lf 9127460872) (lf 15369789603) (lf 15369789603)) (node (lf 139104127525053) (lf 118759872987196) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11745419427) (lf 1117009268907638868) (lf 11745419427) (lf 11745419427)) (node (lf 127556839325832) (lf 7896107285733515526202) (lf 127556839325832) (lf 127556839325832)) (node (lf 66528037642313) (lf 693635711844433940) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195157) (lf 8781650099156684619868) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597603) (lf 3326241) (lf 1597603) (lf 1597603)) (node (lf 101716168319113) (lf 1144039662764933220) (lf 101716168319113) (lf 101716168319113)) (node (lf 1071978770998018190) (lf 8855446071655795523656) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136905372803273) (lf 108861583835156) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 46732801187861) (lf 3408215) (lf 46732801187861) (lf 46732801187861)) (node (lf 1532083) (lf 1134993975837704220) (lf 1532083) (lf 1532083)) (node (lf 66526426865737) (lf 1044933530176258074) (lf 66526426865737) (lf 66526426865737)) (node (lf 62129454063665) (lf 87966299324448) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1270031589472165906) (lf 878307490654584856) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 103916399583387) (lf 1117010363385823260) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701855) (lf 129754385449040) (lf 69825498701855) (lf 69825498701855)) (node (lf 13872496543862660726840) (lf 130853293113386) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10625756967207516225560) (lf 1135014320159031342) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 11806208975238779502624) (lf 8855392010868080934952) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 9003074085041039229092) (lf 81373390077966) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 17114800369) (lf 14764703824) (lf 17114800369) (lf 17114800369)))) (node (node (node (lf 13355835527) (lf 3457327) (lf 13355835527) (lf 13355835527)) (node (lf 11745452195) (lf 963853888912588824) (lf 11745452195) (lf 11745452195)) (node (lf 12544200349672429731860) (lf 9150593983432754987092) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 15772442795) (lf 8560280123490093989908) (lf 15772442795) (lf 15772442795))) (node (node (lf 2080579607) (lf 3424613) (lf 2080579607) (lf 2080579607)) (node (lf 9002857884217955877012) (lf 837765192095219740) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136903762043081) (lf 12013879338) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023669) (lf 1044923081460154400) (lf 2023669) (lf 2023669))) (node (node (lf 51131384569883) (lf 107215269134364) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860061) (lf 1135043453861691420) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918371161129118) (lf 693629114774667272) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17114816747) (lf 1062952873400696880) (lf 17114816747) (lf 17114816747))) (node (node (lf 11476967587) (lf 1035935129162006586) (lf 11476967587) (lf 11476967587)) (node (lf 127008023060679) (lf 9298239969427482083368) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407277777095) (lf 891790796242944014) (lf 131407277777095) (lf 131407277777095)) (node (lf 1144052860462170336) (lf 130856782774366) (lf 1144052860462170336) (lf 1144052860462170336)))) (node (node (node (lf 13490135177) (lf 3359035) (lf 13490135177) (lf 13490135177)) (node (lf 129754989936804) (lf 9297996766251510611992) (lf 129754989936804) (lf 129754989936804)) (node (lf 1761367) (lf 999897532694511624) (lf 1761367) (lf 1761367)) (node (lf 62129856897071) (lf 1044919782925008922) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 18143619751945) (lf 3482023) (lf 18143619751945) (lf 18143619751945)) (node (lf 2023615) (lf 1080962874132037660) (lf 2023615) (lf 2023615)) (node (lf 9150562459341049888920) (lf 972880885618245692) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 8121131093) (lf 999889283538354212) (lf 8121131093) (lf 8121131093))) (node (node (lf 88521357615255) (lf 963877533244899358) (lf 88521357615255) (lf 88521357615255)) (node (lf 139101174472885) (lf 8265042151815214858270) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101321437) (lf 8117333079141820743688) (lf 15101321437) (lf 15101321437)) (node (lf 16980599005) (lf 122052099571760) (lf 16980599005) (lf 16980599005))) (node (node (lf 15369314469) (lf 1008916280780783688) (lf 15369314469) (lf 15369314469)) (node (lf 57730333810761) (lf 9150666020136072118318) (lf 57730333810761) (lf 57730333810761)) (node (lf 66528037642343) (lf 891790796914212878) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211529) (lf 1062968266563715152) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1319049) (lf 3260743) (lf 1319049) (lf 1319049)) (node (lf 1071961176664260774) (lf 8855464059666025971736) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061472918) (lf 16577101844) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9372026984762366017742) (lf 972862187813601306) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 119307817394325) (lf 3416479) (lf 119307817394325) (lf 119307817394325)) (node (lf 12953526453) (lf 963880277192015900) (lf 12953526453) (lf 12953526453)) (node (lf 8389402717) (lf 14899634270) (lf 8389402717) (lf 8389402717)) (node (lf 16443547829) (lf 999889283538616356) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191210140627843104910) (lf 1035935127954047016) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575583) (lf 7084387486198430908456) (lf 12953575583) (lf 12953575583)) (node (lf 8634112179769926238370) (lf 127552476479496) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 14093884496544902529118) (lf 129754989428796) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8486285992611741450374) (lf 1026938375871692886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695939) (lf 9298059835337991585850) (lf 1695939) (lf 1695939)) (node (lf 132506789404901) (lf 738671705970737172) (lf 132506789404901) (lf 132506789404901)) (lf 3375385))))) (node (node (node (node (node (lf 155653) (lf 3162395) (lf 155653) (lf 155653)) (node (lf 57727649128485) (lf 1144031966183538774) (lf 57727649128485) (lf 57727649128485)) (node (lf 1925339) (lf 8412616123096857378880) (lf 1925339) (lf 1925339)) (node (lf 132506789404873) (lf 93468420816916) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10403094675) (lf 3539273) (lf 10403094675) (lf 10403094675)) (node (lf 62125695688745) (lf 783713199668314140) (lf 62125695688745) (lf 62125695688745)) (node (lf 66526426882133) (lf 1044933529773604884) (lf 66526426882133) (lf 66526426882133)) (node (lf 9372022478413690945710) (lf 1071941381092147226) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 119307817394313) (lf 3408255) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953526425) (lf 1117002666804314140) (lf 12953526425) (lf 12953526425)) (node (lf 123709890978005) (lf 16577790056) (lf 123709890978005) (lf 123709890978005)) (node (lf 974951) (lf 891806189405732906) (lf 974951) (lf 974951))) (node (node (lf 35736342749213) (lf 878300895061114926) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819226783) (lf 7822320299542938452008) (lf 12819226783) (lf 12819226783)) (node (lf 64328745918501) (lf 8560181037701221892104) (lf 64328745918501) (lf 64328745918501)) (node (lf 17114816735) (lf 8560280145480326545468) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 1105927) (lf 3309861) (lf 1105927) (lf 1105927)) (node (lf 1044936279962468516) (lf 1117024662070427760) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14430150867) (lf 9150611991234194735176) (lf 14430150867) (lf 14430150867)) (node (lf 9150666052579048063144) (lf 127553281785876) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 83418980840616371656237060) (lf 3195229) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 33538661720085) (lf 864783491727163420) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769369) (lf 16577200160) (lf 66526963769369) (lf 66526963769369)) (node (lf 16175194345) (lf 10738073632) (lf 16175194345) (lf 16175194345))) (node (node (lf 120409073901723) (lf 1026927927625547800) (lf 120409073901723) (lf 120409073901723)) (node (lf 7010609527555859234970) (lf 1135030259721961500) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123710025195735) (lf 1044957171353976926) (lf 123710025195735) (lf 123710025195735)) (node (lf 16711884985) (lf 972870983906623530) (lf 16711884985) (lf 16711884985))) (node (node (lf 12953329823) (lf 954870335466537012) (lf 12953329823) (lf 12953329823)) (node (lf 12953526433) (lf 9150548923247225389096) (lf 12953526433) (lf 12953526433)) (node (lf 1892455) (lf 8707556835206096961550) (lf 1892455) (lf 1892455)) (node (lf 17114603713) (lf 120960775323736) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 40134926082057) (lf 3309873) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167055019) (lf 8264852997332330070040) (lf 129205167055019) (lf 129205167055019)) (node (lf 121510599237843) (lf 9150621013826612281444) (lf 121510599237843) (lf 121510599237843)) (node (lf 1639378441600868452) (lf 8560009910810986151962) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 10268893319) (lf 3539303) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123072213014) (lf 1008901980485435420) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123709622493337) (lf 135802302988336) (lf 123709622493337) (lf 123709622493337)) (node (lf 2056439) (lf 8707854082677108604960) (lf 2056439) (lf 2056439))) (node (node (lf 1302559) (lf 125357412614172) (lf 1302559) (lf 1302559)) (node (lf 11658630518499585720348) (lf 7379481342685233922078) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 53332690051153) (lf 738665108900970504) (lf 53332690051153) (lf 53332690051153)) (node (lf 9372081034554964132026) (lf 14898937904) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8338730055520019054755) (lf 954870336271843392) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7896134315035445444742) (lf 7379562416274619760686) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 127008828350631) (lf 7305757407988951777294) (lf 127008828350631) (lf 127008828350631)) (node (lf 1135043461647171776) (lf 1044943972181082182) (lf 1135043461647171776) (lf 1135043461647171776)))) (node (node (node (lf 148436083138566) (lf 3309885) (lf 148436083138566) (lf 148436083138566)) (node (lf 34637904994319) (lf 8265042148516679974936) (lf 34637904994319) (lf 34637904994319)) (node (lf 103367511405016791359471638) (lf 846775145766289422) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1648386740367253550) (lf 108861986488346) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 84626873552489231146975240) (lf 3375481) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1515577) (lf 963872580610506780) (lf 1515577) (lf 1515577)) (node (lf 16846135515) (lf 13289021510) (lf 16846135515) (lf 16846135515)) (node (lf 7852564565) (lf 108862657576996) (lf 7852564565) (lf 7852564565))) (node (node (lf 122608365609119) (lf 1135014319085289502) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592315) (lf 9371846796239801221150) (lf 4362592315) (lf 4362592315)) (node (lf 123709890961569) (lf 999873890375565320) (lf 123709890961569) (lf 123709890961569)) (node (lf 16980549853) (lf 1044956066809086000) (lf 16980549853) (lf 16980549853))) (node (node (lf 3154452519) (lf 1135017070347386952) (lf 3154452519) (lf 3154452519)) (node (lf 12101532535098593320968) (lf 7896107282434980642868) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 57731273269289) (lf 999877188910710798) (lf 57731273269289) (lf 57731273269289)) (node (lf 3162383) (lf 1062977062656868432) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286739) (lf 3293467) (lf 286739) (lf 286739)) (node (lf 89464347826477860678582308) (lf 1117015865977405536) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 893021) (lf 8265096218100487585864) (lf 893021) (lf 893021)) (node (lf 128108608430249) (lf 891794094777827348) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7748434236364146507923) (lf 3260753) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1369155862660497448) (lf 900806791724777500) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 53332287348761) (lf 846775146571595802) (lf 53332287348761) (lf 53332287348761)) (node (lf 62129856946225) (lf 8560289133987883630618) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7969714099905612644488) (lf 3539327) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16711622809) (lf 1008922871206674460) (lf 16711622809) (lf 16711622809)) (node (lf 123160135155924) (lf 16577822828) (lf 123160135155924) (lf 123160135155924)) (node (lf 2023655) (lf 108863060230186) (lf 2023655) (lf 2023655))) (node (node (lf 35736342732825) (lf 954870335063883822) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738356260897) (lf 8486403086197690269736) (lf 35738356260897) (lf 35738356260897)) (node (lf 13134604257418583777316) (lf 1044909887320621064) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 17114587327) (lf 118760544075846) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 4764803079) (lf 3522857) (lf 4764803079) (lf 4764803079)) (node (lf 1044936279962452104) (lf 1144050657881211000) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14430134419) (lf 9371981927318366765128) (lf 14430134419) (lf 14430134419)) (node (lf 16040960235) (lf 8560181044298291658772) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136316053) (lf 3277151) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973625493) (lf 1008898681950502940) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622509781) (lf 806237802793877540) (lf 123709622509781) (lf 123709622509781)) (node (lf 958563) (lf 127554087092256) (lf 958563) (lf 958563))) (node (node (lf 119859250946194) (lf 1135014318682636312) (lf 119859250946194) (lf 119859250946194)) (node (lf 9224227823600260169882) (lf 1135032458745249820) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202833862815) (lf 78074452492296) (lf 140202833862815) (lf 140202833862815)) (node (lf 8523849851) (lf 1062942977796210730) (lf 8523849851) (lf 8523849851))) (node (node (lf 123708011454617) (lf 1080971125033140276) (lf 123708011454617) (lf 123708011454617)) (node (lf 1859779) (lf 9298167911833444024360) (lf 1859779) (lf 1859779)) (node (lf 61029942616103) (lf 90169483231246) (lf 61029942616103) (lf 61029942616103)) (node (lf 16980517089) (lf 130856380121176) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 79791760605869319544422404) (lf 3506485) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1548459) (lf 8412471985918548705304) (lf 1548459) (lf 1548459)) (node (lf 134704738771093) (lf 9150666050922397696102) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104396091621) (lf 738675006653104154) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10671546503) (lf 3162479) (lf 10671546503) (lf 10671546503)) (node (lf 1515671) (lf 1144009971319816220) (lf 1515671) (lf 1515671)) (node (lf 136904298930377) (lf 16576544816) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056371) (lf 93469494558756) (lf 2056371) (lf 2056371))) (node (node (lf 18144022421519) (lf 138551552344092) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557187765) (lf 8855247890182446678046) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332689952801) (lf 8117306057544056471560) (lf 53332689952801) (lf 53332689952801)) (node (lf 68726792364093) (lf 108857020432432) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10773348927599102173218) (lf 1035935129564659776) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1646665) (lf 8265042160611307880494) (lf 1646665) (lf 1646665)) (node (lf 9076843046387410583718) (lf 9530114062) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227907) (lf 8560280150977884684358) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10671480967) (lf 3440961) (lf 10671480967) (lf 10671480967)) (node (lf 91277957943850287122137102) (lf 7896161310237346398232) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122610110881943) (lf 135799216144398) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192058063) (lf 122056126218266) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 88520954929301) (lf 3473785) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120639541) (lf 1116994970222805020) (lf 8120639541) (lf 8120639541)) (node (lf 14967070875) (lf 14496235571) (lf 14967070875) (lf 14967070875)) (node (lf 16712114405) (lf 122056797306916) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606218076303) (lf 878304193193394216) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341791) (lf 6862972514117985091624) (lf 4228341791) (lf 4228341791)) (node (lf 6913040483) (lf 103363220307976) (lf 6913040483) (lf 6913040483)) (node (lf 16980353213) (lf 1071984262045827120) (lf 16980353213) (lf 16980353213))) (node (node (lf 11745435815) (lf 1026937276360065108) (lf 11745435815) (lf 11745435815)) (node (lf 128107668906121) (lf 9150611980239078457396) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500738633) (lf 8560289127390813863950) (lf 66527500738633) (lf 66527500738633)) (node (lf 3293455) (lf 8560289168072744091736) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1597575) (lf 3244321) (lf 1597575) (lf 1597575)) (node (lf 92919941079177) (lf 1080989267981631588) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040845519) (lf 8412679177889687191624) (lf 16040845519) (lf 16040845519)) (node (lf 136904835899593) (lf 1062930883168043028) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 29139004497941) (lf 3391829) (lf 29139004497941) (lf 29139004497941)) (node (lf 483379) (lf 1026907583170199580) (lf 483379) (lf 483379)) (node (lf 53332287332425) (lf 135800021450778) (lf 53332287332425) (lf 53332287332425)) (node (lf 62129722695761) (lf 93469226123296) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7969822190145161560200) (lf 878297595049787416) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 94905178124558541550665770) (lf 1144030862041055260) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1826911) (lf 108863664291910) (lf 1826911) (lf 1826911)) (node (lf 13872496543863466164280) (lf 122057199960106) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10625612834976808796184) (lf 1035935128356700206) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35737953509409) (lf 9371846801737359360040) (lf 35737953509409) (lf 35737953509409)) (node (lf 130307766132901) (lf 8560280116893024223240) (lf 130307766132901) (lf 130307766132901)) (node (lf 17114833137) (lf 129755660517446) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 11208302727) (lf 3260715) (lf 11208302727) (lf 11208302727)) (node (lf 163831125229611) (lf 810731499300290584) (lf 163831125229611) (lf 163831125229611)) (node (lf 64327672078421) (lf 9372081006510169096264) (lf 64327672078421) (lf 64327672078421)) (node (lf 16040943843) (lf 1044916484390387732) (lf 16040943843) (lf 16040943843))) (node (node (lf 116560313360530) (lf 3490145) (lf 116560313360530) (lf 116560313360530)) (node (lf 9002857885867424759972) (lf 1116985074618007580) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509769) (lf 1062947929356861476) (lf 123709622509769) (lf 123709622509769)) (node (lf 811091) (lf 972865486348484640) (lf 811091) (lf 811091))) (node (node (lf 51129505521691) (lf 107214061027356) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723839311931) (lf 1117024657037197340) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161194702) (lf 6051225685288554807304) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16980599019) (lf 8560280135584721895466) (lf 16980599019) (lf 16980599019))) (node (node (lf 2885984291) (lf 878307492936286266) (lf 2885984291) (lf 2885984291)) (node (lf 1468220762355195910) (lf 8855473075661373751336) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 108203214782563847118798886) (lf 93468018163726) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 16712081601) (lf 130856648556636) (lf 16712081601) (lf 16712081601)))) (node (node (node (lf 11342520455) (lf 3424567) (lf 11342520455) (lf 11342520455)) (node (lf 15906349221) (lf 9150395792063801491480) (lf 15906349221) (lf 15906349221)) (node (lf 1098997070630109332) (lf 16577003528) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1135039063399416036) (lf 10335158298) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1253401) (lf 3309935) (lf 1253401) (lf 1253401)) (node (lf 1466519) (lf 1008905279020367900) (lf 1466519) (lf 1466519)) (node (lf 9150593986187843240136) (lf 129754385449008) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 2007157) (lf 891802890870849572) (lf 2007157) (lf 2007157))) (node (node (lf 17044242358287) (lf 878307491057238046) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100906021045) (lf 7822284265248361283614) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332287299617) (lf 6936741458422261956616) (lf 53332287299617) (lf 53332287299617)) (node (lf 14020088513050138345532) (lf 1044943972181000240) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12148056227) (lf 1144021520621748288) (lf 12148056227) (lf 12148056227)) (node (lf 57730333745223) (lf 9371846805035894243374) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500755045) (lf 127552879132686) (lf 66527500755045) (lf 66527500755045)) (node (lf 3547567) (lf 990910671452045392) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1171593) (lf 3162439) (lf 1171593) (lf 1171593)) (node (lf 131403384938639) (lf 9150548914451132366872) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061571270) (lf 1112518859862933518) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 131407411994799) (lf 8117459189826991996954) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 119307280507017) (lf 3219847) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825541145) (lf 1080969471201902620) (lf 3825541145) (lf 3825541145)) (node (lf 1810525) (lf 14764703795) (lf 1810525) (lf 1810525)) (node (lf 16980549845) (lf 891802891542118436) (lf 16980549845) (lf 16980549845))) (node (node (lf 7010483411371519295630) (lf 963877533915988008) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341855) (lf 7084360464600666636328) (lf 8523341855) (lf 8523341855)) (node (lf 15772475619) (lf 118756383326216) (lf 15772475619) (lf 15772475619)) (node (lf 9335178535360133824700) (lf 120958896275516) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15503515811) (lf 1135023667417153620) (lf 15503515811) (lf 15503515811)) (node (lf 1044953874296258696) (lf 8265042167208377647162) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 66528037642281) (lf 8559982885914686996500) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227925) (lf 8781695135152958406748) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 106663500726406) (lf 3178789) (lf 106663500726406) (lf 106663500726406)) (node (lf 128105521160357) (lf 1080990367493259366) (lf 128105521160357) (lf 128105521160357)) (node (lf 62128917192777) (lf 9150593976835685220424) (lf 62128917192777) (lf 62128917192777)) (node (lf 136905372803241) (lf 9932767252) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 83417800140907063963435012) (lf 3424599) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466531) (lf 1144001175226662940) (lf 1466531) (lf 1466531)) (node (lf 48933972287513) (lf 1062947928685772826) (lf 48933972287513) (lf 48933972287513)) (node (lf 13577312605488510992432) (lf 103364830920736) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1270046982769180699) (lf 900827138058944536) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 138001394393259) (lf 1144031961552699420) (lf 138001394393259) (lf 138001394393259)) (node (lf 69825364418591) (lf 135805524607056) (lf 69825364418591) (lf 69825364418591)) (node (lf 16712114409) (lf 891806190077001770) (lf 16712114409) (lf 16712114409))) (node (node (lf 10625756967207516209176) (lf 1144021519413788718) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 11806208975238511067168) (lf 9150539916047970631720) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1062977070778040484) (lf 666610815545278478) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 17114800353) (lf 14898937936) (lf 17114800353) (lf 17114800353)))) (node (node (node (lf 13355901063) (lf 3178801) (lf 13355901063) (lf 13355901063)) (node (lf 12550791339) (lf 1026904284635299864) (lf 12550791339) (lf 12550791339)) (node (lf 102762974726248130400632852) (lf 9150593984532266614870) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846250155) (lf 8707854076080038838292) (lf 16846250155) (lf 16846250155))) (node (node (lf 5838675991) (lf 3457381) (lf 5838675991) (lf 5838675991)) (node (lf 516153) (lf 864786790262095900) (lf 516153) (lf 516153)) (node (lf 119311441666201) (lf 98417699848234) (lf 119311441666201) (lf 119311441666201)) (node (lf 2056437) (lf 1071944679627030560) (lf 2056437) (lf 2056437))) (node (node (lf 33537319477269) (lf 109964249595932) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738221977629) (lf 1144050653250650140) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918370892693662) (lf 8559982879317617229832) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 17114816731) (lf 13288128560) (lf 17114816731) (lf 17114816731))) (node (node (lf 15235063971) (lf 1080971125435793466) (lf 15235063971) (lf 15235063971)) (node (lf 127007083520135) (lf 7084360467899201519662) (lf 127007083520135) (lf 127007083520135)) (node (lf 131407277777063) (lf 78070694674446) (lf 131407277777063) (lf 131407277777063)) (node (lf 1144052860462170304) (lf 129757942218856) (lf 1144052860462170304) (lf 1144052860462170304)))) (node (node (node (lf 13490266249) (lf 3391803) (lf 13490266249) (lf 13490266249)) (node (lf 1433647) (lf 8412580072309605793816) (lf 1433647) (lf 1433647)) (node (lf 52232775721031) (lf 1112518859460280328) (lf 52232775721031) (lf 52232775721031)) (node (lf 69826572574767) (lf 1062934181702926362) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 31338296188949) (lf 3539313) (lf 31338296188949) (lf 31338296188949)) (node (lf 1368215) (lf 1135006070465789980) (lf 1368215) (lf 1368215)) (node (lf 9150593986187843141784) (lf 999902483382517820) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8121131061) (lf 1062939679261065252) (lf 8121131061) (lf 8121131061))) (node (node (lf 105014166282395) (lf 1008913529518686238) (lf 105014166282395) (lf 105014166282395)) (node (lf 16980123837) (lf 8412616104405159706654) (lf 16980123837) (lf 16980123837)) (node (lf 123710025212065) (lf 8560054936911655288840) (lf 123710025212065) (lf 123710025212065)) (node (lf 16980598973) (lf 127550328799280) (lf 16980598973) (lf 16980598973))) (node (node (lf 125906229469349) (lf 1026930679290298440) (lf 125906229469349) (lf 125906229469349)) (node (lf 48933703852041) (lf 9298239972726016966702) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129454243913) (lf 7969885230639977381902) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227913) (lf 1071975465952673872) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10738581640) (lf 3293511) (lf 10738581640) (lf 10738581640)) (node (lf 1071952929991475342) (lf 9150611964845915668504) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076798001593970114710) (lf 98416223453204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372026984762366017710) (lf 990876586591518746) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 101715094446217) (lf 3441021) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622761) (lf 1008916274136809500) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057693) (lf 16577708126) (lf 68725987057693) (lf 68725987057693)) (node (lf 16443416757) (lf 1044925280483409956) (lf 16443416757) (lf 16443416757))) (node (node (lf 8191210140627843072142) (lf 1080971124227833896) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114341567) (lf 7379535391378320605224) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 129751499767816) (lf 1876069) (lf 1876069)) (node (lf 14093884496544902529086) (lf 130854501072956) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1384489) (lf 1035945575126450262) (lf 1384489) (lf 1384489)) (node (lf 1794255) (lf 9371846811632964010042) (lf 1794255) (lf 1794255)) (node (lf 136904835916005) (lf 90169885884436) (lf 136904835916005) (lf 136904835916005)) (lf 3408153))))) (node (node (node (node (node (lf 286725) (lf 3195163) (lf 286725) (lf 286725)) (node (lf 57727112224777) (lf 1026943873429831776) (lf 57727112224777) (lf 57727112224777)) (node (lf 128657491869890) (lf 9150485886046581620800) (lf 128657491869890) (lf 128657491869890)) (node (lf 132506789404841) (lf 7305676346494193844244) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14161191059) (lf 3178833) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446959) (lf 810734797835190300) (lf 62126769446959) (lf 62126769446959)) (node (lf 48934106603545) (lf 1062947928283119636) (lf 48934106603545) (lf 48934106603545)) (node (lf 1974385) (lf 8707836064980064206874) (lf 1974385) (lf 1974385))) (node (node (lf 119309428072601) (lf 3441023) (lf 119309428072601) (lf 119309428072601)) (node (lf 16711688377) (lf 1135017065582231580) (lf 16711688377) (lf 16711688377)) (node (lf 139103053766869) (lf 15838576691) (lf 139103053766869) (lf 139103053766869)) (node (lf 974935) (lf 93463857463338) (lf 974935) (lf 974935))) (node (node (lf 35736342749209) (lf 878304193596047406) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325167) (lf 7896107275837910876200) (lf 17114325167) (lf 17114325167)) (node (lf 13134604257418583777378) (lf 972852292208951304) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 17114816703) (lf 8707908141265799938108) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 1006706695) (lf 3326245) (lf 1006706695) (lf 1006706695)) (node (lf 1044928033423917192) (lf 1135039060579942512) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14698586323) (lf 9371972920119112007752) (lf 14698586323) (lf 14698586323)) (node (lf 9150634525732254580904) (lf 129752305074196) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 99516071190675) (lf 3162463) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337380) (lf 900812289282998300) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526426767385) (lf 98417028759584) (lf 66526426767385) (lf 66526426767385)) (node (lf 16175177961) (lf 118757993938976) (lf 16175177961) (lf 16175177961))) (node (node (lf 102265185853586) (lf 1035935126880305176) (lf 102265185853586) (lf 102265185853586)) (node (lf 9224227824150620029098) (lf 1144037459110920220) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140202833862871) (lf 1062971569863491678) (lf 140202833862871) (lf 140202833862871)) (node (lf 136904835801273) (lf 990885382684540970) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15100813471) (lf 963877534721294388) (lf 15100813471) (lf 15100813471)) (node (lf 869299194305118368) (lf 8412724196293774934056) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 61029942616163) (lf 87970459942926) (lf 61029942616163) (lf 61029942616163)) (node (lf 16980582641) (lf 122060286967896) (lf 16980582641) (lf 16980582641)))) (node (node (node (lf 9740061028098481635332) (lf 3326257) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1053944579064422562) (lf 8412426949922274918424) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 121510330785941) (lf 9150666049822886068324) (lf 121510330785941) (lf 121510330785941)) (node (lf 132507057873125) (lf 8707583863400931000346) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 14429659287) (lf 3195245) (lf 14429659287) (lf 14429659287)) (node (lf 1515699) (lf 1080959575597105180) (lf 1515699) (lf 1515699)) (node (lf 136903762026697) (lf 1466416) (lf 136903762026697) (lf 136903762026697)) (node (lf 2023651) (lf 8560289137286418513952) (lf 2023651) (lf 2023651))) (node (node (lf 18144022454295) (lf 126456924258332) (lf 18144022454295) (lf 18144022454295)) (node (lf 11658900736126696767540) (lf 8855220868584682405918) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 53332690051105) (lf 6936714436824497684488) (lf 53332690051105) (lf 53332690051105)) (node (lf 2072701) (lf 15570108464) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 963877535526600768) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 8412580084404233699374) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 7969840194643703595022) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162371) (lf 1062958370958999622) (lf 3162371) (lf 3162371)))) (node (node (node (lf 148437156880390) (lf 3350935) (lf 148437156880390) (lf 148437156880390)) (node (lf 61026184060943) (lf 8855337958876459368472) (lf 61026184060943) (lf 61026184060943)) (node (lf 122610110882003) (lf 12013649934) (lf 122610110882003) (lf 122610110882003)) (node (lf 132507192090855) (lf 10335420442) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 84628054252200188107210772) (lf 3408249) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4362543157) (lf 1008908577555300380) (lf 4362543157) (lf 4362543157)) (node (lf 14832853147) (lf 16577511494) (lf 14832853147) (lf 14832853147)) (node (lf 7852564533) (lf 11006509092) (lf 7852564533) (lf 7852564533))) (node (node (lf 87421577519247) (lf 1144021518340046878) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592303) (lf 8265096195010743402526) (lf 4362592303) (lf 4362592303)) (node (lf 15101304993) (lf 1044909887320358920) (lf 15101304993) (lf 15101304993)) (node (lf 16980549821) (lf 1044957166320730160) (lf 16980549821) (lf 16980549821))) (node (node (lf 6912548903) (lf 1144024269602144328) (lf 6912548903) (lf 6912548903)) (node (lf 128107668906183) (lf 8855337974269622157364) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642341) (lf 1044913185855504398) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211535) (lf 1071984262045827152) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1161947396767268868) (lf 3326235) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 89464347790445215167578120) (lf 1135030264486920288) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 14966972615) (lf 9150539933640156676168) (lf 14966972615) (lf 14966972615)) (node (lf 136905372803301) (lf 81369229557780) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1220629) (lf 3293521) (lf 1220629) (lf 1220629)) (node (lf 1369155863667154990) (lf 954849988058529820) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 66526426882121) (lf 12013748250) (lf 66526426882121) (lf 66526426882121)) (node (lf 62129856913489) (lf 8707908122574102265882) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7969822190145161576596) (lf 107212584484888) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9150449853405299277976) (lf 1026937269984591900) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 138553499295962) (lf 15972810803) (lf 138553499295962) (lf 138553499295962)) (node (lf 2023639) (lf 11409162282) (lf 2023639) (lf 2023639))) (node (node (lf 53328528777241) (lf 963877534318641198) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738356162593) (lf 8855337967672552390696) (lf 35738356162593) (lf 35738356162593)) (node (lf 130307766132963) (lf 1062924286098538504) (lf 130307766132963) (lf 130307766132963)) (node (lf 140204578824415) (lf 120959567364166) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1543626759) (lf 3162411) (lf 1543626759) (lf 1543626759)) (node (lf 1400875) (lf 1144052856904466556) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 9150666034429723279432) (lf 14698569875) (lf 14698569875)) (node (lf 15906726115) (lf 972858889278717972) (lf 15906726115) (lf 15906726115))) (node (node (lf 98966248267922) (lf 3293535) (lf 98966248267922) (lf 98966248267922)) (node (lf 134702859460757) (lf 1026913080728420380) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441764553) (lf 135800692277284) (lf 119311441764553) (lf 119311441764553)) (node (lf 958547) (lf 129753110380576) (lf 958547) (lf 958547))) (node (node (lf 981886983952621714) (lf 1144021517937393688) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1548349) (lf 1144039658134208540) (lf 1548349) (lf 1548349)) (node (lf 140202699612375) (lf 639585919246123016) (lf 140202699612375) (lf 140202699612375)) (node (lf 8389615675) (lf 1071950177185169450) (lf 8389615675) (lf 8389615675))) (node (node (lf 15101075617) (lf 1116999922052169780) (lf 15101075617) (lf 15101075617)) (node (lf 1630279) (lf 8486529186987256873000) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 7305649321597894688782) (lf 57731273252903) (lf 57731273252903)) (node (lf 16980517057) (lf 122060555403356) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 9740205152083657170950) (lf 3522869) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 15906349227) (lf 8855193843688383250456) (lf 15906349227) (lf 15906349227)) (node (lf 134705007206549) (lf 806237800914829320) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175177957) (lf 93468823470106) (lf 16175177957) (lf 16175177957))) (node (node (lf 14429708439) (lf 3211631) (lf 14429708439) (lf 14429708439)) (node (lf 2023609) (lf 864790088797028380) (lf 2023609) (lf 2023609)) (node (lf 123709622395033) (lf 118759269007408) (lf 123709622395033) (lf 123709622395033)) (node (lf 1859795) (lf 7305676355290286866468) (lf 1859795) (lf 1859795))) (node (node (lf 52229017165847) (lf 139651063988252) (lf 52229017165847) (lf 52229017165847)) (node (lf 12953559227) (lf 9297969747952281223198) (lf 12953559227) (lf 12953559227)) (node (lf 53332555800657) (lf 8191093033839028895752) (lf 53332555800657) (lf 53332555800657)) (node (lf 14020088513050675347548) (lf 972886377069330480) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10773348921001831055364) (lf 1080971125838446656) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 48933703852103) (lf 8412616113201252728878) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870067985174806694) (lf 118756785979406) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3318163) (lf 8707854103567829532742) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11745353871) (lf 3473729) (lf 11745353871) (lf 11745353871)) (node (lf 131403384971431) (lf 8265096191712208519192) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441649815) (lf 972875935332892686) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507192058031) (lf 127553684439066) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84122774184073) (lf 3506553) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543145) (lf 1135009369000722460) (lf 4362543145) (lf 4362543145)) (node (lf 14698569883) (lf 14496981080) (lf 14698569883) (lf 14698569883)) (node (lf 16712114389) (lf 127554355527716) (lf 16712114389) (lf 16712114389))) (node (node (lf 122608365592731) (lf 878307491728326696) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523341883) (lf 7379481348182792060968) (lf 8523341883) (lf 8523341883)) (node (lf 15504023779) (lf 8560136001704948105224) (lf 15504023779) (lf 15504023779)) (node (lf 139104664527069) (lf 108864268189756) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 11342766215) (lf 1035944475614822484) (lf 11342766215) (lf 11342766215)) (node (lf 127557845983430) (lf 9150666023434607001652) (lf 127557845983430) (lf 127557845983430)) (node (lf 66527500738601) (lf 8707908115977032499214) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326223) (lf 8707863120662688940120) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1335443) (lf 3277089) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 1117018065000661092) (lf 128104447402149) (lf 128104447402149)) (node (lf 14966972559) (lf 9150548940839411433544) (lf 14966972559) (lf 14966972559)) (node (lf 136904835899561) (lf 103364025614356) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 46731190542357) (lf 3490133) (lf 46731190542357) (lf 46731190542357)) (node (lf 417827) (lf 1080950779503951900) (lf 417827) (lf 417827)) (node (lf 66526963769429) (lf 972875936138199066) (lf 66526963769429) (lf 66526963769429)) (node (lf 62129722695729) (lf 765699902952259616) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 32437673631771) (lf 878300893584719896) (lf 32437673631771) (lf 32437673631771)) (node (lf 94905178124558541550665754) (lf 1008923970718318620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701911) (lf 122057803939920) (lf 69825498701911) (lf 69825498701911)) (node (lf 13872496543863466033208) (lf 127554758180906) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10625756950164884652056) (lf 1080971124630487086) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 11806208975238779568176) (lf 7896161319033439420456) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 134705812644005) (lf 8560289124092278980616) (lf 134705812644005) (lf 134705812644005)) (node (lf 17114833121) (lf 130855172161606) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 13355786375) (lf 3309867) (lf 13355786375) (lf 13355786375)) (node (lf 163831125205026) (lf 837753097467166744) (lf 163831125205026) (lf 163831125205026)) (node (lf 51133264076821) (lf 8265105231896812109908) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846282987) (lf 1062930883168305172) (lf 16846282987) (lf 16846282987))) (node (node (lf 116560313385109) (lf 3514795) (lf 116560313385109) (lf 116560313385109)) (node (lf 9002857885867424759956) (lf 1134999473395925020) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136904298930391) (lf 1112518861339328548) (lf 136904298930391) (lf 136904298930391)) (node (lf 811059) (lf 990879885126402080) (lf 811059) (lf 811059))) (node (node (lf 33537051025429) (lf 107214463729692) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064504349) (lf 1135039055815114780) (lf 33539064504349) (lf 33539064504349)) (node (lf 8265145767599913156766) (lf 6936669400828223897608) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 16980599003) (lf 12616958000) (lf 16980599003) (lf 16980599003))) (node (node (lf 6644080675) (lf 900827140340645946) (lf 6644080675) (lf 6644080675)) (node (lf 1468229558448218118) (lf 9150620980841263448104) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 131407277777123) (lf 765690007347609614) (lf 131407277777123) (lf 131407277777123)) (node (lf 16711950529) (lf 127558247841886) (lf 16711950529) (lf 16711950529)))) (node (node (node (lf 110511187370119) (lf 3473719) (lf 110511187370119) (lf 110511187370119)) (node (lf 1941669) (lf 8412553050711841521688) (lf 1941669) (lf 1941669)) (node (lf 1098999269653364884) (lf 98415418146824) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1957999) (lf 891797393312710682) (lf 1957999) (lf 1957999))) (node (node (lf 13745439023113) (lf 3342703) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564839) (lf 1026919677798285340) (lf 1564839) (lf 1564839)) (node (lf 8265118743802991411352) (lf 135805524607024) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 8389599349) (lf 90165322580004) (lf 8389599349) (lf 8389599349))) (node (node (lf 52228882915351) (lf 900827138461597726) (lf 52228882915351) (lf 52228882915351)) (node (lf 16980091067) (lf 8265006123018195828766) (lf 16980091067) (lf 16980091067)) (node (lf 12986944727638820388896) (lf 93467615510536) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 14020088509751603462204) (lf 1062958370958917680) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 125906229436579) (lf 954873085252239432) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166964745) (lf 8855446057362144362542) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731273498697) (lf 129751902421006) (lf 57731273498697) (lf 57731273498697)) (node (lf 3383707) (lf 999917870841004112) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1319055) (lf 3211591) (lf 1319055) (lf 1319055)) (node (lf 131404458745999) (lf 8855446045267516456984) (lf 131404458745999) (lf 131404458745999)) (node (lf 9076798002144061571222) (lf 846775146168942612) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140203773452495) (lf 8560181047596826542106) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 88520954912905) (lf 3375485) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120639529) (lf 1135012667535654940) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057749) (lf 14765416540) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980549813) (lf 8191246171619522560036) (lf 16980549813) (lf 16980549813))) (node (node (lf 8191075032088930599054) (lf 1008913530189774888) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575611) (lf 7379508369780556333096) (lf 12953575611) (lf 12953575611)) (node (lf 15504007331) (lf 120955406614536) (lf 15504007331) (lf 15504007331)) (node (lf 2089087) (lf 122058407919676) (lf 2089087) (lf 2089087))) (node (node (lf 11745419399) (lf 1144030866671910996) (lf 11745419399) (lf 11745419399)) (node (lf 1044953874296258696) (lf 8412616119798322495546) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129453998121) (lf 87970862596116) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277077) (lf 8707908159957497610334) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1409359877) (lf 3195173) (lf 1409359877) (lf 1409359877)) (node (lf 128104447385737) (lf 1117019164512288870) (lf 128104447385737) (lf 128104447385737)) (node (lf 1513271053890756680) (lf 9371954905720602493000) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132506789159081) (lf 118757188632596) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 83418980732527781374738436) (lf 3490135) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466515) (lf 783718697226534940) (lf 1466515) (lf 1466515)) (node (lf 66526426865689) (lf 1112518860668239898) (lf 66526426865689) (lf 66526426865689)) (node (lf 13577312605488242360368) (lf 7969840204539308245024) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1270046982634954770) (lf 954870333587488792) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 138001394393243) (lf 1026943867054456860) (lf 138001394393243) (lf 138001394393243)) (node (lf 1576329145255452758) (lf 999917876545306712) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 16712114393) (lf 7969885246033140170794) (lf 16712114393) (lf 16712114393))) (node (node (lf 10805829785) (lf 878304193998700596) (lf 10805829785) (lf 10805829785)) (node (lf 11806208974138999439392) (lf 9298113868637915480104) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 1099005867797004452) (lf 8559955861018387841038) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 17114800321) (lf 15570108496) (lf 17114800321) (lf 17114800321)))) (node (node (node (lf 13356032135) (lf 3211569) (lf 13356032135) (lf 13356032135)) (node (lf 12550758563) (lf 1080947480969052184) (lf 12550758563) (lf 12550758563)) (node (lf 12544308436063486623764) (lf 9150621006130030886998) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9224444023324234498218) (lf 8707908119275567382548) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 5838725143) (lf 3359079) (lf 5838725143) (lf 5838725143)) (node (lf 466967) (lf 900815587817930780) (lf 466967) (lf 466967)) (node (lf 136903762043033) (lf 93466474971178) (lf 136903762043033) (lf 136903762043033)) (node (lf 2007267) (lf 8191327234213792120864) (lf 2007267) (lf 2007267))) (node (node (lf 51129505521685) (lf 116561319460892) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723839311925) (lf 1144052852273938460) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371950412022486253726) (lf 6051252706886319079432) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 17114816699) (lf 655408) (lf 17114816699) (lf 17114816699))) (node (node (lf 11476983971) (lf 1116999922454822970) (lf 11476983971) (lf 11476983971)) (node (lf 127008023109831) (lf 7379508373079091216430) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608413863) (lf 1044913185855242254) (lf 128108608413863) (lf 128108608413863)) (node (lf 1144052860462039232) (lf 130857453863016) (lf 1144052860462039232) (lf 1144052860462039232)))) (node (node (node (lf 110512261243017) (lf 3440955) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941189349391) (lf 8855301930079440338968) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232641470535) (lf 806234502782550030) (lf 52232641470535) (lf 52232641470535)) (node (lf 69826438291503) (lf 103364428267546) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 48930482233365) (lf 3359091) (lf 48930482233365) (lf 48930482233365)) (node (lf 2023591) (lf 864793387331960860) (lf 2023591) (lf 2023591)) (node (lf 9150593986187708924056) (lf 1044938479656304700) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 8389566565) (lf 1071946878650023972) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606352326811) (lf 1035935127282958366) (lf 122606352326811) (lf 122606352326811)) (node (lf 16980091061) (lf 8855337962174994251806) (lf 16980091061) (lf 16980091061)) (node (lf 15101321433) (lf 9127198728) (lf 15101321433) (lf 15101321433)) (node (lf 139105067180253) (lf 129749620490288) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15369412773) (lf 1035937878545055816) (lf 15369412773) (lf 15369412773)) (node (lf 57729796874249) (lf 8412553066105004310580) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454243881) (lf 8560181040999756775438) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260681) (lf 1071977664975962192) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204243) (lf 3342663) (lf 1204243) (lf 1204243)) (node (lf 1071961176664260750) (lf 9150666008041444212760) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1777753) (lf 135799618797588) (lf 1777753) (lf 1777753)) (node (lf 8855513644349823500462) (lf 999883785980477466) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 119307280490633) (lf 3539325) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416622745) (lf 1026930672914726940) (lf 12416622745) (lf 12416622745)) (node (lf 8389369941) (lf 15570108467) (lf 8389369941) (lf 8389369941)) (node (lf 9298276040562678857908) (lf 1071946878650286116) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8191210140077751713934) (lf 1116999921246863400) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325103) (lf 8855274917277769089064) (lf 12819325103) (lf 12819325103)) (node (lf 64328745951333) (lf 130851011411976) (lf 64328745951333) (lf 64328745951333)) (node (lf 14093884496544902398014) (lf 8117459208518689669180) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 26940786663461) (lf 1080981571400237142) (lf 26940786663461) (lf 26940786663461)) (node (lf 1925327) (lf 8855464078357723643962) (lf 1925327) (lf 1925327)) (node (lf 128108608659657) (lf 738671708118220820) (lf 128108608659657) (lf 128108608659657)) (lf 3424537))))) (node (node (node (node (node (lf 155655) (lf 3244315) (lf 155655) (lf 155655)) (node (lf 57727649128457) (lf 1035951072684589152) (lf 57727649128457) (lf 57727649128457)) (node (lf 761937) (lf 9371846814931498893376) (lf 761937) (lf 761937)) (node (lf 136904835915977) (lf 765693305882492948) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403111059) (lf 3211601) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446953) (lf 837756396002066460) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332287348809) (lf 806232304564568090) (lf 53332287348809) (lf 53332287348809)) (node (lf 62129856946281) (lf 8560280126788628873242) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 119309428007049) (lf 3473791) (lf 119309428007049) (lf 119309428007049)) (node (lf 12416524441) (lf 1144024264971190300) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218709) (lf 15839158380) (lf 139103322218709) (lf 139103322218709)) (node (lf 2040055) (lf 103365502009386) (lf 2040055) (lf 2040055))) (node (node (lf 53328528793625) (lf 878307492130979886) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325151) (lf 8265042157312772997160) (lf 17114325151) (lf 17114325151)) (node (lf 13134568226422340206628) (lf 990866690986868744) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 17114718431) (lf 8781695117560772362300) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1543577607) (lf 3424553) (lf 1543577607) (lf 1543577607)) (node (lf 8560118005452542083208) (lf 1144046259834699888) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14295916691) (lf 8855473093253559795784) (lf 14295916691) (lf 14295916691)) (node (lf 9150666052579047833768) (lf 130851816718356) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 117108257235091) (lf 3211615) (lf 117108257235091) (lf 117108257235091)) (node (lf 93091568025198314593337364) (lf 954855485616750620) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103971162662587912732344344) (lf 135800424103968) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 132507124990184) (lf 120957017227296) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 119857371898002) (lf 1080971123154092056) (lf 119857371898002) (lf 119857371898002)) (node (lf 9224227824150620029082) (lf 1080989262411497500) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025162911) (lf 6051171642093026263048) (lf 123710025162911) (lf 123710025162911)) (node (lf 9187586568371679461560) (lf 999892582073499690) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12953329817) (lf 1026927929504596020) (lf 12953329817) (lf 12953329817)) (node (lf 1630403) (lf 8855446054063609479208) (lf 1630403) (lf 1630403)) (node (lf 57731273482311) (lf 720654011073822734) (lf 57731273482311) (lf 57731273482311)) (node (lf 16980582625) (lf 127557845188696) (lf 16980582625) (lf 16980582625)))) (node (node (node (lf 9740205143286557491204) (lf 3391797) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1400997) (lf 8855148807692109463576) (lf 1400997) (lf 1400997)) (node (lf 134705007239381) (lf 9298240002412830916708) (lf 134705007239381) (lf 134705007239381)) (node (lf 16175177963) (lf 90170288537626) (lf 16175177963) (lf 16175177963))) (node (node (lf 10671546515) (lf 3244397) (lf 10671546515) (lf 10671546515)) (node (lf 1564857) (lf 1116988373152940060) (lf 1564857) (lf 1564857)) (node (lf 119311307448473) (lf 2023472) (lf 119311307448473) (lf 119311307448473)) (node (lf 2056419) (lf 8707863089876363362336) (lf 2056419) (lf 2056419))) (node (node (lf 18144022454287) (lf 131954482479132) (lf 18144022454287) (lf 18144022454287)) (node (lf 11658900734477227950108) (lf 8264952079822667284510) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 53332690018385) (lf 90169080578056) (lf 53332690018385) (lf 53332690018385)) (node (lf 68727731888189) (lf 15838576688) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 55528894308389) (lf 1008913531800387648) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466154191170060422) (lf 7822320302841473335342) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394310) (lf 8560136005003482988558) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195139) (lf 8191327255104513048646) (lf 3195139) (lf 3195139)))) (node (node (node (lf 148437157003279) (lf 3375425) (lf 148437157003279) (lf 148437157003279)) (node (lf 61026049810447) (lf 9150485864056349065240) (lf 61026049810447) (lf 61026049810447)) (node (lf 119311441748167) (lf 16577052686) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192090799) (lf 118757591285786) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84628054252196339615170568) (lf 3424633) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3825639465) (lf 1026922976333217820) (lf 3825639465) (lf 3825639465)) (node (lf 14967070931) (lf 1466448) (lf 14967070931) (lf 14967070931)) (node (lf 7852433461) (lf 118758262374436) (lf 7852433461) (lf 7852433461))) (node (node (lf 122606218076311) (lf 878297596123529256) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362592287) (lf 8855464062964560855070) (lf 4362592287) (lf 4362592287)) (node (lf 15101272225) (lf 1062924286098276360) (lf 15101272225) (lf 15101272225)) (node (lf 16980484317) (lf 1062971565098647600) (lf 16980484317) (lf 16980484317))) (node (node (lf 6912598055) (lf 963886881576763476) (lf 6912598055) (lf 6912598055)) (node (lf 119310502125705) (lf 9371846808334429126708) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129454227529) (lf 1062927584633421838) (lf 62129454227529) (lf 62129454227529)) (node (lf 3244303) (lf 1071986461069115472) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204359) (lf 3178785) (lf 1204359) (lf 1204359)) (node (lf 89464347826474012186542088) (lf 1144037463741677664) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 16040714439) (lf 9371900862525073948744) (lf 16040714439) (lf 16040714439)) (node (lf 132506789388489) (lf 972858889278455828) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 29138736029715) (lf 3342673) (lf 29138736029715) (lf 29138736029715)) (node (lf 1369155863667154984) (lf 963857187447488540) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 48934106505241) (lf 891811142845382682) (lf 48934106505241) (lf 48934106505241)) (node (lf 62129856913457) (lf 90170691190816) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7969822186296669536392) (lf 878288798956634136) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1531963) (lf 1080980466318344220) (lf 1531963) (lf 1531963)) (node (lf 138553297944788) (lf 15973376110) (lf 138553297944788) (lf 138553297944788)) (node (lf 2039929) (lf 118758665027626) (lf 2039929) (lf 2039929))) (node (node (lf 53330676293661) (lf 1008913530592428078) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738222010417) (lf 9150485872852442087464) (lf 35738222010417) (lf 35738222010417)) (node (lf 128108474425509) (lf 1071931485487497224) (lf 128108474425509) (lf 128108474425509)) (node (lf 9408965512754617893054) (lf 122059079008326) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4764852231) (lf 3195179) (lf 4764852231) (lf 4764852231)) (node (lf 1342104577880973346) (lf 711652306021744664) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 8043744303020015894674) (lf 9372026963314640552008) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846266603) (lf 990873288056635412) (lf 16846266603) (lf 16846266603))) (node (node (lf 116558434312338) (lf 3318163) (lf 116558434312338) (lf 116558434312338)) (node (lf 134702322458773) (lf 1035920280117379100) (lf 134702322458773) (lf 134702322458773)) (node (lf 136903762043093) (lf 12013830180) (lf 136903762043093) (lf 136903762043093)) (node (lf 1007715) (lf 130852622024736) (lf 1007715) (lf 1007715))) (node (node (lf 18143888236565) (lf 107212987154460) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738222026805) (lf 1080990361923141660) (lf 35738222026805) (lf 35738222026805)) (node (lf 122610245099679) (lf 81372987424776) (lf 122610245099679) (lf 122610245099679)) (node (lf 8523833403) (lf 8707836073776157229098) (lf 8523833403) (lf 8523833403))) (node (node (lf 1008911880453079192) (lf 1135014320561684532) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 56630687899719) (lf 8855464068462118993960) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808365639) (lf 738668409583337486) (lf 61029808365639) (lf 61029808365639)) (node (lf 16980385985) (lf 127558113624156) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 9740205152083657170948) (lf 3359031) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1941675) (lf 8855220865286147522584) (lf 1941675) (lf 1941675)) (node (lf 1098999269854716114) (lf 74770213634056) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16980517101) (lf 765696604417376282) (lf 16980517101) (lf 16980517101))) (node (node (lf 14429642887) (lf 3260783) (lf 14429642887) (lf 14429642887)) (node (lf 1564851) (lf 900818886352863260) (lf 1564851) (lf 1564851)) (node (lf 136904298930329) (lf 122057803939888) (lf 136904298930329) (lf 136904298930329)) (node (lf 1859763) (lf 765702101975515172) (lf 1859763) (lf 1859763))) (node (node (lf 34636831121423) (lf 878294296917508126) (lf 34636831121423) (lf 34636831121423)) (node (lf 139101174472891) (lf 8855274911780210950174) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332555800609) (lf 8560027915313891016712) (lf 53332555800609) (lf 53332555800609)) (node (lf 14020088513050675347516) (lf 990900775847247920) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10773348927598900822020) (lf 1116999922857476160) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874311) (lf 8855337970971087274030) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 120955809267726) (lf 1908841) (lf 1908841)) (node (lf 3416479) (lf 8560289158177139441734) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13892837519) (lf 3522881) (lf 13892837519) (lf 13892837519)) (node (lf 131404458746027) (lf 9150539907251877609496) (lf 131404458746027) (lf 131404458746027)) (node (lf 122609976631495) (lf 1044933529370951694) (lf 122609976631495) (lf 122609976631495)) (node (lf 140203907735727) (lf 129752707727386) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 119307280507029) (lf 3539321) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362543129) (lf 1144016568389681180) (lf 4362543129) (lf 4362543129)) (node (lf 16846119067) (lf 14496489560) (lf 16846119067) (lf 16846119067)) (node (lf 16712114357) (lf 129753378816036) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606218043535) (lf 900827139132686376) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228243487) (lf 8855220874082240544808) (lf 4228243487) (lf 4228243487)) (node (lf 15772459235) (lf 108860778528776) (lf 15772459235) (lf 15772459235)) (node (lf 139104664395965) (lf 12617121852) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15503532199) (lf 1080980471888609364) (lf 15503532199) (lf 15503532199)) (node (lf 118760746303624) (lf 9298239976024551850036) (lf 118760746303624) (lf 118760746303624)) (node (lf 57731139051561) (lf 84672327663636) (lf 57731139051561) (lf 57731139051561)) (node (lf 3178773) (lf 8781713147352444665944) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597587) (lf 3293473) (lf 1597587) (lf 1597587)) (node (lf 128104447402121) (lf 1135032463510175844) (lf 128104447402121) (lf 128104447402121)) (node (lf 16040714383) (lf 9371909869724328706120) (lf 16040714383) (lf 16040714383)) (node (lf 128108474212521) (lf 8560136008302017871892) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46732801155093) (lf 3359063) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482931) (lf 1116979577059786780) (lf 1482931) (lf 1482931)) (node (lf 53332287332377) (lf 999897533902471194) (lf 53332287332377) (lf 53332287332377)) (node (lf 62129722499121) (lf 10737811488) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10404224882845128286226) (lf 878304192119652376) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 94905178124557991190806554) (lf 1026938369496236060) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690001951) (lf 127555362160720) (lf 53332690001951) (lf 53332690001951)) (node (lf 113643491687329514818043960) (lf 129753781469226) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10625756967207516225564) (lf 1116999921649516590) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 11806208975238779568160) (lf 8265096200508301541416) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1099008067021611234) (lf 8707908112678497615880) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 17114833089) (lf 14496235600) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 11208351879) (lf 3326251) (lf 11208351879) (lf 11208351879)) (node (lf 1342104577880973346) (lf 954846689523630104) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 12544308438262711230546) (lf 9150548947436481200212) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16040943787) (lf 1071938082557263892) (lf 16040943787) (lf 16040943787))) (node (node (lf 1237015) (lf 3391845) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 1144006672784883740) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509721) (lf 846775147645337642) (lf 123709622509721) (lf 123709622509721)) (node (lf 111830139851395718072385586) (lf 999887084515360800) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51129237069845) (lf 107214866432028) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570860085) (lf 1144046255204073500) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371954918371161194654) (lf 84671522357256) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16980598971) (lf 1044938474622779440) (lf 16980598971) (lf 16980598971))) (node (node (lf 11208532131) (lf 1008913531397734458) (lf 11208532131) (lf 11208532131)) (node (lf 1468229559387742214) (lf 9150666016837537234984) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 128108608643271) (lf 9529851918) (lf 128108608643271) (lf 128108608643271)) (node (lf 16175079617) (lf 129757271130206) (lf 16175079617) (lf 16175079617)))) (node (node (node (lf 11342651529) (lf 3522871) (lf 11342651529) (lf 11342651529)) (node (lf 1941693) (lf 8855274908481676066840) (lf 1941693) (lf 1941693)) (node (lf 1098999269854716052) (lf 135798813491208) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 69826572574823) (lf 84667764441114) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 18143619768329) (lf 3457393) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564823) (lf 1035926877187244060) (lf 1564823) (lf 1564823)) (node (lf 9150593986187843240088) (lf 12617932860) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 8121131109) (lf 990882084149395492) (lf 8121131109) (lf 8121131109))) (node (node (lf 52228882915343) (lf 954870333990141982) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953559221) (lf 7896107270340352737310) (lf 12953559221) (lf 12953559221)) (node (lf 123710025212121) (lf 765686708812726280) (lf 123710025212121) (lf 123710025212121)) (node (lf 16980599021) (lf 118753162035248) (lf 16980599021) (lf 16980599021))) (node (node (lf 12148088997) (lf 963880284506996808) (lf 12148088997) (lf 12148088997)) (node (lf 57729259986953) (lf 9150611976940543574062) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273498665) (lf 130851414065166) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178761) (lf 1044953867785797712) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10805698697) (lf 3227975) (lf 10805698697) (lf 10805698697)) (node (lf 855780147877691534) (lf 9150593950447406153752) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076770979996205891734) (lf 12013699092) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140203773452463) (lf 8707755000186771390490) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 101715631349909) (lf 3391869) (lf 101715631349909) (lf 101715631349909)) (node (lf 8120639513) (lf 954873077803057180) (lf 8120639513) (lf 8120639513)) (node (lf 53332555767837) (lf 16577691740) (lf 53332555767837) (lf 53332555767837)) (node (lf 16443547861) (lf 972867685371740196) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191210140627843104918) (lf 1026927928699289640) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575599) (lf 8855247895680004816936) (lf 12953575599) (lf 12953575599)) (node (lf 15772442787) (lf 122054918258696) (lf 15772442787) (lf 15772442787)) (node (lf 69827243663455) (lf 127555966140476) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 15503581351) (lf 1008923977362178134) (lf 15503581351) (lf 15503581351)) (node (lf 127557845983368) (lf 8855337977568157040698) (lf 127557845983368) (lf 127557845983368)) (node (lf 66527500509225) (lf 720657309608706068) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293461) (lf 8781713156148537688168) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 2483101701) (lf 3227941) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160329) (lf 1135033563021803622) (lf 128105521160329) (lf 128105521160329)) (node (lf 1728595) (lf 8486529204579442917448) (lf 1728595) (lf 1728595)) (node (lf 136904835670185) (lf 120956211920916) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 83418980840616371656237074) (lf 3227993) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1482805) (lf 810740295393411100) (lf 1482805) (lf 1482805)) (node (lf 66526963769417) (lf 806237802525442080) (lf 66526963769417) (lf 66526963769417)) (node (lf 132507192107241) (lf 8560136014899087638560) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1270046982769172498) (lf 963877532842246168) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 105015911211163) (lf 1080987063388209180) (lf 105015911211163) (lf 105015911211163)) (node (lf 1576312652513853470) (lf 1044953872819093592) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 136905641238713) (lf 8117459198623085019178) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 106113677910169) (lf 878307492533633076) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575585) (lf 8265105207707556298792) (lf 12953575585) (lf 12953575585)) (node (lf 1099008066820260004) (lf 84671925010446) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 17114734817) (lf 15838576720) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 7305658333200028598407) (lf 3244337) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15771984035) (lf 1134990677302804504) (lf 15771984035) (lf 15771984035)) (node (lf 12544308438262509879316) (lf 8855464099248444571744) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1941613) (lf 87971265249306) (lf 1941613) (lf 1941613))) (node (node (lf 10268893331) (lf 3408231) (lf 10268893331) (lf 10268893331)) (node (lf 516135) (lf 954858784151683100) (lf 516135) (lf 516135)) (node (lf 123709622493385) (lf 135801095192618) (lf 123709622493385) (lf 123709622493385)) (node (lf 2007251) (lf 8191345248612301635616) (lf 2007251) (lf 2007251))) (node (node (lf 51131384602653) (lf 117660831105052) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723839311901) (lf 6862945487022662680606) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843297) (lf 87970057289736) (lf 1843297) (lf 1843297)) (node (lf 16846250171) (lf 14496235568) (lf 16846250171) (lf 16846250171))) (node (node (lf 15235080355) (lf 1135014320964337722) (lf 15235080355) (lf 15235080355)) (node (lf 127008023044231) (lf 8855247898978539700270) (lf 127008023044231) (lf 127008023044231)) (node (lf 131407143526599) (lf 1062927584633159694) (lf 131407143526599) (lf 131407143526599)) (node (lf 1144052859925168320) (lf 130857722298476) (lf 1144052859925168320) (lf 1144052859925168320)))) (node (node (node (lf 900812294652502150) (lf 3195197) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 61026184060971) (lf 9298023787849274884120) (lf 61026184060971) (lf 61026184060971)) (node (lf 52232641372183) (lf 98415820537870) (lf 52232641372183) (lf 52232641372183)) (node (lf 1648386740367253606) (lf 7969840201240773361690) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 48929945329673) (lf 3391859) (lf 48929945329673) (lf 48929945329673)) (node (lf 2023575) (lf 900822184887795740) (lf 2023575) (lf 2023575)) (node (lf 14967087323) (lf 1062952878165819452) (lf 14967087323) (lf 14967087323)) (node (lf 8389566549) (lf 103365099356196) (lf 8389566549) (lf 8389566549))) (node (node (lf 88521357582479) (lf 1080971123556745246) (lf 88521357582479) (lf 88521357582479)) (node (lf 1135012671898730676) (lf 9150485867354883948574) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15101321377) (lf 74772159791112) (lf 15101321377) (lf 15101321377)) (node (lf 139105067049149) (lf 130849266335792) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1026919682362613922) (lf 1080973874818842696) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 57730333745161) (lf 8855274923874838855732) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500755017) (lf 8707754993589701623822) (lf 66527500755017) (lf 66527500755017)) (node (lf 3293449) (lf 1044957166320730192) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1812111379) (lf 3457353) (lf 1812111379) (lf 1812111379)) (node (lf 1071961176664227982) (lf 9298239960631389061144) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332287348821) (lf 972875935735545876) (lf 53332287348821) (lf 53332287348821)) (node (lf 9372026984762365821102) (lf 1044919782925271066) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 119309428007061) (lf 3359103) (lf 119309428007061) (lf 119309428007061)) (node (lf 16711622837) (lf 1035937872303685660) (lf 16711622837) (lf 16711622837)) (node (lf 68725718556701) (lf 15570722920) (lf 68725718556701) (lf 68725718556701)) (node (lf 991351) (lf 8560289139485441769508) (lf 991351) (lf 991351))) (node (node (lf 1318945) (lf 1135014319756378152) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 7379562412976084877352) (lf 12819325087) (lf 12819325087)) (node (lf 59930430971941) (lf 891787498379329544) (lf 59930430971941) (lf 59930430971941)) (node (lf 14093884494345342271550) (lf 8560181066288524214332) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 31339370061861) (lf 1117010368419266646) (lf 31339370061861) (lf 31339370061861)) (node (lf 1794243) (lf 7896107289032050409536) (lf 1794243) (lf 1794243)) (node (lf 128108608659625) (lf 8191093040436098662420) (lf 128108608659625) (lf 128108608659625)) (lf 3490073))))))
set_option maxRecDepth 524288 in
private def p36539 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2052720ce7b027204fc7204e7b9d6a04c473d513b86020e9287ac63921e9412e26e86292096188289cc6290c4e15b42e6513783b2089289ac0e107aa011a80ac299202944ce3c482750cfd444e286850b0e6e1bcc889512986f244a40bd513186064424084432785320dfc193512f86f20e941658176a25b038402344778e1a108c2568476a2570a64193512985960e92893c70d08ed449636890fb07561012401c803013a23c43f75123840e0a3a890c3910519447e31d86d097f304545fc484590ca211288ec5570892142a88dc207209144662ae90fea22f18dc33f5115810602ca449c2710c6e224a889c445064a441c3685111826204ec6f8510f91a21f72886c0e100991fc63ec804f91e61fc2026c04f00020132885d00f0606442616b83a48fb71f6c470883ea16f1c3485b47f391c21fca44dc8e91135441e1d586390809441631d86390da1440e0c99101900623c440750ff8d461c843dc50c389be430a40cc865103143f620290fb8c6a18cc36850f98722065a449c245002201c23fdc7fb112543de06980aea1eb070412250f38d7a1b1c3b950f18f0e19fa877c92f034624e2876c737064943ae20290e987561b42863c6370809217e479885e905b431c41650e786060e92430c8d110c1439635187810cfd438e4688814a1c320b4478883a914723cc45150df8c6e091400c8404a1b7137c3c390daa1bb137c86dc5590a7143660418b78a1af18dc12250d5810613ac09350d390862232404c70d0e1214ca38fc71f0da11d9646888088eb71d6c3b286d0a1a31c8435187c2a19f0e7c1d182e09fd30a7414d801a9d7f1a9c1038b8c82bf057c8094ebd9d7a15342a98ebe9d7b3fa42a88ebca19b1f0c33787bc908722bc4214631843e03ec02f41618c6210120afc15f02c20b8229dc1e51ff114de29d83fb0a6d432e1fe84030a690c8e064847485670a641a882b505660c8c0e9808300350c261848228a1931cac380865b0ef51f8e3f190c791e21f5a862c2cb058e05f2861c55b0a1943062b2850ca11f23843ed48ffa11e23fa462c8f3118941be83782a6a17f1e6426d43158526045418a50bd85260c5285dc2cb058e05ca480c90111fd42e60ab8118a16f03342118476a16b21dc47087e6a167018c003811890df21bc43888fc909323a442450b1812e0a9a42cc90110b142be1c18276a15b1814855c1ef0b95211e1d786571f291f3e3e78847054d42a62c686d0a14f420415348dd8126237415350a59c7e055c75450a3860e015c08450a188861b4284fc0f90159427614b82fb0dea075c159509b870a19f244bc6ff0db2406438b884da11e225a3e9c7d310990a9e14882a6a133239484bc8f91125425609b8e3ea12742240735091852e0d6417c86f50569423e48088e2a10b0bd437f908490532364414508d90d6239e47488e6a11703a4844c7d111d90ae614b82b8a10f19bc13d508584221c5c841c82911b223aa840d06d11c941fe1c3817282f31124059417582ea0b5c0bc507d87e2134a83dc7d310dd41e62b685968ffb23a43fe507780820fc2460c8d9118141d627a8fae91bb41cc07247fb91f21fea3eac7d511ba1ada839d06d0ff538060e38e00a0e315b42e5506f90d241b647c8846909f1f5442782c2a0d721ac413c8e9104d22f648088bc91af236446b506987d6040c02f47ff81a20b823e8c7d10ffd419e14c87090e7a1b42832c29705650ade14b82b6a0c703f402f431385260c4a13ec901112d09ee13d82d504f9417e183905ea0c302fc087505f818a043a82ec1b703f11fd646887f4a0b7108c2294b7989ca049a158c29705612dce5518b73066a2de282cc2990e6e0ca282bc2f105d62dca814c70d018a108c23a4a5f8e0e1bac5d14a5d85320c8a52dca5d14b6190452f4b9b86ca0e6c161902910cd16863838b9a8b371c2c0f985750b91044e2cd86bd0b41042e08982cb02154156183811105b6089a829c6f70b2d4146183822888af11a41e143c5874e0f12228c4510d7e115a135c70106e21dfc13589071073236441c504f818a0442115c307053a02fc80b4225844a0b241154ba386121c9a537d04f14de29cc23f8a76973f02ac2294b9b86161c9a5cacb9517462ea423f8b9a972b2e545cf8483172d2e5624484951729413e5358a71090629b2535c489092a29aa826c1f70ada1722825c307202d41261eb902ea08f23c4416482f84ba1f263e4882f046141160a39043805e018a41ac01f040a01223e6c7cd106941063158404904722bc411503f89ce1b4281ec38305c140ee80e8230a07323cc4175037805e40d61328064a067019480ed01d105d40c62758404a05f00ac024502d84be08c246fc8f911bd21ce4788872a057207447987d8a0532404427502781b20652812c02f00c9408e47887e2a04323c4401501f900a407647987e4903f238440f42bd857a0b041cb501b89ea1b7c3a848b3916a22ca80cc42108c1405e38581ef05c140561c0873d064d404e20b8070a0230c1c06284b108ee3ffc087840d006a01741e2500f8606069c088500d8e1219dc805c1f70b9940268048c4b0bd22ed2804c5d10bae2eda803c5d10baa30b2802c1ef0b91400e25d8ffea00311cc23d80c509b93ffe0628474987b1c0c3828c3c9ffb00ec1e44ffb85ca0cbc1ca4ff98ad616ca388c6ff0e21294e17282ef14a5) (ReplayFast.packedGroup 6 0x19a87ec25d2046411c81a800904612f661d390fc96df2dbc2fb8bd8a48f16f41705245881a0f12921c00f00bd4906275817aa47f18dc81851eba3d6101291ec62b0cfd48ee0b590d4a4730fec0379112a4571be4915522f840a48ba91bc831103e073291ac009009148ce12d8232a4630c9439f8404a45f007c2bf91b9205740ac0e6515b87aa456a31dc4e90c76101288ec4df223948b63f691c6a457077483252298c561a84913c7870cf1489628f8459078543f620790fca4470994033522184ba08c290fc035074e0f9c22b503b8366097481d917ca43b0bac389521b8fca201408c521989be11a490c84050ae60f2290cc469242617241e452178a1a142c37987330da148561f28a6a8ce3137c2348557079219c42995213874e0f9422b51e580fe4792908c37f0255483e133920da066454a905c8af0e9d4826015801d07ae452c8bd91b6a40f051c033866111a61faa902c01d004a46dc3eb90232395480e8e98066a2d700bc0a3800d22d548062ab8508a3ff0a7c0e451fd819a11e289fc217227d47ee08380f305c143ae26f85570a16143422384430eba468c87551f98de216628fbc2fd056947d622f86b6a3e709cc13a82e0a3e311148d1416f82de05c417051ef8856449a8f6c0830255456e46f802b08b6456a8f5c12b0e7e0c928f4c08508de10ba0eac1d50035479e03e8118a3cb052408c51e38ac214228a2c1692289478609581691171477e21084610876226684b8898a3bb0e0439e8324a3b7051c08c91d9a20206528ebd0fb2061471621a91c4a3ab099c8a9901d00cd46be1d391aea3a7438c3f451d1a046471a8e7c0ed05c1473601e82e0a397051c03151c980fe02728e3c15100c5471606e809ca387112407e80aea383099c03351bf8eda113428751bd8c5640c28ddc1c10af146e61029048a36f036402351b583d609e2535c40f14d546ce12e8064a36306cc0e4808f0f9546be315914ca35b01e41f851ab8b7a0f1a8d4c15700cd469e05686fb015d469639b8326a34718bc31686d0a34302b4057919f8df641928cec3b504b6168c33e519b88b60eca8a9c1b322a546668a186d10c5e10128cbc5eb15654656233842ea32713bc190812aa1cb18ac207869f21c946461da90b52049463e27686d0a31b16442c691430a1a142c3ae90a0a317055c03151898ec21b428c3c7670ca5461639085670f85460e3428652a3031f0c3e087310f1d45fe1c0873d0f1d42a62c890a8a2fb097481242c391820b0a43cc51f115621e28bdc8730fad45e63c38532a2ef03e4887c567221d45d63a08326a2e7031c065801aa2e3408c031516f8eca1fa4031516d80fe04628b5c7e500c545a60ad812b064a22e436486bb0a1a143c2b18452a2cf40ec034516583f60a2a8b1c1b3046145862dc83c0a063104c818515f806a006a8aec2fd20c9456e3eb88730765456612e90331ff5455e0129034a02306ec80851558ace136a8a9c267046106de0db801aa2a315b42cc514b8b520ed2899c3b50cc2234c43d51138106049a876c40f21cb16e433e50db804a018a80cc40f078540462c785b50af1401e4378750a003104401c80709ff709741194ff9843a017a73dc15721722e7e003806294d716e41e248f9806a0e9c8a54893882e224a47bc299222523ce211901091e31c3480048978906225a474c41722651c0e31a90e48a771c0c29d4457881a115a470c6fb173d23662518a6a91a31c0c7fc45b38e0616ca18bc293062d1186382846091971c1480c47158dfe1c5238cc6ff0e311c4e37f87128e2f1bfc38b44638e0a118a3bec7010ef91dfe380877e8ef31c043bc477b8e021dea152c5d3200d0a4614882a485530a4415448bb86c63fea45cc29921d922d620b8e7a90e3104c86d482b90e220aa400c87110012146474885090cb23a445c483790ca20da412c86510492036432880c8fdb21943f6400d91e6003240ec8f31039227645a889c912b22d444a4881916a220245bc8d9117521fe46c887e915f23e447b48a591f222da42dc8f910b5218e45788629143234445047cb91c21f2a44fc8e1113d21de47088768f8b23c43e2485591e2232a429c8f111490b0e42a82c290a3214c16147c790a20b0a006c7c700191f2e3e5800c8f8b1f1400650c986e24322855c70b215542b638590ac864710ac19150718e1641c282bc2f520ad2e8e3838ba2a09b1c2c82643c9874e0f221e0c3a707813ff61d38ffc94a70bc4529432b85320caa194c29906511e3e384878e864b0a64192442f875210ba393c7070e4d022e14e808a856b0a5c15a45cb8e16172a805c70b2015173638585cc8b8f1c2c2e350058e1640122e4c70b0b910f1e1d383c687870e9c1e14579875615e20e1c29b0385400e38690029fff1c347ff44738e1a11ca23dc70d08f511d6386847488f31c3423c5029896240a252fc61514bd30f637f8c3c91572344455514f802a08f409542ab85c203dc15580aca29b103c202514389c6450a8a5c1b9003545261fd850a91a722bc4694033806200cc17040df803a037c02347e190ca1f8289ac0e10a9e066a46fc02b22691ade16186b711be214210dc21b05c1451e3788772a28b0594170514389c21b428a0d0fb0cf144fe10f82e0a27b1f3440551178546028242bc2c310e2215a887c72109b9201647988049cf709c488b4815a21e)) (q (ReplayFast.packedGroup 6 0x2da468f8c37026a3dba667d2d10d2e36f47b28f37203e384264bc3cd07a2364264acc95192e0f4c1eb8d84992f32547e083df1afd32561e783dd07b23602636c4e509be38d46d192d4988f102473f4bfd969e1ee438484e109be0ffc5fe92bf08f52ff65a787b90e1214441d184e109be0ffc6368c4708060fec33e826d169e1ee4384851109ca138c1d092950746137c2368449095a433c15a83c505361b3c01a85970452077c64a8c8b19362ff464c4c9598e210247b78bfd1a2d31b620183fb0cfa09b494b8c6d095a189c3108c8983b20882636c4e109be0ffc623c32308ea0b4c0678fd0969f100c1fd879d0f6619e2537c8d90a2206bc27284e307424a541d184e109be1c2c6048a6f169e12bc23985b90e4d2d3e0d783a311b2144427284e307424a543858c0914de31d4336825b0b460e2426f8b4f2286311c23e87270b7231b46448d1318d23454812802f08b61f9c43b83b699133224647c3cd19c532265fb8bf30a8e333c34b8d2497e72bec5ac811517e531b664b8c91191e116c2a383cd1821311e38581af07120e841d184e509c64a5446c839f18124b145a79143052e14445378c750cda19dc136825b18fe31b464a8c911916326c64490ff0d2e165c6238c9898ff0a5c14e80ac98eb181c262872698db137c385914318e2335c63690ff0b2e337a636cc6d18ea31fa66fc70b22860a5c26f83fb0b960f0c01a830903be2ff46378c8318eb04d463a4bfd852e32045fe8cdb8d2a1a4c6644c818afe32ba63acc8118ea336c03f8c3699030a5c54281571a3a320487f8b351a4531c614b8c7119be34946428ddf82ae04d45424b4f8e163024537866d04b6144427284df0b6a15b42df8727098a112415a8ccd1c6a2d3c66c8da397ee368c3f58843051a3d541e78f5c9b47377c1e790251bcd336672d8da319b239da71ac4e509be38d47468e5b0d323a0271ad2d51c6a01fc96b92d9026a30dc6df86991bcd4b6679c86991edd4b5e7b386991fc138d670986991c692a1654c8a85066e2a1a96ace3d1fea3e1495e8dec999b139426f8ccd169e348496892d38d2e3d12968cf6f1bca38cc7ef92bd80fe407e09a8c369a43396434b8e7e969f374c5a78e591cea3366146924d20492d3e7a2828d10762d3c8119024969f3f3c7bf8157169d2fde5fb8b01022a2d72666c4e519b2333468f8dcb1b3237246e08135079e2c0268fc6930d2a36ea66cccd90d261a5472b4cd99cba311e5fe857f048e391a5fecc4717fa0cdc5f44ccd89be494459a8b69169e055c7104b698d261a547064b4f96d22d2c19b8b4e966b01fc09a8c3718722cd456c833715d130e634986951eb130de8d48c35a03e42e2604d0d721ea0a6c8a14a6f8cee19b43dc48d9835e13941d084df08060fec3b385050ec61ea43cb87ad0cf21c2c95e84d7181216fc2dc9143052e02d446c8d1f1a4233646668d1d192a31b463f869502ae04d454a48d994de236461a848b090a30e261acc37092e30ea46cc49d11b2124461a52cf8bfa41c2962c3ff002a004406881f0981b0f3c7c54c09835e1ea428287670ec61eb420183fb0f2e19e433f92bd09ae09b438583a31812303496292c70b6a33b48a152c587964b142e79071259b4b2496685f50bce2ec2966d2c9176e17bc62252c98be217dc2f58baea58b091c7d386290b6a167a606ca6f0942123c2528c3a806700cc02f4c09835e1ea428287670ec61eb420183fb0f2e19e433f92bd09ae09b41d18c0d258a4b246044c0d8ada091c2cf4c09a57a135c96692cb1f4e29bc6068c15093a3022606ca6f0922121460652cd8c524b2e03c83eea593091c03c8220a58f091c11152c58b9e41c403c85cf07e608a4961d2c3258a30842f68c2ca58b17a42f98c22a5872e345c785e517114b062e783f30452305460985ed17094af638584e109be0ffc95e92bf85a6033c0648fd1a286070400d4ddf9fa239dc8d48ddea57b11d423d83b909b94aee0a18534a57300e422b52b7806a0f0a95ac53f0a214ace01783b4a40f09949035275825649d409352b188b60ece01783b2a2d345a409352af80560eca956c00f09ca10140958b790a1a0dfc120835511714aae30f84c517454aa636b871088ef0ee423b82db0b954a9e02185f7094a4212952c4eb025107c600d8fe903e20b82951c4230962449a835d06b07354a8605c818701d140f636586c303ee40f294fc7330e6a101294ec19d00da05ea94dc3710ef54a6612f8232a52f0fa401a8a6aa52b0dd489552938dbe13fc3a852918e561dea947c6d9093a03948448714a51b0da41cb528b86ce0e5a944c48311954a1e24a8714a50b025c0725283a5062e3c5c585d317114a0e94185ed0bc2307a941cc290bae308a940c36724ff0bc438a927da11a0e5a93dc4df0826101293cc3870f1d49de2b09258a4234844889527586fe22e2939c4df24a549c6272850aa4df100c285526d8e2642341ca526b8ab245e28dbc01d236d468e2218447234549a6272812aa4cf041407882e0a2f3104c8bc5171a2e21f5a932c15d2225498e3838622a4c31d9c2b2850d0806194a92fc14310e100360d9800ca4bb1fb44474f7d880e3df28b5c07f22d5209641288c8a4b71f8444752598ece142292bc1b30399495643b8888a4a7105429a525188123dba927c28b00ce4936811883aa4971564286524982a2) (ReplayFast.packedGroup 6 0x4184061801a96931d8c3768510968f37547db8e6f15b740848118e7a95b31d944454ad5a02a4a543de4ad384060a8c0e84a85903e201a53fc58d228529f668b8e2500fe39ba53dc0c9003529e614d81c1228529de1cf8c08818f01d40634a7587ea362c6ca8d831b22151c64b845b182129ce20183fb0d4616d433e4a718b7e0f22530c6950d323e7a46cc54707b630421cfc40307f61c2c3848682847b1bec15b40c7873e139426f83ff018e0dfc11e917302f9031e1cf80c70ec6236428840c789ca137c1ff80c691b30e7c28281a311b2139426f83fb0dda111c3de87c30f121a8c334817d019a01e47fe83f314c129be1c1837f21ad299e39592910ea222bc4814a619f4e29bc5308a7114c612245334a718922122c60d4a6194de304453084a3182929be5378a7514e2127c5394a75894a128461d4a6f890e12342478a7691b3137c272839f07fe2364288876b0ec645d4063ca6f018e05f2537c2d90706302246cc39f09ca137c46c8a6f02fa0b641c1837f181129be1cf88d907fe031e16982df0196031c7e84a598502078c5cd4a578afe2e2252ac4091f2529461628726949f1a645584069805e01a2524c3d71f11291e1e783dd1add2366282839f088e1bdc376824b0346236251fc5cf07f6091c03c822307ee0f0c2e58c5c91b313948ba85cf09be0fec3de87c30f1219a4337817d21ae0b2c16d80cd037201e41118ffd07ee3172459cc731f120ee61ec8c0c873f06bc1d088d90a2229bc223844d0dee1bb437d8cc3073e1a143518da3035e22cc27284e3252a137c1dc8f711f4a377c6e643b9835e0e241dc88b309ca138c94a84df147e3dbc09a8a851f36055c6e54a3f9166137c1ec8a3b111a210c51f8f43051e081c522c0791aed28fe2a38bf300f20fda51dca3b0a8e107251dc4091f6d22ce2728e6509ca102473743b9835e1394271929509be0e8c2aa83b9188d15562048fde87730ee42aa815711663dbc70b8f810a8e2d1c0498a42916704d471145559b8e04d46ce43b98772055c6f28dc71bd2151c5698ae5066e2c8a1dcca85152e2a4451784a31f010e8e71e8f851d1a3fd46ef8dec873f23642888a6f0dee330c37d86ed089a111c36986c10d7206bc27284e307424a541cf83a309c2137c0bf84f30f72317c33b90d7002a00440dc81bd00f20b8411080d108e616e41dc8b6911663eec5b48555149d22ce5b488b314762c045588a3d15b2010c0e38d4e947728ec5fb8be514ca024c6f94a3b9c4628fc5288bed17de2f7c5a584a5067228ea51fc09314fa29fc5238a7514ae127c1a08a3b822a397a459cb2714f22fa40498e228aab34842aa88b30c822bf45ad811517e922ce5b08bf91609155671185550c8222cc51d8ab5167228fc14181e3254d28ee0498a59022a2922459cadb17c204545a6455594f6155456a8bdd022a2d222aaccb511da22cc5228b1d1476106c2508554948b024c52a8115148929ee5948a7b01262faa5b4d2cd2585293e5b48a4f177a2dbc9614a4f949e2b140498bbe977b348403f8c3896df2dbc96485e717ad2da65de8e2316d22dba5ded2c3179a2db47008bbc98bf23642888a6f0dee330c37d86ed089a111c36086b9035e139427183a1252a0e7c1d1838908060fec33e825b04da0b8412380790442188c1fb8c5f199a100c1fd867d04b6139462f8e3518da336266ece5319be01fc7044cd1840e080c6a84cc388061a843294a6f849e29ba65ac6db243932763708341054e1d5464dc7d311f92cbe2f08b2e993317cc2ee8c2898c7176c2f885f51769316639083eb09b52d3e20183fb166b1c2c384867894df236428881af07420e8c20183fb14de2d3c59a86850d461e84341825b04da3164224807918c531ce1e783d31f2d318e1d183a107f608a41fb82472342044c007829d01020f148678c619a06317664a928298b3144421881af0712137c62c8c5d18c601e41238c7318c20a3441e883b107e013c811908f193210247b78d2d1b3636bc09a801f00fe445a64cd1a9193201fc2048f6f1b12347477c4c999bfe34c464c8e3098c331842048e0c98c3137c03f8c9b1986334480f8c609937100c64e4c7389ca137c64d8403051a20fc8478c73193b450c08991ba98e7316c65a8c731a36326610383dd190b007c641c025009131c62048cca98c7137c6f392d498bb13942018c5d228646ec123811298bf00ec1e24c5d993a10246494c59835e1394271929509be1b3c6388c6f048e16641118c590812324262ccc8500fe31642048f6f203e345262ccc5f18ba318c101857f026a2ab25fecd1507ba316259ac1af14de2d3c46c840307f619f412d826d17fa091c59a4c6f99ba32646378d23257a320a68bcd1f1cdd333e72d8c9b9c2601fc72d8e131ece3ce480f8dbe966b1ee438481af09ca138c1d09295073e0e8c26f83fb20ca01e41108ccf1ffa0f24867800f0d9e4684638859f0c4632142048f6f1a2e31a459a8c9098e331c464d4c8598f610246424ccf999e36061ff82d3007e3fa2667c2e11b02468427284df199d379e20492d0999f333c6bf807f1b4738942048e1a9b03139426f807d0102333e6678d7f9cde34962048e64999f333c68f4d1d826a347268fce251ef23edc80f8dd4999f10246674d1d803a445a66fcf43186e36da667cf6f1c3604d47cd8c371b9530e66678c390d26))) (q (q (ReplayFast.packedGroup 6 0x152c2a88fa91f6e3ec420a84df223a389406c804d0fb220143e3927321ba12b43c985088f8f050c0b58e6f072704bc8b64027804e3bba014c2fd0561009e1e5801f1e8e08043428d091a0a3e7c20e8889211e01240128dd500ea3ab400f8201083a221c4468889103a210c847828f179601240268393071a0024013802901b207240e687c70dca1f3a609c201180930467a38c0d8d0a0944604d1211ef130160d9828b0f931f2441e459b8b360192601c469147d3006188823497ff01fc027880510be026c08b818506852ff6307811282974364737402d805a052c0314bf9880e3e7a2cdc7eb11a6198a008c0110b360f125fbc01f23712fd63308837906e23525f9c03507892fc62b685c697df22c43f680628097012c3f8809a97db00ac1eb904922f6452a08ec311027204725f5c7eb111a019c03c8ead1e8e05443488fb70cc20a342d18189083a0f2c9224be9880e3ec25f2c1472406065a0acc08702b2049a5f1c2fb05612f8609f90f897bf00e45354bdd82a204025ebc417007216fc1e24bd18d3210725e6c02f204621cc8ce806497970e441474bc9a56200bc916887c978f04cc08c4bc390a6408c2a291c702a2008c9124bbd90e6408c01783b300c6116495d43b580560ed25cdc4ab08e92e562fc904c971f154c1ed80e11717170420e4b6d89be156492c444189be058221cc4410d5a10e25a1c2e92509232e05e88ca968313d436f84408ef31cac3bc4ad585d61c52537ca6f02f529f601e91aa94ef1c848aa4a758076473252cc079118d29260ce8534947f137c206853291b323c426948c79f5235ec1ed8f9e90db496c20e4839874e45323c4cf791d5a1b1609d8e248b83496c0264555807210441e14505817a477a1e0c0c5224d0e8e16b82c702210e7e015919a86174204154426d86fe0c92134c5f3210908e600a81de8413055c86d4179893a1b6438a415fa24e491423a410f99322e3c2ec8b8a820300948b8804881ef0a5c14e817881e316e433e827700720f241e283e508e903ae1ed83d51f11031e7c580c387a23e5a05fc1010ec61dac063824722ba040412380790ec61dac2828767061603c406384e109be0fec0bf80bf011a03e407580f71ffe01d405981a7033a003c00a80c304da2d34110870b0d8a2d3c1e4859f0d464b2c63040c3845a138c27284df0caa13cc1cf90d70186450c89590150b8229cc2b685bf06c208841fb815f14ea32549608239021e35cc3828b9514f2078c1768281017a313c5cd415f82be32545a48fa682bf0fdc110810f02be4b0411c820917122d045c18b95170e2e4c05e86e30a32477a104c1e30412081c1cd8269107221b211ccc05180617b45bf415f9f4e2e5453c815f04020a0477d8eff0a8e30020afcdbd1cb2055c7b2410f97862f1c5a18bd3179a2db45e88bcb17920bb42f68519017a225a05fc07902021d8c3b58505061603c406384e109c6139426f840307f602fc8959295202a0b5c16c82c704de1f043419143021e1a8c2df810588f641f205fc1010ec603c40638a77017e19dc33681a70f8102fe26f84e5018e04043b18a7704e208e412d80f1048e1d9c03c876b0a0a1d1418584e10806057c8a191bb0af6044c35180bf169a04141e083a31ae10f0605f8b4d060e3ffc138825b0782155453e869719ba3cd470481351ca515562aa8f3c878302fc5a683070c4e0f2c7ff83ff0116006c011827104b6034c1e088c70aab3b947cb820117290f06138825b0747102453e415f81a61c3416f82cd169e043c34286a309a60f2c1d18d0302be01343ef8843051631c466a43a398b6102462b415f840e08146564101818e069c06380f10a22091c27284e3020208f41258ad5049e01e426f902906160fec0bf87c30f7a433435187090f1219a486b90f514ee08940898c3d002206f4223844d147e0f240af82e107ee29d40ce80b71f4e0e8c5a48a790aaa2d2c22d8bc917e22e145ff8be305260b9c52c423d815608f2080c24b0a22091c26f80c7020a03c418187c30d4604041fb83fb09c23ffc3de866907820c1c35082cd01ee433452486bd20a6317453a82fd09c6139456a8075033a3e9c1d18555169229e45a5845b1792304c5c28bff17c6236414081c71da92d2e6ee81571ce92d261ea8f9094f32d645af848916ad292627084530d9e030e272840307f6302480a8682817f0ffc06180bf0035231e66786431492231c8478047003e00746fc4a498812357a185cce7049e2dba124c24b1edd03d6351862881e3031c27084df08060ffc1fd870706162d2453c80f101ea03e407587271ffe1a8c1248511014e006c5248b4b007e16e48b0867d0c262d346618ce716df10246834b4b880609c44748c0905320b82524c40307f616ec136867c84931a8c383840307f61e4445a867f0cf209b45a685b91b0103c63838b49018e0c2c272840307f62d2c07884c90492450c3678b4d21ea405433f87a50a21291e5238a491ae12d36136826f05c11b3e3b5851084930a5c14c824907421dac1af424996922d2c39086cf0532031c08184d10992092426f80f109ca0b3c53b827102fa0b44828825b0a221d9c3d2879118de091c5a68b6f19b630846248c3f16ce14645fe4b6f89be13946378cb31c6a334c5adc203175d2d366408a7c8493165c124859c96972d24063830b0e0e29e41ff8079021e) (ReplayFast.packedGroup 6 0x302617f82b497df0bfc3934beb85fe1bbc8324b4786ba143a466c827041520be1d383a907811f1e81b802f216a452a3c4cbef0a3d052e0f78222811f490c8e1402798b6375461c88cd004e35ec03c8ead011e050c0a88c1a811f3e7c61c80271af6023c27280791d5a316c6ea88cd1e8e1a146838d0b0f8e3de41c88c0d04b6304c77782590c6e453c122831f064220bc0a5841324f6441c1d486d10ec61434287853f089a1e240cb414b9d5a3edc2a5814a905f316c6ea88cd004e35ec7a38685102e203c42190231796018c101802f1f764a5c7c9414b9d5a065c0cc87890296034c04191a1059605ea3e3cc5b1baa3d1c1288beb04963bbc3f28f17036620ba047c0271af601e47568c5b1baa23347a386851cde051c0478f7904a2092c7778f1704ba493c10187c6811f023c0138d7b1f3e30e403c8ead18b637547378147119a3d1c34283910262303412e8f170c6e24bc93d8fb7168e152c40790f8811f009c6bd8c3900f23ab462d8dd51cde051c4668f470d0a05d420984df1812303412d8c1304ba3c5c86390df074e005c187837f1f2605cc017824b059603040318f79074a24648d087891c4a1f94402885f0686023c08b4c0d80ce49341464c0989be0e447bc876b24952fae033825d04963c5a466cf9f1f7e1a9c60680271af60fa446680791d5923367a380271af601cc6ea8265006a1a14466902310aa019c33081510b4649147db48cd804e35ec7a380731baa0994342883b181200d4128824b1dde3c5c8a987cd207223345f54c0d9f7e009c6bd8f470d0a3e4c62d8dd5005e099403287e50fd640e442180791d5a303477791211ef2092c62e4c0d804e35ec03c8ead005e3d1c13280650fd6210c6064c5da2a63c5a62dc027189f01cc6bd4c49836640b261fc76f0da10c660d98234804f0104013831900f5305606c82010089304e12e8a63848e3c5a47bd15704ca2fe218cc0271baa00947a386851f3e304c18c91b31e2e091c7778201003e305443680488633304c18c80271baa3e7c5318e6f1e8e1a143f287eb2046013c81c8843110a101c20e8fb10a7e3054272850d0a163bbc21888f70ed6091c7128f791e2e007412e82311ff60a340058c3b86620cbc0504c13804e37547cf80251e8e01043428d071a160f2c46383d107ba3e4c7dd8c3f1826050c03187eb1086101c7d885630a1a142c379844317b23efc13287210eb21b442db8c3b1dde163c8b28624987f298c73784e517d1304e7cf83dd1f760f447c98041118e0f2c5318e6f1a0e342c0938129001e02242b384071f62143428587630e6e1eb436881af0b6e12c41e343199f3e298c737804102ba13ac093800f002e0c641e588c707a2115c7c9431994c639bc0ae92a5004e37547a38685187e3de418c8f1704ba304c1288eee987f298c73784eb02ba049c00b80271baa00947a3832d187e455c8d98fbf247e3c5a61fca631cde13ac0ae91131c4a007495280271baa00947a386850fce408c84788850092011c20e820101a614fc2038eef035e3ec412383751172430a531cc39004e37540128f471f3e298c8ab8063187b3efc0a18157183721c47db4a6398363de47a380271baa1a143f287eb2072210c61d8eef048e3c5c12e831105164a641038a6298771f9c84787eb108600947a386850402007c145804904ca0f745314c1b804e37540128f470d0a0944777820104963c5c608c25d23662fe6926828a94d71b4487d83ab24f52966020807a9477097414548f788923ea452c8a3b1f3d009e013888b80ea3ab2013c88b0a7e3d1c3428c39004e091c1288f171ef23e7c1c888f7083a29ac4464ba988021a0a5d2c169010647aa47bc0410ac2231a445cc39111601bc0a180751d5a3e7c0138d0b048e094478b8f79174a2fe45d481311cde13940b4808311ee04aa5d4cead1e8e3de41c88ba915e12fe62a9854b1f5244747db4ba986f21eb41d2850d0596137c2728176974b3ab47a382511ef20e443428e250f1203640c9881714d7210c608912304be298e7dd86a31f7d222e0138bf91f6201d47568f9f04a2052c445854b1f6e105426f90dd0f2614320a5cf791d5a04c40a5878891173ab47a38f7907222a4457887ad0a1a137c2728fb7029239ba3e3c6a31f75197e1d392b88c0304f4813402780ea3ab461c8eef003e3d1c10086851f3e009c7c9802b07a201243ec87d7211e20144398889255e107422c853f0aa6152c7d48fb7223a49cc3e38e24804f3e7c61c80271e8e3bbc10080410d0a104401c83c50cbe18047d488c701c2154c5c38a6303de1dde18382208cbf3e7c020853f0ac2231c4368c1a8c033e7c01c83a7004e115c7db854b08220f0c233847d08b20f142d18c391e8e3bbc10086850c02147c0a180711876096c336883b1f7e215433046019f3e168c27980271e8e3bbc10086851a0e342c45688ab11a6222c20e83dd1f7629ac30286010b6e17e47df8ba9174a197c36b92a90eee2394457874d17561d8c3ac86d098773d1c342807104b60a2a61ccbf91f61306e0208fa9118e44323e7c2db0441009e7778f4704020f2c0138f9f182a1f3c6ea4c159e8e14fc00f8201004a040402484070fae3ec4811887322ae46cc7df8f170c6e30547db851702ae0ecc7378f9309ca0e9c20790c6982b137c209927b177a0e9c7c947cf8a7e0f2c03a8ead0aa6)) (q (ReplayFast.packedGroup 6 0x49a9a3c70b0e0e189a998c3eb266141868309346a6931d141a4534783be4c4e14b9312a0bb24043be4037806e41729a2c311046a002c08b534385320a6c122534189e2101299fc2d50b9947de37c91f6a67b00d41e3533b94ea11c41e45339893a1c5a99bc7090cf54bfe07c844925fe4c920dbc4e502b213948898083036d4cd637684c90b414cce234840d0a694cc63908628a65f18a4313856d0b3d428622390a0a23f091487a911ea65b405444952a38a924a8a184c1eb06114cae07e8ff8a6531c842b387c0a64f0df411d82788d6f0d8c35b53258ac64c8e2248510a64303e42b18511035e0d6405a531f810211ea98ec0f9089202ba8a2d14520013f9634586951fc906ee1d581bb00354c6e1389012a6331bc42cf531791fe1dea98ac0fd08921372955c6a30e424aaa989c2f905c103d639080f4a6231c9426d530f8b2a1c7a986c31125314c2e3a586428e3f0b8410d871f0c454b0e20892c2837306e412253099a460ad437a8510a60f1b243c75305842e0fac89f906b26071c1c26d53018e0e135a97fccad01694be60a492f8a5c704c49719101250d4bf634592caa1ef01f487b51038292440c6f352fb8dee113a04ec13b01394be60988192a5ef210c96552f588b6275a900c0dd24014bce2b0850ca5e3438c42052ef84b619ea535c7590ec629aa976c73f06514bae1e485b907ed4ba628484af0f714b9e2e283c8a5cb04c4971c31122194b7e26f92dea5c302440e4504f864602cc05782fd209d4b7e2ac850aa46b48d40e452dd837615e2338c3a70ce14b6e1c892caa5b3097c8ed52d788ca45e296ac4490ac245d428552d1862204c456e524b89be492a966c5b907914b2e12f828c8ce319c493d52c99a42230646088eaa58b108435b52c387ca0f127fcc3eb1ff14b0616b82db04f14afe3668596a57b0cf407552bb810e006a95cd083041d4ac614b829b03bd4aae3c3855d0f8108660768081015d084e10c821305c14a9e1f59062a547116c8ef529d87d6396a94ac0ed01020342947c0b300ae08e2943c14924e53dae34986891ed53fde34886991fed4a1606681769d7b152c75e524787d218c492383c4a503154c20e527f8a621ef2939c13121f105c60b88275200149b61c283770f79458620891609bd31f3441192570506458a5a3d11509ca2d1c6f4526580160282931c44904a237a292dc00f00d62de292cd1bb0ac21d643b190a124e149162248de8a46f03040438b78a45b1c843125225842e16ec313521d8aae137c28551198f0e446210dc2150435480609d819aa0bb16ec82e480381b2379c097807f100547960d9923722c547860988311253244f488651df8292147a8edc39106220a34637cc6f1075473604180aea393139409451bb8ac245c284dc4eb213546e690b8404a357097c330519d86f20e928c7c85510751dbe8b8850b0ede450a8bad1710ec6450a8b8c50d0a22111c8a142ab89ca0aaa8b6c4e523d945961fd850f097e14328b0c70b0e1a00e41e45155895e108c227514d8a5614c426b514b8e160f225cdc4231735448e32984030a11445e04191e1222544360a4811aa1d30a7414c812aa1bf14fc28550cd82861dd42904ba589de463a155cba521b106de0ad81b70555426e041812ca1031be4832507d8d761b1c2ce506b8e1a033417050618e16498a3e2c7c50fad41263b890c2a04f03040864ad380422b4a80fc13323b533761438cdca0230bdc9474d838daa4a02631c02f22b119c6206867091e71c3447940eb85d6360a063c0eb018d030e1ea80c296930f7c5a4410f98c6043a6c0c2d11b0102fe2b280bea00b1b649434ffd87064a72667c2eb199d33361b48c9698bb0db462e4a71881e29c263ac6ed18e914ee2eb853a86b30d6466646398c7246ea11ec2fd04793fd606292a29fbf18cc80843238e1a0c8a7e8c7c50fae01227c2c4e510713e06272850c9ecf050c0964f658f961f9a7aad1a7089d3ce637c859688af0e9c22b4f37a13619e277fc56d0bfe401277dc55b0a153a0606c809a9cf70f441da4e7789be480272fc4e50a1d396e8fd805e811f03f40474e5981ba065271ec55317a138d620684049c27207c4184e01814a006a6ffc039242937e601291c69be700e49094ded875243a26f4c08309ca444c88a812b015e143c37a837f11720bf412390649bcf04bc8f24ddf825e47225e6cbcd0fad371e27592649b7f101c7b74123824645d26dec201004a007c6ce80488f1305442a287889b3b1f5c6c8d02323651a061e7914a86ab0d5411d837d117119ee34083fd0cf5360e6679081196935460418124836f0e9c01e81b69a9f0314258810c90df1cac437928c9a631cb43a84d238df602ac8fb4d218dae17b468fc2f50e2505e617b81789a3b0bd42f9871898370db460d4d1b8ac21124284417d819a05f2114c0570451345e30281ef03ae088a684c40b0ea1341605d80e499bf235c34d4cdd85da17cc36d926c99b70df413b4cd98dda4aaa66ac6d50be61c4a669c6e1054d21be437874e999f1b6c1484ccd85f232b637a906491b741ec46d4c9989462b5636d8ad4992f1cac3be4c9586fa19fa640c13317c931c6303867898df411c1194c6d8e2a1d4445788e498c31b5493f4c5f8ed6143262ec72f0ef9316e17d86f903b60ada60dc72f0a321df25f7c6ef17dd304e176906b0415) (q (ReplayFast.packedGroup 6 0x7cc2ba81c2a82f2974192808309de47aaa0ac2d5058e0882a09d1b317761f9440e903903920cbc117523182ae0402889c4eb222647b40b68251048e48c292ac25717d602d28e8d1d11035404e92a841c84eb09d48095411884e1094095540f8bda071c95e506b8d8e1b2423d82db0b991d560f5906a8ea71d4c3548754a09b179495446778cee4132a06c29705f60b821cec1d717d50e661ce82bb0731502e24f8c60a23f06b41d2409d81b20272190c321223d2cde5658283166d429e36d90a719693f4601583d11fa140be00f8201205d4f469e8940984024ff61038eeca7a335b41018d44a3b305248ec45c1840e17029e3c33727a14f169e293c6806f085401b4fe58d2e3f92990c44926413fde34b8ff69ed71a5c7b54803803a200a75ec17f1d794ab600992aca7bb12dc9ee521181064842154c6e705514d962709364a76713b49d951e989ce47a294ac03125294b0e01c92c2a2ab1bb48aa4cd585ea33527fec0c11ff947be06693fc819303248f74ca595ba329268ccaf51a3103c620780f0a433103490c4bff82762ffa025c01d0095485e2019216873f0f541cf54078f0219e243cc1570a8e21e2a02c1432225500e01787870826464633f867904b6168c8c851d99bce152c09780d923b1491e01a9246a13705b418f909aa803007c1008048a79716349e54c8584023212815c01f2056320a2e0c69907ba03842e0928099171a3c64553ff87fa194a5cac66d172947e632591f8a7fb149c5cd53fba16a0eca9fcc87307654fde7298f4302ae36da9fac38304fd41ae1c1906aa7e722044764bf997f201925ddc25d177646ca72cc5491cb145ee1ea802b073e45ec06f45738ce607dc2b953bd89de4ef29f8c391181943063b390c0a7df0f345e453ed8ece4bca2b7c56f0b314fae18792989c6b13ac1d38e34a7d3407411b53e78aa62f929f2c843051929ae0ae8b7888cb156426f91790f0e119453592e8a7c707cc2ba85ca90f3116c43c83b2a7c317cc65a53df83e6006a9eec1ab0606031408642a985d2025c154462d8c5a15e285bc4df22f242dc43853db8d2240d492e841ca7b310ac064808aa7af158462f50e195ba339a869c40915e9331601c8411078932e607c8c65889202d257acd07198a2bd456e807900ea314412a8c65195e009412e8cb7a7ae46ca659c41321e13286315927a993f0f7441a4c8ba05a097c643d0e105152f16869841c978340343134bbba49a0a225b8c02523652dbe4d5832f13752b7656e8b6f15eb093c65c4add99422bd456e8255195d2bd66628b7115ba01cc65982511a0e335c63286970722097457a8c0c95bb33145b88b6f045a0a6c16882cf19c601cc632827704ba40943f5884304ae328416782c5052e0e9466b839105122eec0e38adc96e3314466293d900f643a465782c505a20884167820116de095c12783a5178a2dc46458c8707222f025e2c2cf058a0e9464f8cb707222f125b8ccc527b232bc10082c505a2088416783a519ae0a6414b831117822a8419d8b70a1d30a6414e812521d201ac1ff8fe8a7b309545b753d7a03a458a659c409196532ae1e891b6989b49348904bc599560b441628221189a08045e0c299052e2dca56ec299052e2f045e28bbb0ca20cd456e53d58366073e01081cea48304440564c8f859e0b4c14c829d024a49048744c8d991e33b257ac299053a050c0a38151191a2bd467c515f98a20f44671429b85360a741d3915ea0df0b9445dc32f20de22ea57ac4eb02592b7657a833715b94f4e2668110a7a31b8469853cf89ca43a29e6c0af05fa02ca9e5c59123314f261ed912ca78f35cc1ec8d78a78b0f741ed8fa6a787081402653c1878a400c1e453bf901e06529dec083063a04aa9ddc3111e194ee60668474a76f14345cd850e8ae715cc2e453b58df21b429d9c46726c94ec62048eac94ff164453f53af879a35ca9d6c3fb0a1d4eae2038ea6a753101c6ba53a7880e387a9d2c3d11a7d0c660d98318a6cb02249b2530985fa4c22929c16b00e1468e275816b24a5448e2b087672246468c329537182924dc46f353a3915e1614357874ca7431054220539f859217323e5c32316f10c6603f83110f9620c418c539d803e08145f6539b801608da9ccc40b1f314e5e17a820aa72b102c7d140c3818635c29c9c40919d14e462048fbe901b20346f3538f88123e827e6c409080e3f329c6c40917d14e2e2058f9ea71310240135387a072458a9c2c4091dc94e0e7dd840b1f5d4e062048f88a6ff10247ce480da3be2034458537d8ba617840e64bf597ea458a9bdd1630b522fd204dc0210276026a2a6c5530a9a3a9a04dc2a301354de60628478a6ef071c07541cf8546073a9bac81d10214d7e2a488a988b605248ef8131114e22a4402887726be04629b9d13d022d4dc640288a70a414dbe3fa8820a6db03048d04c3f8ee23e023afc75f187d4dae181810ca6d3111404280ae985b043c6168c270bc22e329b3c5d125654d96221842e978f137c9994b9f828e2e7c5e3536388921b3a9b0c2db05920432136c26d16f14d7e003919aa6bb022422941f183e207d4170515d816645740574c018366300277dc4df1df54d6e0a48da0a6b3100c28741bd837a09129abc25b22c54d5604180aca6a70fa41e1535182a2410a977c5a325dd4d3e1bd867ea69b4074119534b86fe) (ReplayFast.packedGroup 6 0x2eb20d5c1ab0f6e0a9417e944116360de46a882b50df21bbc6918125011204a42729091254a01546218229151e0c8c23d847d075a069c85181090082181460f8b21163a2bec55583a307c1307e28c8a8d153210be27a842e8c0b2cec5838b2d156e17ac1f0cd2127e60f82217cea70a963e62114c2a503561a14989944116360de409483fb024a003c17e8d51056a1be437786bd0da6022401481b909ca42449528055188610bc19181ed0b4608a43028cc30d4a1722302c47d0712069c60f85cf21fe310471786051d5138be5908ae5164a36fe3888c4791fe3172620cf611fe240247984c1f9d52307c9c14bb5976a2bf260fc3a31f5a18162a88f9a84530bf43028228885f0bf415a86ef1a46134c0d3810c878713d41d1cb21163a17b455542a5a8822c6c1bc82fd1aa208fe02c8e8683574c4ca208b1b06f204a41fd8125001e0bf46a882b50df21bbc35e84e52122310c33f8653034e04343dc84cd096e0f0c2e68621054a4e0a02acb1b06f24c4c621944105fa31040d587b70f6a1ebc02a8d51024a04a415a93dd021a003c1fd840309ca1af437c84cd0cfe194c1e185cd0c4208fa152c2a5183d08fe8518b692622508c7178ec080ab348c62087af07464d6420082fd163648ac6df802900aa380411f92e680ab06ac3da87b700aa0144a0a8e3a87470bf462081ab0f6e1ebc3da8b1b188e48ac329842f1ef215841d1900f00ae18a45b48ec902623a32623cc4103561edc3da8b1b188e3ad26dfc2fd2456348ca208c43188206ac3db87af0f6a2c6c16c81d303ae38ec2668055014a0432623c2fd245615841d1805900ae18a45b48eab188e04c47bb4c41a8822c6c1bc8dbf1aa2069c6918c410a223ad2217c42f1ef204fc09c8e449d13095412792e6885f3de476181311d1106ee0e98051014b0abc05282971c0206ec1ff8401105e10ba75ad18f1d6a3a9c0988e68a31f3dcc72e81331d353106a208b1b06f236fc6a881a705b24c4c6218d2307120bf414b86f5195a1eb412a8c4124de452491581d3048e142c33f91430af2168c98894252722463c72981311d2d509673281311d45463e348900908123c5a804d1ab231e4b2a620c2fd195a075c17e8cad0dea09543b9873321e6310275ac13f027238fa620c1a70f5a1ea417e8cad28822c6c1bc8dbf1aa248ac71d8059201e31041f2862300f623a42e64c4185fa48ac71d81d3166240242e583bb188138ee5b48629166136fe0d39309005209546df93111c5e3ad42048ec29c5f04ec71784091c7536fe6df9423828204fc6fa53d384ba476a5cbcb9709fe2eaa989c2fd06ee5112973c2fd0052419470086bd0385067e0cf837902ed2ae61338ab897630bf40528bb0a50724cc0f18930a32b00f420792e6a01f01648074f8395c22bac24a8ae49e670bf49154e87834e0422730c3ff0a15390e69c83111aad312e2e686249197146c4654c45a78a3e72616c7b50a21309e38387090f71225e17a80bd0a36225a582caf7160a13d457d4b3196623a7c73081331f052cc65988e4302723b025dbce871f060c447994bb39af23e441e88f9c966304fc0988e86965f173c5b49079021f2edc616810f0bbe17dc5d94aaf96622cbc55785d915612cbe2f98b2e96632acc59985dd16612bfe57f85df0bee2aba57fcaa50bc22bfa02ac055184d10be21787430da1310e384837b2625310605281bb1c020e9c2e54bb7985a043c62585e3176d30a65818ab30bc62cc2613c1ab27a5308e207867f0806465487d42a5854a511c61485e5184d30862bd942528452ed655285ed16052eb65d6928297630ad435f808a975b2eb42ea85ef0bd62ed25d6cbad0bbe178c5d84bad975a17dc6214c1f983e308462085f1188530862ef85db1889307e6118c1f0bb23082a23c5e70bd6312aa12c5ed0bca25eaa11c97d144617a450a5009a84640246229425188551160d383a4a88713fc27d89e89fe713d47f9544186ea2c6e0d382fd07492a3e5478b1b162a146c5924b1b8a32145c58d4a8f95222a3c28a8a9aa87f50f47a486891e7950f634b868b1f4107b680183c508f507560ea908083d307b40f453f583d601b49fa47cf860e428c02b87cea17f42fc29953bf825e051c56d93bea67b19bc13c5311a6223dba999c4590b464cf2988c4091ef1058e23484572666058c988543b804a1e22a1cc4491df546460179190a62329f453a9267262150de0a892229a0b124468241e983d2006a2b8c571003550d636b85e50e2550ce0cd881111461402a18c65b06e21c4ca17c8ff0efd410620b9040a85b1d9c288507f8b6a188251fc55709be11a422b9333147e00ec83f53fd8f160e0c29c52358db632d4905d20b11c93d8e00f883d107e2074847923483a3007c02241cb83a200140e54ed79b263b5c9fe8d4a9b2750b47b182011b2550b610182051ac101a69f4806890174b9440587cd180150ae1d383f2a8533b7c72383111d95509e2b881c2a3fb149c8fe46c78d9a1b1c27853419c7e0c4474945778032070c36686c70aee4d02295c0c10a5605daa12c5dd17613a2e0a881471d15508ea119425175e174c5d954258bda178462054238be617642f28baca8433ab42bf8e8ea83f1824855541d8caa402a45dc2f10db622ea5a4cfa7169235e21dfc32300360efc0678478a837196c34ec77b0d3a506646b890683e7))))) (q (q (q (ReplayFast.packedGroup 6 0x107e5cc84ff17710f0e345874e87471be42cf436b86d642546fa436b826604f46f74315948e2eca135c8eb11ca22dc84b85890d6610da114c26b045213ec27a8aa684d72e745d584f7156908a65cb8aaa841b0ffc00d41d58c52405c31041bb9f4e3e741e68f90821b0bf405584c30219004617e801105aa51120d5c36b0629055628c8373192d054e19c8d30829b250c00d41459276006a088c3f9175103d632d929a814b015c08840558c82506434d4051892a36fa014c61317dd00460d380291a46014400887a9185901463d687b70a21004617e8029262601540d58bb1245602946918b1b06f20d84621944101ea15842ac87af0222403c9ac93ad0a1e015c0288b690c5219fc270807307fe006c0a68fff00223e9c69181451696116c5848b1909322be20a6cfeb028a3b147458dea81eb14445728b25213a1cbc0dd40a5805213cc02a8b1b06f24c4c62194411a460bf429f93090a22142c730808d195a13840d3922b213a074c0e287a90f5a38040a68051022211f40528aa1154e2ab45598ab10bca054a052c0a501ea07545758b33165217a40aa41d585ea401207ac8e5212e10e2052cabf16262c445878b0d05ea17cc36b94308053015458d837906c24c4c62194411a460bf401486f5195a071412a87730f5e1ea43d68729213a06ec05280f5151a2afc5898b11161e2a9c60d81e305ea0a0c2f988cd120906ee5928ac316162c8458f8aab0db2196c98b81058be6347a07ac0290dea0bf465682550ee61ca436487ad0f521ebc14b8b1b05b2433c87981c5212201541bc83612626310ca208d23014a4274082814d02aa1b6424a80f482ab2a5c59d8ac716662acc60d865b03c60a0c482826b104e018452c820c82a71b6407a414d8a262a3c7ff847b01fa400403d410583562ec402a8b1b05b24c4c6218d23052e173c5578b2f0b961724611900e81eb1c4447188eb120220a462e8acb156e2cdc0f19396814b2a1c5778f8315d62ba428c877d120a239c8268d1d15ce076c550402980aa2c6c1bc836105b24c4c62194411a4600a4046822901ea03f408280a5151a2a0c54d8a990e5e1b7c0a28059151605343888a9717d62fbc3d987b5043a2a545488a810cb60a0c20d869c829b1b7c54d88e311ca240484b90c9192e2a5428987b7151e2a447ff84f5083e10ea0a2cd23151a051402c8a8a828b12642498a970f6a2a42052c0f5262600a407e82291a460154621814d014a2afc5648059157a051424c8493158e1ed456141459f463ea43a58f70814b310c02a81ab052e2c6c16c90cf005208a407a814d28824c4c1b083791762041403980fd05fa015c02c8051014a075400d81d30526348c17e906517d64b9c35f86d3045a05140a985130a3614642b48fff1629051659d8b13160e2cf45968ab70dfe126469081e31ee2399c0a288ee82a70a4c380872f18ba240c482890b10b6239c189831702a62a9c5598aa509321c420a9c1e31a3e2ce40a2c14510ae054c0a38e8f03fe3a5a0a9cdd50e96373a0a2c14502a63692052cd2300321004052824504b1053607e8d2304aa2fac02b80511d1220bc49e8949129a24c444b893e820b2a1c49b810500a23a22082caed1a462b8436f8aef01fa0bf4915810515ce091c8328beb0d7e2bac0a68c97120a239c3888d2109322a8402e8ade829b144c28d8fff15c5041669180fd0376096207ac2fd01ea075c11040f5852e2c6c16c90cf05fa04441148029011a348c0d5805506f20d849898c4328823ccc1d181050a6e11a425e84bb0f7203d412786a517662b7c5828bb681eb0bf40888537097a1ee425d846908fa348c0a680f521ea009c0aa8ae115d62b945768ae716824264954415582aa2c141f093410e960f0c59185511cc90f867b78d6b07a23db21e1d3410e960c4459185511e1905567348f1106223dca0a6c2fd022214dc25d84691a461a9c5d9807b15be2c144498bb6820b0bf40888d23020a05343909382829b11f43dc83c307c20534589842f16490536380850516422b945488b1d15862aac95482f50526078c471884f029a055471f45058a3210bc54643e196462a6428c8b3c878711f47ba8fad07862ce45768b3d1656311c95443c38e96009a082c25520ca2fac35f87b90d4a01ec800810487471edc26684b70f6a18a403d900117662bdc5838b03154a2a2c44b8af8845300a417e8d23052e2c6c16c90cf00aa0de462185cf0452044482883a309a2133c25e87b30a6e2a3c1e1922b155a2bf42fa8b2687873eb458285e70bde2ac21d1c47d011a348c1e1857b07c22ed426684bb07462a3c3028b11152e2ce458c86e30a09181636b85ed154e2a0455a850515510f0e2e7808d07860abc12a8605152641e41f08bb495272bfc614460588fa0bf469184cd09762a3c9158b2915262c3459583a3162e1b54282c4f50a090f0e2e78d2305fa42041f08b0d16562ab45da8ed7099a0f0a114c5cf00520bf402a80fd17de08a4840822307c201645da43e187c217bc8cb43e1965217dc5564229805203f458d82d91a46310ca2081ba805306ac14b8b1b05b2433c5d88055262600a207ac0f5189500a617e81090082043423e82b50df21bbc35e86d30052071485181d300b2014400d83a712662524498822903c61c4417a92b883572c6c1bc94410356100c09442a588123e62114c5cf0b96) (ReplayFast.packedGroup 6 0xcec5f38a7517260a041b282f1020a23ac477882920f602a41cd818b14d10af60558c3306622fec1aa8bd306762f9c53a8b9305020d9439b832d05e21eac1358c2f184a50d461688eb031620a40548a6884d719448a341e98f5630ba055c33f160d02a617e832d245630941788a75195a2c1c5c981c5066217b461440a7814e2f9c05582fd186202a460e87bd14ea0d745838b931a4648ac6568c0f184a071436c849509ee17b413540ab83d202ac5c98c1d180e29a40c88c31014e2f9c05488ef20f60bc43de82bd07360d941b18c1e857b057c5e9835517f60cc458341e9983a301c53481911862029c5f380a911de41ec178839706ca0d8c5e98bfb06aa1ef2055c0a717ce075c0538be705f630746038a69032230c425180a911de41ec47687d105e202ac1968cad0f7902ae1cb82bd06ca03a45e9804115f102a66038c1d05e227948028c0f015629a425187150e321b5c2e78c2502e62e4c62d82fb03b602a40f4822282e70bc438a86d7184a1b5461987190b9e34742f08c2f185615b40ee91f88157301c1788c1d0156310c5c940ab980e0bc48028c0f0156316c61286d70e2a11f424488f3182d029e6188c07183a0bc40b980a7200a303a053cc31183a301c0b98ad50912305c386847d189629a462386db05e2108c8148ff5081a029c21c8b9311e602341538b0720da063c44b48f380ae417a21ccc31196a173c36d829f05e2279410593e10bc230946178c2b0dee15b45238b950da22f4c274882b10d6212414881c508721012053cc31180e30746258a6902e62b542448c17196a311c36d82f111e641b443480a7031e2c1a479c5cf13ca0a4415381c5040602345c98307029623ca053cc07189629a462382f125160e5c5b1836106ca0d8c5e98bfb0532067403680a7059208ec13b41739862301c60e8c4b14d2311c36d82f111ca23bc836907b054e0234583818f109a0e641cb8b6306c20d941b18bd317f603044f2819d214601b47fe8b9302e60a1c617823b04f6317e33390309897311c36d82f11932239483682a701262c1a623c33b160d310e8028d21181e30940ee823c961747bc60b42a981760aa253ac35d21391ad636b871286df0cb41ae8b07035630ca0f1c2f72115057e1408c0706ae0be49158c25050630bc3db8c1d03c60e9416b815f002229a20f1cd2111da1f4447588b711c60a0460386d70bda078c17a86ff034e068c5348b6309460dbc95086b5040216220afc4a30dfe0bcc1ba837706f22fec5e98b630526078c1b787f911c62c2c95040a785d6279456a900508fa128c2448c0f14d2305c6a78ff50e1a031421180a714ea0b849ef815e90570d941ca420b97ce071c61885ed01d6503c61981c70bda0bd41978bfb06aa2f4c105882b11de3482620c2f906ae0e92616c2f107364234a1a4c298416307e5fd835517a50296060819d0149226e05e8517112a0bc4244886b11ce226c60f4c2389be143260fc4610d5a1c5256bcad7075e2b4238bc4a321161c5a60dd13f224e0fac0194c0988aa113c94a913f254d2ede04c809512292ed66e58f0d1f123cf45d9d03b1dc92ec61b58e1f1d4e04bc73448cb89f2232a46ec6db11b91c5e25187169757183c1f64ba9a17646725cec67903ee19fa5cbd3e30b960eac00d4b4b8c561a7c33c419f8182067a5a1c445089a449259ec6a50eae194a2c3c5870d56162a59dc151249d2ce612e82651e312cde386930296672c748204b2f95d64d62596c56518bd2cae86086a514fe49823b7d1710ede110c3af4b29a28646e20b1c56309be058a593c2cb058e05ea592c099054d2c8e27a93c6964303041c39016963b13841fd93ca9637137c2ac90b70a112c6617590a6962f10041d583a907f216542fe94070da12c563ab87611bd92bc61c8855115e12c4ea0a913a96231bd415a4b0f8402007c5704b0d87ba4f0a297c52f277107b606281ec954f425c4578aa7086d082e0f1828104152c2e103871896130d946304a3f8aae28fc909840d25592c1612d87750cfd2c0e34c8f3495ff0804565452d885214b427841ab8e5a06aa57ec30115f307ac1104af780da421a577c20902ae01fc90d4aed900a046a575c403237e47c22e2c68f040e23da01ec03d0b8a0f12574c5a915cf097c5fa4ae587d648b2571cc871891224e348889295c3009464187e320692b2e34588f695930fdc2aa4ac788261a8487848fd8946024c072908915a910ee1a080990875232e17b84a30daa31b244ac2f1109b060c945484b8922062c63047d38db2120c465884d0e291ac60c58095093a31841609010887f1b8c15387d311fa212c44a92930d6210fa561c2f1031e49f48024ab78842025c21e42a9855241cc5a14909817603a244ec51b06e6232c64b889d1211038e177884b20da1f4443482bd01c52ad61c487ba95671bbc6044a7b8dae129438b40cf819e29ea555c23b06552aa605d848501cd10ee36f82a710961f4c44a88fd08762a9e3588750953718fc54ccaf519cd2a3e03f901e950f0a6c6894a81898a12fc3e14a598af6073a340c02f0d01291e8698ce6919b434c664489790d20e62449c02f10b709945fc485789f61d42380c3411ec519161018bf88c0b434c64845c9804a2fe22b7d387107914de2ef8a1486df0dbc05c884e80230d5c00845058752143422a44398c8a15ba217c7431bd9)) (q (ReplayFast.packedGroup 6 0x27da64ccf351ad6080476f4a7b85ee29ea64bc07105212ce6200861b0c2a194a148c291192e2ce41338f00992f36cc12f8db6990f3d04788825d1b9d320e2ff865298db25ec18089cc8cd319a42e34c5f87560e9c51090ab1301316e1d583a7139642ac4b64c4b8bde17dc50a4c4787560e9c50890ab12ed307650e85e514212ad655a8c1d1445310e2ee896c986717442eb897a98631c243988dec983f273c2e989c88a6f307c29b89da983f175460f4c2f934e27ac49189f905d2041604b81048bc717842f189e0985b13d44a04c2b874e016c1f84c29874e3d242d48f3a984b1bac2ce4c1f8ba6278260ec5e112f5305e3758652981f27842f9896e980f0e9c50f897f1402178c1d78f9097f725ec0e389aa97cf35d45e9c3a71f320f447c64b95818e35bc6b983cd1ae12e4e00b844b055a02c25b1c80520724d12585cb0b093e121c4ff4b0b93c212244eb4b0793c22be424483c113ad2be648d84a313c110e61ff84388a7b0ffc1fc853915f214f20c3c18712b606444a94af9896e20ba161c2c30b652ad62ec85dd12f92aa60f785cc94d31bd40ef48f5a456194a354c9b312721aa419a909d133d23ce4cf83371365237650989770be628520c3c187030a271a44bc911032225d244ad2c90a7521a60d982011fa1215e4ec847f092e21264eb882f12351fee36c87108ee721cc1cf473593d227c4399c3a9074e128c244891d0782279a366c6f10b2d1aa649c89b3067227422ccc0bb05ee124484987148ae300d49a945278a7a14e42559126887f13948d74439802e049a1dec02f02a2018c1ccd1d321f10dbe23a8e35224d0d9e2b387a9034e135a1b2cb9d20e219e2087c70b0e0e043a15ed3c51ae20ad61ef8f9685233d2459c8dd684d71c1c269422790720fc2105c3ab0ae107a6354877c83a70bb480380a683571b54395885682e70b1c164806d164e09fc28986550ef1057e1bb8153834e439a0a5cf350d2e3dba091c7370ee500c601892ba821b0bdc849810c824317f45f8410d8db24ce2082c42115521fec21e40e38daa1c52054c4f50ea5029e1438394814b026471c406b8152029c6188c07020a30cc0528be700d62ad2055c15302660e5a035c6d5160e0bc403587130e2a11f40558a690d6212446078c170df647bc2118b63112a219c42c81ab17f60d4407182cb1736156422740e3821a48ac61240ab8b9e1b5417e810d184a1be40ee864d01c642042cc823d11ea0d443668c0f10b22fec055836f16c5043669085d31726345c615406b8daa2c1c17889e511ca23bc457907b109a2d8c0a58a69034203040868c0f09fe4a4c0a9872917f60d441bf812322560c94090914f0476006c5e9882b02be2e4c02b806b00f5052e17888ef20f621345b188ed0fa227940c586b1072e303c1b0836506c61bec8f78bd317f6305c1a8823b1a0a2974046812105720ad40e982c9003601ac85740e383ba0bf411e9081181e0d4427f815317f502966188c07020a30cc36a8b070152029c17889e5053e05cc61780a5257a1c4c85381c511d623bc0468093013220a483d8a69181e21342618b63044e06845c9810b204e082c02082c9058e309432681130bf230ac0f2821105022f4c7fe806d2176317c13f40a59862029c0548b07020a30cc0b98c2f180e1b5417885cf02962d8c1358c2503d241b443488e515aa11f41488b93044e029489b8a690082062c071429185e217846158b9517a60a0441541e9852207140f4426b853e30c460386d5014e0bc41058b9304d62b54472906d164a0a9c6078093044e130c534426b88fa029453486b109222c2c60740a5860e0292113c08d012629a40d08307204d052e2e78c31014e02a45838105186605cc617829f180e1b54178889510d6212414882a7038a024c53481e9184a082c2e98b9318560c1c0a541e98b9e19340894173980e1b54178817316c6060c1b388951b063374435847d172621244738291054e50d465a81c5011a024c61285cf0bb229a4615830711e607bc2b68eff0b9607a4113417385e205cc60784ff013210ec64e843f214e02ac31f8c250b9e1afc95f41738daa0bc48f78c1702e63354a1a8cb515aa2e4c61285cf0bb211f424881d9185629a40f7856d1dfe172c0d0905503d3103c95b417385e223ac472882920da0a9c046809314d20684261810b204e01041838b93050e17cc15e4105960e02a40538c31180e0bc40f48c2f04d60ef4607810502e60e645f390a7196a024c4778a6920f606844268b62873305fc1788a7506ba348c5c98a69050e157c1cc886b1ee2239c2489435182e30945cd82cb24550ef613582f10db21c4c472906d164a2f9c53a835d17260a1c79a426b8bca09ac3788c2482e7301c6188c2f0152029c17885070de604140b98be704d6429c65a808d012623ac4778a69105241ec085884d00822d8c813830717260a1c15eccdd057e0842135c5cf0be617942ec8b93184a30ac0ec865122a105ce6178c3113ca29d41ae8d23172629a42f9818b1d3e3a743138629092248ac1358c1705961b243998735224e0ef4202410585e211f42618a69031604145f38a75172605cc14388ef20f60e620f4c7ab014d041623e84c3095629a460b80bb11b902ae23e849d090629a460b85271ffd02a60538c07186202ac6198b07057a141c60786d903d20cc45fd835517a6) (q (ReplayFast.packedGroup 6 0xdc4480877d02aa144c84a895483571ecc3908fe282e7429c4f289e313b210041ff83f90b4605cc3d984af0e42277c7c1867913aa177432b8ff282e7429c23e89e313ca1cac4ec80190026005c4f085e30daa1c4447188e5120222bc83881551312255493681a302e60e9419681ab028904de4f089df13ca176400c8013002e0c4c4e081ad0f5e0c044f186d50e561c4c47188e510b2240445790c913120ddc1d2832d0ea231041a689b5203e05141b6813721790c4e4f089df13ca17641c487bb24fa238c47288ef10b22404836907b06260e5400c8013002e0cec0a2472f865e0e5653a89a086270da49468395050a262453a8355134226d436d8ccf054e1cbc62e8313217a1dec624913d1bcd17661d583a70b9e176485589dca55307642ce5295a52a45c44d05295865a1bc419789b50ca2048a949c0190026005c2838cc90986246c0c58144a4fb1c4c38c86d908fa49f44ea48498daa0eac1d48903120a22bc47387150906275437b844f20a613cc31f874c8907120c24e8848a517252419d89ac8c97192c3078596983f173c4e78c1f139217b462d45cb87560e9c2e5527f852e1bd4368527d8a0e332292cc70d260148b628a89fca4371c841f84c9d86aa26ea417c2f10fa5125623e84970e6a20bc24a8c9c8ba71b5c2e98712a433271428a89d299930ea4664509f8752005c22a909f089d484e16682d90749403e3798c309fcb26b40e38a149fc70eac1d390bb0b8d0d3e39b8375069e0c927b5cf6b201e289a7b5c65b0cba286a7b4cf691eb63f947f14f699fee3dac7b451f9942a178450851f1874e180c1f65069874e1a941f6496b845a08ec834896aa3a7144c28a909513f547164cc866d143d46fe28985190a2a258c84a8a00a37330a47a251b192fa174c4bb519787521bec227518f93e619044f7517183ba0e8a8a8c14d129523d620088f4a28f07949cb51398db60c2a195c32b048944ae51289ab067a27327f8cff112fd449655a8979143617cc50e510386ea0c92879d0d3038e26ac32089aea1e3285c4d3833d1391434e4bf864112f542ee200801307f2005c1d38b9d172e19e260ec61318492aa61d583a7183a190450a89a701d6173c8558aa8983b0eac1d389ab144603ac2e790ab1839053600c8013002e0534320894687470eac1d150b78476477284ec3ab07520a5c9da48f39232267c4e789c5213a270a413c82711e542c638387090f751fe634887f8a107288c4fe8927135642744f750559552288c60ecaa91436174c5094aa9983a17442ec8a148ff350fc7a346158c2a4152305c60b04ca097c6da460b8c1636ea356c3ab074e2aa2305c2671e09172e0f7860b0b95118605d87f9100209f447784610d5a422a399c73313c2123c4ff4733892212944eb44978e6a1ccc24e849714151cce23e89210e6624a2840d083123e420448e5083a106420424589e8a10727dc24b89e6894711f43d987a1214e1226244908313ee128c4ff4489924224a4244891ea14f0ffc1d483f9074e11cc89380cd0a71427604b859886170bac1858ad4a12b0ea41d380cd08f542461d583a9074e1c3423986d1095a1bf2846c3ab0da61b5436e85971429422e17b8714a1130bdc17789cea10f1b8436a89aca10712442458a0aa103121423f892083770e9c0dd50799f7a3e541e78fa0a0e714dc62389dd0bd62872838c65d253541a6396836306660c4a35aca290d6a285a82fc3a9074e0334893847b0aba49fa02ec4d100ba50aa82ac1d9184941461d586d30dba1b542cf8a14a03f27844da89a1066e2c62808c5171405084617a8210a01f196451050078cae264a413c33d06662672053c2ed104e21ac80380a7137a0846108908319a9401e1769006814f0bb415f81e5014e402619989b8904f239c4138cd50422079450e500786c60ccc05340558b9e0eac1d3900b0bf619544ed80550ef53ffe1b1833307293fc64b4833d12d93fae50985dd142130961d58c249ec30dc4a0d409d803a027259ec2d31ec12c961c2933c885f0dec217485788fa215a39ac47d0e691cce24a8732964318bc59e4307860e2c82373c6e716490ba617490b08d630cfc3584bc78baa511a53dc5eb14f52aae1be8aaa84e7155c5e3403784e600da297c4290a5d00f6207803c9fa3087c982481f903e46c27c1c56125d13d8e33892189ec30b2c99d4f39a68e44e2799c13d23893cc62ac90b69d03007474041b7a79e06da77fc12f22053b269e792589d8b0eac1d3941e9d870e9c2668ec180b20fba74fc3a707d93a760ab8e3e9d1b06b44a046118c221934744c1d9022510be20083ff05b20dd42174e4587523912306c3a9074e149425984728a57193430641a1870e06842954bb787521bec22a49a3976e268c049891c9d0f0ebc5034e4589862382195c3810e7a4054125832a9c77291c6f64e3987563ce2306c3ab0dd618342cb4e35874e186426583ec9c5f071c4cf4e01875e286a6f5c0ad08a529a600c86f114d136fe20083f906ee4d3a454c3a71f563e547578fb91ef622a47384d4f80e634ba610c017015a130c059466987560e9c33448dd98422372698c40107fe0ea416c837b06ea1d0c8544d17880e3ba264bc01307f2325c4c34d1380e6351a336c3ab074e19b48054d059ede4eec732425388020eac329825318493376009906899931bcc2274c9d8906) (ReplayFast.packedGroup 6 0x113c228801700ae469a9c3cf9d2707101c7d75377943e19644cc535380b6187c1f9534f8f06449c1698dec9fd70eac1d4836906c6289c83389ba98670a044ca45e99fd630cc50d85e912f14d160c6819112714d0611d827aa67f28642ea8a209897312c4964ccd805e166a47fc2f10e2623fc66640a7850e029a8a3c97b228e286a99ec9f109ea28a22ccc6d50b314cee87780ac91fb0bdc0c688fca6730ea41d3853108e54c660498948a62f0b040735309a61224f2989c78321514c46329878121514c264d1890d012e24d2982d18f13d54c0e4938641124530b661689f3129613dc5064c2da88630b449e51ad874e46b2980cded069a1d0a884c2cb22114bee200825325d3184c329434b8e0e10041ff8017052e1bbc6f6874306964afe0578ab29fd73fac4bb4b3187560e9c82a90ab11b902961ff801725d202cc82e8b3102560d54808899d09ee029239ac949127224d449b80ea892f0ea41d384950e6a125c505847f078227fa366c3ab0d993e1e1ff83f90a6642ec7bc8f351eea4afc34a868b1f0d4ba650489c7050e25d2973c9cd066226ea964c9cb066226e295fca09245a289a8e9d1d3140d486e1d586130b2d0a6614c873724fd47e61d3921b07dd175e8fc85ed0bae287295eca05141617b44ba464b8de2192a95dc94712620a0c499477f929a063c4e9438b8efe0e2c1b88986a56f2504490818b138d1f4e1d4812308aa24dc3e952ad85a611ea945cdbd1e4d311e3ac8dec928724344a4893f188e250a30ec61d1855192e1d5864a9f071bc41d58f82a5130e9c1f683ef00b6188a93fc7070dd237b24cfc3ab263126764cf89690502260a49bc937126a0cc44ce493786760cbc49b527da516273a8a6c3a9074e135c0d780cd229a11ea877c3a700b2131c1f74bfb97f6284a746d0ef1d1a14644a6526d87fe0fe43c18532a41728944e8828712fd26464ca89910bce3da289ec9d1133e0d0449c439d8e0e0a5c1d583a90dde1b4417f801315660e74915805f20c62c842d04e419c823dba873c34d02a542f619d86e6a0af25f44bf896912e224c482b843b89fe10ea82ec93112720a1c4a3501f8f761ee4180911e92a71eec3dc911f059e10ba3e9c9cf138627144e9895320ae1f4a80dc283050e261a808c97113860a044c550058ace01ea4b1c957125e13fc4b14ff388020eac1fc83a702be439c33f933e9fdb0eac1d482d305be1d6a7c1c6510b2d3b1e1888c629897244c32e892494f7273c4e2891901760bdc8498a7a988f1b5c2cc45eb91da02ec3e880e68a6f0eac1d385cf189614dc8398c47215617ac4be4d23945628644d89377130125966678a0f20222592667cccf12b614544ac4ccf8a32146c4fb4af7941e24b457b896499530ffc1fc85330a72429c0ce84dc961318a4356862095f3434c4bb4af785ee4a82561d13f0c510c2e51489af140212341854aab8e962aa2485c3a90ac2308422a48db87560ea493f45f187560e9c2e785f70bbe17c446d897a8eef015c3bb482b850a20aa481c3a925f5236e8558a1a88c30ffc23048678df20eac1d381dd2456167416482fb1e71186e36a82f124161c4a126c32d14520bc437c8a250756287c8b881dd0c7e09342ce8627236a266414286591056236c34d44618dee14121cac73d04762aac57b843883f307e48fd4313874e417c7fa890e84fb1bc461841e99382276413e80190026005c3de831313ca0da44ec89e105e2291c1d583a9073621ac473900513aa0e540f4870d0eb63cd20f4c867120221ac47389e113ae2c2c28a81e90e290e56691846084fb27043cc89e506d2186c19687a513c6333c19e890b134241ec1ce839512de0bb41cd414593c227043c989e30032004c00b891b04fa2754358814484fb27043c989e307560ea413e833d066626844da86fb20cd09f64ec8af913c227043c989e30daa246c84588ef20f606441788d8316120e5c4aa898906c62bdc11d89b481cb291c4e089d9075627941b4890313c21ef41788ec71586246c57c827d03221bcc1cb80e510d62cdc4738b150e32422c2e786d70b2e276a561c9d913ca0ffc1d580190752004c1fc8017074e2b0c4ea8ff5028a14cc4eb818f0a2a226c7ba89550eb606746544ac386d20064009801715860512763c9d913ca240c523839108c2348c19683ff0032004c00b81450a160cec19889a1136a1bd432781229a470cb400c8013002e348c0a2833b134111864f082f113b20eac00c83a90026005c48d8af904fa1bcc0728b370da21cdc4da8331028903964f289d90752429c22989d7011a145405d846101c909f648d89e113ca27644ea84dd02f2429c47189d704fa145405d92889207006400980170f4a278c30d833f0289186e3d289e3199e242c83d8903115e1cac00c8013002e406c4ea861b06264a3230dc2ed05de25bc48d861b2669333e66681550a2614543bec955212a275a1cac0190026005c189c18f028906b61d583a70caa195c80589dc83570eac1d483a705960b2423d87870b9905ce1a6815e81c727944ec817313ae14541ff83f90a66278c20080e30f6606ac4ef8fe30bf6276c32986411fda3f8424585531236069c76340e393ca27644eb851513c61cac4f087b916160bd433680e31312238c1b8905c82e7278c4f2872b13b2429c23e817313ba06ac4f087b905ea19b4071898911c6)))) (q (q (ReplayFast.packedGroup 6 0x104831863107c60c2c2ff858711061b6c2f58801158636fc28341d581f6157405c8f9b011a12ac260847d002607bc02090630d5a07544ff891f0be20bdc38c93f307c507561d7845f143a24942f881d483df03ec05c844b09560e9c18a8d7103de03ec2608b09287e3e7c12b8867121507be493824d00861ab44bd40b981f615841e880b92751075617b90930e3102e607d856721c20b9c2258ded011a157425584c108fa0eac1d4801307f20e9c83180b9215607bc356932b0c6217fc381878116421b6c0ea8b4d1b7e1eec3a9c75b04b11b6e009801705ae03440368277232605d22f5c01301f6418c2b390e105ce112c6f68729011a15842ae84ab098211f41d48929124e248c496904d11c624043bd836106d20db489f8c0914f6245c0369109063a05d22c3c0b7017602f481e890e861727fc48f8a0305ee1c6447188ed12021f4498b877a81730f3c1e8840107f2093418589ff123e27ec17b871911c623b448087d101ce02dc05c8959280e1ca49fa898d01ea19645018fbd0f0a44fa185c3cf07a20ebc50e892505ee17ac38c42e788020fe41d3870d0e16339459a8cc91a2233a46638691049b38044fe41d398a60f4467440fb874e074c0ed80fb19ca33a41e68cf083b70e9c6468ce681f7254c1d4890308a602342c3830b09e6004c6f687290eb24e440ed80fb128e28944fe824d00be25ec47089ab0dc20b9a126ca250082185402b8a230b32249a0edc30b120637b43ac8b4881f70c2c4818ded27221d6439489530752114c0468587008213cc1d5801701f6185402b80ad05f6076c832859d0b3e0cb41ab85cf0bfe18fc3dd87810f0a44fc05b824d0ea623ec3fe85071252186c48c45078e664224073424d849a274207dc9530616240c6f693910eb21ca40e983a908a602342c3804109e6100400983f900be03ec47080ed18e6141c21787a305c207845ce88bb145226bc500897f0be21b6c2468f971f561a4484248bba10e22ec499897d12920b9e1738341155124ce2f88cb51632238c19683411202057c49990c9129922ee1d583a7135a25a44d885f10422402c14189828a0f0eac1d487bb20ce0d7c45d8507104e26b44d2848d1ee122ee514920b135e274445d89be98e710041fc83a70f6a1e6c99a85fb0cf226c42838a01145a211c50f45078dc2141a4d8c3a71352269442389b08a0f141c554833d22792aa63a88c9b19a5141e17282e712d9074e4a983a91206161c18584f307fe004c4ef8cc90a0e291c6f68a5f0e521d6402f896f13c623844d0850d12761b843da879b068227044f2836903a5254e481830b08020e9c8c3895319922aa45238ded1f263ea49c889d708b63edc2ac926c92a7240c2c3830b272e254c63983cd19ce33a46f6939113fa121c22d8a090ab23e6a639c01907520e9c6728ce31bda4e444fe848f124e015c47081df17f63b8a4a9c30b0802461c5ca83a712a63e2434b8f3a92a70c2c52393970802461c5ca83a91206114c2c383ff00260fe463983cd037633a43188ded0eb2254ca1f87810e061d0c33c8b9d06fa3b148e78032a72f0c2c2009187172a3e5c9cb93a38d2e3cfa9cbc30b120633b46788ded2722161c3ac83a71f163e5c1e781bb00260ea4229863112a600644fe83af14363b1402f88e103be2fec773539187520fe41d38473224e03343c190dc92a710041ff8b090f021d0c3dd834d12a5240e2c3830b08020ea41d386f30dee1bb48c389030a6e06ec58486291e62015c2398b951c8a1ccc981c4091f2d3916981892a972b0e9c7d48f93079a3e7a481c6ed0df61bdc37986d30d7213cc4ef89e313b62aa44d089e10bca32d447588e5116e4e8a2c3c5870dee1bb4481458786162da46648a4708020ea41d38ded0b0e1e0c23989d7172a461c5548f931f52335622d8fb6972b0c2c5b485871992291c6f6875907fe141c3cd850c8b0f2da46648a471bda2e547f185cf0b0e17ec283458786162da43ac89e30e5233242798401230e240c4ed8aa91af63b1436e896f0e9a23ec432858704023d1a5cac30b16d2279466489df08020fe44ee86790cae35f45ca918715523efa5cac9df0cae141c30a896f0bba3ef4a1f8fbf0b263bc41008f488a0f33241858a471bda141c5ca4cc993be10041fc870b0e122cd44ee89e50cae34425cac9e113be13cc394875913c61b543a688fb11ce33544b785d916921c4c65a82f71342391448d4b69874e2e52283c6f70616291c5b487590a0e403c6f689d9214e2c2c6784b6993c20eac31f90530b9e0ea437b8453011a278c49d917113420d0458c4b4987fe1432481c30b074e240c5a48b31062a340c5544b4992060c2c1d386210e162e54554c9db13be19044f186f30eb238ea481c30b0802461c1d483a71f2635ec7d483d513c2276c4ef85e51f762c24798847325ea3eda185c40107520e9c6648903089e11448cb86530dda02349c8830b1f2635ec7d483d513c627844ed89df1342179458c834112750c2e5a48b69038a023436983a9002e0e9c8d383c106162aa4555814d06823e346ba8fa307aa2682185c30b13c52da600b82250c4207bc3bb91a6969310043298019074e077c5b486291dda2d247dd90f313b54e461d4844f0dda100466489030ca6465c00c8013074e4e4402f81df16d218a41e08eed1f4e3eec8798a1513f212344ed53918752) (ReplayFast.packedGroup 6 0x149c807873713ca26d42c385ff1f36145428c877c8bff11f4289926d18ba12bc258890513c2246c47385fe8b0f02e417389df01f6291c6f685270e6e26d480789e5162a27640a6847d0a86317448288e70b0e49b425784b113c2246c2ffc2f71a3a1c642ec896e8b0f3edc34b8f428a4f02e44ec82e7148e37b40a689e309f624ea0a6c0b901f611f4394814d0982159c2b084c313c23a9c7cc891b0a4e278c36a908b11ca22bc204874c8a4f1ebc94989c0829b1b2c05c89df05ce03ec0a68f9906422c547d886971e810c8640081ab9f661a447a0414d81f611243ac83ff0a0902e607d83a701723e240a68561033f101c7c6414d874e02e407d814d1f121c84200819f0de61bdc223865316123e347c991191f1e3cec2a186971411067e1d380b901f605347c4872119c60b9c6f6819f0356136c19087830f722c543ac8fcc86430e9c75083ff0752005c84a847b1f1e0b2c16b854b1242256c0c381491cc604b418e83a4835702e41d3819f1d42338c1738ded01f605347c487211fea06ac9368f951f1e152c50486911e75067e07d814d0e420e9c05c8ce305ce067c0d380f90bd61f0a0cfc3a70172338c1738ded01f60fe40a6872107fe0eac1d4801709b6067c2c3875b201e1cdc3ac83e10f823e341c481a3025614e47318f8f02723a320cfc0fb029a1c8426d83a70172338c173801319ba3fe410f85270c6217ac230414d874e02e467182e701f60eac0098f910be2067c0a68f89062a3a8406d81030dda017c79d8ded21561a6436d8a1b20a61754509419f874e02e47c88ce305ce03ec1d580130982130c29b831500be1bdc82986db1bd905361d380b91f2217c467182e701f6004c7c4831501b61bb499a84af1bda017c36d926d1f263e3c349854b1411036e511841b141502e617380fb07fe0e9c05c84c3029a0c5408180fd21c217ac06d86bb0a09036e17380fb01720e9c0a683150206438407e85eb099210041d58ded21421bdc32985371f763aac71180db1f5d053607d80b9029a067c8708cdd0d59067e07d84c90c521bdc31384c3074e3fd417383ff075637b493681ab1e72402c16d82c905aa46040cf80fd0bd614120cfc1a7074e3fd46f6926d07fe0eac00c83a900260fe400b810900f601c40cf93bd064204ac88b90670f71053607d80b909861324173840100ae1ab40a68b150f86194c69881d584ae054a0a6c0fb0172130c02b86ad074e3fd426482e70756240c0a683d103aa2c240d58ded21421bcc2258be70f8634bc0d380db1a7d06ae1d583a907f21e040d5880083ab1bdc2ff8ded049a2204a1f414d81f602e402b89030d5a0e9c7fa82e7029a37b40ea88810bfe50fc12641d587f203ec05c84c300ae1ab4173814d1bda13241d583a91612219c3c081ab8e061d6c0af87c0829b130c26486f30dee112c3e181a703a902e607d8401074e02e40a683150e42136c35688bb0de61bdc37d84470f861ee43298b090c4218a45f3837b0b7606ac80b8221016e071447e89039af60f447cf48fd9c8a2aac5148a0d135e23f44a548bb8172053435680fb074e0c5439084db05ce37b42c38b150eb22f9c9c580b9029a0b9c3568ded01f60e9c18a872109b6161c3ac840717cd161e17386ad1bda03ec1d383150e421f0c3dc88bb0f062c2483585870c4d1ab61d3915f19cd161e18083a9074e11ec16d8c88829b02e417380fb07fe0eac009805f0d5a053462c8ff9043e161c293859f0c7e2a643188b150a09149e07d872107f20b9c1ff83a9074e2c2431088bb120611ec95587870a4e0de40d190e1202d240e00b82d31fda46842f548bb87520e9c4009119255a37b22c3c0fb0d5a111c22585869127282451189ab11fa251a0a6c3cf0802224c37986f7088e194c7d78fbb1e8a1a5c5048a2509f60532449c3cf19fe37b436d8fbb1126403c3ac90bb1f5e3ef43448a090aa201e47554893874e0eac85583cf03f620047de86891e8a28241268893095e374c3dc80770f063aac2a58fb48db710041d587572552194a356c01300be02e407d83ab19ce1b6c22586ad255218c617380fb089637b4224801307561c8499586310b3e1d5c3e1842f1106427c1d088f49107005c62080ac910310041fc87810cf217fc85d46ad8172339c17380fb0db6112c6f684490026017c1d583a9002e219c3ad900f162a3e7c35690bb265618c48d046ad83f603ec7d086ad11021c8458448819f3a41cc34391550499219e07d84010ca63e7c40086ad287e093450984af178e2c247ce48018f0243fc85d46db81720b9c07d807919ce17ac23081d599ce17ac200865303aa3e7a2f5c3a90de6311c22a41d59d46386c67383ab01b646ec7cc40db827a454205cc0fb08fa10041d484c10ace158405c84550de61bdc329853703aa01042c38e1b1f323a8c7cf83e3027a391444080db11da1c644a445878752115437986f70802194c9c641d58802194c0ea830b87a207be2048d7a83ab10043298e1b1d463e7c6b880d91c8902e607d856721c215842ae84ab05ce10041fc844b1bda02e47cc8f9b03aa1e0433f81ef0616161c48f892d0a36141c48745879ae2010c4b989810a36253c283c06d00f50c2e20083f90f0242ec33c85ff16424e2a0f7c0fb0ace4384173844b1bda1e0485d85cf08020fe433c8b9d0cfe1954394808d0aba12ac260847d0026)) (q (ReplayFast.packedGroup 6 0x31602a90a707f201445b480b90802004c1d3805f21023b1459c8f971f1619e45ca824d0d123eaa02ac0b901ea06b402a826b0e3a37b40628785085e1efa062c0c507560e9c05c80f507f206b402a826b0e3a37b440085c700a2053418a840100320ea400980fb026e419c3c1824503f2135402f90950c2a1b6c0388291132107e600c801300ae07e207dc0c507560e9c05c80f5035a0154135871d1bda20042e3872300a20c5419087bf063603ec0af431b88020ffc3a1801300be46d403c831b07490c8605c80f5035a0154135871d1bda200439183a700a2031418a8013064247ec02f92c723690c860d680b901ea09ac38e8ded0f060eac1d490670f3a03141d380551002171c028831507fe478c00982db03d611ec02f9063180e0c8455980fb84a6165c07d4321904e0d7c6168f7284d7014406280b907fe03d40d6805523c609ac2f882e7985a3eba062c0b907fe03d40d6805523c601440628c2d17cd088e1d583a7201a07ac31340c58172014407a81ad00aa0ffc8f1872104d61ee41d483a709a623c43c18ded0da61e2c26e80c50f861e1c29880110b9e11f41d580571782088a135c0db14164cf47cc422387f2004c03881a70606100400c871111ca22bc1d2834d048a0a444c5898f130a26645918982835b014405c83a719c61ab467390e1079e040c8878cfe81eb1c34135405580a202e41d583a9074e2c543ad80551bda49fc3b186f109a6137429b88f1018a03d43c587872096053418a8f9d1f5e3eec08186891d56154450440f581720ffc1fc87c1195214e4181919c80ab0ea41d5875b162a0fe402880b907fe004c1d386bb0e62015407a87210e460c542cb90bb1fc603ec26a805f029a04dc0f593f50a72088c23d8247258104de7b58137132905361d39078826f3dac803899a81f70e9c3908315097a015c2f48f9d1f223eec7de8689049903d61fc80510172100426e87c11446036c515815f0cfe265c32d8fa080ab02e41d483a70e1e134c26e87c111e214f418181a72339014605c83a9074e27544ef8cc9026e01544f084ab0db203d44ec8495148e37b407d84d3064223c461887370a26279402889b481f727644ea83ff089503d605c89d500aa278436c89df095604dc664840107560ea41fc83a701f6120c6768f8b0e2237b447188e511de1ca448088af20f605344f182e7136a419c4f280f5131206b47d5929123220dcc6e6806d12a90b9e4f1872908020ffc18787430f461e044e08fab05e20ccc1e18ffe829b04dc66480fb00aa278405c89d5090633b46f689df09563e9c1d583a9162a1d6c39b87590f5e3dc44da89c1252a1cbc31440fb8172275402a89e10db2277c2558137199211f43888a4711c637b4480872901f630c439b89e5136a03d41b68989035a1dea07dc9df0ac210044f180fb0ca6276c3208c3881f7278c09b847d075603ec2cf80b913aa01544f081d903ba25bc4d082f5087624ea07dc1371992277c5238ded0e5202e44ea805513c21b64255847d0e222394457863f01f61d3202ac13707560b9c390814d064201542cb82550b3905364ef82e7148e1c8409b8cc9162a30c436689e521763f8c4ed89dd029a195c7de432193b204dc66489df148e37b405c89d507fe278c8f184f506423e62173c137199202e44ea83ff05ce276442b8a471bda112e225873113c61424260c4f51f45112e4ec89e5214e275c93685151f490b9e4ef840107f21ed43cd87a7138227944f1836900aa297c4b7828705ce277433c86570bba4a44483943f19bd0b9e2fd8fe280ab1e9c4f1879b13ca1cac3da89c106d2277c20083f90ca6276c320814d1f760b9c762896f050e01544c4867f0cb63efa173c9e513be10041fc89dd0cf2195c7df414d93be173c0a6413793be02e44ea84010d821aec09b871b0e3a49fc37589e30ca6276c260864110ae3eec3cd814d8ba23f8c4ee4137817227544f0813708fa120a09bc9df0956278436981370e220bac0a689a10dea1be4260413793c21aec3698cc90172275438a814d026e387417384c1213a112a260c9e313be100432989db0c823ea209bc9e10da61c540a689df09563e9c4729097199202e44ea83a9002e0e9c046843d084213044eb89e308e60f045a080b113b21be429281370c510536472909711d622dc4ef84ab0da6332405c89d5002e0534046843d0d6610844eb84c113c62d044ec84b701621be44ed86410b09130635d801711b602ca0a6c9df0d82332405c89d5029a2c541738e251c361a5c704414d93be12ac05c89d507fe278c8f1814d09fa387a255c9e10bb2303a173c6bb11b6112a0a6c8eb116e02e44ea814d065a0b9c225c9a1013224ea173c9e30da6277c20086f90ca6276c320858b1f7607145f18628829b02e44f188e50da6275455380fb89fe24ea05cc40101f611f405c89df029a1b4c379871d0dee1bec22589e313c2194c4ed89a105d61c5432085e511d6239471288b7115e162c2c282a30d5e1d3a0a6c0b901f6291c1738ded029a146426084ab0aba130c4f089d71236149c28384071f35149e1d583a90e621e8c83389e3138226d41b18333109624ea283c0b901f61464261891b0982278417b84ab13ae159c17389df148e37b4394847d0026279409b851b00be25bc4aa8d1d11c6240407a85071311146617380b913be03ec5238ded13b2) (q (ReplayFast.packedGroup 6 0x5c03d8071060e068433e917f025503fe07f80ef018a036c05c84d907560e9c80682230c4e18840ec8776821f0e9c6ae8f3d07a23cea083c0ff018a036c05c84d900ae4cc407e8107021e1be40ee82b6821f0e9c1d580ef01b603fc06280b909b2015c313900d00aa1e8c3ca85610aba11f40878439029a0fe400980711e824fdc4b1414d8246415a087c10f065a0e9c1d580ef01b603fc06280b909b2015c313900d00aa1e8c3ca8709035a15741c391fb244a1e3c39483c324162674091897b12fa50fc91a4123a03630cc4e6410f874e0eac07780db01fe031405c84d900ae189c806933101fa03cc02080550f461e542b085670aba11f41ff801723ee415c0878eb500e604ac093838102f5043e95d894b1292251c941821081ff01540778775018a036c05c84d90ace157429f805107fe005c1d383151d563ed407e8e2326e239b409380c501b602e426c83a700a20c5407980550ace03bc2ae838700e605ea077c0c501b602e426c80ef00ae03fc9a3810f1a0503fe06280db0172136407780fd020e015c0a681ad00aa15842b38051075600641d483a7162a1d6c58880ff0a6e18a40ef8f911c463f8c85d8f771dda093415189b081ff2c443d783ff002e1bc47c1899f0246173c0e2812b1d6a1cd2077c14d018a036c05c84d9035a015402883ab0752057c07f80ef05c2074c3ad80ff245630820e9c3a703a63392170c3a700a20c5406d840107f22c2459a83a7018a014418a80db035a01542b3840107f22c2433f91f300f5057e1d380c500a201540a687af01b602e426c81ad0ac2159c0af83e105c20b2c0608b1107fe005c93e81271d6a24e4497893f127a20bc4a642e180a20e9c06280550ace06b406d80b909b205340af83e1062a1ebc2b0855d08020fe408490a3059a0b2417e8629162a3ce4378867f1ffa1f4a0afc3ab07521d6c7f682cd0211053606280db0172136402a85670f7605340af90a30f9e0944884415f802e03bc170414d874e0314028814d062a036c05c84d90f760c0c0d680550ac2159c2ae8017268e189c0af8f3905b60424170c0110165057e5f383a7062a0c0c23e840107fe0fe400b85bb0cfe36fc0af8ffd05c203bc1a6812d06d624bc49f893d129a22744a5414d81b61eec06280b909b206b4028801300ae05342e793470c4e106c2dd8dbf2539106e06280fd00ae01542b0856707560e9c805841b1f663abc713842f1e91106e06d87bb018a03cc00880fd00ae01542b085671fe60cb41e1841b1f323a8c70d842f827a4aea20dc691144626ac5138a250e56102491a43c3818a01542b083219e7a05ce2038f40829b0e9c7f190bb224a05347ce8f91049a1a447a240db818a06b402a805108020ffc0098017074e1c1c38e87210e46133c25a879b0f4e37b418a8fe321761d0c02f814d026e07ac9fa837d0ffd0316190805501b61e9c3cd8173074e03147c580510802004c1fc8b6901f606ec02f8ec5167219e4126943f1f510c8602a80db0f4e031405c8f97064215640edc4071f45036e0628f97018a036c0b983a71f16014405c83cf16d206ec02b862903b627bc51189fd0db21fec21088e5212e101c21b41db874e3e2c1e781bb19da33c40ed8f3e86db1d649ca432183520ffc18dc50f0ad1076e20083ff07521a4434b80f5172a2c5485487810e861eec1ba90e681b705cc0628ced19e2015402880b908020ea400981db04d63e9c18d8b6900be3cfc06d86910d2e1e5407a931117290c6e0628f9684d70eac1d385cf0be2176c2fa8a1d215625f20edc9ef144627f449385f10db21fec21088e5212e10f404a894682e70e9c0628055075211cc2ac8fa3080e3e5a06dc0fb037610041fc86910d2e03d45ca8679162a320a062c05101720ea41d380c501b60f040b989f1094a24720b9c499093624a206dc0db093212044ff40db93e212344f340c580aa014405c8401074e1ed43cd87a7018a036c0b989f3138627d44f383690e56076c7628fe30bf625c42e7865313d60a1c8c78f93079a0eac1d38f610d3a50744c541db93ea10041fc83a70cf2211c4f641738902280420080fb037605cc2fd865313f219045ca4173940610041fc867913f6195c07a40db93de12044fe40c580aa1e9c3cd8051017210041d4801307f20e9c1e08b6901f6017c0dd8ec50c2a2ce433c8b95287e391424d89ee80ab014405c8055018a036c24b826b0f22429a06dc0c507f2015402881db07fe33c47cb8b15172a036c93f87910eb2429c2998fa31f4a150c9d18a0881b701547cb80c500a203ec1d380c701720ea406d817313de282436c87fb11ca425c18d89fd224e0f048539339016e249c3cb82f7030e1c5a18dc421086e13dc4a3417380a201547cb80c503b633c458a93a31729031602a80b907fe14240628497185a3e8a062c05500a203ec0dd871b018903ee1d388b2818b1c1c05c805100aa03ec0ed8b6908020ea400983a71bda03143c1878108e650fc5ca865314be017c2d085fb02e609ae1358493090e279a135c9f7090227a20b9c3a71f2e3e2c20d8e8713ed03ee1ff850913de28245128493098103161fc805100aa076c3838ded08020ffc3df8743060a1c9c06280fb01ea05cc38140fb8f7e01541828727018a069c028840107fe076c3838ded0e8603ec1a68ff281f705cc09b40f5874e3e547d583cd1f41) (ReplayFast.packedGroup 6 0x69e32e894c8343283c503865d131d03161ff83f90aba02e408680430026017c85f81890a723d141d583a7215a340c52383a90342283c4e38a0707223ddc3ad87bd0e461d544c78111018906861ff83f90aba02e40868043217e06247a28a4703424d1448c41a18aba340c1d583a903220e447bb875b0f7a24ac257809520ea24720c4c55d00861e843cc87930a6213740c3831302bf24840c48918821b340c0218a4702be1e2c33481f904b604320afc55d074e340c52383ff07f214cc7fa9387012b025473b410d8aba010c1ff8793021a14249c3410d9a06010c523878b0cd207e43c38fbd0eea15741d38f910d0a0ffc1fc84b10a6a01b46668dd2818b19747de40b9817201e406240f5819a373407a87751999031605c80c5034204341ff83f90abe20240218a4702be069c01386a52705069e204810c8343157c02183ff07520fe41d380cd16d21e843cc8145078229220c2c4010032096c1958290821b0ffc06283f90172157c4048043148e3e74352802703420ffc1fc855f00863e5c0668799021a14d40ce8488821b010c3cc87a107520e9c1e08185028903361ff83f9214e14ca062c0b9018a03347cd8043148e04347ce86a5004e33a40d0d39902bf005c0d0410d87520e9c239804307fe0e9c7c48f9708b627dc2a08b0b1f321e9428640cd874e159c0868f891f36116c7cb40c58172010c0668459018a1ec43cf8567034a06a40c2891b02be1ccc7d2418580f22da20afc9550a362792062c0cd08b202e4021840100320ea400983f902be06140d686a30e4229dc26981a7033a03e40628965176e11543c9917f0d761e3c1b0838500e209141488c97133226244c78997126e502a0d6c18508b2010c1d58013074e3e440d68315075e040c26d805f0f3242b44b291d3144106b66818185148e005c4ec85431f5e068698e80da830b0e9c0c18fa708b63e420c1c10f0085057e22c8043074e3e3c7da8f4302be3e941e689d916161ecc3cc80e482bf0e9c7c7845907fe005c390807914ee35dc0d3819d01f20f444e08127127638844aa89e113b239ac09a889a819b02e4021810d019a3ed4087c6a52711043602183a9074e1eac3d887b70ace06940d4847312b227fc48f8a01127e2714399833f1b05033605c804307520e9c06689d913ee11ec16b82db021a4e241d583a70caa173450386a523720c5403b8dd304fe09944c7410d8086102401386a50d423ef2066c043019a4e22083cfaf0d463eca07fce6d0d4639c2077cf450d463d2206dc3ff0a1a17ac73040cd8a860ffc35290c11f5d03160218a47075625943848793237502e60218eab0d4a009c2048ea2816f0f3497a40558e42291c1ff80510a62015428480958eb21d8c6f64055819a1c8498a8a4708020ffc1d58013214212c42f5874300be417c1ba8fd080a3291c1d584d324da4282021c3a900260fe41d380b900a20154062847d0aba159c2b081ad01b603fc07784590e1a12dc23d9095016e057c07388eb10fe010c0388095021a043c69f810700bd043e02880c508fa01542ae85670ac2036c07f80ef08b202e425b815f01ce23ac43f83f9212a004c0218071012a043c0bcc4071f59043e02880c500aa15742b080db01fe03bc1fc90950026010c038847d017212dc0af80e711c61bfc1d483a708f602dc0878cf31b9e054448789511e820bdc1308263109d043e02880c508fa01542ae85670ac2036c07f80ef08b202e425b815f01ce23ac43f83f9212a004c0218071080e0252086c3a717a60f447c78ea12876372204acf991d463e6c1f1943b1b95010e062805101b603fc02a80ef07520e9c2ae847b05b60b2c2b08043012a01045e9822104aa4e2c1d383d114a9025605c80c508fa014406d80ff00aa03bc25b815f01ce23ac43f809507c5039e3fd871905ee247204ac0b900a2031423e80550ace06b406d80ff01de1c3425b83a9074e157423d80b702be010c0839095012a249c48e890f0db21fec47188e5120222bc073891903062432073c7af0f464424495892d065a1cac1b9874f0d121dea04ac0b900a2031423e80550ace06b406d80ff01de1c3425b83a9074e157423d80b702be010c083909505ee1c6447687d101ce02544ab81811279025602880db01fe031402a80ef0aba425404a8097125e0154062856707520e9c2ae805101b603fc077847b0086057c23e80b9035a1c3425b80b7020e04340c28938821b0b5c6208934820f0e9c7508ea3029a0f444f7892703c605e2021c15f07520e9c02a80c50aba014406d80ff01de11ec16d9095096e1c340d6856708fa02e41d5801300be0c5431386291e7240340838655016e03fc087890f12ae253c021810d012a24ba087c10f01fe0684493891d125a24443fd8373050e238c48c89010f5e4a4449541a1821e03fc17b81810e32239483681a1221241720d0c40107fe0eac1d4832d0eb61eec1a687431bda4274369893505d224f20afc055018a157402880db01fe03bc84a84b70e1a06b42b3801312c224a40d0805f12fa010c0af8d3e834324a4511814d02bf06044a4414d88020ea47518eab1d2e1a5c3488ead1d5e2c5432988812151041e75093a51d4503fe2f8826b144503be02a80ef0f461e5406280db017213640d685610ace1574028810717ce03fc0a6810f2416404427f905c829b10041ff801307f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2124473847d15a9025602187b30f321ec404a80b781ca07a204ac0430f621e9402880110b9e0ffc00983a7062a03ec1e7805f0992478c6168f8c80a300442e7804307fe004c1d38f3d012a02dc33480510f4a1ecc3d880e5062a03ec02f84c923c630b47cc40518022173c02180b70cd219b404a80510c7e1a9c32a83a71f120ffc1d5801301720c5407d83d30a6e017c83186cd1c72414c0818e1b23c63a8c7cc80c5827a03144be8969130225fc4b38ad50e56238c480929a818b17dc4a440b98022173c02180b70cd219b404a80510c7e3cf44b789e1131217b414089db13821b343db80e2816f025400880b7017227744b785e113c102e6028863f075600442e78095016e2eb482986cd07fe004c1d3831501f6017c83191e30206386c7cc8ea3027a2a4a05bc0950022173c02180511e7a0e9c1ff80130f4a1ecc3cc87b101ca0c5407d805f0992478c9cc40958022173c02180510c7e1a9c79e8ce9148e1a1420083ff07560fe41d381fb215a184483987a50f661e643d880e50d0603ec12d871d051637b441e874320720c3c11d82331e19014667483a71f1200442e78043148e0eac01386a10c9a2c547d085c70b5227745088a1f062a14dc2f786dd0f661e643d8897913964cfc5038057124a0bbc0c8886f065a0cf41ce89a88023014400880b90086025435286a3004e3e846b88f3d016e08047728251008602540288f3d002235c405c86a5004e1a8c7d080b704023b943428f6f07220ffc00b82471e1a097c96591db107a399481c93eb025502de6748a4707560ea41d380b70f261eb43ad8f6f072225b44e990ad13961aa432e8355130d02de1d38f891ae200ac34280b71ede0944772801f018a01143ec9039189203d61258f0c818b33a4523840107fe005c06980e101b23e5c70d8b93015a37b41ab8351268a1d0c3cf92b6816f35c41ff8391051e20fc847840b1f32031407080d9016e3e5a062c3a71f1235c401583ff008a013400e8b69016f346c70d40959f3a01460088043074e0144087831480a302e4028854b008627643d587b10f3e1edc4f189e113ca27043958095067e24ea04ac4090c35014600880b900860e9c20480270d4a340c7da8315012a27642a985511f4e01447d74095818a010a028ca470ac2447406d40118172010c0088051012a02dc0c18f9a816f010c05c8011074e014404a86a30d0a060c79e8fa100e6372ca1b82650fd6210c8908f6f049609445da409587560e9c7da8f9d0376152c20480270d42171c04a8561270502561d38f910752004c1fc8a07075e27dc84a81ed12b624840c0894080a300440218051012a02dc08780b91f6a3ebc2a5856113b102de1d483a708e603d40c18f91016e3e9a07ac0b900863e942a989d9018b1eac3d8879f0f6e043204ac05100220ea41d38f9b1f3a3e246748f99012a11cc97a8f96812b291c2b08721262a036a028c043080e3e74352840b004d004605c8043018a1a8c07a855d00a200444ec80951f4215440834095808601443528027054a010c028855d13b202541ff83f91012291c34283ab07520e9c2a88f8900e6372c5de8265107644847b784f90eb6278a04acf3d0aa23d02008c0b9018a03d4028801106410156351938e80a30ffc1fc855d10121c84523805500a2025429c84b1031104462038f10802303d423e80c500820044475887f03060f8a008c0f5002602e4062811100be0ffc1fc855d10121c8423e817f148e0eac1d483a7028a00443c593fd0a7214cc02a816d06f23fd43de90110eb61fec75a8948802303d41ff83f90aba202402180c50d46291c008866d15ca16546f687830a7201b4123827a828b03d405c80c502220ffc1fc855d10121c8423e80430d4a009c3518a4707560514008866d15ca167c4cf86d30dee1c4404a8a0b267a0a92008c01301ea017c1ff83f90aba2024062872108fa02e40218a47074e07e42fc816f0a6600447fa87ad20221fec4a48a0b031e273a0b7ca470f421e0c6f686d30e22059e4be899701e70a044e7401181e60ffc1fc855d10121c845238401074e14cc3de8ff502a6004437e9300828b1c842ae83ff07560fe41d382d50f16173429c8ae506f2267c3de411187fe0fe42ae88090e42010c3528a4708020eac00c83a9074e015c10f821d18b211ac0c48c1b0a720de41bf83830f7a09143a940f58086031435280270a2602e41d380f5019a1eac3d887b70ab2043498181111f9a3e22088c3cd273103d6021817f148e0ffc1fc87090f421e643cf87830f2637b40af853501ea27640a281a100ae059c7cb85511f4503d61fc83ff00861e7c3d0815f0a6a291c38487831bda1e4c3cc817f002604447cb80f500be076c0b3c0430d460ffc1d583a70a121bdc2268625273e409a07ac3a71f161e2c3cf87090d46291c342821f042e44fc0b78167030a03d20afc3a9074e4ce41e0818702be243a088c0430f3e1e641d483a7034e282c2508b0b078224a2062c043018a3e9c08887990f3e06ec0d041a787520e9c24f848d094a27dc1e0892083430ea41d38b0713b104462898043019a1eac3d887b7037604364f289e313c2270436a88fe818b0e9c05c817f0086291c1ff83ab00260fe42ae810d00be42b485f81890a7203143d687b306f20c041d28755065a04447de8c4b034206344a281a7132e26644cd872b1195) (ReplayFast.packedGroup 6 0x34407283eb00f20c6a072c011074e40141f740d18026005c8f9806d01a102e600883ff0a1203941f580b9185a3d0205cc3ff0a121a5c6b88ee501723e62072c49727463e5a05cc20112fe25d427a8970812b2ad402a801108020fe4523943f166a2c5c07240558b46014404a80b900aa1a1407f863f01de0964342801100b6089420083f9287e4a2433e827115fa461403d40ef8d0a004420083ab0752004c1fc801703ae291ca1f928918562cd433c8f370f021e1c10a871f1bda424437e8a8121de44ec0d180d080ab01442d1801100aa288c50986d70ad603bc2c488a511ca1c4423e928881df015402885a301fe015405c8095038a03bc4a38a250b4600441e583ff03f6016ca0a901f02061f0c504850d071213ec7b98d750e020a3a081ca251446004476187a31c8a4a244e68a810d6227ba077c0b900aa289404a80510b4600441ff937f0c463cd40fd874b128e3d0419f850d139a31b402d9415223d015600883a700aa0fbc05c807100ef102c152407187fe4bca02ac0fb0022016407783eb0d4602e402a810300e2041c03b86630eea1ef408789d108120e440a2c0791d4501de1d388d5108a1fb489084091f123a8c81b80771b95043e981874b00220164039810f072210247cc85651d45043e00883cb074e273c48c8409051a12447c48dcb27f220ea083c09524a101c6008861d0172025400983f904b6197413280b70f3e041c086874b1ee23704244933900e104364bf828113a1041e12d840100320ea400983f9002e0e9c3de810709124ce40af847300e20a446d28dcf048a29ac80a410787fe14347d141038f6e128c981405580aa03be028937e817302e404a80510b4610041fc80ef0206335c7bb8f7b0d4619e43c3879518623dd450487631ede150c7b9410381de02e404a80510b46102420083f91f3a33a47d086a30cf21e0433e8797216e236c5b789cc81df025431f80110caa03bc523861d0f261eb43d584091e7a040c0088ce90c3a291c5348ded0eb24e62081cf6f04b2040c7728ce9002e041c1aa8737133a37b415186f30166386a083c937139238bc5b94103802210041ff801907f2005c37a82b920ca0b3416482c705fa236c05787370eb2464c05584ad048a14cc13f806d00ea259475a8f431eea3eb47548af11f3503be05c809500a218fc2d18a23142615ac07780ff8c464dfa079c6f518621f02077c6d70caa100453a89ab05d632d447588e511de22dc836907b0b12071412c894701de04dc9a18797201e273485e89ee81df004402d8afd06aa4fd497389cd109a257a05cc0b90caa50fa05cc05101724dfa052cf45002246b405240e5a5a63e7205cd43f00221a142d1809500a2291c311928900b602e420083f90cf21e0433e8f370f2a403c618879711b607ac3b180e5029a499c8a640e587fe005c0bf807b04e201b48ee812d1d6a24e449b814a81570ea43798c47089d02560558094817310041fc8b351a2102ae1d583a9148e4e4c3ad4095865a01442d18011012a071405c861d01ca040c07780f30156043c02880110c3a071431f82f1020e238c47288bd10b2240445780ff12ee25fc4b388d112d6078415f8b252522260207fc1e50a7616cc50b86ab0d5e3422055c5a300a202540e280b9020603bc07280110c3a0cb41ff8017142a25f44e78a290b0614ec0ff8fe5117e230c1a888af20f6252409589bd01fe0d8c05540f380a20434079897c821b0434087c9c9112a25b2086c1e705020bc44bb85d311822342081c10308123cf412f80f4820f1ad482887128207025407d840904960e9c0088f89038a0f2c7868bb522c601cc4188d71211e40ba072c0110b46014404a81c50172187434287a126fe1a8c07180e501f7102479e40e5a71e0e2432e828d107a40e48b1840901e9038e19683571a4502e69bf801107560ea406280b9069a1f0c3dd9067251212fc37e40b9818a188c008805b282a10041ff83f9002e0d7c1808afd07420884095867d05b602e4286832d287e288c4a389ab1762023458c40b98022004c1fc928900f6157405c40c58c46004402d941507fe004c1fc801706ae0bec1a887c3044204ac16d81eb251215748c2807b017305dc03840b793020a044e9409584a24e12028c5a3002241542eb861d2361010e30b8c2a8023010c0288011018a1ecc3d880b68023010c1d583a7012a42b40fd80110b9e02e2028c04307560e9c04a90ad03f600442e7805101731e6405c4051808602541d3805100220f3c79d8ce50b9e03ec1d590ad03f6291c342840107fe0fe406287a50e3a37b43a1830f01c61a9c341825b04760a2c6378f0a81c7038c02180c50f4a10041ff8a47074e014400883cf19ca03ec38e8ded0e861ecc2e78315012a03941a8839c81cb010c1d383ab215a07ec00880e504ae3db2072c5cf21e2175450f89a9067a316a071c0430c220252062c095008607ec00885cf07560e9c85680b98c2241ca04ac0510022173c0218013074e025405c831501f614dc1e783d900be418c0818f8301c619a406240e38172004407185f70bc62872071c97d0bbe25e2062c3a71d42010c00880b90a6e38642e783ff075619b45f886550d4238e482991e3018a3e3205cc0110b9e010c1d3896f13c2178c17a85ed13ba276c336866917e226244f286550d420dc43668e3913c626843959291120a)) (q (ReplayFast.packedGroup 6 0x1c5484582f5122101c602387b700aa19b400b80130022180c1d38b97008618741f883ab0b8e016402082d505920b6c32a91f108fa19a447687d100e2317c50c8af70bda068c07183a480e323b43e888e312020ea41d3872b25221de494d82bb0582144c4c7891301d211ec28a818d15810156023802701f6010c02a8a1f008e009c1ff80710f6e281c4a2850d09f60a92038c043143a015450f86d5008e004430e897913960a044c980710f3e0e543378a0713721a9c199872d0b9e347c47288af0ea213ec4a240718086272c50f8a1d002218744bc82f5074e28843de83691d8624944a2818b067e31841cb847d10d62eac4738d21142101560238043143a004430e897905ea192c3c987ad0f5628445108a071a4223bc83d894513960da40c7928d07364b241408355132501461ad83a4808f010c00883cb074e014404a805507de03147c98d7b1cf600ac43e87e10fda0244712801d236e01240238ead01aa159c03a88931e8e3754141902480ab004402c809500a2005c05680c51c4a039c02a83eb00e23ea202ac3ab20a60152062c409012b01440218011002e031402c80f3015a3e5c70d80ef07d6025407340c5818a3a8c1d38f8900220f2c00b83ef1ae200ac07f887d0fc246dc70d80b3098e02b207fc3a71f1200441e583b4818b0e9c7c48011079601e403a8d711e7a372c01592b310fa1f843f6940123663b94053c2471e1901460628043074e00448b88051014e0fbc7cb80f3874e3e2400883cb080201e40398ea31e7a372c9598bc910fa3e6c3f69403206e3e82053c3a71f12010c00883cb002e03bc6b8802b076a21ec43e88430fc21fb407980a71d86159c25f8ea3015e46dc70d40f3874e3e240158011079610041c482f906ae3cf4a008ee5048e3c348be92fd1b963e8403a88e9074903be008805b07d623747ce40c588120142053c29701e61f0a028d17100220e9c7cf805500a23ea41f78071874e3e4c00883cb080201e40398ead1e8e37542a9802f17924f6c7db94031f7d01565988fba80a30e9c7c9804300220fac6bd8e7b10fa1f8402a80511ddd015643a885f1a160a7c14b83ff002e015412882470e8a236c93a8f791e2e1d647378fb102720c441a340559a160eac8dd8be880a30e9c7c9801107d635ec01583cb28023d1a021c0110756168c0218055052e03fc03880271a1601447dd8f9f22e2188c94482fb03ae031415892d5271901c60778011014e41a43528f9d01fe101c0388fae814f03bc07f805508020eac1d486530df2041c84e872904ae23d417c87bb20ce029c51289cd13760ccc08440a780aa100407f865303ba041c84e825711ea0be43dd87830f020eac37c83a920ce00443e1853f05fa0b1c16482b90b3a185c07783cb07fe005c1d3812b015e12fc8cb83ef2182010445480a7049e09e2084c0ff0086288c512861b1399029e32c80ff0b46259c9bb80a7130d041e16690b102070d5c47a40ff80aa0a5c2d1810301de1da458a82cd1a0632b4352859301fd040e02a80430b46009c0288fbb22e203fe53a862280a3010c01385cf01fe014202ac043012201542e7805101de009c07fc11303b22ad2077c0510c9a01442e78011156a036e02d9136812b00441ff83ab0752414c37b845508a61d9c25f85048123004400b933b0165015602185a308020ea404a805518ee31e47128b150d4a194c2c88e1b012203bc22a409198ee31e458a83ff0a1e4e9a02ac04300220f2c1ff83ab0752005c1d380b91a0e342c7c980ff01a63b0c02c80db1af63ec400e802b008e1f644028103185a1d6c7bc814100aa24d449e8eef0122091c78b9275023a39ba081c011098e114207fc0430172342c68380270b46039c61c80ef8bd600441d583a92376114c37b9288817310041d486a50172039c075845508a6461c3b3856108c103ae20086f30dee194a073c9a3261102e635283a901721d5c3b3876108aa004402c8ec3074e2a641f78c311bda12ec3e082df059a0d9c08440b980223b0c35287c30f720dec0ea4095808600441d38fbb19fe340c7118b15012a3b0c02c80db07e63ebc2638c2c812b010c7dd80e519fe340c58a83a700220eac61583f107da010423e91bb1f5e02e40f282f50e3223ac414809481cb26b498c8928817325a4488809312610256107805504ae3dda02ac2a3028224d2021c01107560e9c31f805500861874325860f17fa0fc41f68e3920a60714020805908fa025405c8ff103ca44f493e82ed0bc24ae407340b980860154008864b0c1e18fc1d59053002e38e41d383f100b202c404a83ed08fa2ff40e2861d20ae02e42f08e2301d6268c49a40b99452273c4d689f112920bb421d409587fe00441d383ed23c61edc61682a48087015431f83ab0086288c8b889ab05d6025455a8cb511ca41b4072899f0b3e1bdc4f780b90dce251a072c5a30c7e01540218a2322e2025455a897b03ca26ac65a88eb1052238c48088bd0af60714075914701721d1432188c9108a03944e68123065e3272072c5a307121e5c1468a271ed641c435785b2817326ac5128341128d025600886171d11010e02a8011008601542d1840107f2025405c8a4704f903464b98287138902e633c943e812b015431f85a3002210041ff83ab07f20254089859f07461ae436086f7287e19e433e878701723b0c3d1860d061a) (q (ReplayFast.packedGroup 6 0x3d12054c927135604144f74097871217741438a1f104e3cd204ac911112e25a4154897081270e247b88f3f1fe20a1c89540558026010c00880550d76486c0498fa7174617a2049c01300aa01c400880430d76486c00b83a7098a13440588c2f0122016c6bd8d791afa35bc6978e45231e16a404b89a8812300640ef85e91f7643cc776407188020fe4a03405580861c1c00880470e3a486c6f68c5119fe016c2f4404780861c1c00883f71f4e33b402d85e90dd637b2009c0430e0e00441d58013002e0e9c7f18b970b8e0b443c08ded0e3a0fb2021c01108020e9c02380550122024c021870b00e23b0c04a86530f7604842fe860d0f020fc41f68ded213a010423e84bf0da623cc52980a9017224a44d6810513e102e6021870b0802011c04880950ca601543dd83a7002204843c0909d00e23b0c2fe83ed097e0fc4020860d012637b436988f314a6420c23e86770b961c54477907b017217cc4b38ff1105502e647588d711c602a438280430e1610040238091012a194c02a87bb074e00440908781213a01c476185fd07da12fc1f880410c1a024c6f686d311e6294c84185670f0e195496781e10c7e3ed47c88cfd1d561a6c22f838d109d02a600880710122015404a87bb0c1a0e9c0218401008e194c2fe83ed097e024c38581210f0237b43698ec307e2010484e908308fa4b3c0f085cb12e627fc0688268812b010c02383ab074e1a8435285c680e3010c0488055008e1f0c3de86a50cd1010e0488055008e010c00883a7143a287c4e586d505e201c43e18a0720d21a9423e83f10e2a010402c88ed124a1f440c892a11212257482f89fa80e3010c50e80551396024450f804700223b0c492807120d212fc4f686b1128901c602180111d86249450e805513960bc40488a1f0daa011c31f84010ca642c43dd860d13f6124438a88e5115e01c484e87290e7a40243a740718086287402a89cb05e2024450f86d500223b0c49287bb0c1a27ec248871511ca425c20080470ca60e9c4d48071156e0fb425f89ec81272a6c0234091808e1d9c31f8a99162a33a42038cf680ab011c31f805501221c2c049409180aa1e5c0218a21008e1da43d7863f0122024e54c8b1481230ffc1fc870d1012484c67d81a3199d01560238011080201543d08653012a01c4049809101b64492048c0550802011c3d08653012a01c43d1870900220ffc1d58013002e0e9c2e38b970f020b6c16882c91bda03ac2848c2d0122387c11f80e68127015420080470f42194c04a80710f461c241ff83ab074e33fc04985c70f0237b4075850905cd024e02380550f4202540218a1f1352024c1a089448127010c50e804700aa1e8404a89a9196a2394457906d05d6287c36a87a3140e1004329863f01520a9c4f6808d08c101c6023863f008600441d583a90b9e16442fe9067143a287c4d489b90e5a0cdc91a4055808e00441d380551d8601643dc86a507e10156023863f00aa023403886a5012a02e2038c04707560e9c03885c70d423f8a038c07100aa010c49289a901262512038c011074e0fb423e80470c7e010c1d582f9012a1a843db85c7143a287c5108925140e1b54395908b11c6239448088af02aa1d3c4ae832d06f2068c1d24055808e010c1d583a700aa025435086a50f6e128c2e38071143a287c49289ed140e1b5484590991681025617c810280ab011c00883a9002e015403886a50f7203ac25f8dea80e3011c021801107560e9c1f883ed008212fc25687b90d42171c50e8a1f124a16644fd4055808e010c00884010756005c1d380b100aa194c30e86a10d4a171c71185d712f101567048043002201c402a83eb0bfa387450e8925093a27b2038c047008600441d383f11a5e164c30b85fd1bf608044bc40559c46004402d80550f6e3f8c8924055808e010c00883ff074e1ee428486a100f2387c70d81211bea1544503404780220ffc1d58017074e011c02a860323e20fc402c80710c9645c482980b123c602543db80b781ce30b470f4095808e004402a860300e2044c0e283ab20a645c4325861d004e0e9c1f885c701f6016432a91f108fa19a43368095133a404456a913911c6025c480892b016e244a038c0470022187401383a700aa180c1f883ab0b8e03ec02c801700262e5c16d865523e211f4334866d0e16291c1d480710f5a1eac3ad8095018a02b44ce80790bd62b5426b80e711c611ec7118df51c2a240428992bd07161dfa062c3a9008e291c02a870b075601c43ad8011074e180c1f880590082005c0098b97059219b420083ff00321bd446d8b11188e1cdc046824524ea02bc03c84771d6a250a038c043008e004430e802701f601c4062810d2389031604a80470022187401383a700aa180c1d585c701f619548f8847d0cd219b484680c5120a239c388871505e2307a062c0b71336261c1b49290816f02dc395929a812b011c008861d004e015407d866d02cd01c600883a7008e015430183f100b2010400b8013172e0b541d585c70caa47c423e86690cda187400c87b700e225f45148929141628ac4cb82f30e564a6c48287fd254225840d18c41110603940ef8fe51bf501c602387b70022015430183ab074e171c32a86690c3a010c0388a17238a25fc5168a0d06e234848df942e80e300441d3804700aa180c1f8805923e211f430e86d500e2) (ReplayFast.packedGroup 6 0x29654c80430e0e2c5405b8f9f012f1a347dd40938086004420086531f5213142658721012312e4048405b8026010c00883a9074e11f400b847307da280430980198dba27e2009c043002210041d483f9074e004c23e801700321ec43cd83ed0c26181c32986790126144c239805b1f263efc22d89fd13f6195c501405b81260e9c009805b08b64e02049c04300321ec4200879b07f200441d3801308fa0fb430386790e36184c3da8ec3002e0ea40498e45012e113c2ac85651f723e6c7548689139a062c4a34097812e004c02180190f6200441d3847d07da184c00b8ec30126391424293048127010c00c87b1080200441d3801308fa0fb400b86130ca6024a04bc04300321ec42008011074e004c23e83ed002e184c329805b01273edc7cf85592719016e02180190f6210043cd83f900220e9c009847d07da181c33c871b002e1c1c1ff83a900b647f4239912721ba0b4c16d8ded0e864c9c09b8fa100e3101c7d9405b808600441d3801308fa00641f686130f62005c0494019802611f402d80170086004420080a90c26186438d8653016202ec0528019018a3edc0498017012e11f41d4848b08fe3914470918f00e103162008043002202a430c8013002e184c32983ff074e031422d8f93012e15042868f8c818b010c054871b0e0e004c008861308fa02c405d80a51bda1ca430386190b9e005c4fe8a0113ee27e44fd85410c8215ac3a6858510ca23ea052c47d00b60e9c14b8ce3256233e4657845b014902ee23e80b98162010c383926d1c7502c6021870707520e9c239934f214d02a6009847d1d3e004202dc04300220e9c9a94019802e010c3838011080200641d386130e36194c0ef8ded24da016c7778ee31dd6116c049c9fd140219044fc405b80861c1c38d8ded24da004430980a500b6024a052c9a513f2071c4b940938802005c32983a700e243cc66a8f9280e3281423f89ea80b7005c23e83ff0752011e286844e802f11f4021801108020fe43c887a50f4e033485380170c0e19e402382cf05a2343c67c813712ca01b413f40478086004423e87a70f22429c38383a701563b04840401788fa010c3d38791214e1ba4383805d0e4e420416280aa8027010c00b80130f221ea43d2805513a627344e480b71fc642ec4e586570ba23ef2009c01700861c1c00884010026184c30c87210e36181c3298ced1f5237b40388fab015227343da879d012e03348538a27245a3e92009c0170086004402e809300261ed4182879d1fc6011c262834b0129011e02187270d76011a009c017012600444e680a507ee3e9c009805b1886272a052c01713a2024c021870700220ffc1d583a9074e1314265871d097214244e189c70f7e271421084f520ce1c1421b8f8d19ea33cc7d789b3112237b439687d51002169c2e389ca8127010c00883ff07f20e9c71a87b30f320fb44e389d1098a12e428489c3243214cc27a8fac80bb010c00884d100b20fda00bc01705c60bb417782e50126017402180110802184c30f86190e42194c4bb90d31f510176021801100ba24444b484d117dd0176021801108020fe430e8ec500b6017430a83091c8a249c329867d1f763efc3478f468127010c00886e9016e1c9c268891114ea245200bc0430022005c3c887a500aa02dc7f190bb014a33fc0498d0e814b005c05b80430f4e0a643d287910e0e00441d583a9162a49fc3ad87590172131425c80a514ea24dc7c340a580861e441ff87a707f214cc3d290bb1fc60e2402a83a70bd234047c88cfd1f763ef47da8f45014a1a2c05840b98752010c38383ab0eb602dc14c8bef126e3dc205bc0430e0e1c846768b1524fe0db47d440938bd204dc02d830880ab010c37480110ca2486a00bc0430022015404986190f322fbc26284d107fe100414b80430e0e1bbc6f68743002e0d4495f409380aa0a5c02187070dde37b4008840107fe0e9c04986130e42181c3298f8b19d633bc7d480711f5602a405b8fa50f0604dc3a1934100e647e205bc3a9074e144c23980b1852e010c38386ef1bda1ca450d8feb13fa16c42d7845d23e902a63458f3e812f282450686411409024e14b80430e0e1bbc6f68729071200441ff83ab07520e9c5f784c5099612e428487bf24da200483385c701221c140498f9119fa3ef47d78fb508ba117c04b8a07136e16c42d786b6812f150c7ce40938022010c26284cb0972024438283ab074e171c1ff850901263ecc7ca8d0d1f72117422f80970a863e8204bca07136e16b42d386b68127004402184c5099612e4048870507560e9c2e383ff0a12134404985a90b4a16ac6708f8f1f1a025c4db892113d20d8c05d92c4812f0e9c2a18f8881270ffc2848043143e286c50389ed13721a1c27a83331f62094c7b9409187560e9c2e383ff0a1228044f389f713f613d47c68faf0b523eca02ac0a900aa02a404b80a90086004404886150dd6486c1298093098a132c26880948123004461584010ca6004c0218011012217a44fc84b91f4d02a6021801108020064309861f0c321c8432981df1f523b9c5fd90f312ee0a1c79f405580220e9c83b8055012f00440218e3523f201641d383ed098a025600b80b107fe142405b405588b20e24021801108020eac1d4801300aa094c3298615184a1bac0e28093098a132c26887bf20ce02540548287012e)))) (q (q (ReplayFast.packedGroup 6 0x1a20ddcd9f26be3742034c1bb00d2028c0e78fa3079a154c7a082571ee601cc6e781d517923ad40c08fac839f3ebc051869f039d078600f915a83bf08045c741d98b6a18b2034c1bb00d24e0a0e9c13d027e385a034c0a303a6101c03441d788262cd481f81068353296499840e58c5606a2034cadd00e63d046e780e500d2387c12b8f7302760752034cdcf1e82095c03481d51ee5039667b862b0a9606a47d640699dd2095c6e7862b1d6a093c08480e51e22321c7d6830f0366054403441d5877a3eb40c08e69208a051c1cc41d38d3e101c0e7c62b1aea3d0477483d1002e1f7c3eb884310e639ec2d181cf04ae3dca0e7c01f04020e44144825b0cfa32cc20b8fad17ba373a0ddc1bb080e3ecc7a08ee900e6373c81b81ad8fca40e462481ac838f01cc6e741bb880e3d047748fb31aea1a4404a81ad849e3c420d4c413012e041a0d3d1cd222a0bf465641a3a636433445a4103805e040a018c1351c7d00460088030834300445944191802207c2067c011019d05860088160831300441df41878022444a0c2c0112081060e0089416830300448de417b80224e820b7c011194105b600893ca82cf0044155415f802246620aac0110881053600890c68297004491f413780223fa2091c011253d0486008927a823f00448f5411d802218ea087c0111ec5043600891d68213004481841078022101200dc011003504160178c108207099c899406f80220aac03790d881ff1a34133937a81e730d48c540a584ba0292051c0a31d2d03be798850a81d746ec8ba87592142142a074c3cd0a8e404c8cd40e78d321912052c31102ae46a43f2880520724e6c08f40a39d424ec4052824f1d2640ec05140e5810603f46a88b272341038e44388852072408c8168009206902960528da481b718ac350940281ab45bc08d40d1a6e608d204fc57f0406027a066c7410651032e3529186814b02940398d3e818b004431590410d3e2c748c340c18ed62c6a031c02b09be21c42ac91790286116403190b5255d02ee3859336817304d457740b78056408c439806525de39ea058c4df08ca104c40440a989be49aa052d3b11d2e028c75080170fb22074100801f275602a43428691014a3aba054cea12756028c00b908f111208040e283d10082107405483f1044a3aac5c6939d0d423aba054c0170fb240e43eb80a91d5e3124055c24f1d2502a60088ca307a221cc957902315ba1a7c6508ea9073e145c75290db22462ccc6d240a58c56461c127857b24ae3a4a051c2551d1d027e32181cb067a0a3a04bc4e70f0e025c2da8b4a812f44643ab9188812b097c1008ae281271bec17d82b681230d74656405d89ca015202dc2a324ca073a02ac011010647b4093921102f62c9c06091730196469c056914f0565011e79f8f41086a3822021d26906a63e02014c4c30215000e0518003013d006600884e5010649d490890d923d6143491c8529034a2c9c9b6817a802f0f44817401387ba2f42008c3a70022010c00986190f4a0fb4262852b00a9004e00986d30086004400c863f2436011c0148017016e3f8c85d805b1426286450886571f7a1a54614405b808e00a400b80b721760064009857d19fe3ef4048868b1e8900a602380130da6004402180190c7e486c20083ff07520fe402a8cd9098a2be4227805b144a285c51680290b0615f417f88e10a1a31d4722894b0f6a19e450f943d13a207941b4818b1825016e00986d30022010c00c863f24360154023870708020ffc1fc86dd0dc21d245098a19134e0a5c17f8ded18ea1d0c33c8a1106a2195c7bd404780261b4c0088043003218fc90d83ff07521e743cd879100aa2a0402340558026015450b86e313e5015600986df012d00a60098a170dca26ba00cc0130da6010c38380110032016c02e879b0052131426884b900aa49b46f6829701290156021802900ba1e6c00c805b08023edc02a86528053010c02e879b0f3a006402d80130da61c1c0088401012633e47db8ded0ca64bec3c0861300523dd47dc8fb522561a3c7a1409380261b4c05c405d8032016c00986d300861c1c00883a9074e01740498a9907da37b43098b211f523edc2ac844f1f6210cc4f980978dba27aa049c05d0032016c00986d30086004420087bf019a0c147db92e90e4d017600c805b008600441ff83f9098a132c25c85090a6630b47d6405b80861c1c00883ff07f21e443d3805b097214cc67c8b151f6d016e00b80430f4e1e440668fa48033010c008840107f2016c00c879118e242ea00cc05b00261b4c02187070022100402e86531a0e00646f684cb1001017600986d300861c1c008840107f20e9c30983650f361e0402a8a511bd9016e0218707002210041d3805b1f7e343c58a86530c260fb4265805480330e9c7c9851300260ea42398fa908b6006450040558086015400986d30022486c309825300ba131439188f50129016e00986d300861c1c00883a7153237b402d80911426184c90d83ed0eae131451286df13dd024600980430e0e004436e86e3144a27bc26280aa80b7004c36980430e0e2a646f6851300220e9c02d809108fa116c1f68f930c262c82048c011008647e402c8401074e029404886530c2630741f681dd098a132c04a409180863ea47cf8721012d016e0218011074e016c05280930c260fb426284cb0121) (ReplayFast.packedGroup 6 0x3de47d482e71c490bb612882ed05e310247a342ed911a210c17642ef9af6389473791d91f6d0bb620482eb9ef20e4478b8fbf0ff24b2a174d30d1e1d0b9e2a9821e85cb45f453142e389d218d408342d590864b6a15dc2bb00d10b060398d74857709549c642a7880e06aa126d32f0d7e111c46c423f8ac21a94153406980d208fc108c40905820844051824d0576154c9f78fb704ae3d0c7ba82d51c42087c407902322fa0b861278f1285ab0e44030805d049e39ac789813104ba2f9215dc0611f4a3ea42a5815126a21fa487182571e7e3dc487c92870276399c02e8e1c849b0b0410880a315ba0aec56e82d505c2374c7da81e104990b8656e82d515ba0b840f0826b079a154c56e862b05661a7c6db82571b8206ec02e824f04a636cc10f8811103a461c2bd93d485c333ec6e880c51f6d0b567d48dcd05663e9a160c40905aa048431b816f05823c5c81d8f4685ab102410882c101460b540b7826b079a007c46f87d710e64abc16fc45901510b560b78fa8858305bc77742bf8c56461a108c4090421094e6a78d988447382472991d91e85085e6e080731ad508460518add0422085c1118e251dde094c7db854b26a21f944028de71cde13947a393d71ef209fe09d83bc84a7342c01084df0242104c2ab814d0c6618d478b90a1036649c48b58e6e84472b740b7822304a63ed49a887e5103a095c35087670ac2309c891824f0af6388c7bb93d51e29094e56e82198d3e1d9c2b08c270431088e7758dfb26a21f944028de7059e391a10cd12321fe163453f8781214249da10bc21100c2028c224911d0532088c6bd80fd238608647dd8d0b004e31949b4800f07d64a9c23d821714ea503426c9359275a182479b422388922d1c88e8257049e01ec07e821926d2495423d84d709b214fc1f5827e842b11ec26a4211842209ac1298add05661a7c63385610429084601583d101460afc1608add042237547a38e2528021f5c43992af08b2105c68580b11f6e476473784e526ca3b2408386bd21f502c60138557016108460518add05aa374c11187d710e639ec2d1816f0c56105c0c28fb509ca152c10886850cf21dd473693711c450b560b782b31ba236648ec8d9f059f13949f642c181462b7416782c105aa09aa160c449168e44746e9807305810b56127825708922d1c88e82b3055237046d98dd1054a36da167c3d100560104224911d01462b7403d82cf1f762d1c12b824f1f6a152c13f42cf88922d1c88e82b31f6e39bc7a3854b28021f7487185610d9e4a1c7bc42cd8d461192160cd971a76365412b824f0a9635b46ad92e31ac90afe56e82bb9dda0ade7778dab19620312159c62b0d3e031420b8b34847f102411f405b8862016a154cd9f00e634da11fc069014608fc0d48fbf1dde3d1c3488265206e1f943f5903910863124890828185023c5a0d4c069047e028c0d482a9005e0acc12b82b70aa60f349ed920f049e3c0215bcf3f1ee21a440f242b39da23b9c3489037055749740f442a981463bc47d58f490aa64fbc7dc825709be3dec1c882a91c4e0374151813b24022044407804f10be408c04d8343208a410c03e830f1ece39c2154cf4904ae3dec1c88061049e0a4400c8e7102622f920d4c23f01460aa415580a303520acc7a290370fca40e4624824f1e290ace0308add0ece15840fc87210d4a309c20c87c3054e1ee41bd930702d906a67de8d7d04ae3dec7a4824f07220fac017806105223c6481281b317761f943f581fb103a210c047828d1c4e1a140d442ab9de23b4412b869104ca40dc6268ede85530a6411f42a78ece309c8914299808209f6030807a84d7313c6ea423f847e028c7778dd5189e3d1c7df83d1005609ac13e828184963de213ed4010fb60a62135cfbf1e8e3c5c3fc8094847f093c0ea421f87224802108c3d110da088a0eac21f0146084411f826b079a09f40ea427f9e8a3ed478a8f7725c639b20eacd7d1af2095c05186a504fe042c6ae8d2f07de1a440ea427f8ece00649258d5d1aaa35ac69b91e11aed09ae11f80a304fa35ca11fc0a307a200ac00f826b0aa6237c8ad87d90fae423c81c8873111239ec20e827f047e19648b18f0084ff09847dc426b84ae3eac135827f0fb240e4140426b8ece0064925826a854b152c97142998d2208045e542819e1e312479f427f80560f4400b91b71c1d09f60398dcd079a36dc6eb86912502221c81c8c491b6509ae7d28f0f1f563dc479f91e11ccd084610f821100560984134cee71de23b44775869101d109863b3924a8477137c20a8106846b1924597421f849e087a111c02b07a2005c8db8e10843f088c11d823515ba087c129cdd3049b01cc6bc423595ba028c1e8802b049a094c2a58f43046a3c4a129cadd043e08fc7a2424d803e3d24a0087df211e2224126854b1f7109362b08767083a1a1461391230af637a478c424580e636da11fd4010d2221b211dc4df27d908d6348809484473bb456e821f8ece15843528c27042b463489142119a2636aa107c771184507e62ab876716da1a943908c270f72110c989912283e340e4986412da08640940a1825b025a005486b406980d24e320f6c0731ba907ae02780a080b7008402d41e9879a4a020f3c0832422047a02dc13b00b5079681b82651899078e2048fb083ab037453241cf8826048c0eb4069880e)) (q (ReplayFast.packedGroup 6 0x1e403a8d2b049e3554017917d0362351a073c07904aa023c697802b021a01d46cc8d9d049e380a024c04904a2095412380751ef237541318f16809301d402482ab00f2039c1168d7b1baa3bbc00e8b0f057605620dac6370241039e6bd8f17036a3752024c075049e0aac03f8079009236cc1618daa8093039c155807f01b601e4017830104ba45f43f287e72072423c43b83b3001a351c778801d00921a4498693db0b36326429f8515041e3baa180cecb1e323554348830081cf0aac06d807901ce36cc6d5807f00f20b0e01088691a55039e0b78af501ce3bb46588b2a81cf00bc03f802101ce008478982bb1aa90aae04782ab04aa3892155c075011e3664155808f049e389215dc20124610aae03c808f1c0645f43f3908f02190aa60108bcb05460c445ff883c843b2b645e841c7803a00ac03f886906323cd206dc409080e023c70f8e69075a087405182bb055235d47d88f41038e00bc13487c71f5a036c7d942a980564764902920919563eb46e78fb30fae10544398e7b0812168c9148fb0843b10242038fb1080e39a47a0824f1e22095c03a8f731d8e373a0d8c7e5001b008400641599af6009c7778fbf1f6e3c5c64284130c6e2f32086cdfb002e34ba079c02f01e5039e8be81b31ec9023e0f180e707960f341e883cf075a0434034840904aa3ea46bd8fbb043a023a086c0791ae6158ca1c844901f24c7426a9369263d010e03a90d9168e020c272807902b206740d280ad0a1a010c93a8247229e467c00d82c9007d03fe65c932506ba0c6a073c40901ce03fc7a340e78812078c0738b47088a113422493cf09ca03fc1d68d0b1f5204346bd802b0362028c03d85c1247201a408390fb05d506c65a384491f5243640a180751b8e37547db9043216a466a086cb4708923ea46858445089a4f3c1d6807900e6028c02e8dd50aa6043401793db1f7d039e20480e7008203fc0f183ad0362028c03d82a904a2091c7bc8e6f1e2e04c418882a51f6e447411d83ef25da2b7a154c3ad0362039c02080ff00d2173c34c8207044a0a8601383f1171906c60d880ff052b01d46ea41b1881203fc0d882511ef2298c131d17d0fca40e473783111ff506d66de8eee8363039c0f180ff055102f6587801f190a080481587d90fae040414a81b5036220748118873039640949578e7b0542098c38280bd05850aa67378eef003e08045878c3d0201039e20480e701fe09aa0ddc8430a9622345e840e7881203fc1d682a922fa09743f288050376028c07382511ef239bc08dc147062204c408d40e7805e0eb403480e71ddd06ee07f81ba855303fc1548a631ddd0aa601780ff03c60eb40e281bb014601a434c820304d23edc88e82a904963de45e5883b1086408c446904525023a12154ce511e5e0aac8224269a38e152c811888517a106ee03c8d7a81ff09540dd8ed103c609a40dd8f4501fe357412b8f35049e095400c802b106a1f6481c8f011802394a07fc1e304ae3cd4127825500320eb403c8073014601a47688db71e02394c07f90451e921f940b7880525ca3d0a0ddc26903c6093c12a825700320eb419980a300d206ec02094090b8208941548bf707e2391c10b8ede85531a643ef908f108622245e58bd11ee214fc3b393228377078c12a83ad066601a40518269037601cc6a38255044a093c12b8019075a080c1f88d371ad6085e0988aa48377078c12a824f04ae00640dd82b71b5645f412e9429269906ee19981e304aa0eb403486990146093c12b801906420d2c57482a91bae05bc10b81bb1b990aa688e821705520a946e8434b849e36ca190c1e304aa0eb4199806904061a64051824f04ae00640178bf904ba3c1c1908e4c866709a40f1824f04aa095c00c83ad00f201d4112831b07ea0ccca0483470d322e3432790c306960d3477383511b550d1e78a8eed1b7a374a15bc255049e3b2a134c1e3049e095412b8019075a173c034807900ea0c6c1a3802b04d236dc7688f011ca63cfc90788791e9205bc7a1426983c6095c127825500320eb42e7806900f201d41a3802b06360fbc15b827b05220bf43488301179e09a432790c2856f18fc57a816f06960d3415b8ee706a3391c43c8eea869b36f400b8dcd1ba21dcc3eb434b9b66393478788791e250d1e6ae83339a5634dc6b58ec71aa90c6ea1c82c1a642431497f41e3a71a101c7a08333075a0c6c6e780750146095c7b981e30d32080c5e5883f211e2fdc160433f875a08941f88347075a028c34c833f1dbe351c1c8820716fe2e343db8b86868f3b445fb8d5c867f1a645fb8203179635aa18dc31b27190cf61018337911a210c5e5432b84062f2a18dc31b080e0cac199c2551dd10cae7a08699005e01841018bf9049e321a190cbcb249a411218dc40703c7078c7d7431387e235ec184c11314ad078e1d685cf057601e4203830903c6095412783131ac2352c81d8d5886270c4c3eb82551e82005c7744313849e01848118c8720490c261d685cf057601d4183c4071b9d073e20981cf0b6a489a171c41305c50c1627481068607483c7804301961e0bfe04a8db285fb00ac78c8ef11bae367400b42f7882a494a175c0a304aa0baa17ac4091ba90bae17a82f1048e07a620482511e2e3de46bd8fbf05d6097c01587f9107e476c0f4908f1cde3ea465592631c490bd612382ec85e7) (q (ReplayFast.packedGroup 6 0x3de47ef87e5100a018c7378de702363edc0da8f1680c7342c7644049802e0f3c1e881e3075a4ebc6bc915f04320c2c00bc01700c609140248063011e0eb4058825501d201d405180691c1235749048f4881d3005c0318db68093018c00b81e30092139405881851b6d02c61788063802e078c02484e5075a040c058804100f201cc05180e904aa095c12781d502b21d9c9f6924b00c63742074c0b100e603a2058c10303c60eb40588255048e04a40d480a283631b147bc41a985da07a2094c0b104aa005c03a82f48163078c02484e5075a02c409480690b9e1d9c286853f17a222344448843211e095c19f410d89ca192428640b182060eb4074807500d2173c34c80b1044a0fc475f4103820601cc0864103820609540d481e3009213940868417020e18cc31a83ad00ea028c081825504a24f3c04784091af63de4685802b01b246dc1c8813b0fba438c179819b2142437a0d4c08f08123892086c103002e095417a4103802e078c02484e5011e0eb4081807900e6028c1088d9905ea060412b8dd127da018a081c1e3009213941d6810300ea061410884090219040e00b8049011e03a40c081031b3237346e8917b1a55040e02481e3059e03a600b82f4816f087c7bc40638d32152c031841d1b620cf46e240638d32152c20e888f1032222444f888510e6221c40e80dd01d2116c10f800900020ec4254937d1b51005e1d680170c7e095403181b1016e01e412781a91e9216a434681031e0106c60318049002e06047a181e30092005c1d680b700f2028c03184e517924fb479f412983c6139486041058a1a463437984430eba49d4368801503b1018e00b82550c7e0eb403180b700f2093c0d486990f8e3c6408282031de102de0f18049002e018427290c100f5018e0248017005e0eb40c080b70d32018c03c8257049e028c1348f131eea45f412e8c4c80c702dc00b804903c6060412a802f09ca0eb4127806304d2032686080a280c700bc03140b7802e01240f1825509ca0eb4860806880c73c4c8be87e7211e35dca008eea802f10247a381e300c609442048f79048e005c1d68079014601840478391016e032413d8e2502763c5c8be825d0fd61f9c55e884310ee016414683b3146215643488ff708b2037462c8fee8193005c0318409016e078c12883ad0092091c064917d0fce21dc16f83b28193048431984e5198202a49258ec9019249d205ec7eb04ba4f9205bc08f075a01e405182511ef23edc2a586c50779018e00b83ad00f2028c03484091e8e00bc02487c704d23efc34c8eef040604147db814b1e2d005e00b8063048e10247a386991af606c478b4063802e10240868f46802f10247a380170812083c6bd82511ef2091c031806104f63efc01382911e2e1a448ab8ac5269a1fac19892f680c7078c031804903c63eec68580b71fbe3b2200bc08f081238947a38d7b002e3efc5878eee802f0eb4034804903c6005c0e380b79f6e45ec7d44017803a078c02484e5075a01a42b1850b088e110c9e78eef004e342c1008dbd002e43ec0808f170fae041c0a1824b016e049c0948f790cea419c00a80bd0af615e20e3ca6b0242156c0ae80c9219506c6103810481e7152c5e840db9b7a3c42024c0491ca6102406d40e78c661dba06dc0491e8e039c02481c701b6095c79a81310362023c704807f048a411407987e71e8621dc0b786811e91071e07381b100923d1c04780491c12036c6ae9209044605bc7a441b180923d1c073817f075a095403440e781ce012412a8f4681cf0eb4051804903623cd407381c7049601247a380db009241247a1802f00fe462c3f28f01001a3b420d8c3ad0146039c0d881c7809201d46db41b1836201241278f468363036c03c80491e020cb40d88d67038e3b6a0d8c311026a01fc079802f00c20cb40d881c71db2430c0b7905904f62ae476e41b19a86358c907816f1ad1039e0478e090093102402440b18b9e08946a382030625012607381b104aa036c128802b0082012456e83ad0146023c71282ef19561f7487182f301620baa107c08f1c4906c60738041075a0124051808f00d2173c34c8207021a0fc41128b8d036237bc90486a11ce106c602083ad00d2081c2e7822507e2028c04781b104ae081c02085cf044a085c7bd92091c2906c61d680690d3205ee3508b8c81cf05ec07382551cdd05ee0738d371cde01241d680690146036c0bd80731b3d05ee01787c704d239ac0b78e7081cf012406d80e7036205ec1078255189d083e12a8dd482f70eb40518069041e08b410e817b00e604320bdc07302f635da10ec54b043a379a116c20f049e3752107c3ad00d2028c116826b04ae098c1d68069014601cc34c8d6b041e351a131c0731aa908b66d9826b0d32095c6d58dc1041f080c15441b181ce0566047825281cf01241d680a3208a051c3f2880507260eb402480a3208a1f9440280db011e039c03482511c2a046c123808f1c05039e017808f0f8e09a47138e2102de3892024c409009239bc127807501ce09540248d9f1c9a36f472340e7809201e469b404980921a6403c80e7021a091c03a8d7b0056081c78b8c111ba9043634c85cf075a089466882a081cf036c024825501ce01fc086801d040e446c5f687d700ea408c12782fd02de05646d988691b550566104917d1e250436073807f04aa) (ReplayFast.packedGroup 6 0x116c56840c585721bec3b6850e8097005c79e80171dca093c315800d020a048400b83ad01ee07bc0c284e304ae3dbc13683290402012c7ea8d151cfa3c9c1ea82b3062208941fa8b7a80970eb400b8105001a093c315812101ee07bc03a825704da08040c284e306523dbc27084730096088c159822507ea0bbc0628b8508b639e2111c29d052e0b4c162924083df005c6968de31bc200ac1cf81b587aa06a643e87e1280103de127862b020a048400b83ad036a01ec0c284e304ae3dbc194826d01ee080468a8e7d1e4e0acc1888225044d03de00b8105049e06d403d818509c60eb47b7832904da080402580f70566089473280c585660eb40628311154204c475c83d70445031615983ad1d2a3ca409883d70351012e1d68017020a093c03d826d04023dbc0258c93192238fc0629111044a0c540d4c3f11549012e1d68017020a093c03d8f6f04da00ac100804b003e0c646fb8c7b18fa4b940628807035207ba025ce4f197632fc7038e95018a01fc09a82a301b20c54025426d830a138c1948f6f18ae315469c8d57018a0c44112820f044f0c54111c3f116f506d6127800d020a005c03a8d2d1b6a00ac00f82571b423dbc18d83191b35041615f800d802e0eb43158061005e088c76a81211eb2089c2728107001a357c00f81051eae456c8bd8e9900863832082cccb119a00ce03d8257049e13942b181b5020a49c2006c4e51eb2332c466806100f23a6402e8257049e05448e38e0d1ede3c143f287e90042003409d82a303662074871807d039239645bc926924ea07ec7ab8b2706fe14342879165098600ca113c017044618ac0908f591daa00bc0308e5723161f943f3880510ee089c6af801f073e3d5c12b8f6f049e3c1497283191d320c6c706422780f23a6412b8f6f25ca093c7824223802e089c150818104460c2c0178061002e09fc02e826c84ff00bc00b83ad008609b6127827f04da3bda13fc01704fe45f43f38877073e35c213fc0171aae45ec703426d9b0a3c8c1808e2c8447060400b82231df2093c81d8f2684470604030801700f2017412b8f6f04463a446fe827f1ded088e00b82571ede093c030818100ba18ac13682231d723f5c719827f8a9209fa136c4e50ece032c287859108a61b24a08808904d90a8631582270542048400b83130617362477c8fd507aa0c2a189c2270542005c12782c3005e005c17e918b0fce21dc05283059e460e7c6ab42fd802e3992150c227002e01e412b8f6f05420bd482187e91156093c182903b05f90a8600b82571ede18ac09080791cfa3adc15081470262093c3f28b631e4d0c1674a8e4f25463c8a113c2cf060906d6107822509ca18ac2b181b50a1630fc2868447044e0c547b782b916ea2a9419d833516fe093c1a78b7a860b0c4c030807b060a0c4e3158121002e01e41898e7d1d6e0a8412b87e51ede201408d824f1e4d0c4e12b801700f20bd482187e5100a3dbc1278ea31cca3414098910c85fb0bf4725430b849e4a2a182c257005e018400b831b049e35c47728f0d1c360c0600f82e485fb029476742f582a23a72179c0171f350bbe1ea83d71fad0bb604191a085d740e49ab42e5840246cc6ce82e50fcd0b7e00b8d711d4600ac60a42c384ae3dba0ebc2e303ad09a613480171e7a0b7c00b824f05850b7e12a82de85cb207c02242c3a0763c32134c0171f32005c12a82e5057e0b0c6e5801705be00846b88e651e7a00ac03f820104d21f6402280d900ea3a8a134c00d04d10b9612a8017057e0b0c17280751b950b9600b8dcb0302014434f862b002e105c0c28b3509da13bc16f8d711e7a339c7cd802b040242a412786531e1a1d1475181b3004204f406c8545008a1f64451881d0a024b8400642df802e3b92161c0171c350afe00b82bb80e6372a155c0731b350aa600b8f98854300bc00b91c7208a39f2028c051002e3cf2111c01700f20604154802104463c8c74a82a11e4d0aa600b8e2d1bee38c4150c3d3179109ae0a88be080a30954028824f002e2ecc7864269849e3c3205ec0bd2365014631f8050848b41f4122426389e215dc216801a848b1b1c27886bf0b390216042808309e108b6041801a8447080c01791b304ba1f943f3881d10ee495c5fc85e726cd087633e8f3704ed07a689688152269014602881e8842f1514971405180a2005c7cf4211a7a23cd20f7c0171dda3d6c6c58f291c663ae473f8201004200ac0d980d900fe1f140e84051830a18ac00b83ad04ae093c7b786a104aa01cc1f88315044a35c40f788e900ea2a9472084ef064a2dec198833506722dfc5ba8b9105f20142107cd7103df50247ad82051da907a600b8dca83c747743e041d987d61c842b0931483ab18ac3508678838f1a8415f41b58ece4c920d4d08f223505663178304825321c4054814308b24fec8214103889203a62b0942c816301fc09a80a0811f4cb445a40698ed60e848c240498c562b1a00bc049002e0eb41e783d11aba01e4034806384aa0bc2024c017079e023c1d6804900c601e4051806904a21024039824704aa09ec1488fbf004e06c43488ac480c7005c1e8806304aa07ba031c01707a20eb48af83cf1af2314c0f1806908122cac6bd4049802e0f3c1d6804900f201a40398255011e078c00b83cf079a01241d68079014601a412884091baa38947d48fbb05ca))))) (q (q (q (ReplayFast.packedGroup 6 0x65c40b880f1086214c14782890a421a1458241098156051206ac811101e201481190b2818b0f9c80c40ab808e4a5c03c80ab060e10fc12b816f1b3e37046e88dd31b4a36ac6db854b0292080c34c8bcb25e249ca055c047252e01e4062843f04ae05bc0ba80ab01aa3d147368f771f6a3a2c098854b01e72b6c407927281ab05bc12b843f006a03541e583d92032116407986990236051c0848f750722303412e82e08213051c2a58109116220643f6928700ce09740dd411b9cd606d40848853107503ce7a193f71e6a394c79f854b0212203409888a71c1220148f391c281ab05bc12b843f01aa03cc0a3811b110e221440290232396019c003825d023204c40ddc24f1e0d046e34c841d2502152c7d283e70d422d72079ce6b037606d206ac16f04ae10fc7688f431e6a394c127880b1e0102ae7478eab1d2e3aa4101869905ea493c12e80aa818b011c94b938304ae01e402393ab006a035475a80f3243e03141ec81da818b046c443888d110a2014421902302e606d40a380c5023106d634c8e470656397208dc4071f4638f47a040f3823603cc0bc888f103222140a8854b15b6065c72e83911ca5035603c8047275600d40c080d502370f2c80c845902f20424456884302e61a642038f7306563ba206ac18100f24eac079888f103203547748eeb1dbe046c76840d580f2011c9d5818101e62214429888d1086103c01a80d507ce406422c81b5021305442a5851e81e7101c7d680f31e8103560c08ebd01aa223444288432046214c08481b59eea08ac7a1410982a2019c290825b0eea1a8491e40d5880e2f447a040c5800e472a061c25d249d011e061800d1b92093c006804700f2028c06a80c481cb0a8c09d8acc81ab18fc57a8f3b1e16339412e80d501ca3e3a06ac63f15ea05442a580670fd2438c12b82191eda2f847c640c5849e095c03c80a3001a03140b781b51e163db406a8f8f04ba00640a880671c321fa48718108836b003479d40c5801a3cec0518f0b1f163db47c6854d04ba0e4409f8be51cc606040628f8e8237154413541099e760b9c7c54047849e011c061c00d1f11011e12b80790146003431580471dda3b4c6d68ee11d9a1a6412e8391181a476c0a88e4902123bd2023c00d1b92003403c80a3008e18ac0618f531efe3c8412e811b1f9605bc7e782a5059e39d208dc3910aa2320473a81091f9e03160a8920317c1030e03c800d01463c2c0cf816f1e7607bc7c7404784ae01e400680471de637647b78f4b1e363f0c7588391040609742b78288808f003403c80a3008e030c7768ed31b5a3b847248ecd0d324f4a061c07901460034062800d008e01e405180c31ea63dfc73a8f211f920e44098825d27cd030e061816f042e154c1ec811b0d32080c5e8888d10862f2c0da411b9e063cd47a8880b1ca9030e061869904063df45e5883d100a101c08d8e72808f0034315810900f2028c0238eed1da636b47708ecd1dea1a641c881cf84ba05446064047801a01e40518047018b36e46e18ddb1bba1a6410183d9066e4a02023c62b0212028c00683ed034e011c00c85691d7a2bec0628fcb027e3dfa062cebd039e223442181b5027e3e32023c00d034e0fb43158109008e13940628f910146003411181d302763db20e9cacf0d420a8c0f44047801a069c1f680a308a215a475e8c0b008e2bec3508c190d32074c7e5422b8d320caa111ce0b1c0a07bc71442179e9a3c747e381ef8d32080c12e8b3a83d32c0c58041cf880e2f447a741b59e123cd458182031475046e08d8f1e834f0ee47c841838d4218ac41c840f048a194c3ab810584c613c4214919481ef00340cf40d59eda3c2c73180a51f1d030e2038f4e812f096c0244051827242e2025c07f15a62a1485c403f89ca0612019c4e522d1003612a80171e7a00fc006826904ae03541548051002e0eb4315804b0212025c7208ee5002e3dbc01983911f2e35c4061802b003e07a204bc62b0826041c273869f166a0b8c03a8d812152194c0e786f50de61ba41f780b50166188431494150455012e006826904ae0354028869f0c5603dc01f8017001a09a412b80d500a21a7c15483ad0c5601d41278097005e012c0c1830f020a45f412e87e50fce40e443b822f0366352477c839f1ded041600b81051d9d060e0418d5123da06741fd84ef09da2d3c6c082ed234e0b2436885b50439041600b8f231e4e355c0da8304812f005c0f78dae807f005c79e800d00a218fc01f8a990c56104c083869f166a025a01fc00d00a209a412b80d50d3e0aa4315803f01ef03dc127807b21d2105c0c28b3509de13b48548653034e1bcc47486d1030629cc0368d5081ef0034154801704ae3dbc1278f9b002e3a8c78682171cc900fe00b8257075a01d4127803f1b96012e02582f2807f03e404182ed015a0b2c164872505f600fc116942703e6188a025c0171ede0bf409c802f02ae012a06ac00d00a21a7c134862b04ae01e406a80730302323c02a84ef09da2d3c8548653034e1bcc22786d10e420fac83f40d5801a01e412b80171c82093c15d8017006639940178017028e012e68280d48067005c751400d802e0eb4006804b09ca06040c28dbb18d631a46d780f7006607ba07bc4e5030a06046f18daf1b760eb403c805d1b4e095c1558f6f05460e4409d80c5159a44249f684791bc2) (ReplayFast.packedGroup 6 0x8046e48f6d004a03da01fc0c3001a3b8c12b80c3008e00346b78047001a00ec061822502de007c01f80c9030208141ee817b1ea239549188db883033dfc7e78e751bba3d4c12780a51e41032600680c3007605bc01f801f008e08942728181040a0f74064817b8d320fc40bd40c987ba3d446dc8bdd0191060600f8ddd1ea6009412780191e420b94715403f808e003401d80c3044a00fc0c2824f019a060410283dd032e3db41f88f0b06222dea0cbc03b007e030c0068e628303061401d803f049e0334023800d018608947bf8f211cea3d4c1888201044d030e01d863f15ea18ac20791af09c2030c34f8b3502da071a061c2570c56011c01d8f85032e093c061816f030235346998d431a8a35040528d26832f030c01d862b1f0a05bc023824f030235346998d431a8a350415280751a7906060618eed235e18ac01d8f85049e033402382251da2502434c94290d422df20a2c1311541030e12b81970c5600ec7c28047028a0604127816f018634ac6bb8d37014a35520cbc047028a35720c0c62b1f0a093c6ae81811ad634dc6aa82a500ea34fa0a2c257008e08940cb814507ba08148d7862b00763e1412780cd02de067434c81d30d4205020e9cf071b7a37020cec3dd040a007c6db93f702010516315803b032e3e1412781451ba639b47bb8f45014a3c520cbc62b00763e14127819d07ba065a0ced1af0c5600ec7c2824f019a007c023822502de1a840e3857b033a08140e9869902822e3403a8f7507ee3a6c2b0854b174d074e79a8f011ca63d0c92b881b204201d49728e96833b18ac7c2824f032f05bc7bb8fb51e8a3c5473682a500ea3aaa092c741064901b60368125013101b68d7803900da06fa091c3910a96065a082c08309da13bc2078105024635440ce8f55239900ee01d8d1683770f2c22b93c48077095c01d40f7849e3c2c0d9825d282500ee01d80f680931a8402441b58d4206ea0a0cb7d15620cd4198833916ee2e041ac8bb8818734a46b68f751e6a34d41088d530d32055c0614099a35e103c31590e50d3e0262092d1af09da13bc207862b0d3e2cd4854824f03a5048e8ee8c95064904162078b35010603e48d391a1174a0b242df821c80db46bc27684ef22c218ac34f90a900da194a01dc04700764ea2036d1af0d42093c31581248077011c0ea806d049e075401d863f15ea0126207862b166a46bc27382e300921e1c33c8b9d0b7e09dc36883770ec2305c3dd403b83aa011c01d806d8d0a1a7c0f481b48077075403691af081e18ac01d90e5013316e40df81f5049e087201dc1ef03ae103c3158b3503aa01b48d7863f15ea011c1128245049e194c091905909e21d8421484250572465410e810500760eec8678217044605041ee8b8d17122dfc5ba8b8316f61a642c0809920dd07be0ea81db808e01ea0ebc1d500da46bc207862b049e021432981d70489021609184f1010a1d84212915c83af43942dc81bf03ea0872082c40f0209075635091af00da00e40df863f15ea06ec8d78039030606fe20785b916960f2439d852c837746bc20780470c561e1c0ea85bf03ae1d8432986eb0f7215742918ac88307093c01c8182836b093c2038dcf1e82321c2e4406d8d4201b206dd161007213b4275840f01b62e945eb8a7107ee400c25691cc81b713b427784eb010a469c10681f3278101b631f8af5081e18ac59a91af09da13bc02381b500da42a411281bb037e1bc437c86f7222a093c10b814107ba076c6e780db1e81076e11481db0ace0fdc5c884ff170506fe0dd91af09de103c3158b350c7e2bd4276806d2152011c5d2856d0ca246bc275840f0c560894276824f043a085c16d9195007a11d425984b9095a1f0c11483891b9e3d047888025177506ee02391af09de103c3158b350c7e2bd4276806d215208940da8075037e1bc437c86f7222a085c0a081bb03b7076c34c841e83b73cd409f8e96837f01d401c8047235e13bc207862b166a18fc57a84ed00da42a411281b509d62e942b68bd714e219f433c83f7095a400c259846d097247348f982b9061a1e5c10b822903773a9c7b9813b1c3d01b631f8af5081e18ac59a91af049e194c03681be82833ddc7d781411c4501b63158653049e46bc31f8af500d906d6207862b166a46bc276863f15ea011c12781bb03b606d489b81ef0b7e2e9437c86f7222a088e10b8ab1153e088c34c8f3505463822111c01f1ba63c547a28e23043300941724217a81208147a241ef881e087416d9195007a0dbc1e584b9155e0d1c7a241e9880e3b5a0edc1bb049e103c3158b35235e18fc57a81d38ca606fe0df8761174906fe20785bf0af206fc10e41bb849e46bc31f8af50c5606ec092c65100db1d842078b35174a23a42df8579117219f400a806d024906ee315863f15ea011c32981b5226e101c6c98f41149e3eba0dac40f0c561a7c59a85910b1a2e948d74197978a0a3a0c0c16f1aed05160b78fb4823718ac34f8b35020e29fc0e34109804a327a023c073008d02ae7328de71c35025e34c83d92501011e0238097087e05bc05582571ede3cf47cd8dcb1cca093c079c0a51e19025e08480ab008e4a5c2078f3d1f3a3b946e58f990406046c73282c302660e440798f9b243e3e5c2a7809717c903ce09981470a8a03ca08dcf3d0c56095c0c08f6f1f3604fc1c881510a8a)) (q (ReplayFast.packedGroup 6 0x5dc80a81bd059644241108098814f2bcc8978a94802b3a8c7b783911ae233a487084e524b6029c0558695287e3e7420b806d020e059c08f86331c36005404480871d92036487d810b04b21d8c2ca8a5b006e086c83040ab9ede3a8c6b8806f1c36036409d8a3d22622bca053c4e51d463dbc1c88d71048e3b941008205014e50f414740a7848e3b942728ea31ede0e446b88ce9107e210484790e3014e3e2420891071d923e5c2a480e124020664a028e1a814f35c400f8ea303c20b7c7cb92451c35010e204823d00a606fc03a8d711b96010c73280ab1ede029c34a943f1f3a03cc7b78dcb1ae2399410487e710ee423c012856519ce33a412380bf036a3b94285850d1f12031ca0087630582110c07587210796386c15c85b503ea04d41518ad68157372c6b880431cca08243f488ab0fce423c012856504a21dac1d08ee5043a46143df801f040250047cb8775008a1284247851c814f39947b780f31cca08243f3908f0fd6210c012856519ce33a41238ee5003e08045658bf9008a0a3c7d0825b01a60e2405f81b5035e143406391a521ea03aa021cd711b96159467384e5165a029c34a943f1f3a010c12280bb04b1010e2728b2d1ede15947c08745004a33a41238637036a3b947c480c7008608047648e1b038216d415185790af6072c40d882120462184032812d050a0c3c1a240a789ca2cb47b7856524e210c47c08d711b9600940538f0d048a015c93a825d16e2456405e9245028601f48b387e5065e0cc470d800503d5029e2728b2d1ede15947c087451ae2372c0128ce9048e3b9410e820115963e8431b81b5018e010c7648e1b0b6a07042bc82a30af60754321403d842600f204fc05d0c6e29bc7c280a31b923db470c815102762a52029c409057608f40df807900a602ac7c480a70d2a027ca1f40ab9d4605440308ce920861f943f4880521c622ac1288f6f01ca3e5c0538695287e3e747ef81d91d9202aa053c2511ede3a8c0f480a680a73a8c0a88ee500a6033c94b8fa1287a09948ea8c0d1e1a0e4412440cf9dca3a8c0a880611f3a044c34a857f0406036c5b3924f09ca017412e826501ea033a04fd2971f39014e7728ea302a201847c4903b20863c343f287eb0fd2231440e884321c622ac1258f6f013e3e7407280531f2d03967518549043e4a8c70d805d1cc9014e1f587210ac2014c12640578eb215948e48057069e13240d740d58262035493940cf964e3dbc12c912905620e448a780e5002229ba02bd10303c5014e1f587210ac2015c0298b3718b2033c09b80f701d6082c2ba862081b705d406d8b66813f1a5404f42458aca13949388f810ec649d4041935c817702ec7ef80ea847b30e49c69398845f3a4c76581df1e1d08ae03992971bad08a620792cc844f18dc13890ec835316e490a80ad0791033e26e80cf09b5031e7c48f97018e06a210ec22502260872111c12f186d06261f4857117e607cc0c440cf8846033a10ecf9d1dca085e34a821684331f048c08387035d0736101857f039902ce06c8efe815b0c8c05680b2842f15fc5ad42118ae60f2206fc7e301bd08360708549094d06a60d4839e815b40a40564205882e05320fac45908f60edc16582db0b4608843134093964e409a02fc23d0126017a07bc01501ed07be0a3927283d30e4412e80bd224200243e441bf837e3eda0edc3e522ed075e98581d5904a072a0e9d12125e2087a0e3c56126c506fe2048f9a836b103c0d3c0bf0299039677e80e51c6d067e12b8f7a833b005c0cf4197802e3cea0c0c1811891061610088f6830700340384181906e198a0bec0171ed905ee092810682df157496b4163a2c24512042d2ed010904561f28114828b103459e411b87ca058a08ac65f147d02ee16e82d904ee02ea006c255001904160d38f8881ef10ac067c0cf08f503c679f85471e85036e17a935b1b4d03260618dd11d52051c73540c385ea36940a48d9e807b103c01a804907ce00f472d409981320a141418aa281332a741438aba810b477464a8a5c80db05a413a40498e1a452a023c387070619fa01fc4bf07ed00ee5178a8d093a2a5a006c03b001a3e24315840f235e00fc0b784e1008e1a7c2dc8f37010a046a023c2570076011c01f820f044a18ac7c2816f235e3dbc0248d391b12357c0368d2d049e055c6ab80cd1c862cfc12e8b6b215e0e0c0be9194809300ec023803f0c563e148d7806d049e03347728f6f0132012473281351c3501267b7820f044a01ec18d83f70092007c0618b7b062204540808db48133083c11280988187395c7278dbd1b4102666828aa080db46bc315803f1f0a093c066803b008e083c1128f6f1cca341403a81451d4500fe12b803f235e01b40df8039013101b634f840f0c5616e479b91af09d613b4036808585a60b4412780f0807f011c01d8d7104ae00ec772824f007d012615a8c44807f00fc01d80c3019100fe54d80c3049e01248d7803f081e09140428cc281872a6c0da8183007f2a6c01d803f03b6030c12780c9803e3cf46e58f0d0432386a061d1af0c56093c3508104807f46bc01d8f6f008e093c03a84eb041e00fc87480da807f007c7cd8f3d1f323a8c7868e1b027e15141c881b3054603640cd9375039100ee01d800d01863b8a01dc047018600346b7800d018600ec01f801f0c7e2bd415982571e76) (q (ReplayFast.packedGroup 6 0xa147bd8eaf2402389a08ac0e100ea3aba080c00d00c2018c03a8df3020208bc08a840704c23ba208ac201012a05a45c78eae82030034348826100e1035e12380d7049e375403181151f76081c1ee8699004e3bbc112801f171a04049c683f7028609cc0b74115849e04541238eee822b093c01380630022018c12780d7271a080400f8dd51a162bd4206811509be231c0a68ae11f7d035e123806302ee0894a04824f075a009c7dd8eef02261a641ee8baf00ea2e34a10858107ee170401f8ba702de15442348fb12346047426f827327ae0c9c0a08f78807f0fdc01f84cd09662e645268ba101ae03642108463113210f20bbc24f00c601840138eef02ee08047df8691002205ee03a8df31d5a2e3c7d44177804e089c6ea416f804e00420b6c8c71be637520b4cdd71be63eaa0b2c00f0646058e80c822907ed0586342801082b70954127801882ab099c8e081b327d104d627281e681a30c440a38aed0fca472c004800701a1046e272916d242204dc19284190d8606da087c41308de16e48a0410d882a00e42348df304224002081d0c31df61bcc2ad84df0826048440490fb015205bc79840639aba018c00682f081530484319855b242e11bc0544069882200e411d846902f6043c12383c90e72170c31e406380c6065c768811b080e3d042048f4700d2291c66381851e863d2403a8e970a9604347a283dd02ee03640818e08821b291c663841107ca155423380f182da08fa034c11b0822007c7a484071e82331c5238f3f07b606bc7a180f100ea3a5c07081771e8a04d472984e502c2041c03486850ece143c5758e090216043480091c906fa0552086c4e50ece143c2088107021a18bc0b08039148e05a493c91ef0aaa0f242de860704f2058c3dd825705f2064479a406988223d0c09a8e5309ca041c31780e107b600e420e88871112223c81c908f10324f243b386a5001201a4286850f028605945cd819924f215541e483890c0e1eea09ac13502b506be20382611e81046e2048f470236095476841a9881a43aa08dc4091e8e093c6db802506063d2208ac11b0229068e187923283230a8c09d80dd1465061620890ea826b152c0a48131026905ee2ab8c0282ef1a344368b0c82bb05748e440158e1a00520b3c4e524e9056e12b8f3482ab4b04208803922c209e416481f707920c8c0c8411d881a047209bc3250e7e05ea09ac0e1032a20444098805211e046400393c8825b375412a8daa821337540848fba81eb1a8c02340f3881a15c423883e917e600d4923822d213607ca072c13f0a8a0392075c68b03c903960a88399286d036e101857f00424792069c8f9063e4f62067cfb90a8e3eaa063c2a3040615fc0eb40c5881a2fca05fc4df218102ee00b8dc8816710340aa40ab871e07fc14440a78d1e3da204fc6910d323ef2023c011008e3d1a047d1010c0101a620884e5020e40048e4825b061e090c11b8f0080af00d40624047802203ea021cf4507b23cfa00ac70b078d00460df823d002a3e7c00882511dde010c75680171f26015c737814904963c5c0d980471af601ec8ec801f0402104401c8e25038e3ea446380e10b822e3c0268fbb0d221f647df881d23fe06a2023c0171f2601cc04c80471ba9015e7cf80171f260944777876b09ca092c72f93d71e2e10c47d480570d221a6404c8fbf1f7635ec463840f0b72007c10080e117ba01346ea87dd007222841e484590419015e00b8f93015601cc6ea8151008f09748ea924f1f7e080c047404384a23bbc03c8d7b00d2092c78b8dbd052900460df823d002a3e7c68c8f7900ae3ab42a58391002e3e4c0088e6f02920a94943813101aa3c5c4078dd510a600e40d18fbf0d22029a008cf9f002e3e4c68584e500221a4404c8fbf081e0534021807a80233ab400b8f931ef20e442a5809f1f52004478b81cf1baa01cc20881671af606c4085804714790046756824700223bbc055c1df1af5027e2b0924503622c7a008c4e51d5a005c7bc839100e637540a88c0d229e0994008809f1f7d015e7bc80171f26015c73780ab0d223efc0da8f17014a0a52055cf7900ea375405580a51e2d015e00b8f930aca342c2728f810ec6015c3488fbf036a2f649d9824480af01e46bd80751baa00942b28f810eb249c42728d0b01563c5c122805704ba02f49d9814302b6493c1c48bd90f1e081c9948fba815701e46bd8247036a3bbc0c28fbe80d335ec7cf88c707ba01a47dd40998d221a647df808fa52e3eea023c0d9008d0056204801480a71584075404781c23872021c4e50822041c92d806d0c66047c764832325d6155200ac1bf047a014c021807b1ae23a8c00a82511dca087400f8201008e39941258f0d013250fc0558f9722b603847c48bdf011e0f2c12d804d105a458a055c76b0ac243440e383890166386a04ccea304963c341288ee5040233a48708095180a3e8412d808f1f1207847cb93d70ac229cc3b7408f882e00e42dc9001079219ec1c39284808f0944772801f0ed6139492d824b1f02397c9eb8f0d1f2e456c7c48411008e50fc2dc83c923de1f2a023c411040202546028fa104b616e480091ef079100567518d7119d201ec8708f6f072200547328149026202cc70d80a7008e1a54a1f8f0d04b23e749718fdf0a924b547cb4047848e029ca1f8417011e22d41388637008e) (ReplayFast.packedGroup 6 0x33c7d240e3818600fc0308027001a02cc13d8291004e103426f81070ab2191c5ea403f82fe009c2a9803f1e7e3e9c05980bf1e1d030e00b80271f163cec12b855304ca3db41c881d3181a38640a3815b1cc502de01b8017004e004c7718ee71da2095c76f80b725020f2c0678eeb016610347658bf325b6168c41d8855235502de01380e3056d028e0098027006a0fa400a863f15ea026611f8561231900de04c8027001a3abc01b80990d223a5a01bc0b7013200dc9d5802700c200347578e8f1d5203cc74991d5059e030a01bc0992756009c0098257016e0264051803707d200d40068eaf1d1e3aa474b8e9b01e6043c74985a3014a47541e38e3f02861f2a079c24f004d00de013800d1d5e3a3c7558ea91d4a3a5c08085470406099401b40b781324eac05b80f301321034009803507d20f142d180270166043e013800d1d5e3a3c7498ae71d2d03ce0798099275503ce05b8099004e02cc013800d1d5e3a3c7558e93017e3a5a05bc099014502c615180b0813301e40094097a6923e02013c409004e004c17880171f2603cc204801303da102400982f100f23ab47d480b7002e3e4c04c8115012e3eec0878247252e094440b8f171f7e0b547bc4115911e2064087c40900260bc403c8ead1f52154c05b80171f26009c1288f79008e07bc10f840d1cde061c71240b788120bc400980171f26009c05b8fa901e7487c00840b78812004c0f6840900260bc403c8ead0aa63bbc00b8f93013200d46858af5021e3eec1f492971f7e09940678fb7081a0f142d1920715ce19847378f17119e03cc12590e3016e3892087c40905e2004c03c8ead002e3e4c04c8097040622344218bcb14760a02084c81d0399040675583d91d4903c617b816b0346472206bd12121fa20ea067c54b002650dc0a882650fd61fa446988ab0cc24ccc28f40bf8406035a054c1fb0471018e7c8863f1dc6089418440138812005c0098d6f0026005c7c98017002600347ca801300c6005c05482551dc502a63488017012a093c7854013802635ec067801315ea02a412a8063001a35f46958d47017e35dc0788d790406093c06b8d5481e300346be8c53049e35548ea8151165634fa05fc0bf00f5033e00980cf1af5035e0d98c8a819f004c0548255001a35f4031824f1aaa097c3488d4718922b9c0c087cd208e168c3ba888d107633141e5876700c600346be869105160a3420e8203071214fc6bc86a50f7d02a600993a8806f2f14145401380c6004c12a8027002200dc0098255019e3efc03d8d0b15ea101c0548fb0819f00dc06b801304aa375478b806316e21fac42187e52072097401386550d2209ec1288f79158a4a6419892ca806f018c0678027006e0042034c3cb17bd00de067803900c601d475680f11112423c01b8fbb0376081c2e0804d1f520364712911d271900de0788889113e018c00980cf00d23efc01b80751d5a009c01c916100c22bd47ef85b91bfe08a40bd816d1f52116423781fb0aa60384254870f0c461654368878d021d03c60318013019e01a47df803700ea3ab401c81011f76170420380f11f5104060308dff02da0402034c0cf00ea3ab406b8f170026018c3488069111a210c96d82511ef101a603186910caa033c03a8ead0026101c7d88069118e04069408fa8819f0954009403f9f4a152c7524037804e00e48b08af514c205847dd81710f0e3f7c2dc803704520514171810f08de4c3a009c0d700c62bd4009803f1e2e3bbc6ea8dbd04ba08040128d9d118e2eec5fc920f02120e240b092ab1f7d00fe031800d007e36ac77880250d22033ca04885a819f00fc6588d17165601ea01fc063007e00341488dd71e32009465b403f80c6080434888f705fd004e06b8063075a2bd401c80cf2812089400980271e2e3bbc0898fbb03661a641ee807519162ebc5c68ead1f7e16041fb8b8f007e2e9c0b7855101e319c47d8401380c6003404f810101e23b2c7768ef11dd601d4747854b0026223442192db04ae3b7a078c063001a027ca0480f11f7a3ee41ee80751d5e048c0cf40f180c6003404f9409012a3c5478980751d26152c07880128203018c006809f2812458403a81011d1e2e3c77381851a2d040603a800d013e50248b081011d5e2e3c7d5818500e1040603a800d013e458404a822f030a0442078c88d10862f2c12b8f06819f035c0318af5019e3c5c777820101e2058404a8fbf1bfe3ea45c7888a81e3018c10080d71e2e009c03080751be605b40bd8ead1f521a440708fbf009a1e1c2dc87d905d619ea067c03922c2018c0068101019e4b0c1f285a300ea16dc0f9855508b211b408a80f11d963bc47758e8f2356152c46788d5115621148ef92db080e391c76f8ee909ca1dc49db40f187ca1554233841122c203c40068071012a044208ac00d0d223bc478c8fb91d5e007c10081b304ae3dec00d8053054a01f40d58e71027e020c71382a31d024dbc0e440cf82020034031811d019e3b2c7788ee71dd60f6c2a3841d111a210c12b8edf25b601d474740cf80c6040408e800d040205041ed8115019e04748b08095165608ba0a0cf0f012a3eaa08ac0630402003408880951f56033e06781151715047600691610d0a1a447788f191f56033c00f820107b6045402687d90fba207481c90e324ae101c2bd81ab230e458c12b9261046a)))) (q (q (ReplayFast.packedGroup 6 0x40ec045814302a200540b791c9030e0672062c05b0caa02cc00d943f006e2b9c81d85a323aa00540a883e9018a067202dc05b03cb093c0cf405b8496074c32a943f006e09941c880eb181a00540a18151028e06740b7805b04824722079c151028901c603880f30331048e0bf807a81e7079412a825103a6048c13286551ed2448441d90fd048e03ca0f2c255006e1954353825103a60e440f481e51b4507a63478265181a050c0a390d91afd0796347826504a2074c32a813b048e09ec562407180e206620f0c2bd188901c60388027006e02cc05f811b849e006a038c027016600dc038819e81a304c40b7408b82620342038c2030d1e01c4000885a80e3080c132868f00e1017e021803f00be022c0f0811a83c7093c08a41e18312291c595411b80f2231c0cc8017006e455c3f2903915fe02cc128824703a6006c986824502dd022e03c811b0115028e0519153021d046e0cc8655011200dc0f281e104a2091c0e9811b03c507966e381e104a2091c0e981e3804a019600d806502dd078658780b28117022c0cc4097849e077a045c017006e025c128824703a609140454187881a477486e408ba2ae1f9481c816d01160ba40e5416d82da4c340c34097961e025c04580c88027004c10741df8026182a0ecc0131a09075e0098a8683ab004c7f341d380263dba0e5c0131cf1070e0098eba8383004c65341bf80263f120dec0131e5506ee0098fe0836f004c7ec41b580263d7a0d8c0131ead06be0098fd28357004c75b41a980263f520d1c0131b11067e0098f9e833b004c7cd41998026372a0cbc0131c3506460098f968313004c67441878026381a0c2c0131c61060e0098e368303004c716417d80263e820bdc0131fb505e60098d8e82ef004c7ee4173802639fa0b8c0131d6505be0098e6482db004c6f841698026393a0afc0131d0505660098e4a828b004c73e4141802634e2096c0131cad048e0098f5a823b004c75c411580263c8a088c0131aad043e0098f048213004c792410180263c9a079c0131e51038e0098e9481bf004c79640cf802632f2065c0131f8103260098ef68187004c6c340bb8026361205bc0131abd02ce0098ee48147004c76a409f80263a4204bc0131bf901961338311269a0192045c02501be455a02fc03f0026195403c805f04aa091c13d860b012e022c6e5409787ee1a9c7b48c45179d022e04b808880bf004c03c8225041e022c6968de11bca36ec6d783df017e36d4127805e8117004c03c808b1eb6362c7768c45161d022e0098079041e022c04bc5c5006d022e0098d5f1a92099434780bf05162fe46ab883d00120004127881d039a3632044c0131ae1017e1fb805e80e3216c1458009021220f202fc0130caa1a9c5c686870d1e3d7202dc40d09be041a021c0131f3100fe0098ea2806f004c79e402780263e7200dc0131e19005e00980791ae100567c48013802e006c01f8015004e0034009822b1f29006e009801b007e010c05180368087004c0398015017500de0098073002a00dc18380150026009c6e680791b4a154c348804104ae37041c880f31b664b6c96c88411b3e438c0ad920104a500fe01f8015004e003400980731bad00fe0098073007e0054013863f1ba603cc6d980bf025900fe0098073006f00546db401b80e60c1c00ac02704aa006c013800d00e200dc013800d0036018400a86851de23d2404f803f1f72054400980171f2a028c12b80f30ece3dec78c829103124ffc05280670af639c43f2815b1cbe013c40e805b1c4d00fe0098027001a005c7ca83e9006a34447a4863f15ea10341278571078a056478c829108de16dc85481b30da2095c38d8f7b0c520e440fd87c90511006e00d8015004e0034153401b803600543488037007e3b4200dc261004d005600d80150306009a00dc037002a010c00d8061004e00347dc825702a23dec1c88c0d049e0a42021c015002e009c00680130086487c7ca4043806e005400d84df004e01840098043006a02cc2068049004e18fc57a800d1f560a442a98257020e3dec11a81d31c4d010e00b8027001a3e5200dc027001a3d2200ac01b002a00dc0098173033a487c1f380cf02f1006e00a8037004e004c00d804304ca095c02f808907ce033c7ba9121107a40e48a982e08113005c7c7817d02a24fc202fc0270026095c00b921f0aae44740be8e1907224484151813b181a20f40a3885f012e398a021c017004e18fc57a8f3b198e06a401fcf4302a203cc8ea8f008037005401b8017004e18fc57a801319623b8c76881a907ce033c7754015802a00dc00d8173033a101c7d680cf286e0f2c811888525023e8a00dc0151a2e05cc079819d002600d4206801b07d20f142d18ae70221006e2038faf017e3c4200ac03702fe018405b80c3007e0054079801303120ff41fd8027001a0a4413d825707d200d43528767019616442c6850f0086056c82d845314fa02240e1801a808703240ba8b44802b004c01a83e9002a009c030863f15ea003426f80b3081a09ec1488571078a11c423785a30b6e07cc12b810702be006c11a876d0116397c323805f17ea2efc5ed8ac506823c1a01fc02701c600fc7a28fb504ae0994a1b8c4d1eed00fe07180c3007e0184013800d04ae010c20e8887111a40e4421824f22a60a4478391211e01010e1e583d90086) (ReplayFast.packedGroup 6 0x7c2077c257033d03b6000802f02f5039e1fe840303cd0376187811502aa0322023c6a7008d035e0699157006d035601781d522ae09946bd8001036e492481281bb243e06fa069c02f02f9034603c8178819b0cb418880131469031e0158088816f067400d91e102dd00ae0598015040200ac0e840af849e006c6248255016502560598095003502b614483910103095c0e9405d8c7e00040b881a9022a054412881d30362024c12e93f0805f00bc0524031801a067a017c031005e447402bc00d047900c6006802f0062018403c819f00ee158c224927101f231fc65c8563089203fc98e9369055e452492c926f03ba068404092dd1fbe16fc1f8821480630034017819f0062014e01b803f033e01840ce809302a2014c0e9840b0722010c224924502de05d406a8131151214fc54a87ad0a21014e0e380768063447403b402f801a067c0008191005e01dc523818902420b8c3198030805f065c05280f5004e015c0178025008200dc04982071822006c029804300ba092c0e9405d9822006c063804a80a700dc0138a470312091c05982250226085c0d380530cd618e202bc02f01ea0074012819d007e009c06c8df90fce423c0228207006d00c6850921c805f02240188079007e00540cf802f00ed012e12380b2805f00dc0178197148e06240cf80010322012401386950096006c31b82470496048405980af03a606748e88ad2809700bc81d80bd01660e440a54049859a03d201ac0e7007500c601a8089081e000494b8191033e065c01380b307ce487c02b857f00f200840ce8459007e00dc1018a6100ba006c01880430f122f0c004881b039900c601f824b039e074c0b78031009500f607990a4806304ec0184035811207c4207803500920eb40eb8079252e029490f805708da00f4056803f0086009c01b819d04a229840e981cf030d02b631b826f01a606e2052c1910003035c0068001033d004e97680cd020d00060098001148e040c03b40938d0a011a009c0f500ee11f4049804103c20fdc00080ad0026094412381d30036067407d80a51a4902b623e804103c20fdc00982470159004e089822500262e2405ac027015f15fc05940ad88fa094412240a3833a116c00a4093802e0002035c079016d01760d992571c264882000c001007d00ee272810680230e44008400181ae0034000401184ba07a2000c00102fa08f4030807b08fa00ec00884df0ab203ba008c09309e600dc000806100ba03cc0ba847d01ea00441f68105151601ac5ac818f0146063452040a396b211f49bc8b5714f211fc99a87b316a501ae3d887ab0f6e1e7c5af806b16c203745a8403b81260a6c2078035009200ec26f82e3024205345a1863323d2143c36886f10ebe1bd412c928f016900ee0498037002211f4076936900c20a6c20780350092028c0ba80f3252e00ec056832308ea02bc8d382d717b2310428180d10a920672068ca4316aa062c548403b881e012423e83c914e2199441c9143089a02d45f782ad007603440e940ed806a103c076805917e64064332847509c220e2051d16d00ba2d1c05184eb063a2d0a06ec6d507220e3453340c1884e1094a08934b023d024e0cb819f0126030406e803708fa018422880430a9e04f421a8a8f040a05bc0e9824b003628dc12e9361157e42bc66d92a481270304030819d0086054404940c184fa03040cf40db8116074a060c129079600dc23e81eb09be104c090814d01b604140fa84df0826053400a801b18c603040ec4105820a009a06dd29717e6009c00d86650ce6298412e80db01662b14128813b03a507ae01b812903d6041407a802683d74a5c106412983d64a5c1078129002907d694b81f4841f4a5c10741eb806e084409084df08260534013801b14c2097406d80b304a2074c1c89121107a40e47fd81d90276037423e81eb0cce2c0402c8a3c84230834107c19d17920052106c0dd081e0674013854914c2073c9df816e839f0544272814d003609740e7924f0722080c105c1d304a202ca102c3910e9650ca0fac5591e6249c20a5c25103a5035e000817c812711f42b4854f032e114406e843514da024c5b240a3882613ac0a581e68003028c000803e818b0e440f4407183be019a000c47d00c201c40cf820d00e2067c06b8197006e153c12b81d3043e2044407804f204640d400081f480e30184205804300e2102c021803701ae065c13282050112195423e8061018a091c128827b03a60e440f5818681af035c23e806104160836021825500b5082e01b80d704ae074c1c882650a9e039409f8be5033a05bc12790d504aa006c0a191d50165035e01b82650caa11f4030819f287e102c021805b04a2091c0e980d70035029e32a80a681e7051c07941258106049c0928d508413102c756420580820184051807a83eb001c79941058b9e11f41e98104814707d412a801703ea0094051824f22ae1f9481c80b31892006a0ffceeb18920402051c061049e09540ef9033014507de2058f4683eb067c030847d02fe102c02f41f18816067a07ac00d01e9031e34a80c682b7095c0ad41ef83e21f920f6c3910511048e12781b680b7017c02d8122830f05bc045801a80b701c402d80c5030d07ae0bf80dd027628c455d923726d507a6196817f028e04c45418ba91575061e059819f003600dc12b81d323aa)) (q (ReplayFast.packedGroup 6 0x420a816b09d64a94093830f001e01f408382f70482096c1be8355003608cc09b8e5f10620944021908f0fe600ac799810d032100be00080372476008a012cb631022064a011c03f02de009400b8033008e008c01780308027004c9684023807e074c0be92d90036093c0f88022808f00fc0e9839102de000420a8089008e50fc0cf8255049e02cc009801b03b208049688b131541011e342803f03a60e440b78001082a0624523800d00621e1c53088b5004e006c04292d10082012403b40418036074c0b7803f0112064488580e1019900f60828042806703bc017d2df00ed00960998023a5be010a00bc073000100462a492e2800300040cc4005811206740cb880302dd00060118043000a000426f8011014900160128017004a034c0008059014a0014044803f243e03ac00a402580b20014069868b04ca455c3f58843224200fc052800100b2034c002868b0b8a2bfc012911d148e065c05980270066091c0324001833a034c2898005004600040308055000a18fc017851300a6011c01e804100c2017c39084490ac201ec07c81db263a03dc26b405981f60012029c513000a008c000806100a603b402ac1af00b2016c0bf824700b9014e0308053002e01ea029c03d0a26001431f807900a500f601180430002064402a8197000a00bc069803f287e00dc1329437007a1fac0b7884309ca44840084055806e001402a80d3002e34940028aff032e02e41054055832e144c002802f0c7e01540238037148e05f4019c17f00b2159c002826500be13949388f810eb21d8c9eb84310886005c06b81890da2074c012801d15fe1f943f580b3009e210c42d82470b1e0a340fd801b006608e48ac807d053e0cc4050405f8046010a02cc02300c2017c0764055800a014631f8092807b01fc1114011a7ae074a002c005033e008c008803d1d4e00bc0bb8001035e3d0402880c300aa50dc81b805880ab00440118f41005e06b40bb4051805e008c008817704ca00f4753820122ae1fac42180ac807b00bc011801102ee093c0848f4100f2312402880c28023093c0408011005e07140008061007a05ec0da80d101be0154012801f040206cc0c182a30392364440d403d8022018404b803d00d6043c012920c807b01840e280110046016c02a8079004601840e2805b0ac61d9c074924b1f0210c403387e50079019e0279039189205b40b48021016100f68ab80ab03450046008802f0002070c65281c102e23a5c07180bf01320472008c02f038a000400884e5007a4fb40bd403d80c2008c9f6805a802305fc12b81d3005e0004008806702be072c302812d23aa02fc01e81f902e500460a3817f005e0004030813100ce01c400891d500fa05ec8e1807a80e3019c01781470022475403f818280cf0184017827b01be077c08780c502d100160598247005e02cc12a81d5037a099c0028ead00463ec412881d3000206dc030827b1e8e0e4404580d51cde1f943f592632072210c712807b25324b6c144813b061e029c0fd8abb239249a41f5837902a6490a002c0b304aa008c7d8825103a600bc0ea8001036e158c03c8d7b048e3d1c0129157037a1f9402790391ff64c34816830f1cde0014005916d02ba49c47128161086230ec05e40599f5a487c7c64011828e0184017827b0622045c3b287e900b200440da405980c201c202ac15b01fd00b610081ec8047102c01b80d30002008c03c81e5033e09540168121017601463e687eb22ad00b6028802d006e008c03c80af03ca034c0cf825504ae099401780f926aa0bb45f582c705f204940a181a500ce1f9481c810302223b2c012820104321a1442d4023805a0144057803701a6008c125824f03a606ec0728eac8047067c0308051005a02bc03d803701a6095c12a81d300aa027c1fd8023020203940714023810600048a991d520761f340a187eb024a40d41638023234208b407e805903e62fcc06540af8106034c00080f309d643540db812b0286093c12a80dc80a3000402880af0816032406780f3036e072c08a817104ae036a067c051015e102c0648061005e09ec069803704ca051401e8175035604cc54140c9806e034c0008079019203cc0db81cb022a02ec12b915703de074a064c1bb148a09548ab901d03fd02be2058001015e03cc09140af80a2093c0dd405183e2034c01b80ab0fca40e4000825703a601440e5930d03c502ae1329157244646a40a0807905e9014601b80d3005a095c0e980e50a26099401780610fca201481c80ab02ae04e4028807d007e095c07c8255049e468413d90c5150502ae12a824f02b2454c0b4402d806e04a431f80af020a074c0168255013f034c000809f019203940798eea805b04a4057810503a600fc06982650c7e039409f8391027a0a8c08d87f70fde210c3e6886320464084055828922a60d241a19223005a2e7c0fe87470526053c18b885d049e033c428411b872204fc069811b00420a8c8a988330f9a21843f58349206a001c27e80a0827b00040c080f3030904a6057810503a607dc0698001081608240db80e501e606ea090c001022a454c06441038206034a082c40b01dd03ce0cf80f30235031e0208197006e036406340f384aa00dc079921f01a604143f290370029041681c8103989202ca079c089053202be0698037002e035c3f29039015e) (q (ReplayFast.packedGroup 5 0x1600180b3000a05f40078431007e0004128803704aa091c0cf943f000e006c12f81d30722000497e92d9107a05bc0279039046201bc005809d032d001600b80030166094402b80090002006c0e9803f006e0e4420b800f08620034008816f000a065c2248041002500160b78089011a0364002925f0049004601f8001082e00240068a4703120224007925b09ca04d401d80c100da047c0cb86350c66485c04380d9214215640148b9b032205940518a38801b074c098813b02de04d40cb40098096000e001824b006e000c008803100ee00fc00481970006006c01b80210022005c04480d9040200c40008417001a071400784310312291c00a80b5022608945568a4b025e042c014803502dd00560cb80d9000200543ec804f2072377c0b7925b01e203d200ac19701b20004063806900990046000800702fa071404a943d01dd002601b8003038a003c01f800104ae067c01e8073089211142268089003e0024044819101c200040c48a47082e43ec11d803b020e06740b78503228615248ad8149002a00e45eb8163200614bc521400982fa50fc04a4003806e074c0e2800f007e062452380010006065c004804300e61124222844d0112064400f8201003a006c00c825902de2bac008823b033900760008073011203841c88189148e093c882823b033a024c8ad828f002a210420890e300764be40b740098002074c01f81f1001a093c0be807300360224624825f208e20ec0164003807e003c2188002800f01cc044400383a6000c00b808880070a8c09d802104020364003800303921fd400487dd0089003e01f80170112003c0118197003a036401381d3006e00ac05982010546001c0e48009001601143f8809a800f036441088230fea1f7c04d800703a100ae12a8017006e022406c819d03a60e4477f816f048e04ec0cf80930816010c9388e5f0a7e1d140b3819b00fa204440b88c5009e210c3218e81051e15ec14f80a8804f00f401f800f033a008c0cb802702de1dac72f4027802e022406c8de7029204bc01390210086203c3b592b50329009e2a28de70292023a011c02b00ee00fc007802b0046074c01b8051002e0224000824b04a2006c0598095040206cc0be80f5038e009c0f083f7209e48bc2aa8062804700dc028819d004605bc00b8089072200bc1478201040e02cc0138247016e03d40be402f8262052441e8841100a438c08c90f725f100ae01f800f004600dc018819f02fa095c0e9824f016d008e00b8089006e445404193cd004600c40cf817d04ae093c12a80e7245602448c1809480472d1c03b400f805e00dc01f81970046005c04480d9003a) (ReplayFast.packedGroup 0 0x403a800301660014021825503e1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36539 : (runProg 6 (evenMask 217) (s36539,get4 s36539 0) p36539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h34 h38 h70 h72 h86 h88 h98 h104 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u86 (R u72 (R u70 Z285 70) 72) 86)
  have u78 := (R u86 (R u72 (R u70 Z287 70) 72) 86)
  have u102 := (R u86 (R u72 (R u70 Z289 70) 72) 86)
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s36539 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3439,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1001,Z4644,Z1001,Z1001⟩,⟨(R u101 Z1899 101),Z5710,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2678,Z7211,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z434 65),Z3658,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1206,(R Z5057 u78 78),Z1206,Z1206⟩,⟨Z2225,Z6214,Z2225,Z2225⟩,⟨Z2857,(R Z7374 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z608,Z3881,Z608,Z608⟩,⟨(R u91 Z1425 91),(R Z5153 u78 78),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2352 u45 45),(R (R Z6555 u34 34) u98 98),(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7568 u34 34) u88 88) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z778,Z4312,Z778,Z778⟩,⟨(R u91 Z1592 91),Z5369,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2556,Z6849,Z2556,Z2556⟩,⟨(R u128 Z3239 128),Z7714,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3493,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1036 u88 88),Z4708,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u57 Z2067 57),Z5775,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2694,(R (R Z7252 u34 34) u98 98),Z2694,Z2694⟩⟩,⟨⟨Z484,Z3729,Z484,Z484⟩,⟨Z1318,(R Z5076 u78 78),Z1318,Z1318⟩,⟨Z2241,(R (R Z6310 u34 34) u98 98),Z2241,Z2241⟩,⟨(R u128 Z2887 128),(R (R Z7444 u34 34) u98 98),(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨Z656,Z4096,Z656,Z656⟩,⟨Z1493,(R Z5175 u78 78),Z1493,Z1493⟩,⟨(R (R Z2406 u39 39) u45 45),Z6642,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨(R u128 Z3095 128),Z7601,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z810,Z4432,Z810,Z810⟩,⟨(R u128 Z1648 128),Z5393,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R Z2593 u98 98),(R Z7060 u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨(R u128 Z3299 128),(R (R (R Z7746 u34 34) u98 98) u104 104),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨Z141,Z3548,Z141,Z141⟩,⟨(R u86 Z1077 86),Z4927,(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨(R Z2143 u34 34),Z5853,(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨Z2764,(R Z7299 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u91 Z544 91),Z3789,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1372 27),(R Z5107 u78 78),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2261,Z6440,Z2261,Z2261⟩,⟨(R u121 Z2934 121),Z7475,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z690,(R Z4164 u78 78),Z690,Z690⟩,⟨Z1519,Z5198,Z1519,Z1519⟩,⟨Z2436,Z6793,Z2436,Z2436⟩,⟨(R u121 Z3150 121),(R (R (R Z7646 u34 34) u88 88) u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u65 Z875 65),Z4516,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1812,Z5521,Z1812,Z1812⟩,⟨Z2633,(R (R Z7118 u34 34) u98 98),Z2633,Z2633⟩,⟨(R u128 Z3315 128),(R Z7769 u104 104),(R u128 Z3315 128),(R u128 Z3315 128)⟩⟩⟩,⟨⟨⟨Z300,Z3602,Z300,Z300⟩,⟨Z1154,Z5013,Z1154,Z1154⟩,⟨Z2193,(R Z6124 u88 88),Z2193,Z2193⟩,⟨(R (R Z2829 u39 39) u53 53),Z7349,(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z583,Z3854,Z583,Z583⟩,⟨(R u91 Z1393 91),(R Z5129 u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2307 101),(R (R Z6533 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2953 57),Z7513,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z758,Z4244,Z758,Z758⟩,⟨Z1553,Z5275,Z1553,Z1553⟩,⟨(R u128 Z2473 128),(R Z6823 u88 88),(R u128 Z2473 128),(R u128 Z2473 128)⟩,⟨(R u128 Z3195 128),(R Z7673 u88 88),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z936,Z4580,Z936,Z936⟩,⟨(R Z1842 u34 34),Z5596,(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨Z2656,(R Z7145 u104 104),Z2656,Z2656⟩,⟨Z3359,(R Z7809 u104 104),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3446,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1009,Z4660,Z1009,Z1009⟩,⟨(R u38 (R u37 Z1908 37) 38),Z5753,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨Z2682,(R (R (R Z7228 u34 34) u88 88) u98 98),Z2682,Z2682⟩⟩,⟨⟨(R u65 Z450 65),Z3691,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z5062 u78 78),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2229,(R Z6246 u88 88),Z2229,Z2229⟩,⟨Z2862,Z7385,Z2862,Z2862⟩⟩,⟨⟨Z612,Z3885,Z612,Z612⟩,⟨(R u91 Z1429 91),(R Z5157 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2376 u102 102),(R (R Z6559 u34 34) u98 98),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7579,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z787,Z4384,Z787,Z787⟩,⟨Z1606,Z5376,Z1606,Z1606⟩,⟨(R Z2565 u34 34),(R Z6858 u104 104),(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨(R u128 Z3246 128),(R (R (R Z7733 u34 34) u98 98) u104 104),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3512,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1040 u88 88),Z4724,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u121 Z2102 121),Z5780,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2699,Z7260,Z2699,Z2699⟩⟩,⟨⟨Z495,Z3753,Z495,Z495⟩,⟨Z1331,(R Z5080 u78 78),Z1331,Z1331⟩,⟨Z2248,Z6332,Z2248,Z2248⟩,⟨(R u57 Z2915 57),(R (R Z7448 u34 34) u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z4112,(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,⟨Z1498,(R Z5180 u78 78),Z1498,Z1498⟩,⟨Z2417,Z6737,Z2417,Z2417⟩,⟨Z3105,(R Z7608 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u72 Z821 72),Z4452,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5400,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2600,Z7084,Z2600,Z2600⟩,⟨(R u128 Z3303 128),(R (R Z7751 u34 34) u98 98),(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3566,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u86 Z1128 86),Z4935,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2156,Z5859,Z2156,Z2156⟩,⟨(R u86 Z2788 86),Z7311,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u91 Z554 91),Z3817,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1380 91),(R Z5113 u78 78),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2265,(R (R Z6462 u88 88) u104 104),Z2265,Z2265⟩,⟨(R u121 Z2940 121),Z7483,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z728,(R Z4180 u78 78),Z728,Z728⟩,⟨(R Z1526 u22 22),Z5241,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2442,(R Z6798 u104 104),Z2442,Z2442⟩,⟨Z3176,(R (R (R Z7650 u34 34) u88 88) u98 98),Z3176,Z3176⟩⟩,⟨⟨(R Z904 u22 22),Z4532,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1817,Z5543,Z1817,Z1817⟩,⟨Z2642,(R (R Z7128 u34 34) u98 98),Z2642,Z2642⟩,⟨Z3320,Z7778,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z3615,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1170,Z5020,Z1170,Z1170⟩,⟨Z2201,(R Z6138 u104 104),Z2201,Z2201⟩,⟨Z2837,(R (R Z7356 u34 34) u98 98),Z2837,Z2837⟩⟩,⟨⟨Z590,Z3861,Z590,Z590⟩,⟨(R u27 Z1397 27),(R Z5134 u78 78),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2316 101),(R (R (R Z6540 u34 34) u98 98) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2973 121),(R (R Z7525 u34 34) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z764,Z4264,Z764,Z764⟩,⟨(R u27 Z1560 27),Z5308,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2483 u104 104),(R Z6827 u88 88),(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨(R u128 Z3199 128),(R Z7682 u88 88),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u91 Z964 91),Z4596,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1854,Z5639,Z1854,Z1854⟩,⟨Z2660,Z7154,Z2660,Z2660⟩,⟨Z3386,Z7818,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3470,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1014,Z4676,Z1014,Z1014⟩,⟨(R u101 Z1997 101),Z5761,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2686,(R Z7234 u88 88),Z2686,Z2686⟩⟩,⟨⟨Z469,Z3707,Z469,Z469⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5066 u78 78),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2233,(R Z6262 u104 104),Z2233,Z2233⟩,⟨Z2869,(R Z7403 u104 104),Z2869,Z2869⟩⟩,⟨⟨Z616,Z4060,Z616,Z616⟩,⟨Z1455,(R Z5162 u78 78),Z1455,Z1455⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z6564 u34 34) u98 98),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R Z3073 u64 64),(R (R Z7591 u34 34) u98 98),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z796,Z4400,Z796,Z796⟩,⟨Z1620,Z5380,Z1620,Z1620⟩,⟨Z2578,Z6865,Z2578,Z2578⟩,⟨(R u128 Z3291 128),(R (R Z7737 u34 34) u98 98),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3521,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1065 u5 5) u22 22) u53 53),(R Z4907 u78 78),(R (R (R Z1065 u5 5) u22 22) u53 53),(R (R (R Z1065 u5 5) u22 22) u53 53)⟩,⟨Z2117,Z5787,Z2117,Z2117⟩,⟨(R u101 Z2736 101),(R Z7267 u104 104),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨(R Z509 u66 66),Z3757,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1354,(R Z5084 u78 78),Z1354,Z1354⟩,⟨Z2253,(R (R Z6364 u34 34) u98 98),Z2253,Z2253⟩,⟨(R u57 Z2924 57),(R Z7453 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z674,(R Z4128 u78 78),Z674,Z674⟩,⟨Z1503,(R Z5184 u78 78),Z1503,Z1503⟩,⟨Z2427,Z6759,Z2427,Z2427⟩,⟨(R u121 Z3132 121),Z7618,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u1 Z833 1),Z4468,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R (R Z1786 u33 33) u39 39),Z5405,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2613,Z7088,Z2613,Z2613⟩,⟨(R u128 Z3307 128),(R (R Z7756 u34 34) u98 98),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3574,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u86 (R u70 Z1138 70) 86),Z4987,(R u86 (R u70 Z1138 70) 86),(R u86 (R u70 Z1138 70) 86)⟩,⟨(R Z2165 u98 98),(R (R Z5990 u34 34) u98 98),(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨(R u86 Z2797 86),Z7329,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z560,Z3823,Z560,Z560⟩,⟨(R u91 Z1384 91),(R Z5119 u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2269,(R Z6476 u88 88),Z2269,Z2269⟩,⟨(R u121 Z2945 121),(R (R (R Z7502 u34 34) u88 88) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z733,Z4200,Z733,Z733⟩,⟨(R u86 Z1531 86),Z5258,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2450,Z6803,Z2450,Z2450⟩,⟨(R Z3181 u64 64),(R Z7655 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z909 u22 22),Z4548,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1825,Z5548,Z1825,Z1825⟩,⟨Z2648,(R (R Z7132 u34 34) u98 98),Z2648,Z2648⟩,⟨Z3337,Z7788,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3620,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1190,Z5029,Z1190,Z1190⟩,⟨Z2214,Z6158,Z2214,Z2214⟩,⟨Z2843,(R (R Z7360 u34 34) u98 98),Z2843,Z2843⟩⟩,⟨⟨Z598,Z3866,Z598,Z598⟩,⟨(R u27 Z1401 27),(R Z5141 u78 78),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2325,(R (R Z6544 u34 34) u98 98),Z2325,Z2325⟩,⟨(R u121 Z2977 121),(R (R Z7529 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z770,Z4280,Z770,Z770⟩,⟨(R u27 Z1571 27),Z5340,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2523 121),(R (R (R Z6840 u34 34) u98 98) u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3204,(R (R Z7690 u34 34) u98 98),Z3204,Z3204⟩⟩,⟨⟨(R u91 Z973 91),Z4612,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5664,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2664,(R Z7180 u104 104),Z2664,Z2664⟩,⟨Z3413,Z7835,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3475,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1029,Z4692,Z1029,Z1029⟩,⟨(R Z2009 u104 104),Z5770,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2690,(R (R Z7248 u34 34) u98 98),Z2690,Z2690⟩⟩,⟨⟨Z478,Z3718,Z478,Z478⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5071 u78 78),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2237,Z6278,Z2237,Z2237⟩,⟨Z2878,(R (R Z7426 u88 88) u104 104),Z2878,Z2878⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4080,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1481,(R Z5169 u78 78),Z1481,Z1481⟩,⟨Z2392,(R Z6618 u104 104),Z2392,Z2392⟩,⟨(R Z3077 u64 64),(R (R Z7595 u34 34) u98 98),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z802 u8 8),Z4416,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R Z1630 u64 64),Z5386,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2589,(R (R Z7043 u34 34) u98 98),Z2589,Z2589⟩,⟨(R u128 Z3295 128),(R (R (R Z7742 u34 34) u98 98) u104 104),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3540,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1069 86),(R Z4913 u78 78),(R u86 Z1069 86),(R u86 Z1069 86)⟩,⟨(R Z2139 u34 34),Z5799,(R Z2139 u34 34),(R Z2139 u34 34)⟩,⟨(R u101 Z2745 101),Z7279,(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3778,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1358,(R Z5103 u78 78),Z1358,Z1358⟩,⟨Z2257,(R (R Z6410 u34 34) u98 98),Z2257,Z2257⟩,⟨(R u121 Z2930 121),(R Z7464 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z681,(R Z4148 u78 78),Z681,Z681⟩,⟨Z1510,(R Z5190 u78 78),Z1510,Z1510⟩,⟨Z2432,(R Z6771 u104 104),Z2432,Z2432⟩,⟨(R u121 Z3142 121),(R Z7640 u88 88),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u65 Z862 65),Z4496,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1799,Z5413,Z1799,Z1799⟩,⟨Z2626,(R Z7109 u88 88),Z2626,Z2626⟩,⟨(R u128 Z3311 128),(R (R Z7761 u34 34) u98 98),(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3589,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R (R u86 Z1143 86) u88 88),Z5000,(R (R u86 Z1143 86) u88 88),(R (R u86 Z1143 86) u88 88)⟩,⟨Z2170,Z6010,Z2170,Z2170⟩,⟨Z2813,(R Z7339 u88 88),Z2813,Z2813⟩⟩,⟨⟨Z576,Z3830,Z576,Z576⟩,⟨(R u91 Z1389 91),(R Z5123 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2273,Z6506,Z2273,Z2273⟩,⟨(R u57 Z2949 57),(R Z7507 u88 88),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z751,Z4224,Z751,Z751⟩,⟨Z1539,Z5270,Z1539,Z1539⟩,⟨(R u128 Z2464 128),Z6812,(R u128 Z2464 128),(R u128 Z2464 128)⟩,⟨(R u128 Z3187 128),(R (R Z7662 u88 88) u104 104),(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩,⟨⟨(R u86 Z922 86),Z4564,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1835,Z5581,Z1835,Z1835⟩,⟨Z2652,(R Z7137 u104 104),Z2652,Z2652⟩,⟨Z3352,(R Z7800 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z390 70) 72),Z3647,(R u72 (R u70 Z390 70) 72),(R u72 (R u70 Z390 70) 72)⟩,⟨(R Z1196 u88 88),Z5043,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2221,(R (R Z6196 u34 34) u98 98),Z2221,Z2221⟩,⟨Z2853,(R Z7370 u104 104),Z2853,Z2853⟩⟩,⟨⟨Z604,Z3875,Z604,Z604⟩,⟨(R u91 Z1421 91),(R Z5149 u78 78),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u38 Z2343 38),(R (R Z6550 u34 34) u98 98),(R u38 Z2343 38),(R u38 Z2343 38)⟩,⟨(R u121 Z2981 121),(R Z7541 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z774,Z4296,Z774,Z774⟩,⟨(R u91 Z1585 91),Z5352,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2537,(R (R Z6844 u34 34) u98 98),Z2537,Z2537⟩,⟨(R Z3232 u64 64),(R (R Z7694 u34 34) u98 98),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z985,Z4628,Z985,Z985⟩,⟨(R u101 Z1894 101),Z5670,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2674,(R Z7203 u88 88),Z2674,Z2674⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3441,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1002,Z4648,Z1002,Z1002⟩,⟨(R u101 Z1901 101),Z5711,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2679,(R (R Z7217 u34 34) u98 98),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z437 65),Z3660,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1208,(R Z5059 u78 78),Z1208,Z1208⟩,⟨Z2226,Z6218,Z2226,Z2226⟩,⟨Z2858,(R Z7375 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z609,Z3882,Z609,Z609⟩,⟨(R u91 Z1426 91),(R Z5154 u78 78),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2356,(R (R Z6556 u34 34) u98 98),Z2356,Z2356⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7569 u88 88),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z780,Z4372,Z780,Z780⟩,⟨(R u91 Z1596 91),Z5373,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2559,Z6852,Z2559,Z2559⟩,⟨(R u128 Z3240 128),Z7719,(R u128 Z3240 128),(R u128 Z3240 128)⟩⟩⟩,⟨⟨⟨Z88,Z3495,Z88,Z88⟩,⟨(R Z1037 u88 88),Z4712,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u121 Z2093 121),Z5776,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2695,(R (R Z7253 u34 34) u98 98),Z2695,Z2695⟩⟩,⟨⟨Z485,Z3743,Z485,Z485⟩,⟨Z1324,(R Z5077 u78 78),Z1324,Z1324⟩,⟨Z2242,(R (R Z6312 u34 34) u98 98),Z2242,Z2242⟩,⟨(R u128 Z2890 128),(R (R (R Z7445 u34 34) u98 98) u104 104),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z660,Z4100,Z660,Z660⟩,⟨Z1494,(R Z5176 u78 78),Z1494,Z1494⟩,⟨Z2409,Z6674,Z2409,Z2409⟩,⟨(R u128 Z3097 128),(R Z7605 u104 104),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u72 Z811 72),Z4436,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u128 Z1651 128),Z5394,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨Z2594,Z7065,Z2594,Z2594⟩,⟨(R u128 Z3300 128),(R (R Z7748 u34 34) u98 98),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨Z161,Z3550,Z161,Z161⟩,⟨Z1083,Z4930,Z1083,Z1083⟩,⟨Z2144,Z5854,Z2144,Z2144⟩,⟨(R (R Z2775 u22 22) u53 53),Z7303,(R (R Z2775 u22 22) u53 53),(R (R Z2775 u22 22) u53 53)⟩⟩,⟨⟨(R u91 Z546 91),Z3792,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1377 27),(R Z5108 u78 78),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2262,(R Z6452 u88 88),Z2262,Z2262⟩,⟨(R u121 Z2935 121),Z7476,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z724,(R Z4168 u78 78),Z724,Z724⟩,⟨(R Z1521 u22 22),Z5225,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2437,(R Z6794 u88 88),Z2437,Z2437⟩,⟨Z3155,(R (R (R Z7647 u34 34) u88 88) u98 98),Z3155,Z3155⟩⟩,⟨⟨Z878,Z4520,Z878,Z878⟩,⟨Z1813,Z5532,Z1813,Z1813⟩,⟨Z2636,Z7119,Z2636,Z2636⟩,⟨(R u128 Z3316 128),(R Z7772 u104 104),(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3603,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1156,Z5014,Z1156,Z1156⟩,⟨Z2194,Z6126,Z2194,Z2194⟩,⟨(R (R Z2830 u39 39) u53 53),(R (R Z7353 u34 34) u98 98),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z586,Z3858,Z586,Z586⟩,⟨Z1394,(R Z5130 u78 78),Z1394,Z1394⟩,⟨(R u101 Z2310 101),(R (R Z6534 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2954 57),(R (R Z7522 u34 34) u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z760,Z4248,Z760,Z760⟩,⟨(R u27 Z1554 27),Z5276,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2474,(R Z6824 u88 88),Z2474,Z2474⟩,⟨(R u128 Z3196 128),(R Z7674 u88 88),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u27 Z941 27),Z4584,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1844 u34 34),Z5609,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2657,(R Z7147 u104 104),Z2657,Z2657⟩,⟨Z3382,(R Z7812 u104 104),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3447,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1011,Z4664,Z1011,Z1011⟩,⟨(R u38 (R u37 Z1913 37) 38),Z5754,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z2683,(R Z7229 u88 88),Z2683,Z2683⟩⟩,⟨⟨Z455,Z3692,Z455,Z455⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z5063 u78 78),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2230,Z6250,Z2230,Z2230⟩,⟨Z2863,Z7388,Z2863,Z2863⟩⟩,⟨⟨Z613,Z3886,Z613,Z613⟩,⟨(R u91 Z1430 91),(R Z5158 u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2377 u78 78) u102 102),(R (R Z6560 u34 34) u98 98),(R (R Z2377 u78 78) u102 102),(R (R Z2377 u78 78) u102 102)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7588 u34 34) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z789,Z4388,Z789,Z789⟩,⟨Z1609,Z5377,Z1609,Z1609⟩,⟨(R Z2567 u34 34),(R Z6859 u104 104),(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨(R u128 Z3247 128),(R (R Z7734 u34 34) u98 98),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3515,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1041 u88 88),Z4728,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u121 Z2106 121),Z5782,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u101 Z2729 101),Z7261,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z501,Z3754,Z501,Z501⟩,⟨Z1347,(R Z5081 u78 78),Z1347,Z1347⟩,⟨Z2250,Z6350,Z2250,Z2250⟩,⟨(R u57 Z2916 57),(R (R Z7449 u34 34) u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4116,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨Z1499,(R Z5181 u78 78),Z1499,Z1499⟩,⟨Z2418,(R (R Z6738 u34 34) u98 98),Z2418,Z2418⟩,⟨(R u57 Z3106 57),(R Z7609 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z822,Z4456,Z822,Z822⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5401,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2601,(R (R Z7085 u34 34) u98 98),Z2601,Z2601⟩,⟨(R u128 Z3304 128),(R (R Z7752 u34 34) u98 98),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨Z165,Z3569,Z165,Z165⟩,⟨(R u86 (R u70 Z1129 70) 86),Z4946,(R u86 (R u70 Z1129 70) 86),(R u86 (R u70 Z1129 70) 86)⟩,⟨Z2159,Z5863,Z2159,Z2159⟩,⟨Z2790,(R Z7312 u104 104),Z2790,Z2790⟩⟩,⟨⟨(R u91 Z555 91),Z3818,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1381 91),(R Z5114 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2266,(R (R Z6464 u88 88) u104 104),Z2266,Z2266⟩,⟨(R u121 Z2941 121),(R (R Z7491 u34 34) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z729,(R Z4184 u78 78),Z729,Z729⟩,⟨Z1527,Z5243,Z1527,Z1527⟩,⟨Z2444,Z6800,Z2444,Z2444⟩,⟨Z3178,(R (R Z7652 u88 88) u104 104),Z3178,Z3178⟩⟩,⟨⟨(R Z905 u22 22),Z4536,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1818,Z5544,Z1818,Z1818⟩,⟨Z2644,(R (R (R Z7129 u34 34) u98 98) u104 104),Z2644,Z2644⟩,⟨Z3321,Z7783,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u72 Z331 72),Z3616,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1173,Z5021,Z1173,Z1173⟩,⟨Z2203,(R Z6140 u104 104),Z2203,Z2203⟩,⟨Z2838,(R (R Z7357 u34 34) u98 98),Z2838,Z2838⟩⟩,⟨⟨Z592,Z3862,Z592,Z592⟩,⟨(R u27 Z1398 27),(R Z5135 u78 78),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2317 101),(R (R Z6541 u34 34) u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2974 121),(R (R Z7526 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z765,Z4268,Z765,Z765⟩,⟨(R u27 Z1565 27),Z5328,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2490 57),(R (R Z6829 u34 34) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u128 Z3200 128),(R Z7683 u88 88),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u91 Z967 91),Z4600,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1864,Z5640,Z1864,Z1864⟩,⟨Z2661,Z7163,Z2661,Z2661⟩,⟨Z3388,Z7823,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3471,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1018,Z4680,Z1018,Z1018⟩,⟨(R u101 Z1998 101),Z5762,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2687,(R Z7235 u88 88),Z2687,Z2687⟩⟩,⟨⟨Z471,Z3708,Z471,Z471⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5067 u78 78),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2234,(R Z6264 u104 104),Z2234,Z2234⟩,⟨Z2871,(R (R Z7413 u34 34) u98 98),Z2871,Z2871⟩⟩,⟨⟨Z617,Z4068,Z617,Z617⟩,⟨Z1469,(R Z5164 u78 78),Z1469,Z1469⟩,⟨Z2382,(R Z6570 u104 104),Z2382,Z2382⟩,⟨(R Z3074 u64 64),(R (R Z7592 u34 34) u98 98),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z798 u8 8),Z4404,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1623,Z5381,Z1623,Z1623⟩,⟨Z2580,Z6870,Z2580,Z2580⟩,⟨(R u128 Z3292 128),(R (R Z7738 u34 34) u98 98),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3522,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1066 u5 5) u22 22) u53 53),(R Z4908 u78 78),(R (R (R Z1066 u5 5) u22 22) u53 53),(R (R (R Z1066 u5 5) u22 22) u53 53)⟩,⟨Z2129,Z5788,Z2129,Z2129⟩,⟨(R u101 Z2738 101),(R Z7268 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z510 u66 66) u78 78),Z3762,(R (R Z510 u66 66) u78 78),(R (R Z510 u66 66) u78 78)⟩,⟨Z1355,(R Z5085 u78 78),Z1355,Z1355⟩,⟨Z2254,Z6390,Z2254,Z2254⟩,⟨(R u57 Z2926 57),(R Z7461 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z675,(R Z4136 u78 78),Z675,Z675⟩,⟨Z1504,(R Z5187 u78 78),Z1504,Z1504⟩,⟨Z2429,Z6765,Z2429,Z2429⟩,⟨(R u121 Z3136 121),Z7619,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u1 Z836 1),Z4472,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R (R Z1787 u33 33) u39 39),Z5408,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2616,(R (R Z7097 u34 34) u98 98),Z2616,Z2616⟩,⟨(R u128 Z3308 128),(R (R Z7757 u34 34) u98 98),(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3575,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u86 Z1139 86),Z4988,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R Z2167 u98 98),(R (R Z5992 u34 34) u98 98),(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R Z2800 u102 102),(R (R (R Z7333 u34 34) u88 88) u98 98),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z565,Z3824,Z565,Z565⟩,⟨(R u91 Z1385 91),(R Z5120 u78 78),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2270,(R Z6482 u88 88),Z2270,Z2270⟩,⟨Z2946,(R Z7503 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z735,Z4212,Z735,Z735⟩,⟨Z1533,Z5259,Z1533,Z1533⟩,⟨Z2453,Z6807,Z2453,Z2453⟩,⟨(R Z3182 u64 64),(R Z7656 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u86 Z914 86),Z4552,(R u86 Z914 86),(R u86 Z914 86)⟩,⟨Z1826,Z5550,Z1826,Z1826⟩,⟨Z2649,(R (R Z7133 u34 34) u98 98),Z2649,Z2649⟩,⟨Z3339,(R Z7797 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),Z3642,(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨Z1193,Z5033,Z1193,Z1193⟩,⟨Z2217,Z6160,Z2217,Z2217⟩,⟨Z2845,Z7364,Z2845,Z2845⟩⟩,⟨⟨Z600,Z3868,Z600,Z600⟩,⟨(R u27 Z1402 27),(R Z5144 u78 78),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2329,(R (R Z6545 u34 34) u98 98),Z2329,Z2329⟩,⟨(R u121 Z2978 121),(R Z7531 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z771,Z4284,Z771,Z771⟩,⟨(R u27 Z1572 27),Z5341,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2525 121),(R (R Z6841 u34 34) u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3209,(R (R Z7691 u34 34) u98 98),Z3209,Z3209⟩⟩,⟨⟨(R u91 Z977 91),Z4616,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1868 u98 98),Z5665,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2665,Z7184,Z2665,Z2665⟩,⟨Z3415,Z7838,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3488,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1030,Z4696,Z1030,Z1030⟩,⟨Z2028,Z5771,Z2028,Z2028⟩,⟨Z2691,(R (R (R Z7249 u34 34) u98 98) u104 104),Z2691,Z2691⟩⟩,⟨⟨Z480,Z3719,Z480,Z480⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5072 u78 78),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2238,Z6282,Z2238,Z2238⟩,⟨(R Z2881 u64 64),(R (R Z7434 u34 34) u98 98),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4084,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1482,(R Z5171 u78 78),Z1482,Z1482⟩,⟨Z2401,(R Z6620 u104 104),Z2401,Z2401⟩,⟨(R u128 Z3089 128),(R Z7597 u104 104),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R Z803 u8 8),Z4420,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1631 u64 64),Z5387,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R Z2590 u98 98),(R Z7045 u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨(R u128 Z3296 128),(R (R (R Z7743 u34 34) u98 98) u104 104),(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3545,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1070 86),(R Z4915 u78 78),(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨Z2140,Z5820,Z2140,Z2140⟩,⟨(R u101 Z2746 101),Z7280,(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3780,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1363 27),(R Z5104 u78 78),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2258,(R Z6418 u104 104),Z2258,Z2258⟩,⟨(R u121 Z2931 121),(R Z7466 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z683,(R Z4152 u78 78),Z683,Z683⟩,⟨Z1512,(R Z5191 u78 78),Z1512,Z1512⟩,⟨Z2433,Z6775,Z2433,Z2433⟩,⟨(R u121 Z3143 121),(R (R (R Z7643 u34 34) u88 88) u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4500,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1801,Z5510,Z1801,Z1801⟩,⟨Z2627,(R (R Z7110 u88 88) u104 104),Z2627,Z2627⟩,⟨(R u128 Z3312 128),(R (R Z7763 u34 34) u98 98),(R u128 Z3312 128),(R u128 Z3312 128)⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3591,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1148,Z5006,Z1148,Z1148⟩,⟨Z2175,Z6020,Z2175,Z2175⟩,⟨Z2815,(R Z7340 u88 88),Z2815,Z2815⟩⟩,⟨⟨Z577,Z3832,Z577,Z577⟩,⟨(R u91 Z1390 91),(R Z5125 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2274,Z6514,Z2274,Z2274⟩,⟨(R u57 Z2950 57),(R Z7509 u88 88),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z753,Z4228,Z753,Z753⟩,⟨(R u86 Z1541 86),Z5271,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2465,Z6814,Z2465,Z2465⟩,⟨(R u128 Z3188 128),(R (R Z7663 u88 88) u104 104),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨Z924,Z4568,Z924,Z924⟩,⟨Z1836,Z5582,Z1836,Z1836⟩,⟨Z2653,Z7138,Z2653,Z2653⟩,⟨Z3353,(R Z7801 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),Z3649,(R (R (R u72 Z404 72) u88 88) u104 104),(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨(R Z1197 u88 88),Z5044,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2222,(R Z6202 u104 104),Z2222,Z2222⟩,⟨Z2854,(R Z7371 u104 104),Z2854,Z2854⟩⟩,⟨⟨Z605,Z3876,Z605,Z605⟩,⟨(R u91 Z1422 91),(R Z5150 u78 78),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2345,(R (R Z6552 u34 34) u98 98),Z2345,Z2345⟩,⟨(R u121 Z2982 121),(R Z7542 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z775,Z4300,Z775,Z775⟩,⟨(R u91 Z1586 91),Z5353,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2541,(R (R Z6845 u34 34) u98 98),Z2541,Z2541⟩,⟨(R Z3233 u64 64),(R (R Z7695 u34 34) u98 98),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z989,Z4632,Z989,Z989⟩,⟨(R u101 Z1895 101),Z5671,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2675,(R (R Z7205 u34 34) u98 98),Z2675,Z2675⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3443,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1005,Z4652,Z1005,Z1005⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z5714,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2680,Z7218,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z441 65),Z3689,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1210,(R Z5060 u78 78),Z1210,Z1210⟩,⟨Z2227,Z6222,Z2227,Z2227⟩,⟨Z2859,Z7380,Z2859,Z2859⟩⟩,⟨⟨Z610,Z3883,Z610,Z610⟩,⟨(R u91 Z1427 91),(R Z5155 u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2361,(R (R Z6557 u34 34) u98 98),Z2361,Z2361⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7570 u88 88) u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z783,Z4376,Z783,Z783⟩,⟨(R u91 Z1597 91),Z5374,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2562 u34 34),(R Z6856 u104 104),(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨(R u128 Z3241 128),Z7727,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3496,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1038 u88 88),Z4716,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u121 Z2096 121),Z5778,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2697,(R (R Z7254 u34 34) u98 98),Z2697,Z2697⟩⟩,⟨⟨Z488,Z3750,Z488,Z488⟩,⟨Z1329,(R Z5078 u78 78),Z1329,Z1329⟩,⟨Z2243,(R Z6318 u104 104),Z2243,Z2243⟩,⟨(R u128 Z2896 128),(R (R Z7446 u34 34) u98 98),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z4104,(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,⟨Z1495,(R Z5177 u78 78),Z1495,Z1495⟩,⟨Z2414,Z6678,Z2414,Z2414⟩,⟨Z3098,(R Z7606 u104 104),Z3098,Z3098⟩⟩,⟨⟨(R u72 Z812 72),Z4440,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R Z1653 u88 88),Z5397,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2595,(R (R Z7072 u34 34) u98 98),Z2595,Z2595⟩,⟨(R u128 Z3301 128),(R (R Z7749 u34 34) u98 98),(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3551,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1094 u69 69),Z4931,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z2150,Z5857,Z2150,Z2150⟩,⟨Z2780,Z7304,Z2780,Z2780⟩⟩,⟨⟨(R u91 Z548 91),Z3811,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1378 91),(R Z5111 u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2263,(R (R (R Z6454 u34 34) u88 88) u98 98),Z2263,Z2263⟩,⟨(R u121 Z2936 121),Z7479,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z725,(R Z4172 u78 78),Z725,Z725⟩,⟨(R Z1522 u22 22),Z5231,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2439,Z6795,Z2439,Z2439⟩,⟨Z3158,(R (R (R Z7648 u34 34) u88 88) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z883,Z4524,Z883,Z883⟩,⟨Z1814,Z5536,Z1814,Z1814⟩,⟨Z2639,Z7121,Z2639,Z2639⟩,⟨Z3317,(R Z7773 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3613,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1158,Z5017,Z1158,Z1158⟩,⟨Z2197,(R (R Z6130 u34 34) u98 98),Z2197,Z2197⟩,⟨Z2833,(R (R (R Z7354 u34 34) u98 98) u104 104),Z2833,Z2833⟩⟩,⟨⟨Z588,Z3859,Z588,Z588⟩,⟨(R u27 Z1395 27),(R Z5131 u78 78),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2311 101),(R (R Z6536 u34 34) u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2955 57),(R (R (R Z7523 u34 34) u98 98) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z761,Z4252,Z761,Z761⟩,⟨(R u27 Z1558 27),Z5278,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u128 Z2477 128),(R Z6825 u88 88),(R u128 Z2477 128),(R u128 Z2477 128)⟩,⟨(R u128 Z3197 128),(R Z7678 u88 88),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u27 Z945 27),Z4588,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1852,Z5613,Z1852,Z1852⟩,⟨Z2658,(R Z7148 u104 104),Z2658,Z2658⟩,⟨Z3384,(R Z7813 u104 104),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3449,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1012,Z4668,Z1012,Z1012⟩,⟨(R u101 Z1995 101),Z5758,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2684,(R (R Z7230 u88 88) u104 104),Z2684,Z2684⟩⟩,⟨⟨Z459,Z3694,Z459,Z459⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z5064 u78 78),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2231,(R (R Z6254 u34 34) u98 98),Z2231,Z2231⟩,⟨Z2865,Z7392,Z2865,Z2865⟩⟩,⟨⟨Z614,(R Z4052 u78 78),Z614,Z614⟩,⟨Z1446,(R Z5159 u78 78),Z1446,Z1446⟩,⟨(R (R Z2379 u78 78) u102 102),(R (R Z6561 u34 34) u98 98),(R (R Z2379 u78 78) u102 102),(R (R Z2379 u78 78) u102 102)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7589 u34 34) u98 98) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z790,Z4392,Z790,Z790⟩,⟨Z1614,Z5378,Z1614,Z1614⟩,⟨Z2568,(R Z6860 u104 104),Z2568,Z2568⟩,⟨Z3251,(R (R Z7735 u34 34) u98 98),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3517,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1042,Z4732,Z1042,Z1042⟩,⟨(R u121 Z2109 121),Z5783,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u101 Z2732 101),(R Z7265 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z506 u66 66) u78 78),Z3755,(R (R Z506 u66 66) u78 78),(R (R Z506 u66 66) u78 78)⟩,⟨Z1352,(R Z5082 u78 78),Z1352,Z1352⟩,⟨Z2251,(R Z6356 u88 88),Z2251,Z2251⟩,⟨(R u57 Z2917 57),(R (R Z7450 u34 34) u98 98),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4120,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1500,(R Z5182 u78 78),Z1500,Z1500⟩,⟨Z2420,(R Z6740 u104 104),Z2420,Z2420⟩,⟨(R u57 Z3112 57),(R Z7610 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u72 Z823 72),Z4460,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1765,Z5403,Z1765,Z1765⟩,⟨Z2604,Z7086,Z2604,Z2604⟩,⟨(R u128 Z3305 128),(R (R Z7754 u34 34) u98 98),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3570,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u86 Z1130 86),Z4948,(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z2162,Z5978,Z2162,Z2162⟩,⟨(R u86 Z2792 86),(R (R Z7322 u34 34) u98 98),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u91 Z557 91),Z3820,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1382 91),(R Z5116 u78 78),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2267,(R Z6466 u88 88),Z2267,Z2267⟩,⟨(R u121 Z2942 121),Z7492,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z731,(R Z4188 u78 78),Z731,Z731⟩,⟨(R u86 Z1528 86),Z5245,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2446,Z6801,Z2446,Z2446⟩,⟨(R Z3179 u64 64),(R Z7653 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z906 u22 22),Z4540,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1823,Z5545,Z1823,Z1823⟩,⟨Z2646,(R (R Z7130 u34 34) u98 98),Z2646,Z2646⟩,⟨Z3326,Z7784,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u72 Z334 72),Z3617,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1187,Z5022,Z1187,Z1187⟩,⟨Z2205,Z6142,Z2205,Z2205⟩,⟨Z2839,(R (R Z7358 u34 34) u98 98),Z2839,Z2839⟩⟩,⟨⟨Z593,Z3863,Z593,Z593⟩,⟨(R u27 Z1399 27),(R Z5136 u78 78),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2320 101),(R (R Z6542 u34 34) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2975 121),(R (R Z7527 u34 34) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z766,Z4272,Z766,Z766⟩,⟨(R u27 Z1566 27),Z5330,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2516 121),Z6835,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3201,(R (R Z7688 u34 34) u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u91 Z970 91),Z4604,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1865 u98 98) u104 104),Z5647,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2662,Z7167,Z2662,Z2662⟩,⟨Z3390,Z7824,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3472,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1019,Z4684,Z1019,Z1019⟩,⟨(R u101 Z1999 101),Z5765,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2688,(R (R Z7238 u34 34) u98 98),Z2688,Z2688⟩⟩,⟨⟨Z472,Z3713,Z472,Z472⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5069 u78 78),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2235,Z6266,Z2235,Z2235⟩,⟨Z2872,(R Z7415 u104 104),Z2872,Z2872⟩⟩,⟨⟨Z621,Z4072,Z621,Z621⟩,⟨Z1470,(R Z5165 u78 78),Z1470,Z1470⟩,⟨Z2388,(R Z6610 u104 104),Z2388,Z2388⟩,⟨(R Z3075 u64 64),(R (R Z7593 u34 34) u98 98),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z799 u8 8),Z4408,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1628 u64 64),Z5382,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2582,Z6874,Z2582,Z2582⟩,⟨(R u128 Z3293 128),(R (R Z7739 u34 34) u98 98),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3524,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1067 u5 5) u22 22) u53 53),(R Z4909 u78 78),(R (R (R Z1067 u5 5) u22 22) u53 53),(R (R (R Z1067 u5 5) u22 22) u53 53)⟩,⟨Z2130,Z5789,Z2130,Z2130⟩,⟨(R u101 Z2740 101),(R Z7269 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z511 u66 66) u78 78),Z3763,(R (R Z511 u66 66) u78 78),(R (R Z511 u66 66) u78 78)⟩,⟨Z1356,(R Z5086 u78 78),Z1356,Z1356⟩,⟨Z2255,Z6392,Z2255,Z2255⟩,⟨(R u57 Z2927 57),(R Z7462 u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z677,(R Z4140 u78 78),Z677,Z677⟩,⟨Z1506,(R Z5188 u78 78),Z1506,Z1506⟩,⟨Z2430,Z6768,Z2430,Z2430⟩,⟨(R u121 Z3137 121),(R (R (R Z7633 u34 34) u88 88) u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u1 Z840 1),Z4476,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5409,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2621,(R Z7099 u104 104),Z2621,Z2621⟩,⟨(R u128 Z3309 128),(R (R Z7759 u34 34) u98 98),(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩⟩,⟨⟨⟨Z176,Z3577,Z176,Z176⟩,⟨(R u86 (R u70 Z1140 70) 86),Z4996,(R u86 (R u70 Z1140 70) 86),(R u86 (R u70 Z1140 70) 86)⟩,⟨(R Z2168 u98 98),(R Z5998 u104 104),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2806,(R Z7334 u88 88),Z2806,Z2806⟩⟩,⟨⟨Z567,Z3825,Z567,Z567⟩,⟨(R u91 Z1387 91),(R Z5121 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2271,(R Z6484 u88 88),Z2271,Z2271⟩,⟨(R u57 Z2947 57),(R (R Z7504 u88 88) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z737,Z4216,Z737,Z737⟩,⟨(R u86 Z1535 86),Z5261,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2461 u64 64),(R (R Z6808 u34 34) u98 98),(R Z2461 u64 64),(R Z2461 u64 64)⟩,⟨(R Z3184 u64 64),(R Z7657 u88 88),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z918,Z4556,Z918,Z918⟩,⟨Z1827,Z5568,Z1827,Z1827⟩,⟨Z2650,(R (R Z7134 u34 34) u98 98),Z2650,Z2650⟩,⟨Z3341,(R Z7798 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z381 70) 72),Z3644,(R u72 (R u70 Z381 70) 72),(R u72 (R u70 Z381 70) 72)⟩,⟨Z1194,Z5038,Z1194,Z1194⟩,⟨Z2219,Z6190,Z2219,Z2219⟩,⟨Z2849,Z7366,Z2849,Z2849⟩⟩,⟨⟨Z602,Z3873,Z602,Z602⟩,⟨(R u27 Z1403 27),(R Z5146 u78 78),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2341,(R (R Z6546 u34 34) u98 98),Z2341,Z2341⟩,⟨(R u121 Z2979 121),Z7534,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z772,Z4288,Z772,Z772⟩,⟨(R u91 Z1580 91),Z5342,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2529 121),(R (R Z6842 u34 34) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3211,(R (R Z7692 u34 34) u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u91 Z979 91),Z4620,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1869 u104 104),Z5666,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2666,(R (R Z7192 u34 34) u98 98),Z2666,Z2666⟩,⟨Z3417,Z7843,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3489,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1031,Z4700,Z1031,Z1031⟩,⟨(R (R Z2036 u8 8) u39 39),Z5773,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨Z2692,(R (R Z7250 u34 34) u98 98),Z2692,Z2692⟩⟩,⟨⟨Z481,Z3722,Z481,Z481⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5074 u78 78),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2239,Z6284,Z2239,Z2239⟩,⟨(R Z2884 u64 64),Z7437,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4088,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨Z1483,(R Z5172 u78 78),Z1483,Z1483⟩,⟨(R (R Z2403 u39 39) u45 45),Z6634,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨(R u128 Z3090 128),Z7598,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u72 Z808 72),Z4424,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R Z1632 u64 64),Z5388,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R Z2591 u98 98),Z7049,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨(R u128 Z3297 128),(R (R (R Z7744 u34 34) u98 98) u104 104),(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3546,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1073 86),(R Z4917 u78 78),(R u86 Z1073 86),(R u86 Z1073 86)⟩,⟨(R Z2141 u34 34),Z5829,(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨Z2748,Z7287,Z2748,Z2748⟩⟩,⟨⟨(R u27 Z531 27),Z3784,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1365 27),(R Z5105 u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2259,(R Z6419 u104 104),Z2259,Z2259⟩,⟨(R u121 Z2932 121),Z7469,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z684,(R Z4156 u78 78),Z684,Z684⟩,⟨Z1513,(R Z5192 u78 78),Z1513,Z1513⟩,⟨Z2434,Z6779,Z2434,Z2434⟩,⟨(R u121 Z3144 121),(R (R (R (R Z7644 u34 34) u88 88) u98 98) u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u65 Z868 65),Z4504,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1808,Z5511,Z1808,Z1808⟩,⟨Z2630,(R Z7114 u88 88),Z2630,Z2630⟩,⟨(R u128 Z3313 128),(R (R Z7764 u34 34) u98 98),(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩⟩,⟨⟨⟨Z187,Z3593,Z187,Z187⟩,⟨Z1151,Z5008,Z1151,Z1151⟩,⟨Z2181,Z6114,Z2181,Z2181⟩,⟨Z2824,(R (R Z7343 u34 34) u98 98),Z2824,Z2824⟩⟩,⟨⟨Z578,Z3833,Z578,Z578⟩,⟨(R u91 Z1391 91),(R Z5127 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2275,Z6518,Z2275,Z2275⟩,⟨(R u57 Z2951 57),(R Z7510 u88 88),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z754,Z4236,Z754,Z754⟩,⟨(R u86 Z1544 86),Z5273,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u128 Z2467 128),(R (R (R Z6819 u34 34) u88 88) u98 98),(R u128 Z2467 128),(R u128 Z2467 128)⟩,⟨Z3192,(R (R Z7664 u88 88) u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u86 Z927 86),Z4572,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1837,Z5592,Z1837,Z1837⟩,⟨Z2654,Z7141,Z2654,Z2654⟩,⟨Z3355,(R Z7806 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z406,Z3651,Z406,Z406⟩,⟨(R Z1198 u88 88),Z5051,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2223,(R Z6204 u104 104),Z2223,Z2223⟩,⟨Z2855,(R Z7372 u104 104),Z2855,Z2855⟩⟩,⟨⟨Z606,Z3879,Z606,Z606⟩,⟨(R u91 Z1423 91),(R Z5151 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u38 Z2346 38),(R (R Z6553 u34 34) u98 98),(R u38 Z2346 38),(R u38 Z2346 38)⟩,⟨Z2998,(R Z7544 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z776,Z4304,Z776,Z776⟩,⟨(R u91 Z1590 91),Z5359,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2552,(R (R Z6846 u34 34) u98 98),Z2552,Z2552⟩,⟨(R Z3234 u64 64),Z7699,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z990,Z4636,Z990,Z990⟩,⟨(R u101 Z1896 101),Z5694,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2676,(R Z7207 u104 104),Z2676,Z2676⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3445,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1008,Z4656,Z1008,Z1008⟩,⟨(R u38 (R u37 Z1907 37) 38),Z5716,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨Z2681,(R Z7219 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z443 65),Z3690,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1219,(R Z5061 u78 78),Z1219,Z1219⟩,⟨Z2228,Z6234,Z2228,Z2228⟩,⟨Z2860,Z7384,Z2860,Z2860⟩⟩,⟨⟨Z611,Z3884,Z611,Z611⟩,⟨(R u91 Z1428 91),(R Z5156 u78 78),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2367,(R (R Z6558 u34 34) u98 98),Z2367,Z2367⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7578 u34 34) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z784,Z4380,Z784,Z784⟩,⟨(R u91 Z1598 91),Z5375,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2564 u34 34),(R Z6857 u104 104),(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨(R u128 Z3245 128),Z7728,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3510,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1039,Z4720,Z1039,Z1039⟩,⟨(R u121 Z2100 121),Z5779,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2698,(R (R Z7255 u34 34) u98 98),Z2698,Z2698⟩⟩,⟨⟨Z489,Z3752,Z489,Z489⟩,⟨Z1330,(R Z5079 u78 78),Z1330,Z1330⟩,⟨Z2245,(R Z6320 u104 104),Z2245,Z2245⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7447 u34 34) u98 98),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z666 u69 69) u78 78),Z4108,(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,⟨Z1496,(R Z5179 u78 78),Z1496,Z1496⟩,⟨Z2415,Z6734,Z2415,Z2415⟩,⟨Z3102,(R Z7607 u104 104),Z3102,Z3102⟩⟩,⟨⟨(R u72 Z820 72),Z4448,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5399,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2597,(R Z7074 u104 104),Z2597,Z2597⟩,⟨(R u128 Z3302 128),(R (R Z7750 u34 34) u98 98),(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3564,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u86 (R u70 Z1127 70) 86),Z4933,(R u86 (R u70 Z1127 70) 86),(R u86 (R u70 Z1127 70) 86)⟩,⟨Z2155,Z5858,Z2155,Z2155⟩,⟨(R u86 Z2783 86),(R (R Z7310 u34 34) u98 98),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u91 Z550 91),Z3813,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1379 91),(R Z5112 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2264,(R (R (R Z6456 u34 34) u88 88) u98 98),Z2264,Z2264⟩,⟨(R u121 Z2939 121),Z7480,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z726,(R Z4176 u78 78),Z726,Z726⟩,⟨(R Z1525 u22 22),Z5240,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2440,(R (R Z6796 u34 34) u98 98),Z2440,Z2440⟩,⟨Z3168,(R (R (R Z7649 u34 34) u88 88) u98 98),Z3168,Z3168⟩⟩,⟨⟨Z898,Z4528,Z898,Z898⟩,⟨Z1815,Z5542,Z1815,Z1815⟩,⟨Z2641,Z7124,Z2641,Z2641⟩,⟨Z3319,Z7777,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3614,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1164,Z5018,Z1164,Z1164⟩,⟨Z2198,(R (R Z6132 u34 34) u98 98),Z2198,Z2198⟩,⟨Z2836,(R (R Z7355 u34 34) u98 98),Z2836,Z2836⟩⟩,⟨⟨Z589,Z3860,Z589,Z589⟩,⟨(R u27 Z1396 27),(R Z5132 u78 78),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2313 101),(R (R (R Z6538 u34 34) u98 98) u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2956 57),(R (R Z7524 u34 34) u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z763,Z4260,Z763,Z763⟩,⟨(R u27 Z1559 27),Z5299,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u128 Z2480 128),(R Z6826 u88 88),(R u128 Z2480 128),(R u128 Z2480 128)⟩,⟨(R u128 Z3198 128),(R Z7679 u88 88),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u27 Z954 27),Z4592,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1853,Z5616,Z1853,Z1853⟩,⟨Z2659,(R Z7149 u104 104),Z2659,Z2659⟩,⟨Z3385,(R Z7815 u104 104),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3469,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1013,Z4672,Z1013,Z1013⟩,⟨(R u101 Z1996 101),Z5760,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2685,(R Z7231 u88 88),Z2685,Z2685⟩⟩,⟨⟨Z462,Z3696,Z462,Z462⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z5065 u78 78),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2232,Z6258,Z2232,Z2232⟩,⟨Z2866,(R (R Z7401 u34 34) u98 98),Z2866,Z2866⟩⟩,⟨⟨Z615,Z4056,Z615,Z615⟩,⟨Z1447,(R Z5161 u78 78),Z1447,Z1447⟩,⟨(R (R Z2380 u78 78) u102 102),(R (R Z6562 u34 34) u98 98),(R (R Z2380 u78 78) u102 102),(R (R Z2380 u78 78) u102 102)⟩,⟨Z3052,(R (R Z7590 u34 34) u98 98),Z3052,Z3052⟩⟩,⟨⟨Z793,Z4396,Z793,Z793⟩,⟨Z1617,Z5379,Z1617,Z1617⟩,⟨Z2571,(R Z6861 u104 104),Z2571,Z2571⟩,⟨Z3263,(R (R Z7736 u34 34) u98 98),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3519,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1063 u5 5) u22 22),(R Z4904 u78 78),(R (R Z1063 u5 5) u22 22),(R (R Z1063 u5 5) u22 22)⟩,⟨Z2112,Z5785,Z2112,Z2112⟩,⟨(R u101 Z2734 101),(R Z7266 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z507 u66 66) u78 78),Z3756,(R (R Z507 u66 66) u78 78),(R (R Z507 u66 66) u78 78)⟩,⟨Z1353,(R Z5083 u78 78),Z1353,Z1353⟩,⟨Z2252,(R (R Z6362 u34 34) u98 98),Z2252,Z2252⟩,⟨(R u57 Z2923 57),(R (R Z7451 u34 34) u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z672,(R Z4124 u78 78),Z672,Z672⟩,⟨Z1501,(R Z5183 u78 78),Z1501,Z1501⟩,⟨Z2421,(R (R Z6754 u34 34) u98 98),Z2421,Z2421⟩,⟨(R u57 Z3118 57),Z7615,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z826 u78 78),Z4464,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1773,Z5404,Z1773,Z1773⟩,⟨Z2606,(R Z7087 u104 104),Z2606,Z2606⟩,⟨(R u128 Z3306 128),(R (R Z7755 u34 34) u98 98),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3572,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u86 (R u70 Z1131 70) 86),Z4975,(R u86 (R u70 Z1131 70) 86),(R u86 (R u70 Z1131 70) 86)⟩,⟨(R Z2164 u98 98),(R Z5981 u88 88),(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨(R u86 Z2794 86),(R Z7324 u104 104),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u91 Z558 91),Z3822,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1383 91),(R Z5117 u78 78),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2268,(R Z6474 u88 88),Z2268,Z2268⟩,⟨(R u121 Z2943 121),(R Z7493 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z732,Z4192,Z732,Z732⟩,⟨Z1530,Z5254,Z1530,Z1530⟩,⟨Z2448,Z6802,Z2448,Z2448⟩,⟨(R Z3180 u64 64),(R Z7654 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z908 u22 22),Z4544,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1824,Z5547,Z1824,Z1824⟩,⟨Z2647,(R (R Z7131 u34 34) u98 98),Z2647,Z2647⟩,⟨Z3331,Z7787,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u72 Z335 72),Z3619,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1189,Z5026,Z1189,Z1189⟩,⟨Z2207,Z6154,Z2207,Z2207⟩,⟨Z2841,(R (R Z7359 u34 34) u98 98),Z2841,Z2841⟩⟩,⟨⟨Z595,Z3864,Z595,Z595⟩,⟨(R u27 Z1400 27),(R Z5137 u78 78),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2322 101),(R (R Z6543 u34 34) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2976 121),(R (R Z7528 u34 34) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z768,Z4276,Z768,Z768⟩,⟨(R u27 Z1570 27),Z5336,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2519 121),(R (R Z6839 u34 34) u98 98),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3203,(R (R (R Z7689 u34 34) u98 98) u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u91 Z971 91),Z4608,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1866 u98 98) u104 104),Z5648,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2663,(R (R Z7178 u34 34) u98 98),Z2663,Z2663⟩,⟨Z3412,Z7830,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3473,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1025,Z4688,Z1025,Z1025⟩,⟨(R u101 Z2000 101),Z5767,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2689,Z7244,Z2689,Z2689⟩⟩,⟨⟨Z475,Z3716,Z475,Z475⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5070 u78 78),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2236,Z6274,Z2236,Z2236⟩,⟨Z2875,(R (R (R Z7424 u34 34) u88 88) u98 98),Z2875,Z2875⟩⟩,⟨⟨(R Z639 u5 5),Z4076,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1473,(R Z5166 u78 78),Z1473,Z1473⟩,⟨Z2389,(R Z6614 u104 104),Z2389,Z2389⟩,⟨Z3076,(R (R Z7594 u34 34) u98 98),Z3076,Z3076⟩⟩,⟨⟨(R Z801 u8 8),Z4412,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1629 u64 64),Z5383,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R Z2588 u98 98),Z6878,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨(R u128 Z3294 128),(R (R (R Z7741 u34 34) u98 98) u104 104),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3525,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1068 u5 5) u53 53),(R Z4912 u78 78),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R Z2138 u34 34),Z5793,(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨(R u101 Z2742 101),(R Z7270 u104 104),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z512,Z3776,Z512,Z512⟩,⟨Z1357,(R Z5087 u78 78),Z1357,Z1357⟩,⟨Z2256,Z6406,Z2256,Z2256⟩,⟨(R u57 Z2929 57),(R Z7463 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z678,(R Z4144 u78 78),Z678,Z678⟩,⟨Z1507,(R Z5189 u78 78),Z1507,Z1507⟩,⟨Z2431,(R (R Z6769 u34 34) u98 98),Z2431,Z2431⟩,⟨(R u121 Z3138 121),(R Z7639 u88 88),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4488,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R Z1791 u33 33) u39 39),Z5412,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2623,(R (R (R Z7108 u34 34) u88 88) u98 98),Z2623,Z2623⟩,⟨(R u128 Z3310 128),(R (R Z7760 u34 34) u98 98),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3579,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u86 (R u70 Z1141 70) 86),Z4998,(R u86 (R u70 Z1141 70) 86),(R u86 (R u70 Z1141 70) 86)⟩,⟨(R Z2169 u98 98),(R Z6000 u104 104),(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨Z2811,(R (R Z7335 u88 88) u104 104),Z2811,Z2811⟩⟩,⟨⟨Z570,Z3829,Z570,Z570⟩,⟨(R u91 Z1388 91),(R Z5122 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2272,(R (R Z6494 u34 34) u98 98),Z2272,Z2272⟩,⟨(R u57 Z2948 57),(R Z7506 u88 88),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z739,Z4220,Z739,Z739⟩,⟨(R u86 Z1537 86),Z5269,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨Z2462,(R Z6810 u104 104),Z2462,Z2462⟩,⟨(R u128 Z3186 128),(R (R Z7660 u88 88) u104 104),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R u86 Z920 86),Z4560,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1828,Z5574,Z1828,Z1828⟩,⟨Z2651,(R (R Z7135 u34 34) u98 98),Z2651,Z2651⟩,⟨Z3351,(R Z7799 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u72 Z384 72),Z3645,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R Z1195 u88 88),Z5039,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2220,(R (R Z6194 u34 34) u98 98),Z2220,Z2220⟩,⟨Z2850,Z7367,Z2850,Z2850⟩⟩,⟨⟨Z603,Z3874,Z603,Z603⟩,⟨(R u27 Z1404 27),(R Z5148 u78 78),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2342,(R (R Z6548 u34 34) u98 98),Z2342,Z2342⟩,⟨(R u121 Z2980 121),(R Z7539 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z773,Z4292,Z773,Z773⟩,⟨(R u91 Z1584 91),Z5348,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2532 121),(R (R Z6843 u34 34) u98 98),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3225,(R (R Z7693 u34 34) u98 98),Z3225,Z3225⟩⟩,⟨⟨(R u91 Z980 91),Z4624,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1870 u98 98) u104 104),Z5668,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2667,(R Z7194 u104 104),Z2667,Z2667⟩,⟨Z3418,Z7849,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3491,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1035,Z4704,Z1035,Z1035⟩,⟨Z2064,Z5774,Z2064,Z2064⟩,⟨Z2693,(R (R Z7251 u34 34) u98 98),Z2693,Z2693⟩⟩,⟨⟨Z482,Z3727,Z482,Z482⟩,⟨Z1307,(R Z5075 u78 78),Z1307,Z1307⟩,⟨Z2240,Z6298,Z2240,Z2240⟩,⟨Z2886,Z7440,Z2886,Z2886⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4092,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨Z1487,(R Z5174 u78 78),Z1487,Z1487⟩,⟨(R (R Z2404 u39 39) u45 45),Z6638,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3093,Z7599,Z3093,Z3093⟩⟩,⟨⟨Z809,Z4428,Z809,Z809⟩,⟨(R u128 Z1642 128),Z5390,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R Z2592 u98 98),(R (R Z7058 u34 34) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨(R u128 Z3298 128),(R (R (R Z7745 u34 34) u98 98) u104 104),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨Z139,Z3547,Z139,Z139⟩,⟨(R u86 Z1075 86),(R Z4919 u78 78),(R u86 Z1075 86),(R u86 Z1075 86)⟩,⟨(R Z2142 u34 34),Z5839,(R Z2142 u34 34),(R Z2142 u34 34)⟩,⟨Z2753,(R (R Z7297 u34 34) u98 98),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z541 91),Z3786,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1371 27),(R Z5106 u78 78),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2260,(R Z6420 u104 104),Z2260,Z2260⟩,⟨(R u121 Z2933 121),Z7474,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z687,(R Z4160 u78 78),Z687,Z687⟩,⟨Z1516,Z5196,Z1516,Z1516⟩,⟨Z2435,(R (R Z6783 u34 34) u98 98),Z2435,Z2435⟩,⟨(R u121 Z3149 121),(R (R (R Z7645 u34 34) u88 88) u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4508,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1811,Z5517,Z1811,Z1811⟩,⟨Z2632,(R Z7115 u88 88),Z2632,Z2632⟩,⟨(R u128 Z3314 128),(R (R Z7766 u34 34) u98 98),(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3599,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1152,Z5010,Z1152,Z1152⟩,⟨Z2188,(R Z6122 u88 88),Z2188,Z2188⟩,⟨(R (R Z2827 u39 39) u53 53),Z7346,(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z580,Z3835,Z580,Z580⟩,⟨(R u91 Z1392 91),(R Z5128 u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2304 101),Z6522,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2952 57),(R (R Z7512 u34 34) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z755,Z4240,Z755,Z755⟩,⟨(R Z1549 u78 78),Z5274,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R u128 Z2471 128),(R (R Z6821 u88 88) u104 104),(R u128 Z2471 128),(R u128 Z2471 128)⟩,⟨Z3194,(R (R Z7665 u88 88) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R Z933 u66 66),Z4576,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1838,Z5594,Z1838,Z1838⟩,⟨Z2655,Z7142,Z2655,Z2655⟩,⟨Z3357,(R Z7808 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z411 1),Z3656,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1199 u88 88),Z5052,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2224,Z6206,Z2224,Z2224⟩,⟨Z2856,(R Z7373 u104 104),Z2856,Z2856⟩⟩,⟨⟨Z607,Z3880,Z607,Z607⟩,⟨(R u91 Z1424 91),(R Z5152 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2348,(R (R Z6554 u34 34) u98 98),Z2348,Z2348⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7557,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z777,Z4308,Z777,Z777⟩,⟨(R u91 Z1591 91),Z5363,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2554,(R Z6848 u104 104),Z2554,Z2554⟩,⟨(R Z3236 u64 64),Z7701,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1000,Z4640,Z1000,Z1000⟩,⟨(R u101 Z1898 101),Z5709,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2677,Z7210,Z2677,Z2677⟩,Z3437⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36539 ok36539)
