import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def s24227 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 1144021518205829148) (lf 1138823) (lf 1138823)) (node (lf 9002857884217955877012) (lf 9297969746852769595420) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1117015867253129368) (lf 90165322481672) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 114852675792889672658419772)) (node (node (lf 14429642899) (lf 1080971124496269356) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311925) (lf 1008916279237279788) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345490653) (lf 891797393312530444) (lf 141302345490653) (lf 141302345490653)) (lf 116061638510497148122693696)) (node (node (lf 14966579351) (lf 1008913531800387648) (lf 14966579351) (lf 14966579351)) (node (lf 1728707) (lf 1135039060915486832) (lf 1728707) (lf 1728707)) (node (lf 16846282987) (lf 1062970465587003406) (lf 16846282987) (lf 16846282987)) (lf 3408183)) (node (node (lf 7181131823) (lf 1135030264486920288) (lf 7181131823) (lf 7181131823)) (node (lf 14295916691) (lf 738671710735466516) (lf 14295916691) (lf 14295916691)) (node (lf 2056419) (lf 1062957271447371844) (lf 2056419) (lf 2056419)) (lf 3375481))) (node (node (node (lf 303117) (lf 1116999920575774750) (lf 303117) (lf 303117)) (node (lf 9076653869361316282518) (lf 8855392004271011168284) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14698569883) (lf 1062957271447273480) (lf 14698569883) (lf 14698569883)) (lf 139104664527037)) (node (node (lf 50029859676187) (lf 1116999921649516590) (lf 50029859676187) (lf 50029859676187)) (node (lf 139101174472877) (lf 9297996781644673400884) (lf 139101174472877) (lf 139101174472877)) (node (lf 59930162520101) (lf 891816085010481164) (lf 59930162520101) (lf 59930162520101)) (lf 141303956250849)) (node (node (lf 1843357) (lf 117661167542358) (lf 1843357) (lf 1843357)) (node (lf 8486430125394151096454) (lf 9372081028500401651824) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9298240007368016167116) (lf 8117414150532183326740) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3227975)) (node (node (lf 130304812884133) (lf 1135033559263707238) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832804037) (lf 1112510067527876678) (lf 14832804037) (lf 14832804037)) (lf 16980582645) (lf 3309953))) (node (node (node (lf 10403094675) (lf 963862688562855976) (lf 10403094675) (lf 10403094675)) (node (lf 12953526441) (lf 7895981169550786134046) (lf 12953526441) (lf 12953526441)) (node (lf 9298167940976811344076) (lf 1153042459476590600) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304358887615)) (node (node (lf 1286173) (lf 1080962875944468532) (lf 1286173) (lf 1286173)) (node (lf 8523358271) (lf 9298023806540972556346) (lf 8523358271) (lf 8523358271)) (node (lf 1099008066820014244) (lf 1062958370958917644) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3227913)) (node (node (lf 125906229436579) (lf 1008922874092453972) (lf 125906229436579) (lf 125906229436579)) (node (lf 1925315) (lf 129754385448968) (lf 1925315) (lf 1925315)) (node (lf 140203773452463) (lf 8117414153830718210074) (lf 140203773452463) (lf 140203773452463)) (lf 3490133)) (node (node (lf 1974447) (lf 8855139800492854706200) (lf 1974447) (lf 1974447)) (node (lf 14430134471) (lf 84664140283912) (lf 14430134471) (lf 14430134471)) (lf 2089207) (lf 1008913529116033048))) (node (node (node (lf 117110136316053) (lf 810742500255236140) (lf 117110136316053) (lf 117110136316053)) (node (lf 9224227824150620029082) (lf 1035937876733116456) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424664121374) (lf 129749619949580) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023808609)) (node (node (lf 103914386186389) (lf 1008913531397734458) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581121) (lf 9371954901322555981888) (lf 1581121) (lf 1581121)) (node (lf 7584145449) (lf 1153051255569743884) (lf 7584145449) (lf 7584145449)) (lf 3195163)) (node (node (lf 11745419427) (lf 1080981567642140758) (lf 11745419427) (lf 11745419427)) (node (lf 6375989263) (lf 12013142028) (lf 6375989263) (lf 6375989263)) (node (lf 70926084186193) (lf 8707745998485074772004) (lf 70926084186193) (lf 70926084186193)) (lf 3514795)) (node (node (lf 1466515) (lf 9150341751067296202780) (lf 1466515) (lf 1466515)) (node (lf 14430052505) (lf 999880487445102600) (lf 14430052505) (lf 14430052505)) (lf 17114833147) (lf 878304192388087836)))) (node (node (node (node (lf 1204363) (lf 878300893987373086) (lf 1204363) (lf 1204363)) (node (lf 516119) (lf 8855274910680699322396) (lf 516119) (lf 516119)) (node (lf 6241869907) (lf 1071946878649925640) (lf 6241869907) (lf 6241869907)) (lf 141304224768237)) (node (node (lf 7895918115861830975622) (lf 1135014320024813612) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538661785629) (lf 8265105209906579554348) (lf 33538661785629) (lf 33538661785629)) (node (lf 17248821471) (lf 1062934181702746124) (lf 17248821471) (lf 17248821471)) (lf 141304359002337)) (node (node (lf 1302685) (lf 1035935129564659776) (lf 1302685) (lf 1302685)) (node (lf 954875284611965122) (lf 9372026969911710318676) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 13429788193594314408036) (lf 6936669407425293664276) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359035)) (node (node (lf 1417261) (lf 1080989264223535204) (lf 1417261) (lf 1417261)) (node (lf 8043744303020015894674) (lf 990873288056397844) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859763) (lf 8781641078763290329156) (lf 1859763) (lf 1859763)) (lf 3539321))) (node (node (node (lf 565285) (lf 774711504212951080) (lf 565285) (lf 565285)) (node (lf 3825639449) (lf 8855446047466539712540) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057749) (lf 990900775847247880) (lf 68725987057749) (lf 68725987057749)) (lf 9445872513900345131196)) (node (node (lf 10404369013426501156891) (lf 878304193998700596) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 139100905971869) (lf 1008916279774150708) (lf 139100905971869) (lf 139100905971869)) (node (lf 130307497681093) (lf 1062952873400696844) (lf 130307497681093) (lf 130307497681093)) (lf 9482770506747171700928)) (node (node (lf 15101075609) (lf 125357748936804) (lf 15101075609) (lf 15101075609)) (node (lf 745551) (lf 12012601352) (lf 745551) (lf 745551)) (node (lf 9298226494919463764140) (lf 9445615752638705991700) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3244363)) (node (node (lf 4228243471) (lf 1117024662070427760) (lf 4228243471) (lf 4228243471)) (node (lf 14295802005) (lf 84664140267528) (lf 14295802005) (lf 14295802005)) (lf 16980549861) (lf 756688309610414104))) (node (node (node (lf 14161240211) (lf 1026913083346157608) (lf 14161240211) (lf 14161240211)) (node (lf 16711622809) (lf 900818892124225566) (lf 16711622809) (lf 16711622809)) (node (lf 9298154428528259072156) (lf 1071986461069115400) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 140203773386943)) (node (node (lf 33537051025421) (lf 1135006071473012788) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341871) (lf 8855446063959214129210) (lf 8523341871) (lf 8523341871)) (node (lf 6912794663) (lf 122052099571724) (lf 6912794663) (lf 6912794663)) (lf 3293453)) (node (node (lf 125906229502117) (lf 1080980468130512980) (lf 125906229502117) (lf 125906229502117)) (node (lf 8634058124478226382986) (lf 98416222961676) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8855513644349823500462) (lf 999883785980477466) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3424599)) (node (node (lf 16174817453) (lf 9298023787849274884120) (lf 16174817453) (lf 16174817453)) (node (lf 14430036119) (lf 108856348885000) (lf 14430036119) (lf 14430036119)) (lf 8658034745) (lf 1080971123154092056))) (node (node (node (lf 954862087250813074) (lf 864785695783780396) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35738222026805) (lf 7084360466799689891884) (lf 35738222026805) (lf 35738222026805)) (node (lf 8265145767599913156766) (lf 738671705165299724) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70927023611969)) (node (node (lf 14832345237) (lf 1116999922454822970) (lf 14832345237) (lf 14832345237)) (node (lf 1441222253865320508) (lf 9298276011418640646208) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 8120999977) (lf 1071946878649925646) (lf 8120999977) (lf 8120999977)) (lf 3440927)) (node (node (lf 15503515783) (lf 1135024763170685014) (lf 15503515783) (lf 15503515783)) (node (lf 16040845519) (lf 122052099334156) (lf 16040845519) (lf 16040845519)) (node (lf 17248952559) (lf 999889283538616356) (lf 17248952559) (lf 17248952559)) (lf 3195245)) (node (node (lf 93091568025198314593337380) (lf 900814493943431196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101239449) (lf 846761396367736840) (lf 15101239449) (lf 15101239449)) (lf 17114816731) (lf 109964250284060)))) (node (node (node (node (lf 1597587) (lf 109964250300446) (lf 1597587) (lf 1597587)) (node (lf 1515687) (lf 7896071240443822080028) (lf 1515687) (lf 1515687)) (node (lf 8255135771) (lf 990895278289027080) (lf 8255135771) (lf 8255135771)) (lf 139105067180221)) (node (node (lf 1261038683667218440) (lf 109964250431534) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 106115557187765) (lf 9150593961442522431532) (lf 106115557187765) (lf 106115557187765)) (node (lf 2105569) (lf 891802890870751244) (lf 2105569) (lf 2105569)) (lf 141304358969537)) (node (node (lf 12953313433) (lf 1116999922857476160) (lf 12953313433) (lf 12953313433)) (node (lf 1630279) (lf 8855464099248444571744) (lf 1630279) (lf 1630279)) (node (lf 139104127639781) (lf 8191048004439824875540) (lf 139104127639781) (lf 139104127639781)) (lf 3375425)) (node (node (lf 4094009357) (lf 1135032459752079460) (lf 4094009357) (lf 4094009357)) (node (lf 12544308438262509879316) (lf 990890334647713818) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121131109) (lf 9445732872617296904260) (lf 8121131109) (lf 8121131109)) (lf 3416479))) (node (node (node (lf 145138219417609) (lf 878300894658461736) (lf 145138219417609) (lf 145138219417609)) (node (lf 8120705081) (lf 9150611967044938924060) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441861204) (lf 1153030364848504840) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9445872510601273245884)) (node (node (lf 102814874558611) (lf 109964250480692) (lf 102814874558611) (lf 102814874558611)) (node (lf 9298023808194401697948) (lf 8855392017465150701620) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 134706081079461) (lf 990899676335603724) (lf 134706081079461) (lf 134706081079461)) (lf 9482761497348356702400)) (node (node (lf 15235063971) (lf 131954818703472) (lf 15235063971) (lf 15235063971)) (node (lf 1794253) (lf 135800021008392) (lf 1794253) (lf 1794253)) (node (lf 69826438291503) (lf 1153002877057892372) (lf 69826438291503) (lf 69826438291503)) (lf 3178833)) (node (node (lf 130854635823270) (lf 1144046259834699888) (lf 130854635823270) (lf 130854635823270)) (node (lf 134705007206549) (lf 108856348868616) (lf 134705007206549) (lf 134705007206549)) (lf 16443547829) (lf 864774700667502616))) (node (node (node (lf 46731190542357) (lf 1080956278874701864) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341787) (lf 1080973872335814686) (lf 4228341787) (lf 4228341787)) (node (lf 53332690034719) (lf 84664140283916) (lf 53332690034719) (lf 53332690034719)) (lf 9445881518900173848766)) (node (node (lf 51129237020685) (lf 864793392365174842) (lf 51129237020685) (lf 51129237020685)) (node (lf 17114341567) (lf 1080973874617516096) (lf 17114341567) (lf 17114341567)) (node (lf 1108016365720846502) (lf 999920069864292364) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3244303)) (node (node (lf 1026919682631049378) (lf 1135023663659057236) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5436465223) (lf 98417296834572) (lf 5436465223) (lf 5436465223)) (node (lf 1974385) (lf 9445723842328297963546) (lf 1974385) (lf 1974385)) (lf 3195229)) (node (node (lf 1974441) (lf 6346391615862070296604) (lf 1974441) (lf 1974441)) (node (lf 9076798001593970114710) (lf 129749619949576) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249018041) (lf 1135014318682636312))) (node (node (node (lf 2080579607) (lf 954870334929666092) (lf 2080579607) (lf 2080579607)) (node (lf 33539064504365) (lf 7084387488397454164012) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371950412022486253726) (lf 81369229328396) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70926889525345)) (node (node (lf 1302559) (lf 1144021520219095098) (lf 1302559) (lf 1302559)) (node (lf 1581247) (lf 1080987069293920352) (lf 1581247) (lf 1581247)) (node (lf 1925227) (lf 107757508788238) (lf 1925227) (lf 1925227)) (lf 3260715)) (node (node (lf 2751782921) (lf 1026943873429831776) (lf 2751782921) (lf 2751782921)) (node (lf 1513271053890756686) (lf 129749620252684) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 958547) (lf 8781532987974186729532) (lf 958547) (lf 958547)) (lf 3285391)) (node (node (lf 101716973625493) (lf 9297933718055750565916) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950537) (lf 990876586591076360) (lf 16711950537) (lf 16711950537)) (lf 2072701) (lf 1035913685531148316)))) (node (node (node (node (lf 172041) (lf 1008913529518686238) (lf 172041) (lf 172041)) (node (lf 1466519) (lf 9371810766343270563868) (lf 1466519) (lf 1466519)) (node (lf 14832853147) (lf 891820483057057800) (lf 14832853147) (lf 14832853147)) (lf 141304224653533)) (node (node (lf 1253525) (lf 1008913530592428078) (lf 1253525) (lf 1253525)) (node (lf 139100906021037) (lf 8855446057362144362542) (lf 139100906021037) (lf 139100906021037)) (node (lf 15504007331) (lf 1062939679260966924) (lf 15504007331) (lf 15504007331)) (lf 141304224751841)) (node (node (lf 1286297) (lf 1144021520621748288) (lf 1286297) (lf 1286297)) (node (lf 127007083520135) (lf 9372026976508780085344) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104396091597) (lf 738671708118220820) (lf 139104396091597) (lf 139104396091597)) (lf 3522881)) (node (node (lf 11068532865973856010252) (lf 1080990363735162982) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14295916693) (lf 891820490371940420) (lf 14295916693) (lf 14295916693)) (node (lf 8389566549) (lf 8781641079862801956934) (lf 8389566549) (lf 8389566549)) (lf 3408255))) (node (node (node (lf 148439304486927) (lf 109962438205480) (lf 148439304486927) (lf 148439304486927)) (node (lf 12953526453) (lf 9298239962830412316700) (lf 12953526453) (lf 12953526453)) (node (lf 139103322218709) (lf 130849266335752) (lf 139103322218709) (lf 139103322218709)) (lf 115457138711704186634616894)) (node (node (lf 8043492070650799079562) (lf 1008913530995081268) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564735) (lf 9371954894725486215220) (lf 1564735) (lf 1564735)) (node (lf 1099008066820260004) (lf 1153029265336860684) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3449251)) (node (node (lf 55528894308389) (lf 138551888470140) (lf 55528894308389) (lf 55528894308389)) (node (lf 1794255) (lf 135802839924744) (lf 1794255) (lf 1794255)) (node (lf 140203907735783) (lf 9445723839029763080212) (lf 140203907735783) (lf 140203907735783)) (lf 3293521)) (node (node (lf 12953444521) (lf 1144050657881211000) (lf 12953444521) (lf 12953444521)) (node (lf 52232641372183) (lf 129749619933192) (lf 52232641372183) (lf 52232641372183)) (lf 1040503) (lf 954846693215076376))) (node (node (node (lf 99516339626131) (lf 1134999474403246120) (lf 99516339626131) (lf 99516339626131)) (node (lf 138001394393243) (lf 900818892795314216) (lf 138001394393243) (lf 138001394393243)) (node (lf 52232909938719) (lf 108856348885004) (lf 52232909938719) (lf 52232909938719)) (lf 70927023841393)) (node (node (lf 10478164998020038606860) (lf 954865384912748602) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819226783) (lf 8412724209487914467392) (lf 12819226783) (lf 12819226783)) (node (lf 7584145509) (lf 1062971565098647564) (lf 7584145509) (lf 7584145509)) (lf 3408153)) (node (node (lf 6912548903) (lf 1008923973604081750) (lf 6912548903) (lf 6912548903)) (node (lf 6375989319) (lf 107764152565772) (lf 6375989319) (lf 6375989319)) (node (lf 7584211025) (lf 7305793448880598712356) (lf 7584211025) (lf 7584211025)) (lf 3318163)) (node (node (lf 483379) (lf 900812294920142876) (lf 483379) (lf 483379)) (node (lf 14430150809) (lf 882786895388639240) (lf 14430150809) (lf 14430150809)) (lf 8389615723) (lf 774704907143184412))) (node (node (node (lf 10671562903) (lf 1026927928967725100) (lf 10671562903) (lf 10671562903)) (node (lf 68723570860077) (lf 9297996777246626889772) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010329681) (lf 1153002877057400844) (lf 70925010329681) (lf 70925010329681)) (lf 70926621089857)) (node (node (lf 10551960982613777399830) (lf 954870336271843392) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581241) (lf 1117018065336205412) (lf 1581241) (lf 1581241)) (node (lf 16040960235) (lf 999907975236206606) (lf 16040960235) (lf 16040960235)) (lf 3391797)) (node (node (lf 12416524453) (lf 1080987068958376032) (lf 12416524453) (lf 12416524453)) (node (lf 6107603027) (lf 130853897093132) (lf 6107603027) (lf 6107603027)) (node (lf 2007267) (lf 8781541999571487998020) (lf 2007267) (lf 2007267)) (lf 3391859)) (node (node (lf 134702322458773) (lf 900818891990007836) (lf 134702322458773) (lf 134702322458773)) (node (lf 1117015867253227720) (lf 1153006175592333320) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 70926889492573) (lf 1116999920441557020))))) (node (node (node (node (node (lf 1204359) (lf 756691608145297438) (lf 1204359) (lf 1204359)) (node (lf 516153) (lf 7084387479601361141788) (lf 516153) (lf 516153)) (node (lf 1117015867118911640) (lf 990882084149297160) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 114852675792889672658288700)) (node (node (lf 10671546503) (lf 1116987274916986924) (lf 10671546503) (lf 10671546503)) (node (lf 35738221912093) (lf 1080973873275338796) (lf 35738221912093) (lf 35738221912093)) (node (lf 15101321437) (lf 84667764260876) (lf 15101321437) (lf 15101321437)) (lf 116061638510494949099438144)) (node (node (lf 14966841503) (lf 1026926277485690944) (lf 14966841503) (lf 14966841503)) (node (lf 1859779) (lf 8855446078252865290324) (lf 1859779) (lf 1859779)) (node (lf 1941613) (lf 1071978764487606286) (lf 1941613) (lf 1941613)) (lf 3424567)) (node (node (lf 163831125229612) (lf 1144037459983581280) (lf 163831125229612) (lf 163831125229612)) (node (lf 14698602707) (lf 846758101792555028) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 1153029265336959044) (lf 2056403) (lf 2056403)) (lf 3424633))) (node (node (node (lf 565261) (lf 1134993976845107230) (lf 565261) (lf 565261)) (node (lf 1515577) (lf 9298113862040845713436) (lf 1515577) (lf 1515577)) (node (lf 16846119067) (lf 1071964470836232200) (lf 16846119067) (lf 16846119067)) (lf 139104664395965)) (node (node (lf 50031738724379) (lf 1135002772938129454) (lf 50031738724379) (lf 50031738724379)) (node (lf 139101174472861) (lf 8265006135112823734324) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315693637) (lf 103359462211596) (lf 7315693637) (lf 7315693637)) (lf 141303956250817)) (node (node (lf 15101075613) (lf 123158725222496) (lf 15101075613) (lf 15101075613)) (node (lf 8486466157489704943750) (lf 9372081032898448162936) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9298240007368016167084) (lf 7305793440084505690132) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3293511)) (node (node (lf 129754989961380) (lf 1135033563021803622) (lf 129754989961380) (lf 129754989961380)) (node (lf 16443482325) (lf 130853897093200) (lf 16443482325) (lf 16443482325)) (lf 16712114405) (lf 702645114081869848))) (node (node (node (lf 14161191059) (lf 963877533915988008) (lf 14161191059) (lf 14161191059)) (node (lf 12953526425) (lf 8264916051025648255006) (lf 12953526425) (lf 12953526425)) (node (lf 8265136760400524181660) (lf 1062971565098647560) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304358756543)) (node (node (lf 15944730714125) (lf 1080971125033140276) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341791) (lf 1035937877941076026) (lf 4228341791) (lf 4228341791)) (node (lf 1892455) (lf 1071965570347876364) (lf 1892455) (lf 1892455)) (lf 3178765)) (node (node (lf 99517413531813) (lf 1008922877850550356) (lf 99517413531813) (lf 99517413531813)) (node (lf 1925339) (lf 135805524606984) (lf 1925339) (lf 1925339)) (node (lf 140203773255855) (lf 8707709964190497603610) (lf 140203773255855) (lf 140203773255855)) (lf 3539285)) (node (node (lf 12953428137) (lf 9297861658262689251352) (lf 12953428137) (lf 12953428137)) (node (lf 14430134423) (lf 90162369511432) (lf 14430134423) (lf 14430134423)) (lf 2023655) (lf 1026904287253135384))) (node (node (node (lf 117110136348821) (lf 878300894926897196) (lf 117110136348821) (lf 117110136348821)) (node (lf 1126003273486450842) (lf 1080973873006903336) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202833862815) (lf 130849265795084) (lf 140202833862815) (lf 140202833862815)) (lf 70927023808577)) (node (node (lf 121506572230805) (lf 1080966174479351866) (lf 121506572230805) (lf 121506572230805)) (node (lf 1441187619047702584) (lf 9150666030031676768320) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8121016361) (lf 693635708220506126) (lf 8121016361) (lf 8121016361)) (lf 3277083)) (node (node (lf 15503515811) (lf 1080981571400237142) (lf 15503515811) (lf 15503515811)) (node (lf 7449731087) (lf 16576544780) (lf 7449731087) (lf 7449731087)) (node (lf 8657969233) (lf 8781532974780047196196) (lf 8657969233) (lf 8657969233)) (lf 3178857)) (node (node (lf 1482805) (lf 6641602571436743295004) (lf 1482805) (lf 1482805)) (node (lf 16711868569) (lf 1062930883167813640) (lf 16711868569) (lf 16711868569)) (lf 16980599019) (lf 864776899690758172)))) (node (node (node (node (lf 1335435) (lf 864777999202385950) (lf 1335435) (lf 1335435)) (node (lf 93696104730989123072213014) (lf 9297996768450533867548) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6241869851) (lf 1153011673150554120) (lf 6241869851) (lf 6241869851)) (lf 141304224768221)) (node (node (lf 1253401) (lf 1144008872681259052) (lf 1253401) (lf 1253401)) (node (lf 68723570810925) (lf 8855401020266358947884) (lf 68723570810925) (lf 68723570810925)) (node (lf 17248821469) (lf 1153006175592333324) (lf 17248821469) (lf 17248821469)) (lf 141304359002305)) (node (node (lf 12953313437) (lf 1080969473014235200) (lf 12953313437) (lf 12953313437)) (node (lf 1026932878649893058) (lf 9372081013107238862932) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 13429734148749317144620) (lf 7231817312605183361044) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3440955)) (node (node (lf 4094009381) (lf 1080989267981631588) (lf 4094009381) (lf 4094009381)) (node (lf 1744981) (lf 990873289868673044) (lf 1744981) (lf 1744981)) (node (lf 9224480056518695862450) (lf 9445723865418042146884) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3187075))) (node (node (node (lf 13355901063) (lf 878296496611885096) (lf 13355901063) (lf 13355901063)) (node (lf 8120639541) (lf 9150593952646429409308) (lf 8120639541) (lf 8120639541)) (node (lf 53332555767837) (lf 999907975236206600) (lf 53332555767837) (lf 53332555767837)) (lf 9445872513900345000124)) (node (node (lf 1270064576834273307) (lf 864790093830291508) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 139100905906333) (lf 1035937877538422836) (lf 139100905906333) (lf 139100905906333)) (node (lf 130307497681061) (lf 1153024867290284044) (lf 130307497681061) (lf 130307497681061)) (lf 9482770506747171569856)) (node (node (lf 1843393) (lf 126457260105830) (lf 1843393) (lf 1843393)) (node (lf 181426532859982) (lf 81371846574088) (lf 181426532859982) (lf 181426532859982)) (node (lf 9298240007367613317292) (lf 8117459186528457113620) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3260747)) (node (node (lf 7449468943) (lf 1135039056821846128) (lf 7449468943) (lf 7449468943)) (node (lf 16443416725) (lf 90162369495048) (lf 16443416725) (lf 16443416725)) (lf 16980549845) (lf 774702708119928856))) (node (node (node (lf 7748434236364146507923) (lf 1026927928699289640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9150449853405299277976) (lf 8855247890182446678046) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9298167940976408625308) (lf 1153051255569743880) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 9445881521099734106334)) (node (node (lf 51129237069837) (lf 1135014320561684532) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341855) (lf 9298239979323086733370) (lf 8523341855) (lf 8523341855)) (node (lf 131407143526599) (lf 129749620490252) (lf 131407143526599) (lf 131407143526599)) (lf 3326221)) (node (node (lf 810742502202319010) (lf 1080980471888609364) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14832738501) (lf 98416625664012) (lf 14832738501) (lf 14832738501)) (node (lf 9372026984762365821102) (lf 1153006175592775706) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3490135)) (node (node (lf 1974445) (lf 8855446045267516456984) (lf 1974445) (lf 1974445)) (node (lf 122609976631495) (lf 5368823816) (lf 122609976631495) (lf 122609976631495)) (lf 13872528070710259515448) (lf 1116976279800709144))) (node (node (node (lf 954862087519248530) (lf 878307491996762156) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 35738222026797) (lf 900818893063749676) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918371161194654) (lf 846758097832804364) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70926889590897)) (node (node (lf 14832607389) (lf 1135009370007896122) (lf 14832607389) (lf 14832607389)) (node (lf 1441222253865320504) (lf 9372062987713613070400) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 8121098281) (lf 882808885621522446) (lf 8121098281) (lf 8121098281)) (lf 3522847)) (node (node (lf 8486285992611741450374) (lf 1135024766928781398) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1513271053890756686) (lf 122057803939852) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 17248952557) (lf 7305793462074738245692) (lf 17248952557) (lf 17248952557)) (lf 3260781)) (node (node (lf 93091568025198314593337364) (lf 7822194192156302082076) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711852233) (lf 882790193923571720) (lf 16711852233) (lf 16711852233)) (lf 17114816699) (lf 954870333855924252)))) (node (node (node (node (lf 1597603) (lf 954870333990141982) (lf 1597603) (lf 1597603)) (node (lf 1515671) (lf 8265006121918684200988) (lf 1515671) (lf 1515671)) (node (lf 14967087323) (lf 999902477677985800) (lf 14967087323) (lf 14967087323)) (lf 139105067049149)) (node (node (lf 10268893333) (lf 954858787842981934) (lf 10268893333) (lf 10268893333)) (node (lf 139101174472891) (lf 9298167914032467279916) (lf 139101174472891) (lf 139101174472891)) (node (lf 6913040483) (lf 90165322481676) (lf 6913040483) (lf 6913040483)) (lf 141304358904033)) (node (node (lf 15100797081) (lf 1135012668542779456) (lf 15100797081) (lf 15100797081)) (node (lf 179226167328839) (lf 9150612004428334268512) (lf 179226167328839) (lf 179226167328839)) (node (lf 139104396091621) (lf 9445426601454356086804) (lf 139104396091621) (lf 139104396091621)) (lf 3408193)) (node (node (lf 7315365933) (lf 1135032463510175844) (lf 7315365933) (lf 7315365933)) (node (lf 12544308434414017740820) (lf 882803944261713956) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121131093) (lf 999907975236288582) (lf 8121131093) (lf 8121131093)) (lf 3441021))) (node (node (node (lf 1269899) (lf 837761898996252712) (lf 1269899) (lf 1269899)) (node (lf 3825541145) (lf 8855473069064303984668) (lf 3825541145) (lf 3825541145)) (node (lf 12839366271999406669852) (lf 120952453726216) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 2089087)) (node (node (lf 102815008776339) (lf 954870335466537012) (lf 102815008776339) (lf 102815008776339)) (node (lf 9298023808194401632412) (lf 8855446060660679245876) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 130307497435301) (lf 999906875724562444) (lf 130307497435301) (lf 130307497435301)) (lf 3187075)) (node (node (lf 1351717) (lf 136352864755832) (lf 1351717) (lf 1351717)) (node (lf 1925325) (lf 98417296834568) (lf 1925325) (lf 1925325)) (node (lf 110621361578709332567834702) (lf 8191345242015231868948) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3211601)) (node (node (lf 11745468585) (lf 1135043454868357240) (lf 11745468585) (lf 11745468585)) (node (lf 134704470204565) (lf 5368807432) (lf 134704470204565) (lf 134704470204565)) (lf 16443416757) (lf 878307490654584856))) (node (node (node (lf 46732801155093) (lf 1080971124227833896) (lf 46732801155093) (lf 46732801155093)) (node (lf 94905178124558541550665754) (lf 8855446048566051340318) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701911) (lf 90162369511436) (lf 69825498701911) (lf 69825498701911)) (lf 9408965512754617893054)) (node (node (lf 51131384569877) (lf 878307492936286266) (lf 51131384569877) (lf 51131384569877)) (node (lf 12819325103) (lf 8855392024062220468288) (lf 12819325103) (lf 12819325103)) (node (lf 1108012517094375590) (lf 1062970465587003404) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3260687)) (node (node (lf 1026919682631073957) (lf 1135023667417153620) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 6376005711) (lf 90167939727372) (lf 6376005711) (lf 6376005711)) (node (lf 7584211053) (lf 7231970443788607258660) (lf 7584211053) (lf 7584211053)) (lf 3277149)) (node (node (lf 1974465) (lf 7084261378811794538524) (lf 1974465) (lf 1974465)) (node (lf 15101255893) (lf 693635708220506120) (lf 15101255893) (lf 15101255893)) (lf 1153058410315284664) (lf 1143997877564981272))) (node (node (node (lf 5838675991) (lf 1008900883859898412) (lf 5838675991) (lf 5838675991)) (node (lf 33539064504349) (lf 900822191598682156) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843297) (lf 990873288056143884) (lf 1843297) (lf 1843297)) (lf 70926889525313)) (node (node (lf 52228882915343) (lf 109964048818240) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953559225) (lf 1135030264822464608) (lf 12953559225) (lf 12953559225)) (node (lf 7449976939) (lf 990899676335603726) (lf 7449976939) (lf 7449976939)) (lf 3326251)) (node (node (lf 2751766537) (lf 1035951068926492768) (lf 2751766537) (lf 2751766537)) (node (lf 184725470445649) (lf 129754385448972) (lf 184725470445649) (lf 184725470445649)) (node (lf 1007699) (lf 9445615774628938547260) (lf 1007699) (lf 1007699)) (lf 3309935)) (node (node (lf 103915996881045) (lf 9371720694350722990108) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101141145) (lf 999883785980035080) (lf 15101141145) (lf 15101141145)) (lf 70926889607277) (lf 1080949681804935196)))) (node (node (node (node (lf 303113) (lf 1080950781316562974) (lf 303113) (lf 303113)) (node (lf 1564839) (lf 1080973872201596956) (lf 1564839) (lf 1564839)) (node (lf 14967070931) (lf 107757508788232) (lf 14967070931) (lf 14967070931)) (lf 141304224653501)) (node (node (lf 1515673) (lf 1080959577409585198) (lf 1515673) (lf 1515673)) (node (lf 139100906021021) (lf 7084387492795500675124) (lf 139100906021021) (lf 139100906021021)) (node (lf 8634112179769926238370) (lf 1071946878649925644) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304224751809)) (node (node (lf 12953297049) (lf 116561655455828) (lf 12953297049) (lf 12953297049)) (node (lf 127008023044231) (lf 9372063005305799114848) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104396091565) (lf 8117306064141126238228) (lf 139104396091565) (lf 139104396091565)) (lf 3547567)) (node (node (lf 12684992677) (lf 1080990367493259366) (lf 12684992677) (lf 12684992677)) (node (lf 121510330785989) (lf 1112497972765573188) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389566517) (lf 999920069864292432) (lf 8389566517) (lf 8389566517)) (lf 3441023))) (node (node (node (lf 148439304617999) (lf 109964250382376) (lf 148439304617999) (lf 148439304617999)) (node (lf 12416622761) (lf 9372026939125384740892) (lf 12416622761) (lf 12416622761)) (node (lf 123709890928797) (lf 999920069864292360) (lf 123709890928797) (lf 123709890928797)) (lf 141304358985967)) (node (node (lf 8043618172539944263818) (lf 1026919680415924276) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362592315) (lf 9298239976024551850036) (lf 4362592315) (lf 4362592315)) (node (lf 1062975421309026468) (lf 108857020432396) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3514795)) (node (node (lf 55528894341157) (lf 139651399639166) (lf 55528894341157) (lf 55528894341157)) (node (lf 1925327) (lf 12013142024) (lf 1925327) (lf 1925327)) (node (lf 132507192058031) (lf 6936714446720102334490) (lf 132507192058031) (lf 132507192058031)) (lf 3342673)) (node (node (lf 1433769) (lf 1144052853146370172) (lf 1433769) (lf 1433769)) (node (lf 12618104422856248672278) (lf 130849265778696) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 974951) (lf 954870333587488792))) (node (node (node (lf 117110136283283) (lf 1135014319756378152) (lf 117110136283283) (lf 117110136283283)) (node (lf 138001528610971) (lf 900825489865179176) (lf 138001528610971) (lf 138001528610971)) (node (lf 69825364418591) (lf 5368823820) (lf 69825364418591) (lf 69825364418591)) (lf 70927023841377)) (node (node (lf 10537361557) (lf 954870335869190202) (lf 10537361557) (lf 10537361557)) (node (lf 17114325167) (lf 8855446067257749012544) (lf 17114325167) (lf 17114325167)) (node (lf 8121016421) (lf 1071978764487606284) (lf 8121016421) (lf 8121016421)) (lf 3424537)) (node (node (lf 6912598055) (lf 1008923977362178134) (lf 6912598055) (lf 6912598055)) (node (lf 7449731143) (lf 135802839924748) (lf 7449731143) (lf 7449731143)) (node (lf 70926084202577) (lf 882795692287361060) (lf 70926084202577) (lf 70926084202577)) (lf 3375457)) (node (node (lf 1482931) (lf 8412471988117571960860) (lf 1482931) (lf 1482931)) (node (lf 15101255881) (lf 891794094777597960) (lf 15101255881) (lf 15101255881)) (lf 8389615675) (lf 878296495806578716))) (node (node (node (lf 10268893319) (lf 1035922481624170540) (lf 10268893319) (lf 10268893319)) (node (lf 68723570860061) (lf 900825490133614636) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010313297) (lf 738675003700232204) (lf 70925010313297) (lf 70925010313297)) (lf 70926620958785)) (node (node (lf 10671579287) (lf 963875882702389312) (lf 10671579287) (lf 10671579287)) (node (lf 2105537) (lf 1080990367828803686) (lf 2105537) (lf 2105537)) (node (lf 15906726115) (lf 1062958370958917646) (lf 15906726115) (lf 15906726115)) (lf 3506485)) (node (node (lf 3959808045) (lf 1117015862219309152) (lf 3959808045) (lf 3959808045)) (node (lf 6107619411) (lf 135805658841100) (lf 6107619411) (lf 6107619411)) (node (lf 2007219) (lf 9445624786226239815748) (lf 2007219) (lf 2007219)) (lf 3506547)) (node (node (lf 9002857885867424759972) (lf 8264952078723155656732) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008923978503880856) (lf 846766893925957640) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 70926889492541) (lf 1134992877333479452))))) (node (node (node (node (node (lf 1335431) (lf 774706006654812190) (lf 1335431) (lf 1335431)) (node (lf 466967) (lf 900822190524940316) (lf 466967) (lf 466967)) (node (lf 1794139) (lf 999889283538255880) (lf 1794139) (lf 1794139)) (lf 114852675792889672121417788)) (node (node (lf 14429708439) (lf 1116999921515298860) (lf 14429708439) (lf 14429708439)) (node (lf 68723839311917) (lf 1144024268058640428) (lf 68723839311917) (lf 68723839311917)) (node (lf 17248821471) (lf 990876586591076364) (lf 17248821471) (lf 17248821471)) (lf 141304359002361)) (node (node (lf 999903581552459926) (lf 1026927930309902400) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125908377215173) (lf 9298167936022699835476) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129722662957) (lf 1071986461069115406) (lf 62129722662957) (lf 62129722662957)) (lf 3506487)) (node (node (lf 163834346455084) (lf 1144037463741677664) (lf 163834346455084) (lf 163834346455084)) (node (lf 14430134419) (lf 882803943187972116) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 8191345268403510935620) (lf 2056371) (lf 2056371)) (lf 3449251))) (node (node (node (lf 303125) (lf 1144001176099864606) (lf 303125) (lf 303125)) (node (lf 4362543157) (lf 8855401011470265925660) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 1153029265336860680) (lf 1810525) (lf 1810525)) (lf 139104127525053)) (node (node (lf 50031738740763) (lf 1135014320159031342) (lf 50031738740763) (lf 50031738740763)) (node (lf 103915996946589) (lf 9298023803242437673012) (lf 103915996946589) (lf 103915996946589)) (node (lf 7315693605) (lf 990895278289027084) (lf 7315693605) (lf 7315693605)) (lf 141303419248833)) (node (node (lf 1581209) (lf 123158725681248) (lf 1581209) (lf 1581209)) (node (lf 13490512069) (lf 12012584968) (lf 13490512069) (lf 13490512069)) (node (lf 8855504637150434525356) (lf 8117450179329202356244) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3162443)) (node (node (lf 1433647) (lf 1144040762276560998) (lf 1433647) (lf 1433647)) (node (lf 14832803989) (lf 939622408) (lf 14832803989) (lf 14832803989)) (lf 16712114389) (lf 878287699444989976))) (node (node (node (lf 10403111059) (lf 1008898684836642856) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 8855211861385427648542) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976811344028) (lf 1071978764487606280) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 140204578824415)) (node (node (lf 33537051025429) (lf 1116991672963498036) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341883) (lf 1080973874214862906) (lf 8523341883) (lf 8523341883)) (node (lf 6913024071) (lf 1153030364848504844) (lf 6913024071) (lf 6913024071)) (lf 3195149)) (node (node (lf 125905692598437) (lf 1026937272601968724) (lf 125905692598437) (lf 125905692598437)) (node (lf 1794187) (lf 12012601356) (lf 1794187) (lf 1794187)) (node (lf 9372026984762366017742) (lf 882790194729222170) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3359063)) (node (node (lf 16174653609) (lf 9371720692151699734552) (lf 16174653609) (lf 16174653609)) (node (lf 14967038151) (lf 103358119657480) (lf 14967038151) (lf 14967038151)) (lf 2023639) (lf 1035911486507892760))) (node (node (node (lf 810733705035423890) (lf 837764098019508268) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1126004372998078618) (lf 1117002670025932840) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202699579551) (lf 140746078404620) (lf 140202699579551) (lf 140202699579551)) (lf 70927023743073)) (node (node (lf 121508719730843) (lf 1080971125435793466) (lf 121508719730843) (lf 121508719730843)) (node (lf 11806492703664705601592) (lf 9298239982621621616704) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8121098341) (lf 990873288056143886) (lf 8121098341) (lf 8121098341)) (lf 3326235)) (node (node (lf 11745419399) (lf 1117010364661170262) (lf 11745419399) (lf 11745419399)) (node (lf 14966972615) (lf 120958292295692) (lf 14966972615) (lf 14966972615)) (node (lf 141303419363565) (lf 8117459195324550135844) (lf 141303419363565) (lf 141303419363565)) (lf 3309929)) (node (node (lf 33538661720085) (lf 6862963500321660567580) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101239497) (lf 1071938082556772360) (lf 15101239497) (lf 15101239497)) (lf 16980599003) (lf 878307490923020316)))) (node (node (node (node (lf 1597579) (lf 878307491057238046) (lf 1597579) (lf 1597579)) (node (lf 1515699) (lf 900825489059872796) (lf 1515699) (lf 1515699)) (node (lf 6376087579) (lf 882808885621522440) (lf 6376087579) (lf 6376087579)) (lf 141304224768189)) (node (node (lf 1261038683667218452) (lf 1144021519279570988) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 68723570810909) (lf 9371909854331165917228) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843421) (lf 846766893925957644) (lf 1843421) (lf 1843421)) (lf 141304358969585)) (node (node (lf 15100797085) (lf 1080971125838446656) (lf 15100797085) (lf 15100797085)) (node (lf 1026937276696404162) (lf 8855446079352376918102) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13429788193594314407980) (lf 693635711844433940) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3506491)) (node (node (lf 3020201997) (lf 1117018061242564708) (lf 3020201997) (lf 3020201997)) (node (lf 51132995510293) (lf 882803943590625306) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 8707863109667572662340) (lf 2007157) (lf 2007157)) (lf 3219847))) (node (node (node (lf 13356032135) (lf 783718703467708456) (lf 13356032135) (lf 13356032135)) (node (lf 4362543145) (lf 9298167905236374257692) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057693) (lf 1062958370958917640) (lf 68725987057693) (lf 68725987057693)) (lf 9445872513899808129212)) (node (node (lf 1270064576834289691) (lf 878307492533633076) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 7084401006900703232156) (lf 1135017069340753972) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 125909316706469) (lf 891820483057057804) (lf 125909316706469) (lf 125909316706469)) (lf 9482770506746634698944)) (node (node (lf 1008911880251736216) (lf 126457260564582) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1695949) (lf 135799618306056) (lf 1695949) (lf 1695949)) (node (lf 1957999) (lf 990873288056635412) (lf 1957999) (lf 1957999)) (lf 3293515)) (node (node (lf 16040452263) (lf 1135039060579942512) (lf 16040452263) (lf 16040452263)) (node (lf 134705007206597) (lf 103358119641096) (lf 134705007206597) (lf 134705007206597)) (lf 16980549813) (lf 878296495538143256))) (node (node (node (lf 1220629) (lf 1035920282600914984) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 900825489194090526) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 1153052355081388040) (lf 1826911) (lf 1826911)) (lf 9445881521099734106302)) (node (node (lf 51131384569883) (lf 1144013270727770164) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953575611) (lf 954873085050912832) (lf 12953575611) (lf 12953575611)) (node (lf 131407143297191) (lf 130849266335756) (lf 131407143297191) (lf 131407143297191)) (lf 3162383)) (node (node (lf 1026915284316102818) (lf 1117009265149542484) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15906480325) (lf 135800021008396) (lf 15906480325) (lf 15906480325)) (node (lf 9372026984762097385646) (lf 8191345245313766752282) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3539287)) (node (node (lf 1581225) (lf 9150593950447406153752) (lf 1581225) (lf 1581225)) (node (lf 118211661586583) (lf 120952453185544) (lf 118211661586583) (lf 118211661586583)) (lf 17249018101) (lf 1116999920173121560))) (node (node (node (lf 954862087519273109) (lf 109964250415148) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 35738222026781) (lf 8264952087519248678956) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371954918371161129118) (lf 882786895388639244) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926889590881)) (node (node (lf 121508719730837) (lf 1135014320964337722) (lf 121508719730837) (lf 121508719730837)) (node (lf 1441222253865304120) (lf 9372081002112122585152) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 1621361844068073572) (lf 990895278289027086) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 3162411)) (node (node (lf 1384489) (lf 1144031962425442390) (lf 1384489) (lf 1384489)) (node (lf 184724396580942) (lf 122053777408012) (lf 184724396580942) (lf 184724396580942)) (node (lf 140753663541484) (lf 8117450201319434911804) (lf 140753663541484) (lf 140753663541484)) (lf 3309933)) (node (node (lf 93091568007182266614972436) (lf 7895981168451274506268) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14295834777) (lf 891797393312530440) (lf 14295834777) (lf 14295834777)) (lf 16846119099) (lf 1008892087766876188)))) (node (node (node (node (lf 873787397950750854) (lf 963857191004717086) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 1564851) (lf 8855301932278463594524) (lf 1564851) (lf 1564851)) (node (lf 14832853203) (lf 1062952873400696840) (lf 14832853203) (lf 14832853203)) (lf 141304224719085)) (node (node (lf 1253527) (lf 963865987097739310) (lf 1253527) (lf 1253527)) (node (lf 139100906021045) (lf 9371954890327439704108) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504023779) (lf 990882084149297164) (lf 15504023779) (lf 15504023779)) (lf 141304358772929)) (node (node (lf 1581215) (lf 1135014321366990912) (lf 1581215) (lf 1581215)) (node (lf 179227241070663) (lf 9150666047623862812768) (lf 179227241070663) (lf 179227241070663)) (node (lf 132507057823949) (lf 6936714443421567451156) (lf 132507057823949) (lf 132507057823949)) (lf 3440961)) (node (node (lf 7315234829) (lf 1144039659006836836) (lf 7315234829) (lf 7315234829)) (node (lf 14832804051) (lf 1112496871106445348) (lf 14832804051) (lf 14832804051)) (node (lf 8121131061) (lf 8191345269503022563398) (lf 8121131061) (lf 8121131061)) (lf 3359103))) (node (node (node (lf 3020136461) (lf 864783496760524840) (lf 3020136461) (lf 3020136461)) (node (lf 8120639529) (lf 9150620974244193681436) (lf 8120639529) (lf 8120639529)) (node (lf 12839492374438441861148) (lf 122052099571720) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70927023726687)) (node (node (lf 120409073901723) (lf 963869285632622644) (lf 120409073901723) (lf 120409073901723)) (node (lf 9298010295745849426076) (lf 9150593965840568942644) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134705543946405) (lf 1062957271447273484) (lf 134705543946405) (lf 134705543946405)) (lf 3318163)) (node (node (lf 29140078370853) (lf 136352865214584) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679499) (lf 135800692178952) (lf 1679499) (lf 1679499)) (node (lf 110620845065368920025317422) (lf 8707854076080038838292) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3244369)) (node (node (lf 12953444525) (lf 1135043458626453624) (lf 12953444525) (lf 12953444525)) (node (lf 9003002017000365523092) (lf 120952453169160) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9298276040562678857908) (lf 109961364463640))) (node (node (node (lf 46732801187861) (lf 1116985075893731368) (lf 46732801187861) (lf 46732801187861)) (node (lf 105016045559963) (lf 9298167906335885885470) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690001951) (lf 103358119657484) (lf 53332690001951) (lf 53332690001951)) (lf 2105473)) (node (node (lf 51131384569869) (lf 109963646165050) (lf 51131384569869) (lf 51131384569869)) (node (lf 12819325087) (lf 9298113881832055013440) (lf 12819325087) (lf 12819325087)) (node (lf 1108016365720617126) (lf 1071977664975962124) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3326223)) (node (node (lf 1368103) (lf 1144030862913814612) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 135800692178956) (lf 7449747535) (lf 7449747535)) (node (lf 62129856946257) (lf 8117414159328276348964) (lf 62129856946257) (lf 62129856946257)) (lf 3293533)) (node (node (lf 1080969475363537064) (lf 8855148809891132719132) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 14430150857) (lf 738671705165299720) (lf 14430150857) (lf 14430150857)) (lf 2056315) (lf 878288799225069596))) (node (node (node (lf 5838725143) (lf 1008913530458210348) (lf 5838725143) (lf 5838725143)) (node (lf 68723570860085) (lf 8264979109117012951084) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690051153) (lf 1062930883167813644) (lf 53332690051153) (lf 53332690051153)) (lf 70926889394241)) (node (node (lf 52228882882575) (lf 109964250579008) (lf 52228882882575) (lf 52228882882575)) (node (lf 1581245) (lf 1035953272043389028) (lf 1581245) (lf 1581245)) (node (lf 893035) (lf 108857020432398) (lf 893035) (lf 893035)) (lf 3457325)) (node (node (lf 3825541129) (lf 1035951072684589152) (lf 3825541129) (lf 3825541129)) (node (lf 1728595) (lf 129750358917132) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 8707854098070271393852) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3482023)) (node (node (lf 134702859460773) (lf 6862999529118679597084) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711950489) (lf 1062934181702746120) (lf 16711950489) (lf 16711950489)) (lf 70926889607261) (lf 1080971123422527516)))) (node (node (node (node (lf 565257) (lf 1080971123556745246) (lf 565257) (lf 565257)) (node (lf 1564823) (lf 1117002669220626460) (lf 1564823) (lf 1564823)) (node (lf 16846151899) (lf 990899676335603720) (lf 16846151899) (lf 16846151899)) (lf 141304224522429)) (node (node (lf 1269787) (lf 1080971124630487086) (lf 1269787) (lf 1269787)) (node (lf 106115557138589) (lf 900822192135553076) (lf 106115557138589) (lf 106115557138589)) (node (lf 1876069) (lf 1153011673150554124) (lf 1876069) (lf 1876069)) (lf 141304224686305)) (node (node (lf 15100780697) (lf 116561655914580) (lf 15100780697) (lf 15100780697)) (node (lf 8486466157489772093634) (lf 9298276037806919712880) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104127590605) (lf 8707601874500905631764) (lf 139104127590605) (lf 139104127590605)) (lf 3162439)) (node (node (lf 15906218149) (lf 1117019160754192486) (lf 15906218149) (lf 15906218149)) (node (lf 121510330785941) (lf 107764152664132) (lf 121510330785941) (lf 121510330785941)) (node (lf 7852564533) (lf 1153043558988234832) (lf 7852564533) (lf 7852564533)) (lf 3506559))) (node (node (node (lf 1216014783430770703) (lf 954855489308098600) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416622745) (lf 9298275991627431346204) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218653) (lf 1062970465587003400) (lf 139103322218653) (lf 139103322218653)) (lf 141304358985951)) (node (node (lf 8043618171440365453450) (lf 1026927929504596020) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362592303) (lf 9372026952319524274228) (lf 4362592303) (lf 4362592303)) (node (lf 1099004218327990436) (lf 990900775847247884) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3547567)) (node (node (lf 99517145063587) (lf 139651400097918) (lf 99517145063587) (lf 99517145063587)) (node (lf 1695883) (lf 16576544776) (lf 1695883) (lf 1695883)) (node (lf 140203907735727) (lf 738675006653104154) (lf 140203907735727) (lf 140203907735727)) (lf 3375445)) (node (node (lf 16174669993) (lf 1144052856904466556) (lf 16174669993) (lf 16174669993)) (node (lf 12618104419007622332438) (lf 140746078388232) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 974935) (lf 963853892469833752))) (node (node (node (lf 99516339658901) (lf 1144006673658003496) (lf 99516339658901) (lf 99516339658901)) (node (lf 855787295844221082) (lf 1008916278968844328) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105785658228184424664186958) (lf 120952453185548) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70927023841345)) (node (node (lf 12684861595) (lf 963872584167505978) (lf 12684861595) (lf 12684861595)) (node (lf 17114325151) (lf 9150593972437638709312) (lf 17114325151) (lf 17114325151)) (node (lf 6913040425) (lf 1153043558988234764) (lf 6913040425) (lf 6913040425)) (lf 3490073)) (node (node (lf 11745435815) (lf 1026938372113596502) (lf 11745435815) (lf 11745435815)) (node (lf 5302181903) (lf 108863664209932) (lf 5302181903) (lf 5302181903)) (node (lf 8657969261) (lf 8117450188125295378468) (lf 8657969261) (lf 8657969261)) (lf 3440993)) (node (node (lf 1532083) (lf 8486258964412544385052) (lf 1532083) (lf 1532083)) (node (lf 16711950551) (lf 81369229328392) (lf 16711950551) (lf 16711950551)) (lf 8523833403) (lf 878300893853155356))) (node (node (node (lf 14429659287) (lf 1035935128222482476) (lf 14429659287) (lf 14429659287)) (node (lf 35738221977645) (lf 8265006130714777223212) (lf 35738221977645) (lf 35738221977645)) (node (lf 1585337444088922204) (lf 846761396367736844) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 70926084087873)) (node (node (lf 12819095707) (lf 963877535526600768) (lf 12819095707) (lf 12819095707)) (node (lf 1614019) (lf 1117019164847833190) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 1071965570347876366) (lf 16846266603) (lf 16846266603)) (lf 3522869)) (node (node (lf 7181033517) (lf 1117015865977405536) (lf 7181033517) (lf 7181033517)) (node (lf 14430150867) (lf 140749501890572) (lf 14430150867) (lf 14430150867)) (node (lf 2056439) (lf 990899676335702084) (lf 2056439) (lf 2056439)) (lf 3539315)) (node (node (lf 9002857885867424759956) (lf 8855247889082935050268) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1117015867253227672) (lf 882795691481792520) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70926889361469) (lf 1135014318951071772))))) (node (node (node (node (node (lf 1597575) (lf 878296495940796446) (lf 1597575) (lf 1597575)) (node (lf 417815) (lf 7822257242551085383708) (lf 417815) (lf 417815)) (node (lf 6376104027) (lf 1062939679260966920) (lf 6376104027) (lf 6376104027)) (lf 114852675792886373586534460)) (node (node (lf 14429642887) (lf 1135001673426501676) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311901) (lf 9371900847131911159852) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843423) (lf 999883785980035084) (lf 1843423) (lf 1843423)) (lf 141304359002353)) (node (node (lf 10671595673) (lf 1035933476740448320) (lf 10671595673) (lf 10671595673)) (node (lf 125908377247941) (lf 9298239993616737894484) (lf 125908377247941) (lf 125908377247941)) (node (lf 68726792429613) (lf 6051225691885624573972) (lf 68726792429613) (lf 68726792429613)) (lf 3522871)) (node (node (lf 163834346553388) (lf 1035953271707844708) (lf 163834346553388) (lf 163834346553388)) (node (lf 14698569875) (lf 1112496870032703508) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 8707854102468317904964) (lf 1859795) (lf 1859795)) (lf 3506553))) (node (node (node (lf 565269) (lf 1144021518340046878) (lf 565269) (lf 565269)) (node (lf 3825639465) (lf 9298122869240100470812) (lf 3825639465) (lf 3825639465)) (node (lf 68725718605853) (lf 108857020432392) (lf 68725718605853) (lf 68725718605853)) (lf 9445872513900345131228)) (node (node (lf 1270064574955225115) (lf 837768496066019380) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 139100905971885) (lf 954873084245606452) (lf 139100905971885) (lf 139100905971885)) (node (lf 6778560549) (lf 999902477677985804) (lf 6778560549) (lf 6778560549)) (lf 9482770506747171700960)) (node (node (lf 1843353) (lf 125357748478052) (lf 1843353) (lf 1843353)) (node (lf 13490503876) (lf 16575987720) (lf 13490503876) (lf 13490503876)) (node (lf 9298240007368015970476) (lf 8707745989688981749780) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3195211)) (node (node (lf 3154436111) (lf 1117024658312331376) (lf 3154436111) (lf 3154436111)) (node (lf 16443416773) (lf 81365202731016) (lf 16443416773) (lf 16443416773)) (lf 16712114357) (lf 711652313336627224))) (node (node (node (lf 14161207443) (lf 1008913530189774888) (lf 14161207443) (lf 14161207443)) (node (lf 16711622825) (lf 9371720695450234617886) (lf 16711622825) (lf 16711622825)) (node (lf 9298167940976811278492) (lf 1153043558988234760) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 140204578824383)) (node (node (lf 51129237069845) (lf 1116999922052169780) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228243487) (lf 1135017069743407162) (lf 4228243487) (lf 4228243487)) (node (lf 7449927751) (lf 120952453726220) (lf 7449927751) (lf 7449927751)) (lf 3260685)) (node (node (lf 125906229469349) (lf 1035944471856726100) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925259) (lf 16576004108) (lf 1925259) (lf 1925259)) (node (lf 9372026984762366017710) (lf 990876586591518746) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3408215)) (node (node (lf 1581229) (lf 900825488791437336) (lf 1581229) (lf 1581229)) (node (lf 14967038103) (lf 107756703039496) (lf 14967038103) (lf 14967038103)) (lf 2039929) (lf 1080947482781679640))) (node (node (node (lf 954848893111279762) (lf 878304193461829676) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1548349) (lf 6862999537914772619308) (lf 1548349) (lf 1548349)) (node (lf 9371954918371161194702) (lf 693635708220506124) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70927023743041)) (node (node (lf 12684861589) (lf 1116994971498381370) (lf 12684861589) (lf 12684861589)) (node (lf 11806492703664705601592) (lf 9372026958916594040896) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7584129065) (lf 1071938082556772366) (lf 7584129065) (lf 7584129065)) (lf 3490077)) (node (node (lf 15503581351) (lf 1117010368419266646) (lf 15503581351) (lf 15503581351)) (node (lf 16040714439) (lf 135804450734092) (lf 16040714439) (lf 16040714439)) (node (lf 16175194349) (lf 990882084149657636) (lf 16175194349) (lf 16175194349)) (lf 3178861)) (node (node (lf 93089501971846011145191444) (lf 7084324429206577840156) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16711950549) (lf 738675003700232200) (lf 16711950549) (lf 16711950549)) (lf 16980598971) (lf 109961632899100)))) (node (node (node (node (lf 1335443) (lf 109961767116830) (lf 1335443) (lf 1335443)) (node (lf 1564857) (lf 7822284264148849655836) (lf 1564857) (lf 1564857)) (node (lf 6107586587) (lf 103359462211592) (lf 6107586587) (lf 6107586587)) (lf 139105067180253)) (node (node (lf 10330428896601853558792) (lf 878307492130979886) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570745373) (lf 8855446056262632734764) (lf 68723570745373) (lf 68723570745373)) (node (lf 17248821469) (lf 882795691481792524) (lf 17248821469) (lf 17248821469)) (lf 141304358969569)) (node (node (lf 1302681) (lf 1116998270033264704) (lf 1302681) (lf 1302681)) (node (lf 1026937276964839618) (lf 9298167937122211463254) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13429788193594314358828) (lf 8117261028144852451348) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3350935)) (node (node (lf 7315234853) (lf 1117018065000661092) (lf 7315234853) (lf 7315234853)) (node (lf 12544308438262509879364) (lf 1112496870435356698) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8389599349) (lf 8781650085962545086532) (lf 8389599349) (lf 8389599349)) (lf 3391869))) (node (node (node (lf 108862792450183) (lf 810740301231980584) (lf 108862792450183) (lf 108862792450183)) (node (lf 4362543129) (lf 8855464061865049227292) (lf 4362543129) (lf 4362543129)) (node (lf 68725718556701) (lf 1071965570347876360) (lf 68725718556701) (lf 68725718556701)) (lf 9335178535360133824700)) (node (node (lf 102815008792731) (lf 109963243511860) (lf 102815008792731) (lf 102815008792731)) (node (lf 9298023808194401697964) (lf 1144024268595511348) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134706081079493) (lf 107757508788236) (lf 134706081079493) (lf 134706081079493)) (lf 9482770504547611443392)) (node (node (lf 11208532131) (lf 131954818244720) (lf 11208532131) (lf 11208532131)) (node (lf 1679555) (lf 98416625664008) (lf 1679555) (lf 1679555)) (node (lf 69826572574823) (lf 999880487445594132) (lf 69826572574823) (lf 69826572574823)) (lf 3342667)) (node (node (lf 16040583343) (lf 1144046256076603504) (lf 16040583343) (lf 16040583343)) (node (lf 121510330671253) (lf 107756703023112) (lf 121510330671253) (lf 121510330671253)) (lf 16443547861) (lf 878300893584719896))) (node (node (node (lf 29139004497941) (lf 1035935127954047016) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124059) (lf 9298023791147809767454) (lf 4094124059) (lf 4094124059)) (node (lf 53332690034775) (lf 81365202747404) (lf 53332690034775) (lf 53332690034775)) (lf 9445881521099733975230)) (node (node (lf 33537050976269) (lf 1144021519816441908) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953575599) (lf 1008916280579457088) (lf 12953575599) (lf 12953575599)) (node (lf 1108016365720846534) (lf 140746078945292) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3211535)) (node (node (lf 1026919682362613922) (lf 1117009268907638868) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 15906611405) (lf 90163376324620) (lf 15906611405) (lf 15906611405)) (node (lf 9372022478413690945710) (lf 8707854079378573721626) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3178845)) (node (node (lf 16174817449) (lf 9298167903037351002136) (lf 16174817449) (lf 16174817449)) (node (lf 122609976533143) (lf 122052099031048) (lf 122609976533143) (lf 122609976533143)) (lf 16712114361) (lf 1134990678310223896))) (node (node (node (lf 1237015) (lf 954857688331354156) (lf 1237015) (lf 1237015)) (node (lf 68723839311931) (lf 9297969755648862617644) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918370892693662) (lf 891794094777597964) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70926889590849)) (node (node (lf 990895282651873428) (lf 1144016569262653498) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575613) (lf 1035951073020133472) (lf 12953575613) (lf 12953575613)) (node (lf 1621361844068073512) (lf 1071960072789655566) (lf 1621361844068073512) (lf 1621361844068073512)) (lf 3195179)) (node (node (lf 2751782949) (lf 1026943869671735392) (lf 2751782949) (lf 2751782949)) (node (lf 184725470322766) (lf 135804584968204) (lf 184725470322766) (lf 184725470322766)) (node (lf 1007733) (lf 8707746011679214305340) (lf 1007733) (lf 1007733)) (lf 3211631)) (node (node (lf 103916265447589) (lf 8855211860285916020764) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711852185) (lf 84667764260872) (lf 16711852185) (lf 16711852185)) (lf 9372081034554964132026) (lf 1008913529384468508)))) (node (node (node (node (lf 106505) (lf 1008893187278503966) (lf 106505) (lf 106505)) (node (lf 1466535) (lf 9150449837458353291292) (lf 1466535) (lf 1466535)) (node (lf 16846135515) (lf 1153024867290284040) (lf 16846135515) (lf 16846135515)) (lf 141304224719037)) (node (node (lf 12416393365) (lf 1008901983371526190) (lf 12416393365) (lf 12416393365)) (node (lf 103916399599773) (lf 9298239971626505338924) (lf 103916399599773) (lf 103916399599773)) (node (lf 15772475619) (lf 999889283538255884) (lf 15772475619) (lf 15772475619)) (lf 141304224751857)) (node (node (lf 1843359) (lf 1144019867797536832) (lf 1843359) (lf 1843359)) (node (lf 127008023060679) (lf 9298240000213807661152) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057823917) (lf 7231862348601457147924) (lf 132507057823917) (lf 132507057823917)) (lf 3473729)) (node (node (lf 59927477723149) (lf 1144039662764933220) (lf 59927477723149) (lf 59927477723149)) (node (lf 14295916741) (lf 882808893070671932) (lf 14295916741) (lf 14295916741)) (node (lf 8389566565) (lf 8707854103567829532742) (lf 8389566565) (lf 8389566565)) (lf 3383707))) (node (node (node (lf 147337511141389) (lf 878307491728326696) (lf 147337511141389) (lf 147337511141389)) (node (lf 8120639513) (lf 9150666010240467468316) (lf 8120639513) (lf 8120639513)) (node (lf 12839492372788973043740) (lf 129749620490248) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 115457138711704186634747966)) (node (node (lf 6862900449933387776138) (lf 1008905281906409524) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9298023808193998979228) (lf 9298167918430513791028) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1099008066820260036) (lf 1071964470836232204) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3416479)) (node (node (lf 55528357437477) (lf 138551888011388) (lf 55528357437477) (lf 55528357437477)) (node (lf 1695939) (lf 107764152565768) (lf 1695939) (lf 1695939)) (node (lf 110621361578709332567638062) (lf 8781641052375011262484) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3260753)) (node (node (lf 1433773) (lf 1144050654123114616) (lf 1433773) (lf 1433773)) (node (lf 1761367) (lf 122052099014664) (lf 1761367) (lf 1761367)) (lf 991351) (lf 109964250251288))) (node (node (node (lf 99516071190675) (lf 1116999921246863400) (lf 99516071190675) (lf 99516071190675)) (node (lf 138001528627387) (lf 900814494748737576) (lf 138001528627387) (lf 138001528627387)) (node (lf 69825498701855) (lf 107756703039500) (lf 69825498701855) (lf 69825498701855)) (lf 70927023841401)) (node (node (lf 10478164998020038606868) (lf 109964250529850) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17114325179) (lf 9371900858127027437632) (lf 17114325179) (lf 17114325179)) (node (lf 9076870067985174806694) (lf 1153042459476590604) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375385)) (node (node (lf 3154452519) (lf 1144030866671910996) (lf 3154452519) (lf 3154452519)) (node (lf 5436465167) (lf 103366105989132) (lf 5436465167) (lf 5436465167)) (node (lf 8657969263) (lf 8707709969688055742500) (lf 8657969263) (lf 8657969263)) (lf 3162463)) (node (node (lf 434227) (lf 9297870667660967264284) (lf 434227) (lf 434227)) (node (lf 16711868629) (lf 846758097832804360) (lf 16711868629) (lf 16711868629)) (lf 8523849851) (lf 756690508633669660))) (node (node (node (lf 10268893331) (lf 1026915282369413164) (lf 10268893331) (lf 10268893331)) (node (lf 33539064438813) (lf 8855274919476792344620) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010329693) (lf 1071938082556772364) (lf 70925010329693) (lf 70925010329693)) (lf 70926621089889)) (node (node (lf 52231030431759) (lf 954868683447631936) (lf 52231030431759) (lf 52231030431759)) (node (lf 17248559293) (lf 1080989268317175908) (lf 17248559293) (lf 17248559293)) (node (lf 909419) (lf 990900775847247886) (lf 909419) (lf 909419)) (lf 3375413)) (node (node (lf 11342766245) (lf 1080987065200279648) (lf 11342766245) (lf 11342766245)) (node (lf 5839167571) (lf 135805524606988) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 891820483728162884) (lf 2056437) (lf 2056437)) (lf 3359091)) (node (node (lf 134702859460757) (lf 7084360458003596869660) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711753881) (lf 1071941381091704840) (lf 16711753881) (lf 16711753881)) (lf 70926889558125) (lf 1116978478823964700)))) (node (node (node (node (lf 172045) (lf 1116979578335592478) (lf 172045) (lf 172045)) (node (lf 1368215) (lf 1135017067730141212) (lf 1368215) (lf 1368215)) (node (lf 14967070875) (lf 999906875724562440) (lf 14967070875) (lf 14967070875)) (lf 139104664527069)) (node (node (lf 32437673631771) (lf 1116988374428614702) (lf 32437673631771) (lf 32437673631771)) (node (lf 139101174472885) (lf 8855274923874838855732) (lf 139101174472885) (lf 139101174472885)) (node (lf 6778806341) (lf 882808885621522444) (lf 6778806341) (lf 6778806341)) (lf 141304224686273)) (node (node (lf 1581213) (lf 117661167083606) (lf 1581213) (lf 1581213)) (node (lf 7896134315035445444742) (lf 9372063014101892137072) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104127590573) (lf 7231970434992514236436) (lf 139104127590573) (lf 139104127590573)) (lf 3211591)) (node (node (lf 15906349229) (lf 1117019164512288870) (lf 15906349229) (lf 15906349229)) (node (lf 117112149942421) (lf 1112519962998456388) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852433461) (lf 8781713149551467921500) (lf 7852433461) (lf 7852433461)) (lf 3539327))) (node (node (node (lf 10134659219) (lf 954870334661230632) (lf 10134659219) (lf 10134659219)) (node (lf 16711622837) (lf 9372080982320913285148) (lf 16711622837) (lf 16711622837)) (node (lf 139103053717661) (lf 1071977664975962120) (lf 139103053717661) (lf 139103053717661)) (lf 141304358887647)) (node (node (lf 8043618172539877081226) (lf 1035926879670681652) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362592287) (lf 8265006138411358617658) (lf 4362592287) (lf 4362592287)) (node (lf 9003074083391570215076) (lf 999907975236206604) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3383707)) (node (node (lf 125905424130211) (lf 963886877818667092) (lf 125905424130211) (lf 125905424130211)) (node (lf 1794243) (lf 135804584968200) (lf 1794243) (lf 1794243)) (node (lf 140203773485231) (lf 7231970438291049119770) (lf 140203773485231) (lf 140203773485231)) (lf 3391829)) (node (node (lf 16174817455) (lf 6346382606463792283672) (lf 16174817455) (lf 16174817455)) (node (lf 14967038163) (lf 81365202747400) (lf 14967038163) (lf 14967038163)) (lf 2040055) (lf 1008889888743620632))) (node (node (node (lf 117108525703317) (lf 1144021519011135528) (lf 117108525703317) (lf 117108525703317)) (node (lf 1126004373065261234) (lf 1026930677478359080) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 105784551419033653416149022) (lf 122052099031052) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023808625)) (node (node (lf 14832345243) (lf 1008908580441292858) (lf 14832345243) (lf 14832345243)) (node (lf 9371810785588751483038) (lf 9298167925027583557696) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 8121098343) (lf 1071986461069115404) (lf 8121098343) (lf 8121098343)) (lf 3162395)) (node (node (lf 15503532199) (lf 1035945571368353878) (lf 15503532199) (lf 15503532199)) (node (lf 7449862223) (lf 135802974158860) (lf 7449862223) (lf 7449862223)) (node (lf 7584194641) (lf 8191237164420267802660) (lf 7584194641) (lf 7584194641)) (lf 3490145)) (node (node (lf 1466531) (lf 8855193845887406506012) (lf 1466531) (lf 1466531)) (node (lf 16711868617) (lf 990873288056143880) (lf 16711868617) (lf 16711868617)) (lf 8255266875) (lf 837755301926486044))) (node (node (node (lf 10671546515) (lf 1080958477897957420) (lf 10671546515) (lf 10671546515)) (node (lf 35738221977629) (lf 9298023798844391161900) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101321437) (lf 882790193923571724) (lf 15101321437) (lf 15101321437)) (lf 116061638510497148659695712)) (node (node (lf 14966579355) (lf 1008911878976176192) (lf 14966579355) (lf 14966579355)) (node (lf 1630403) (lf 1117024662405972080) (lf 1630403) (lf 1630403)) (node (lf 16040943843) (lf 140746078945294) (lf 16040943843) (lf 16040943843)) (lf 3359031)) (node (node (lf 7181131821) (lf 1135030260728823904) (lf 7181131821) (lf 7181131821)) (node (lf 14698586323) (lf 806229005626982420) (lf 14698586323) (lf 14698586323)) (node (lf 2023603) (lf 999906875724660804) (lf 2023603) (lf 2023603)) (lf 3252619)) (node (node (lf 9002839869819446395028) (lf 9150395794262824747036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117010369560772760) (lf 891802890870751240) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 68726792364093) (lf 1144000076588236828))))))
set_option maxRecDepth 524288 in
private def p24227 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x924122820f041a081c2de85bf0e0a08241f387b500e61e9a3dcc49509a51e9e11381d7006623cc49186750cfa19a449b892f12761784132864d11aa14e415d8269125605641058b1f05c51e8e3cb87108413081c1db8249048a1c1411381e3001201a41fd82090f621ee441687a7057e167c0eb81210f4609fc02a895c907b1e4437c482d8426083c019848702090826104891a901f17ac327480382b2055c4a3889309aa38242a089490cce2552104c0730426083c11385bd0066167c02988f30412121c082880f057e1ef611381d702e605c46dd81ec89831afc37f820a841301cc109820f0b7a00cc0478bbf17a61b5c35f87451b5e11340798105101d081e10383dd10a9081e2df88030ba613041048207047e09241228223107a0fac1ef893f116a23ec3de859f00a620b4134895d83d6256637c86b70e260b8a41ec5bf1006174c260883d124616fc2e9824907f60914109820f12b216fc2e9824511e616fc2e9820f0cd2257412487b492bb01c449d85e10c9e119440749598066375403889591226208c334810508ca26ea4acc67511e5247e4a8867511ed225646486751155200e2d388030016169c2d1814f0b4a16843828345066a002444a83df07ba0f8c22080691246246c48f8139124d247e3da80531a3610a449b48ef8fa6196c3e748dd80160004326864f0a7a14e41e38dea912b168c2d085770b7e1c144ae896910aa256433a86710cb623ec4b0896d05a21374326853912bd21561f8891e898313041f5883d87ae247a260c83d098224fc1ef891a907b08fc401c8b507be22ba260c009047e092403482450e0a002c2cf84c10b7620f4029880307be0f74595817311e6248c5c0867d0296072c497480383ae088c47d885510591d1e37c86b70db20232260c2450422083c38288030e8e23ec41684c102ae22540d8853b0a822584333896c8e8f09141ef874711e5210625e84b70a2e052a3a3c3df07ba1c144018747107a014c2cf8223042216fc420858109a2248c33e8675112e178429c89aa912f19d4334885d0bce26ea401c74710052106107820d006609941ee87050e8e20f4029859f04460844420885d1306237c33384c112ee055c44b853b036121760eb866911de215604682690dba07ac35d86fa9083083c106803304ca0f7c1ee85bf0e0a193429c8541124619f4471889b02ae130241ec249048a083c2df87b10f8a1ef41ee87ab8f7e375433e86690f8e1f4c2f085390c991d1e0ac874709821eac416c20f041a00cc46e82650bd6179c4b6865d12d1200e4af83df12551f0e24384668f57083c106803307be0f7449188d50cd209942f5893a8e8f091447d83df11e513062cf81d70492173c1228223066a003415d826904161bfc35f86f703d607a40298133026a04e43de87ab0f860f7c1ee83091baa147c2604705806621542df8e0110a2381c4228747106a375c33485a110ba174c2f0820d041e088c124823f0c9e193413287a9105e113429e85391066075c416884d057616ec0ad870510820f5c232883d1006014c038808d1b73082c6dc86d68e0b16ec039820b0e0a1aec3a58daf107a0fac41c47479c0e211470088510b7e00cc0058001048a174c2bb857b0b1a168c2d085a50b4e212442c883d105e196c0eb885d05a2193c3268265089a14f429c8833109a05ac2ed85bb0926088403783c710820ddc3a38dae9c0f380442883f507ce0f743d4883d108201cc7034e0982ce14ec26a4e078256045c09081cb106a200c3eb8829045e0afc702c0511c070a0c04682e30db61e1438a4e018b7e380442284871c0620d412285d30aee168434a88590cb22172701c5bf0ce6199c42c885d0b4217842e9820f0c9d38062df867d0ce220d442c82451bff16842e94dfd9bea193a6fdc585044137e60048001078e04040444df78bc2162a6fac345067a04442344df380662efc5f080f317a537c66f8867d0ce2244a6f8c8ff0ce625fa6f7c5e10c4e067c3154ded921e19f44bd4deb82d608826f4c67512ed379e35d86dc9bcb26cc13188e69bc711940824de187c20fcc6efc97b068a0cf44878dc30cea17046ef4dab83ba36aa6efc9b30bc2192c32682dd08d137760ee85c10bd6162a43bc877026e04d445d487790ee04e44304ddb920604dc4344dd983b607ea0ffc1db03fd375e42c88350cea21126eac7bf0f9e19d43d84dab8bd636aa6e9c7970e8937462f0864c9b9f06546034dcd825e05aa318c6310aee18b2131c1dd0bce098a6e5c581097137260ee825c85d70af4175820b163f36e43884b1d8b86058c24c84d0897712ec2bc84c096332b8458c867916352b8e5718b1d0cba2c7a6e3c0e9075e110a6e2c5af096d1a5634a82d10c9d1d961e2831e8d6b1ad43b2432185fe0c826e1c9b712f619a4487487b90f6138c41446ed8f161bb26e0c4a30a151b1e36387538ee21d4a6dfc41b0b151bbe3c686ee9b6736cc3774dbd883e0d223a3c5750e8e1de63c887788e3b1e2c38e4dbb84161bdc6dcc7970dfd36de376878b0d8536b616e85e11b591b363c586cc8dbf1e2c36f4db58dc236ce3c686ce8d931db43ac86c89b6310a42cc86028ebf1d843af4daf86ee0eea6d6c5c108c61a243274dab85ae09926d4c2d70bd609826d3c13f002936960b384d69b47136457f407d87a201f42014da1844a075c09d827d03d1) (q (ReplayFast.packedGroup 6 0xd1419a800b091a03ac22085ad03fa080411c8ded1b86269c2f087b50c51024617187110e2a1afc35c86ff0db6082c0b88090916b023c0b987f701d2023c0b987f701ce048408f88b4917716b431548b592f6243c6e18675136622be2d685e10c55225e3a682e30e331af438c4173840e002406081730467026403341738182081c1a2833502e612342214173811e24cc103894d0e0a05cc215897b07e60f6c3e5896504660144039808d0dae1b6c35f86b90e8a1c5444b4173811e24cc103894d03b61c14005800102e61f2c1f9823d07c2025445781111bc237b46e189a70b820b7429c853d1bd522be4b2897b068a0cf4019881f08d211546998d4d113f030c6684173806601445ef8d0f19ca31cc0b980c91a3634840cd8d2d1106158c0ca89a71a6a07042b3889f035634da44bc233085610bc4bd89b307b604ac08b85ad12ca243c40f85bd00e60afc6d7845b136e1784315826705c5081e047820707ca24ca44ac2cd04b9081e047820710ab2594401c3d512651ef601980851bc5081e04787bd040e269a3dec97b0b66076c33886651bda26cc4db8239053e17840fe83a50c55081e04781d3040d1ed6289851b0299081e1db897b0b66243c6e18ddf0cea26cc10387cb0e7f0fb449942078a7217841db833d001a0004191808b08020c9c2b383a10c4d023e0478209040e0fac45742078412023c10385bf0e0a1cfc45b87b50b46174c12288ab112a19f433488c1119a144c2f086270f5618a23dac209116e0edc0068009068a0e242df8347001622ec3da85d3041a083c12288ab112a19f433488c1119a17842c5864d0a72126a3dac5bf0aee168444a88c90ce2196c46088cd05a2193429c84dd117d1cfe10483f1115d17d62df85a30f7208442e942098b7e169c11f85d2811f081c1db85bf0e0a0cf419a800d0016002400081e3011e174c2bc85a30b4a0c3c0a7820907ea0fc4034831f1236249c09c87b500a6345c27384dd094624bc4958d1d0ace133a104c00b03c616fc04785d30b46053c2d285a10b1a15dc3828207041217d439f8951128a19c432d894912aa0b44326853909ba251a39fc705040e16fc04785d30b1a168c2d085a50016078c0a785f5041215ec2bb83b700021cfc4c886710cb626244ca82d10c9a193c29c853d1bea05ac6fc82208e7f0cd41a28441076e16fc39f83f7126e196c49d82d11bf91cfe09c822703c60024034873f0f9e23bc168864d0ce21f1c26e85390f891cfe0eb85bd00e6014c0f68d1b0dee11dc35f88548beb0cd41a28441001a0c3c11381e303ae16f4004894112de25fc1bb813912460fdc03487bf00a607b468d8d170dee17d424f87768413089c0eb82090e7e25044b7897f02720a040f486f90d6e1b6449183f71baa01cc3d3c05301191cfe10482270cea247c4c881390e7e37541fb89368e7f075c03980530e8e07b2104c335068a11040f1800911ee23fc4818913027210a447983f700d237540298d1a811f1c1411381e3040e16f42df8009041a083c12285cf049208241f883eb00d2023c39f88f711fe1ec42cf805300e61e9c4688803122e1ef42f0864f089a36bc449c7450d7e217636b808c8f7b23dc2cf88ff068a0cd40198441122610a468782510f79200e2de82c50f791e9e01982650bce17ac489865b122d1cfe1db800d00120d141c4820f041a16f43d380730e7e25042cf805310ba160440188df0bce37744bf865d1305200e2cf85bd10052176019826511be200e15d87bc8eef1afc3bb85748e7f01cc108820f041a089c2de83b7006619f4334873f1006099442e894912aa14e445a485d80e616f42cf8053011a217436b864f0d7e113442ac7451b5d200e03985bd0b022154269837700a60c4404683bd1ba61b5a39fc669001a00241a28389044e200c2c088550b3e014c39f8ddd112d215648f85e112a91cfe33a822703ae167c029808d10ba1b5c2f086bf134223ac37f81590e7d200e19e800d0cd200241a28389044e0d1c019800b04ca162c24d880308d2193c44948038cea078c40188eb123e0aec2cf80530f79200e1a28335100618ac084844290071eac313851f02120ab23d5c345066a200a3d3c00d00120d141c48347066a002c6ea87bf0f562362047c207076e0034004834504120fac1c483f10492173c122820d0e0a089c2df8347067a0cd400580010f4e0c8c42a808f1baa1efc46cc67d0cd21f1c3e985e10b16126c28986270c52200e0758442811f0844107820d044e075c2de803300e6023c4a08803123e19a404889550dae178435f82650dfe236439fc2bb0415023e03981d70b7a00cc1bb859f00a6023c36b86d90d7e1adc3a286f90e7e36bc0f5839104ce09a423b8dc911bd21562de88f711fe1ec41bb859f00a601cc04786d70db21afc35b87450e7e36bc23b83908f4f08241f583f10492173c12282110e0a078c10385bf10aa1e9a49fc83d0db1224e4aa859f00a6217242ac00b0f72125419284bd096e052c28f85171be226ac6f4890a8f4f0edc0068009068a0e240f180690426083c106800b029e1e9c42a87ab112622d426585390b1617846f88de9135522d6108820f0c9a16042684893868a0cf40198467020a22d433489411126205a45ac955104a224e0298df290ab003419a882d861e0c9a3d3c00903c601a447b87b11206014c09c8bd48413) (ReplayFast.packedGroup 6 0x9440b98873040207240f3420190e60a843df8845001600242f081c711fe19e44bb851b0c5a189c35c82010b5222dc3f68065029e25bc027813907a90a863d589830cbe1c14150897682e70944048808f0cee19b43de86f90b1a05ca37cc85910522144150c2a10a3618c22c6c7bd011e19b4128858d110e07260e486fe8d6f01cc03889690f6a208a2c6c7bd011e19dc12880910066002c2f087d910fe0a8437c86310b1a18ac07788e30a3e16b43f9814f1312230413981390d6d1f663de82d10b82178432682510122023c2e385390fb20ff42d5862b054221ea3ecc7bd05a217042f0864d0a720944048808f0f6a20143ec88618b5621562b38626900b0b442e081db047223723ecc00900d21f64318851b10f51f66019820105260a8443787d910ca201443080550856027c68747bd811e19ec330867704a202442e381e710d2242c48b851b0bc218b431382ab0b560ff43da812c84a3023c12887050f7a20ce48b867b13051ef6047825103ce02442e38833108a23fc33c897709d21ef4491896f07fa0c1440148418e2a1e0e3c287829067023c0f385e10cee19ec485882f906a207e2e084e309d2241c48188178a721254268821b0c990946047809105ea09423dec5c109c613a4491897312de14e424a8317099d1eae3d589830cae25fa3d5c66d0cc226ea39fc00b000214e429e816a8dff1bfc4bb866d13551bfe335867712fd1b6627188be87ab00cc68d8d07019631a2128c18904a219dc336866103a60f5235bc0331aaa34ec0658c8c8b1b00242f0862b0b5616b403443d5868e0cd44d789ab0c62178429282a38b5218aa128c84509d6074c4bb4091868a0cd4128844301d202420b9c6770cc226bc0e4888a8123023c1288335068a110422180910402047c0b986ff10e505ce005867b02e621a42d685a90c3e053c0d1420185460aac35b4091811e171c12883fd066a0d142218091023e1c12048c033066a0d1422087ab04c6110c2db8201108a1efc4c188df046a1ed40ec881700e20b0c1ea88ff04d602421eac335068a047c22142018cee19ec10085e1023e245a100c03304c60624005858d0c3e047c4858513029a0f540ed82008b1b00cc13186290b5a16a408f83d58312002c0a588f7106a1ec446888ab1bb6014c1388d1484a3023c1d283a107461b6407582510c260bd409687050b1a19dc33d88351216245c2e082dd0c9a14e41ea458d811e1c1442288ff130619e42e082dd12ee193429c858c8e0b198433188fe8df300cc0ee88948db31be438286db00660bc46e4873f0cee198436c816f044d1b660c4800b0db6052c21f86d90f521f5c419882f04ee013c40f818d18d51b660c4800b0db6052c3de86d9103e0a2413b88a68db3062409a887711821b64466482d8bc218a240fc0331a2a34ec0618c8c8f7b074c3f9473f8312002c0a588450f7e237c45b813504e234540b7804f087e1fb2382c1e7087e04b438288ff0cf2198c4bb89830b82178416e86290ace1932382c6770cc219ec48b883512161784314851309d2240a37cc6f910e6071c37fc8ff0cf2072c4bb46f98cee05cc0e381d310fd1b6e0ed823903f905ce0b986770cc219ec48b88691216178428d86288db3178428986288d730a7c15386b790d219ec439458d89c625ca1eac4e3120d09461a28335088e079c113829d02dd089e422866d10b1079e0b9897f0cde23fa0b9c66d0cf6244a0b7c4eb09c613a40b7866d12de25dc35c897282df26ac4c886b91341023e382808f02e623142c6816f023212344bd87cb03ce014c4a6843f044d079e246897b03ce089e4d98675023e243a0f3c7cb01d6123411381d7006610fc131894d07fa239c2cf87bd103e01c404686d90d6e1be40f581ed04e204cc09c8883131a147c0d1416f8b1a1c140478173118a089c1a283350fee20b42468443088e1cfc3e5804f02de1b6c37c86b70db20234039885482df2314027822703ae00cc13188e704e62e0c684825112660f544b28073011a1b5c36c86bf0d6e1bfc37c820b02de079a39fc58d066a0d142468443011e1cfa416c009074a01aa35cc495001621022c6c08f0d7216341f08932900716a428984b70b02189a2c6c6b9011e1c140b9858d12f60cf419a800d000204944878ded1b86377c33a89a7136614e42f083230e7e0fe440186270b5220b2401c335001a144c41646b9811e1c140b9858d0d721fdc40183fd023e25ec4878ded1b86377c33a89a70a7226cc4ce85e10b56189c28984dd1319200e047870502e6163435c87f70f9625ec462803300121ef440f88b5023e243c33a82bf1366178440180ef0c560eac0344803844e075c13382ab110604d417187130d6e1be40f380531006253245ac11f1b851ef608587bc8d731f2c46282270182013c35c86db0df21adc36c808d00e601c44b2881f022a1ef66e187b585ba1ef236dc267044e075c0f381eb026a166c44189b3054237b40e589a68b1b231411381d702421fdc09387cb009e1ae413386db0db21adc37c81e703d604cc09a81390b1a166c441898d1366147c6e586268db70234039893307b6259235cc7f7118a00cc35c828d04e6379235cc7f7118a00cc00487cb00ca013c63582079a12032c6904173811e00cc0b987f7116a081c07782a9053a26cc4878675024225ea103c8b5011e05cc3fb820703b6))) (q (ReplayFast.packedGroup 6 0x1b163c686c490930c041a4430b85fa0c2a422cd6d0bf235ca41ac1dd1b5120ce48089190cc22442417c82f19a20334643482f819203546a648298bd2193a412c5ff0a1909860ee82d504c1208e0ee8260903f0df42c5481b849e352a40bc00502992056219880f8ea21cca3b4c7690f1a1cca1cdc3ad073620123a4c7850e91097e0ee825e8e5f104c397480b8916111a402c50109fe162a3ffc0110691185e24486168ff718fc2a547f18696371a3f6c5e704bd1f8e181858a8fb311dc21a47d3875e019a3e7c38b086d1f2e06480368f8f0e8422147518f1a1d423e2c4130c7e120423647bf8b8a170423347bd842e162426847718232100a371c7710dc51ee62b4854a8c2f18fc236460d8c1a185c2c547b58ba210023d8c0990752019a364c5ff0d911eae04c83a90f53010403346c9832e035428686c9006d1e8e0f081df00291db63ac876d0a191e5e358853d0d5511be3ac876c88d711bc19c846a8f2b170416b880e8c9f1704327405d83b6017411e81fc84bb077412e47478066084e109820f02091cbe24184468e131cbc195425d85aa0972360c77f0d811c163c68768811f1954047425383b2027c12946fd83b2094a36ec7970f291b4620680f3014d1aee36f86c28d671c843bf86d08bbf1d5c3c587308b1b014c0f543e18f2e1c22113c2bb04de0b9a100c147055902460658d0a811f023c0e8809083f7057c26940918122023c1a383350b1a04ac48581fb07ce16ac21c83e5134e198c4d785e10c56189c10082ab0a4a121c2f085c10c9e0f8410a821b0df908061f487c70256242c6d6881b0402238c15d85ab0872178431582670c4e17041f389a7046e0d1c19a87f3013e1acc243864f0bbe083c02788c1044e0a9c35d46b38b5610e42f086270c5617041f48347066a00241cc806503b60a9c2c58525092a121c1f041fb812212342c68949012204ac48580330d6607ec077810d023a099c154881b0f8e230411780710b3e014c37c41fb8d66023c0488347066a002408e80e700d218c40ed823b0b5a07ec0a186bb828e1492359c58d0fe62524048812b121600cc38287450d66238c0ee82630bce0a54133826511820ae4112859f12b207aa359c0910b1a252438284870256242c15d826d0e8e1f1c11785df013e045c40d45df83b211cc0198d111a1a338c6878353080e0dc439881170d66206c39280f5065602342ef86dd04a61aec386474787e624ba3a2c00904651c1602881270f8d1636048812b0b191ade3fb865f0ffd16362c68091011e174c487865f122e1adc2d484e512051bfe03a837707791ade479848707ca0034004834507b60e2437f458d8122023c1a2800d001219e435b85c10bc208042c688e705761c141f283f307b625343e58965071208bc03985bd06ee121c32783e104361bfc2bc85ad09a623141888269112e0ef239fc7a30e891bfe2e085e1068e0cd432783e1042a162c24a848d0bc21bfc31347058b82163449946ff9bde149237ec33d001a000424a87b90b160f0418f43e18bc217041a3833d07c11be63a381ea8d6f199c33c808f0ba626da048c08f0d6e02442e982428db316fc6ff46bf878a11a235ec3950b151ae62d485130c4d1ade0e8808e8c9703a422145d38b7e16361238dfe87c3193c12882a185b61522121c24312ee269c33d890a848737b4121867711fd090e33c867b12ed079e2df82470ba506fe2df85d2822302640324091839a023e08882a1011e02440df85e103ce211447f867912ee170427184e912e6205c4b742278b5a07fa0f3c08f0cf602441508111037e19dc48585e1105d06fe382883281230494048416f81a63212088c2a10122023c0f382270dfe1eac12185c105a20f8404a81110b1a06fc11081db02dd06fe150808f0dfe1eac04881e705a204440df85c1068a0cf4005800102d61cfc328864d08d216041e284ce87c30b442e08243012a0f846fa864f0ca2161439f822087c30cd400683d907c20c222c6c5c1068a0cf42bb857b0c9e2374234420185ae08021eac6bd0df907ae0eb81ea8543049c04842518b82178432541c98fc619e43f94091839202420b9c4eb125d02461288091011e0a8433c8663135e1f4c0b983d512a905ce118893b022e04841ed88250ffe072c0b982bf00a2380c44542a18122094404785b7122e1ec411b82a111ee163447986d7022e0f6c35f880b11f605cc3a2845b1b5d18b62e187b887ab0f9449d42a187ca23ca128c091091a023c048825107aa121c2f085c10d2a193c16b82db054220d433c8850854318b42d486270a3e1adc33c88e30542226a35bc4eb121518b627584e913110f562f085c1090e1a54327864b05ae14e435b848d10c2002442a85ad0b5201a41ea884d09b621221eac00b0b5a16a40a786d907aa18b409081cb05590f562d485ad0066146c310887701de1ae402783d48d73138c3f842518392094235bc7a909c61f12150c17b10fd09460478251054219bc335890a854326ac33c891284a3024404781cb0542094442c87cf0d6e244c11a893703820f94451895102420af470287fa84a30244047866f04a1163647983e507b623dc47d812100e6023402887e284a320d42e0881f09c61604483853909a2086c12842a190d219bc4434251890e1942100c03303ba17ac13241c9825602420b9c07300e22052048c08f0122) (q (ReplayFast.packedGroup 6 0x1b403381db1b51388e7118e2515ee13a457f4e2589ce13ac57c4e2394c629942728a5e9c4313cc1aa87028f7318fc3dc4e1f81e211a270ec40b0869386e20383530e4d112e1eb831e888b1114198844a9c33107c07f846884c3102c1304e178e620db20c3c4f5030d14ae104814a8a47148c199852a9c2b107c05d4161802a1e8c0b082208bc7178c2f283489c270c944734e11859218da707c00502a11bf62f086890c4d17762ee86fc9c1b175c31b4e0b8b3208bc140858c9c131974703c2c105cd381615f82e69c070aa402e4e0180e21e9a22ec35306d6177c22e48418cde08c42e5884105cd37fe1ab836f1bfb1cec01d4df989f2149a6fac5e10c9d1f6620387d89be7104c1b483489be30d542ac836e9bdf225c2ac8ded9b861dea2adc47b0ab60daa6e5c48b1b9537ae2f884409bd313c42f885269bcb1c0c3b3850c9a9b35343e24de3868614926f0c0df0832110a6efc3430885376e24088ee9baf030421a48b7872a0e8c27e409b876622da04ac09b012a0882477c36911dd1fb637784f5032a1c9c20287ed0179028e37786c509ea065439380370146061a195c32b0ea610c26eac0db01fe1f124c6c52b0a4a178c4c648a391461cc239dc6d50e75374638187309b9718642204dc78e3602fa481c4b3033a0c3c48185249b871c8439a4dbd88161c9a6dbc01f17ad36be27c854a9b5300fc1104907920e02aa411c5e71045369624a858a9b47107420d8d369b430d7401c4d7387920c7a6b6c20907f934561d48d14830b13d40c249a7817a269c05c4d55835622526a6c2d5017934ee21184211a6f12a4257858a9a3b0e8468ac3250611344623f84409a1b0d7c3814d078712162a11ec23d03f9339641d84e91269338e2098ca388fe110a607c14100292e0e2458440933b0d344ce4b818662108c2108411916a0c3a207c40f08220e44395c7410e55239e1a683a90611201640288e6965713d40ca81871b6e00da58fcdb30079265617f8994937700b411049b785aa097a4d9c3bf071126be1a7861f076211224d5c4f911cf00cc47349a785aa1c6a4d0c9610b15267625988f6932b13e443d499186c203cc01e44fd89fa263627d858a9313030c36849838296053425881fc92ff0c540d284c30a9125ee0c688c589ee23124bbc2fd069a0d224b9c4f70e4d25be316854892db0f041c4496985f60be436c495d869a25724a0c361128125961e0896180860e224afc00f02992576259830a92ab0d7426381ab12a30c543598894928b0d3c25884ab12892536307858a929310842c54947869e1484424c61f0c1e2144424858a928b214422384430c1e1af247bc4f9033a23da4a0c0f3007121be259886e92770c2c1848349095212bc1bf841d0b1524de30c8520924f1b1401b492389660c3a329c2d70bd6194a48fc49509a1246e342862a922f0d8c3c5489786b6225a489c32d06761492487c3a9061d242e27c88f6920f1b8c195490389fa13ec1d3c397074e162a47fc3cf011123ee1e4808891ef159c29248f38b5618aa477c63f08cd098606380a6810717b4130407f80fe020c00a46d38dc61b4c01c48eb8b5e0ed2473c3691b79185e1a1861691bf0f1418e48dd8d9e00ea46cc4f50e4d23460c286f38de61c22466c0db0f8923262438468918b06ac0c248c1880e1c2245fc12f002902a620580a8916f0e7c2c547a981b61ea245ac4ad096a162a455c41f0c2d229e2d184950971228e366803891371b7c20580aa912f131c18a4535862a14d43b987228fdb09340c347c5808202e23d0c34b075e0c3a3c8c10104411e3e27a8702812f024c04b82208f1b0d9c18f478b835600ea3c2c415082e12b42c5477f8bd60b5c12f477d801e019203ec5c500f91dee1a8836e8c2f0da430b46ff8b7a1bfa3b2c3650ec90eee2de83ba8eeb16f46d745cb8b6e172a1dec5bd077918e62dc86388c6f16e431b476189b6368a0f4c1d703d107b60eb81ec8e3707743f6470f86d21f12375c71b0dd5082e3c2820a8de71c3c37946e58e1e1b9236ac70f0da91c9e3c687268e971d843a547418ec21d02373c7610dcd1bd63ba86f48eb31e443c747578eb21e82390c77f0e411c0e3c587028e5b1e2c3ab45758efa15d2395c77b0ae90cae395832a8e531ca419547278e4e0caa392c72d06551c0e392832a84171c0c105489586ba00ea0fdc5c303f5222e2e08dd08d2b170434a40bb806602ea05bc033016d02f601980bc817f00cc05f432385fe0c8a18ec2ff063909960ee82648ca71704329464d8b82193205cc03301710e26180838886130bf418446518b821942025c1e1009507f60ed81fc89a7170c26948878b86369226bc5c309ad133e2e184ce8f7b16746d044d18b86134226ac5c309a90c7e17f831e89370c0c24d430f85fa0c3a186c2fd06190f462e283d0875b0bf41d6457f8afe1ef2441c6970ba505ae266816a90ff088404b81f100c90eb61a583ad096a0c3a3e3c48d0f8d21ee1b3834890a3105c42847c786961f1a43bc41309061afe1b286be90e70cb419c84428ee71d643b9486f86960bf41d0830e8a6f18d429b48699946005c607486586d2104c24184688d971b2c387873b06dd218623c837090b30bf41a583a1061121562ff84348ef312143574701841615d43bc870090a310542c5470784161c6c38346e18f1a1b82426c00f00d1) (ReplayFast.packedGroup 6 0x1ab42e8864113760c7c74583209e9b26ec7344eef83363bba7a5c4f30aaa142a7a4cedb017d3d1e38d877f0d593d160d786410a8d3d0e078812c8d7b0e8c35e4ef983e63be27a0c4910d593bde06f8ef69e7f12341d2844485270b34149871a9e7b03a42224239813212340748445025a08e40364f2981320e947944f3b860604c400a4f3983b601a279bc4e9145d3cd62d484be8eb718e43ad847c9e6703ac2224f3183e201b21b5c8d90e66157c1b54f2f8b8a17042354f2d881a2362795c47b06e53ca607480669baf17fc6eb4f2781ce07cc0364f25880e3af475d4f238b7e1002790ceab00d93c7e0788e4e9e3b12740a84f0f87323c3a724c3a51c913c6e1db83129e33101c46c4f17834a151a78ac3bf0b153c4e1eb86a69e2313341914f0f808626ca207cb8b1712103c687472b8262126a1c8c3770e560e42786c6450bdd3c2e00781509e130a940a74f078dde0612782c1db03be053a3bcc63f0ef10ec61d8858a9e07038405e4f01881603347394eff801e052a724c1f31c913bf62fd850c9df7011405f4ef9808203840324ef7883202ea77ac1db03be0542779c17903e2054a778c40b019610d2777c1f301ce3bb617a82b69dd70cc41a185269dd3102c2038bf2988f11d423d8c469d27067c7494ee7869e14841a1844086770cb419d4ee586a610343814d0d880e13dc6864ed382f23b4a771c1e103ba02f2770c47906d93b7e248812c9dbb010407081f300d53b6e21189489db31ccc73e4ed781fa22fc43f4ed58026052a769c1ef02a537662d88dd89da30abc06e82649d9f15dc2c084bc9cbb171404282208a6f0d3c31280eb0e5d0d7e1af85369c8316a425e454386b21cc20abc22d02ad09461288542908306ac42040a78196029a716c35f1cb938067208e2c8c8708a4700455b86aa156a244c4890c851f2e0cb87ca91ff00ac47f459584561652754c2c11d5138ee1ae83148bbb123c71d42c5858a17724d9c41b136522ae07f88aa84730a7c11c4e038b5a380a19dc33b0a4d3a4e1a78e929d9b106406f84469d97036c07e8eb5059a04b2764c5b1096d3b1e3998eba85430a842a24ec583e622fc04b80649d870d5c75f4ec186a20c52688c4131a2132ae07f841f01ba02e2213c4270e05305e6558c169d7f157c1b74ebd91b21cca75dc35308ea0db23f1c3010fc50d6620383590e053756231864e8f8f107c6ea47378832037c3e3443388660d4c3a987369957005c6554d1d889204842204923869a248a05ac34b1a39020e05a808287f70f141fd4eb986c200e275bc4071a1915362af877a8a8f153419d8546920f093c27b89069d6b010405b48bf85fe00b445f465181a2033c60844b9897a0d3425c43c7878e11a2183c307096e0d3c1da45438ca21e5416882b28a7f14fc2a183488c07176c30141eb8b3a07aa759c5b300c208f2758c3a503f93abe1f780649d5b166c0f545958b2a07a211cc2391d5716b46ec4e618b2a398274ac0331d293aa632e8ea78bae18e2752c67305d93a8e169854a9d43066c0a84b1f8dba18da420c363163e23123fbc58f10811aee241812c814f102c05386bb006d1f5e3eb84eb0fed1f4e00487d2843f087c0d84a798ace29e274fc23b0b62051c0ff4e9d847e07f274dc23f0b4e37624bfc35d12fd3a661a38335033a149a0e4c1c90fed3a5e2b5861b0a4d1da63b4850c9d2b0b4c6e44e938c4a149a321c643020611b2748c5a303cd3a3e3bd8e710e613a36311858a9d170f24266822091bf0d9446f4e5b878a396a407c80f08693a2665a801718413a1e1a080149ba337441b54d6f996a06446b74b1d800a2c741904495892a133a742c04501f602e2741c1f302953a0607382f7056d029e06580a68d8f1b1c01b4e5d89ee397273fc4b10956162a73ec47506a60dc26f1c3311bc539ee26583209cf30d542aa83708fff00cc21182590ffd39c61ae8e709cef0d541b7497f8d9a1c744bf803a9ceb05340a9813103ea162a739c4f5049e241a738c71d0d9a0c4c01c83b71c3d39be42884409cdb36ec7054e6b80920e223b2c2ff064a1d92734c2ff0ec9399e17981d49ccb186c2914dcb869e372a3d3c2290f4d398e03a87749cc308ac2e549bb805626ea72fc6d10d85397631a85329cb7104c1b284669cb303243684e5780fa0fe253ac84d02a121ee3ca8a7487230ddc1c847378e6e0db2380c2ff10f5124e24987009cab158c1b947ff8ffe02f24dbc0bd136e02e2729c35d062539461ab836c9c9f10644664e4d86960c3a725c6250c4612da724c0ed00d9391e2c985ca9c8b10e42d586269c87118c16e86508b6f16dc11b807104153906141828904ee2a6a533ca671c5a278c13489e69c5b299c136827314d129967168a6509be298253cc19d1bf129c65b58b6114f22d141a9803894cf2794533827f14e129e65a58b6b01e62d1203dc07b14fe29bc1348a7880f701ec538827514d101ee137828114cd01e603c810480ef01ec03b80149c7f03a41d7806a9c7b0d5c01d4e3b81d6187422246d18dbe1b4271cc5651bf138de04080149c6b0d0c19c85c30b82153a2bac3d50ae938ce22987748eb71b743ad415782ae0baa718c35700792b1e1468273158d38be1ab836e9467138c5194e2d89d6138457e4e2b8b8617042a24e29807e0192528cac51436027c5284e27932238966da86d09b53)))) (q (q (ReplayFast.packedGroup 6 0x137457d4a6195ee297e5308a5f09c22bd252fca5f14c313642738a609b87149c25b46c989e61b226dacc0f1bb1328e3bd8dc31ca50c2625c83088e071b343818039080a387a537c8970ab229ba391c5570e452c866d08e5308aa0db211dc143047524ee1b28765064a24ec0168f9911bd2a86247861908892a6e2af8c1486670ccc6ef4a959b421cec7c34a8d874a328a4bbc4f906d225da4b9c9730e652a267108e7894ff08242014a6f9b8638ba4c4c9891b6a2502534c41f0d7d291e243841f1ed1181e738834312fd0e8e1d18d108513181c523828f05122a92523c60714fe0a34534460785060a1c13f8a6e847708ec755415d82ba38fa302c6050ade181a176c23f1d610ba60ed823b0441080e176820305d1282e3468f0293eb27d4138828b0512282a4faca4713ea0a3c5504a4784f209dc5004a43851609e454d4a4194822a24521845b152929065468a4108a6291a546c45508ae2a32573c26b050a09f45504ae395ca2b8c5908ae69aaf30546ab818f19193dfe1c584309b4b0d2c6d24ae58c662b92301c2750c05390617e8e4084730e9411c4f3f8abe37fa584c4ab161135360208d4c83db167c0f64ec581d23cfa73ac0e71d8938b67828e7492070d344814723912e131c71687229e833dfc5794e27818e389a654c32501320ea41fd4c159952005c60a4ca781320ea43d44c1386ae228c1b649518c7e0da42a58545034a130c4a847b986d21ee216fc64905e20b7a585c2fb1e812c26098849b8996126a405c56b0c323bac4054b07994e005c6094ad7864a2572414c545054220a2569cad3160e2b5c3398b0a960f19643338ad495a72c1c569865d16113ece3598e529e131c747294f079e120532781c53d05b61932591cb2115c62ba65908b2295cb2ba45718b2115c92ba632f86670cb22ba2591c67316452c8633c866316412b9632f865715c92c863378b209c7f0b6472e4e0181e609846da8da081c7106407184429bdb108c78149a190a22682405c619101522de1d088b7095e12a44288dca92770bf4000893a9b4b0ebc6514c7d883610741a183690c7e159471c85250a8a18546d24a67890e39c21cdc39b1bd9280e30d8e388933058c24c84d283db08a402981ec93ef299c7008a0313ea09ac4fb4a0384fa09c45014b1b98fa38fc56e8667163538fe332867d15d531f633c86770cbe2b82635c1f302a113ee6528c6b018e31f224dc4fb0935112e1f5844a9be73c1c3674ded85fa0d2c6f94b91869e186471c4081870a02040254b7f9bda3b02594c4f50d91109e2138b289683157c5994b29802e2ca2379cb330a0616142bd81dd03b60bd45a0819b01d6189c15746ed8ece1bb40c340a186ae028c36784f5032a00dc01c809f01421bcc0c3442786ae2ccc0118fb30e661cc421380a31dc6076c0f08b8d1c7e007c5bf44278e0a1b1459981e11f6a109c3f6c6c506ae065401b80c10fd9109e1ab8b331722065427a855f006e109c2864fb586ae028c5994fb39d862cca7d7c0e901323eba599cfab16662d647d58b331f63005c59b4faf874a01b27d5c0231f553eb60ce84bc9f53107c0ee81e11f513eae00e8b249e6718947994e778e7239da771c0df1dc52dce27c834f1be52d060ee81db05ea066c1564b3396662d0400b8b729f4f07740f08fa696672ccc00d8fab1f462d427d5c01716673e8c599802116493ea607f80be9f4f037405b4fa58e66153273cc7311cf13e8e0ce81df03b612cc0a84fa1869e26527cfc63f090a1ab27cec79b0e920ef2301c59b0c053b8e20c8ee29e07010412c8f029f37012445a4f99892e134276cc4b3069a243a70dce1b1db13b9e2b588b69bd70d2c1d68e4d093a12b428488511bd522de2458619069e3b9c45b85209c5b1dcc7164f9780823c0a7cac0410fd93e4e0c78195191d3e46431813910f12d360c8818d1aa52d2e5a68b4b04413906181832f0682149c72085249f1f030c6a04e8d8b8a0ff2103c207019203546874dfb817e02e406e825e8c27184c746457d8afa37ea4f3c9e71b92299a4f3c9e3017a279c38d828113e1355e0ca8d569f1b039c0f982ac9aeb0e74021806695ff299457f8afb09c6298a325c34f0c95353e07386251e7d350e6a180c901aa353a6a1cd43019635d276bc0e91dad3e2e15280689aaf06446ab4f8982f205dc1104e49813239227c3c35106d9059602480bc82c305840b282209ef706447bd4f8384223e0a7c2c0cb0da13e0e10781b0988f04ac0ea4c41988e30ec23c8c40935f003c426811900d526861a789af0892183c4d04329865202aa651c41301d2328a3ecc5fd0fb10fee24383fa9f030d546814f7f95e219cc5674d57831a355a7bec29500d53dee0c68bfa9ef311cc1b64f1789863c5a7bbc2d10a953dbe0d68f6e9e73078479c4f7581c21f127b9c265055d3dc60ed81df02953dbe0d782209edb1b7431c4d4781aa03246a34f5381b63d4a769c19b1da53dae06d804104653da607f86be86bf06ac1af4f6786c21c0a7b2c209029d3d8e0cd81d49ec303c470a4f5f8b6208f27aec40708613d6e0f9877c9eb3003c0354f57891a3cca01ec3571c5e1cec01e4f55819e035469c4f21813203a41d28f211e7d3d4e020887e8efb1df47414f519bea152a7a7c0411e513b5e20c8e8501d200cc20c88cd00823b5a745c5bf0b821aba2e8c3670d62) (q (ReplayFast.packedGroup 6 0xa6e3c98602852f01cc41140af815e0b5414d423b854e08ea12ec29704b9115603a84550cf6190c11887150f061d242b8444587421112365c6cb006d15c61dd85710b952cbe4dd8322964b169412240d99a1e007c64240d781ae007c06c47af80aa01443d74aef964a15dc12247938f262b163c18e6094bb15140b3854a93330d34259852490c32bc452e84e115dd1e865688b0104de2b123c2c63f0ad223bc1ef86ae8c9712642698303002917161108f891b9a058c0a544fd8ac60dc21cac619069e15ac0ce8ee70a4e3bac25884fd072a372a22fc27513c5105e2e28f22806b00d45f741119cfe010c08844158c3607cc0d08e8087671e843f883ad0f090e7e20b85e3089100d61cf803517e203545f4801f17a6192c5988b2f0342008c4cc8bea873f030400f8bd3006a2fc406a8be9073e00845f38b31165e0bd4011819b1dde2fac12bcf8d04ae179c1d98626873f192c0cd81f31d020bdc7c685e716622cbc0118beb04ae0e7c30688b5026231aa01ac01f17a6030422f8bf50abe008c5f587a11b4a12745f98353082a2fe443087330e0a00d428785f10bf62fa4777864b80422f9a20ac02317d61e841a583af16622cbc2478443082a105c6d1445f869e2cc45978099091a3ebc76283a5151a192c2d6861917822fcc202885117f208242b1847907fa0edc22e845f194618d40788bed17ee2c2411c4da3804222d45f34b17962a2c5c3378ada9b0f0e847ab4c678b4e100a18ec5c50b860c72609c5671bf11446288851d0691253679c8851069e35d44a6844897473e2c03349779b4625da5bec18f10f12dae420852696cb13d40c7850a96bb269c13149e1908206844f04b59834231aa5abc6090c2a1f8a5a5c4e91221210630886210fc518de2d681fc8ae70634420456f8ae61e042e5856f0ae23e7431b45738dba374c31b857307791fde15e87f692cb2c244b2858a96931d443938de908692d162038f66886711d42038432830b06540d58a1d0309118623081a50c66152a3f6c0410fd92cee6d0873b0a992c96348864c9647176c12942ef93fa014c4e0425783e63d640358c6b1d06010c01f88b51f120bbc12b82ac94e338944a0439d808603b40f9839d00d5133601684cd0641209627a81931049294627c85671d25286e23d8e5493330d3449184b307660e7c63584fd026214a4308858a8ff70da42b287fa8eb710a432d875a927f1a146fa4643846238122c9c2310b26190c49f858c848b09140df497b8b360a040f4439386ee014c1c9482383da24fc3d3479d883a119a3a5c45b05962bf4753874b0f39169e2d38e9c84bb02bc12e41ff8b4e08fc0ff4087810e38da14dc29b10451e8e7d581df1f622d622c4c2fb1f3d15fe7d68520868f13cc1b1870884c306ac6ff421986620c2a10bc4df1255077e50d80b683bb0fac1f286b0816f2d845a2835703be2d7405b81dd0d9e1ccc01d8a71007203c47288473016a0f145b2846b08f62df431f81ab16f107760ef8b5d03ba02d45b241dd8dc2083410a8219042e2d1405b8b4b03be2d740ee847308ea11ec5b58b7d064a32a446f83c516920984078846b0c7e15fa0eec20d042a086410b8b45016e2d2c0ef8b5d1666304c078855f064a11bc0ee8af10242294205bc3571dc63ea45b28b6b068e1d4405b80f100721b343988eba816f3b8c5b28fa916d6101c23a8b3303ba07847d380b71bae2d5a1a3cfa916d63b8c7638b6483bf0c4459982fd08de162410b81df03c2134c2af8b4512f61e8c1a3833d1332131c5bc8549034a3cfa4bdc311042e086401746f395ca2c8c576446f8de62ccc237897b032a2d424bdc46f031e2cca379c46f03122cea2efc97b1b66245a237c46f0de62d82237cb250bbe2ccc2a88427174612747a5846f1ced2e8e5a88f05038a3bd2592c42700362c922efc5df1746109c5bc4b3b83a23dc250ecdb31c79177e59985510ad2286c5be8b61164a2d1400d835709ea2d442ef836e9437109c379c0171675177e39986f30e0a3bf45ab445f86a611e41b885df08bd119623282dd010a193c2c183d093b328744ec84eb14352a660bd8a9894470c0417e832f088e0ed227dca23145613ec5144a23944628f43388a36944719dc5114309861212f257cc2d10c9d17a62f48dbe95eb31fc65880c718d92b2e1048e229293361c2528d5c87f33e5c6f68948868f0d1c7434381868a0cfc00a404b8102012c1c083f8952f2a5c06580c718f12a5e66b80c31a71278619783410a511d6e2eb845705961d6a129c2c304a5277e22b82cb1d4d1f9e3f387e90029276e4ed89e109ca277a518ca3709ce28c23b0c76115e929de5f88bb50192304251dc32d066211b2417c82f160d28e601683671e2128d657c866b0cae28ea511c66d147113ee3358a34840f04bc0a6416f82de13ec10380d11f1d13ee0b784fa940f27ac5038279144509de13b828f04f629da13bca9704ee2b2a57ec45b1cc52bee57d884518292bee2fe85fb1b0d2be651c8a3d0cbe28fa51aca3d0cee28b2519c2fd096d277651a8a3313ba137c4ef4a3389d628ca51ac9e1146e138451a47618ec22bf42728afa94c712746ec8a6295ef064c64f416f95ee05bc63380cd18e505be062816e95ef033c1034af595f22bd426f8af69bb313a4272885294c7215c4d484e7131d2986217842d1285297e52f8a6114c6) (ReplayFast.packedGroup 6 0xb3c7bb4d618276358271bc0711045389623187949baf0bf457b8d81891a024257bc01100ca0fa4035418d996a06346b0489d86060bfc44e41c7838e074c17a81b31bd20bf457b8d6f8aba158c6c04af785fa220457acd6f032a2bda531ca631c4922f618182fd002612ec25b81f5029502460488af4910f221c45e89850cae260245ec6610cda26f2443c9b51372196c4be453b86060bfc29d8886826f027c69f41359f2204d409b88bc9ae331ac4de8669130131ae33a865d13092e5e33a867b13692dae4c389b50cf626025aec0531a3d2d364dc865d1369222e16e888a934b37a44c3866f0cba390c4dc498d8cda24024c3c66f0cea25f24bdc7cd0cde1eca450c92d03f620ea44ec539099d223e18182ff16ba242243ec99f09ca261a425c12b1d39084671f8211135121062e085e10fc51e4e48884db120915fe112897a89a7014c68b44c789c624d21adc2fd05fe0c9a0e7c793111d06ce26981d1039e134c1ad85130a2e0bfc18181b3099e21046f4852903a61a5477a84c709c615fa34acefd10b515fe4da82851221131e17e82ff1ad6131c6b841cf89a60d6c289851705fe0c0c0d984cf0afe37a474881cf1dcd15fe6f4852903a63b9a294c30305fa004c29584bd8b4612f21adc84105fe0c0c0d984cf09a60d6c4c382fd002607440e5884f029a21f409b8b4d191d0d6e2698341065e0d6c0e5852886b7134c0d9851b06b60bf400982ff029a0c9c2e985259252136c49a435b8aa20d6a269c1b30f460bfc18184cf06820cbc26985250a4215fc34a898b09b613744d485d310a51a5626c884b09be174c4c7457f86820cbc0d987a309a61494290830305fe133c4cd8987109613942e9899e89a70d041978de90366134c2938e410d2a21041808e7f16d615fa34ac2ff0606133c17e8b9b173e131c2ab899a8aff37a40d984d31c8215fc32fc0131bad173e748814a8aff0d041978de90366134c29385e705fe0c0c2678e790afe398c34a85cf09be26e22e7c65f0b9e23a40dc817b11411a564cf865f1349173e32f8e368aff37a40d984d31cf20d0419785270bce0bfc18184cf1352266c4d888e50cc624340bd889d03720842269c2ff0606133c17e8c6b0a3e168c72a81c3109626a44cd821189c6214a0d9c1b3066e0d042b38e2b065e0c0c17e82ff0412083434a8211048e173c26987e3131a15142f0857e931b0cbc18182fd06023b5425e898c8d2b0d0419786d9037e168c290420d841a15ec0df41b3866e0d042b38e2b10820cbc17e8695098615242a2877f1d9e138426f84d9131e215c47481b30372304c4428b9712213b3e19b85670d2a130c42083410a8a1dfc2a48e2b065e0bf44d488e509b6138c4c58853036606e46098881121a2e5e5b5826b172d358e49a8d5b89d620ea34ac2ff1bd221043d186950ac60cdc1a085671c56358c6ad8b6b1b45356e19782fd11ee356c0108cae9ac737a42b38341065e149c0e38e548d2b0cdc1a085671c5637a4197830305fa0bfc4cd81fb09a6298c52e898b16d629e474e8e551d9e121c34a4b6b86820cbc181800d066e21242f082a2908337a41a082fd066e21045b58b9f1ab3159c7154b6b85fa0bfc5cd85c10b7e170c263899f134a198c17a890890832dac77081d110810d6e17e82ff06b6358c26380211ab1358e17e80211ac53b9e77d89a286b70bf417f8cad196e0d6c62b4841833e0d041978b6b08de210429482fd060612f42d182ff0ace133c7734ef5910a21f4271882a86b713dc0d584c706b53b860cf8341065e2dac23788410a52159c0098ee10a560bfc18184cf1de93bf641b866f10ad3bee4cf866f12113bd617e82ff1dcf0c9c41d893509c624b2770cde905fa0bfc74881cf1d8f0c9c758c8f5126a19bc49c4b6b8f462daa755c5e11cc5395672a89ad135219bc4864e9d9d3a25f44c0866b12f13a9e09089809d3b3a744d6867713693a76338866d13513a1e2f08e631362198c4d44e81917219a44674e79911a220432f88849cc7398c3338679137139de73b86670ce626f273bc9b10cba26b2731c9190cbe244272ace55122a19ac4884e558cf219cc4da4e2f8cf225f2425c30305fa212c42784e709d6261c717899e90970c0c17e84df09c2136442b8e2f109538fe26f8e3789c2215a717c5a318d52d760fd8836851b0cfc00887e5051a2d7448a4e259316212c275898e9c4313744964e159c2a21ac13888ac9c2b09ac13488629bd338546f48e1f803a2ef270ac0231bd30bf465c801718492dae1a0832f033e2daa6efc5a9096d28063f288d304f62452063cc8318e2031c66349ff93fe27f43358a00883300cc20c8fa09bb3037407f8e14936f07844db477d83e60684073877c9baf3a44295494d81320e94074894c9b9b191c6d741e183c2012473f4dcb81f63bea6d9c3531dc134e669884771a5d34ce69c84791a65024600f80911a49368e52e862d0a89343e03a88229947170c65149b38d7a26ca651c5bf15fd25de0b789d889ab25dc1a6830a892f134c26a84970c920da42a54ba380d22e8c74d4c6b897a067425b453580462eaa1adc35b0a692fe62f085a10d0a18a25fbc43f11e515c633885708c5f179c3174b318b4612da3c9c8a50cde228215fc071057e130237cc58f0cda172a321c229009e166c14686f88c070a7436d45718852181216ac0730f4d))) (q (ReplayFast.packedGroup 6 0x15fc4a583770a0a1bea1eac1430b2e03946f486750ce6041c21281e308ba230c4bc83dd0876258c4a58377071e1d0c1ea8e0b07ea1f2222ec1430b2e03946f48675020e10940f181b305fa3a242f981d11062211c0eb843b07ba20fc42185bd06ee0e3c39e87430eee0f54250857e8287039408381e3036637a40a1845d0a56264c33a897109770fc4494445d85fa12ec4c9866f131d050e18182fd087a050c79a82ed92e219ec4c7414386060c042df852b12e219f4334898b1d3a265a072c1b305fa039425d81c706060bfc482845d02862454176883703f6220c3c9890885db071c4828143122a06cc17e845d1d1211bc072810703c60c0c180859305560bb430981351729164e0e38b4b05fa03940e38143122a078c083843d1202164c45681391aa606cc2d086290bce234c0d18e148b27071c0d98de90b5a3a6c31489110bc20de63308918828706cc17e845d1d12071c283886b028624440e285928287071c0d982fd08ba3a24283886b1bd217ec072810703c6050c0e28836828703ac17e8d531d3604e445640e583c6004c0728143038e24140d982fd1d123a84176c2a9054a2454283886a8287071c072890503660bf41bc89151d12141c43582ed122207d40a1859389d220da0fac9050606004c17f814f03f607d2176c37901ca041c19f832f0026164c22085a505da079c0a7459385fa37a40e38379122a06cc74485fb020e078c008843b11f208241fa88ad0f6601a45ae445d838e117448645058e820e3a22ec1b31bd20bf46b7437981ca041c0f181c7036637a421e890106f22434332867712322fe44884379838e241400983791222174c7b24379838e37a43308919113a07d626d890881cb041c0d9830305fa03946ef81c7036637a418182fd03ea2cc472a41f5838e04cc0d98de9122a0bf474485f70bf61544212833f065e0c0c25b8dc50b62168c47c8441115a244423986570b2a1bec3a0847f071e2c1c434837906ee1172072c19b03c6041c07281c703660c0c17e85050b2607d425b4593922a37a400982af02963a4448886571b562462282c30305fa392a083c1e3038e06cc6f482fd0026041c28289150c620aa41558593029605442d488031d22189c755890c8b27071c2828915036618c415587a510d514160e381b31bd20bf428284bb120a25242fc8e888a0b164c6f485f10a09164e6f481b305fa2bec10480130336197c0a8410783c6041c2c987551bd204844c347559bd219d433981cb12f21bf61f889308b2737a40d982fd0b261bf42958e890bf235742528b7c8dfb37a433781b305fa221474485f9031e35722c9c2fd1bd206cc57d80130b2622f478345938026164c74887548b2737a433781b305fa221474485f9032a32c2083c1e3038e06cc6f482fd0026041c3f5863105520aac2c981510b52200c74386268b2706cc31882ab0552099c6f482fd031a2214431867b0cc621d44468dad0dfa201c2d588710b2604743d647eb820e078c1628de88fbb264c26d8ee68fab37a4282c1c709a70bf417f8ec6897f16c425f43e39bd2071c0e58e54858b2e5c753410783c60b142828393020e0a9474d41078726232c08381e7036614ac4c982fd002216944a983e30fa2134c5d18053094a349a1f1c3f71271041e46581b30a56264c17e885b027235743ea8de9067e0bf419b83f513020f8c23b8d5f020e11a23eac4d307d624e2269c7d105fa00444a98ba309a514ae18182fd0a550e4e0d9830305fa2cc4099801313260824465814f0b3a1f544c083e712a60fd43e881ed0df61d041ee839312d51f566f4867d038a26b2282c0130a0a197c3aac20902a114ae2d184be8a0b0b1444481b30f490b160f181b31bd20bf400986310b42189c2f382a905561d543b681510a0a0b140c68878858b0aa415580130b421db40a882fd058a063443142c58cce0aa415580130b421db40a8826705fa08942ce852b0f4a22044338883105604d46ae81e909ea1bdc28683e10ed60b143a98e1c8f4b0bf40c6452b85fa3a22282c1e3036618c415482ab002616843b681510c4e178417e888d119e14ac4cb85051ac11db61818a328a5716840d986270bc2078c31882ab111a004c17e852a8eab16840d98627002618c415585e11bd20bf433e8669111a14ae4d88e89110614ac7c941e3838e06cc6f487e50fea1f543fc81e30cea19a43fe88010b42178431341e38faa1fe40f182090fb9078e3f787d50ff21fd40e387e5036637a41a0832f05fa0c0419b801103c639e43d280651d9e1ff431885a1076a189c37e87eb0ffe179c4008053055a199c6938d251a16062420584350eaa13d43b64ecf83c61f543fc87f5038e1f940d98de906060bf418085f10cba2bec40082b11d1237742fc85a51a4a014c3f54e798faa0fd43fc47d58fea071c3f281b31bd219bc33d86630ffa1fbc40086310dfa36b413385ab0b5a1f543f58ed50fb91fd60e387e51bd20cfc1818301002239e476787f90cf6198c33c87ef10021fd421c85c11b5a178423787eb01721f5430987e3106a16b43f087dd04d23b562c981270f493b3e0e387e51cf206cc6f48303060216fc24687ef0cfa19a43fa88011d3b11bc3098bf89cf337a419f832f088e1ff4224866f07ce1fe2720c33f0b4a288a5c2cb850c2504a66f4801100ca01ac09483ef1d3906367c9818c9c7f) (q (ReplayFast.packedGroup 6 0x71c0a189111232195c48a8113026d050e6f481c707aa06340a1848d038a0a3415241c580220394060833f027602f417e81130121050e6f4818d038e0f54731801101ca030419f813b017a06cc17e88e9135209b4237814f018604e40a180908273030417e8301027216ac57b83b481870394060830305fa0c0400880c30872184c463806b129e01545c3414f81ca03040d982fd002218c40618439118e01ac4a780551a3d04ee07280c1038e06cc6f482fd00220f8c73183d5027606342f381e31c8a01ac152894f118e26a402a827f029e071468f413b9bd2071c1f183d51cc6039406081b305fa0044488890d1232195c48a85e703c63914456806b11f209cc02a86310d720a640fa8905027621aa1eac3d510650f8e0e38de906060c046ee879507c610ec5b58911131a245221dc0e5018206cc19f832f05fa00440f185ab00d6110c3188cab01210f8e07280c1054e36aa1c9c8d3013e094c38686e701ad0de61f487b2854f0cfc00880bd1c4a02e20c6cb4d0cde198c4de4137838e37a40ed85ad10822464330890100220394060833f0366078c05e82fd1b01044e0d981e301ca071c6f482fd022618c415381f306f20634331886a8227076c2d688410022030408989190cc2240421c8067024e2402089c1db0b5a210400880c1067e02f417e866307aa23c421c806706f204dc089882686f3076c2d6884105fa0a9c0f9818d11190bb603583a5051b0394060801100d616ac0e381b31bd2189c57b85e107aa0de448042739bd2071c07287a301820bf417689190cc2240421c88f900aa071468f8273051a234a176c5e10b82030419f832f06060bf418080110c261f8c2d588f9088601546d68d1f017209cc41a88d2854b37a418182fd060219ec3318679054a16ac1da843907aa25e42e085e108de1af2152c0e503660a9431882ed052a0e3e07280c1067e004416280bd19561e52176c0e505fa02440d982fd1a4e18c407280c1067e004405e8255053231b465581951bea2232162c2fd01210a9607280c1067e0cbc17e8443054a0b1468f827f04da233c45484830f290b16060833f05fa004414a8dad017220d416281371152015446d413784da04da162c80900aa204a152c33f065e0304221830305fa0c040088623038a0a542e08dad1bba184c05c846f171a207404f88e4852b255c02a88ce838b0c0c17e8301170e2e12061cde901ca071c48881070872253c06081b3067e0c0c17e83010022076c0f180bd11d209b40e280c30f9a01445c386131a3d030e2d681db06060bf4180823d0c262e3c5c380c316b507160608011038a019a0f1c5ad0bce0a5431441c5820e030419f82fd002202f4474826d028634fc04f81131041050e17e82a703e6050a09cc94f01820044463806b00aa04e20a7c94f036618c46f480e5038e244408380c105fa004c00886270d7216b44c788c700d6015409c829902a2221409dc13b1a2d04e617e80c1067e004405e88e91a16027c08b8820820f030419f832f05fa00441ea897d0b821784282846f0fc616ac2d6844300d6253c463842b01db015469240e583660bf409c80e5060612dc2d487d481cb0a9409c80ed01ca041c0f181c71bd20c0c00982ff029e07ec0e2866f0fba19ec18182ff03f610f425082ec838b0a94076801302a2053c09c80e5020e078c6f482c5087a25f40e28504858b03b41528013029e04e40a881c71bd2071472a42ab86060bf476442a5836604e40f1810701ca0a943ea413981da06cc00981391eca07fe18182fd166104e61048de903fe03940b6845d1d2203b40998107084a078c09a83930ce619d409c41ff820e0cfc197888303ce169468e4139918625e44c5859d0afe10ec1ee86fb1296258c3a08377071d04d600985cf02a103b608381e3026a04e474d80ed03fd04e609a80e5020e078c0d98de9027219bc16282a59bd210f415482aa827304d4072810703c606cc6f482a5027210f4155c5ad105a0f52152c2fd054a050e0c68884827337a40d982fd038e395474489b50bf6354c0e5818f110904d608381e3038e06cc6f482fd028604d41558e551d120f8c4da88c70a0e17ec44280eb1aa604e40e2869487c704d40a1849d0556078c0838de901ca2dac21d85b5038e395418183010cde198c46589bd1bba23b4134852b07c60aba295c2fd1aa604e409d885b038a2222155c13501ca041c0f18de9087a0aac2828e2f12f1141633e867b13510aae6f480e5026a078c083843d07aa170421f814306060c0423786130a0a19ec463852b027204ec15581c5110914ae1ea832f05fa354c13488e91bc220d2282c97d0a0a13a4423450586060bfc0fd84a189b625d21eac3d5130a198c4be43d58cf619a44dc42ab908e19ec42b413581ca041c0f181b31bd20f5421e85a1026a0aac5fc81e7108e19a442f445d83c6041c21e80e51bd2174c429867d108d0aae2df810706060c041068612826b0f542d081e3020e10f40a1849d01ca06cc6f482fd08ba16145c98629055604d222ec5a10b7e0c0c17e83010c261f8c5fc85e71d0204e46a9826911c219a447843d587aa24e4083833f065e0fac1f8844087ab050c072810703c637a419f832f07aa11742508c6b0882137444e83eb125912860d982fd1d12050c28383f1039621b222ec5970cea19cc21288c312f20f7409c843b12c6) (ReplayFast.packedGroup 6 0x4ac44340539bd2014c08380e51bd2196402986fd020f041c32c865b12f1041e4d686651301014e083811307ee0fc41f587d107be2604104895312d6232c229807300a608a44498774822724e4083c0ed1bd2196c083897101da12ea083c5d71bd2196c2dc80c30b2e044c1fb83f107d61f041ef82091286256c08388b8822737a432d8113124a0f9c48e41138bae37a432d85b9124a030c2cb83f504120f743db88b11242041e1bb81d7094e127c2ba81ec809f0fc447a404d9bd20b8402686330cba053c072818c809b01346f482e109a5013602682ff009e3a442fa80ed10b6268c27089ac809f01346f4804f020e03961f88938809f01344de889d134616ec10488cb03ae089449c83eb12a6013c0f383df07ee15dc4b587d1141601cc45287a7057a056c6dc404f9326137442d404d9bd219d4026804f01ca044c6b881071e0615dc0f3813a82270394026804f07ce044c09b83f10a7624f41ee8f030aee17542f583f503ce20ec48e89290f6e248446b892d045a05642cc80730b7a0ddc0ec82bb0925044e6f4867306060c0417f8e910b4617d41fa80ed1cee252c42987c913360f746ee8599045a16ec0ac896311ca01cc0ec82bb04de130437b858d0412230a072c04d009e044c0a180e502aa0fc449e41559bd219cc1a0833705fe390c1f881550bea03b42a44155926220ec49485391c4103961f8893d01ca15dc0f341439bd219d418182ff1ae2226423282bd12b616f40a1820903ce07ec45c85a512ea075c112894302b624941fb87c100e639b20a1cde9020e04ec6b84113809a013c6f48675022635c408388991032050c09dc15512e203b6076813a82ab211c44e84dd12e9050e15e8de90cea0c0c17f820903ce07ec45c85a512ea075c11289430b76056c49283f70f82382c0388dba82773a4429441379bd219cc37e4113809a013c1f881210fd103b628b81fe811b0c0c17f88a0809f37a4337804f0ff1015602a85390a7a3b9c0ad81ce80ab05546f48e5506060bfc26b8ee702b605640e781bd0d29013e0908b6a809b013c060801100aa01341048eae809b015402682871bd219bc1708303060239545b5818d113a3b9c2dd83ab07d20f4c6ee87cd12ce23a4117807303b20aec04686d707c21304591815b1042073c29e89a481cb0b746ea405581820044119404f818237a433a866f0ce60b8419f832f05fe013c02a8e5516d6063415380e50892253c2178599113a2e246958b8b1dce13147588d2d07b60d4420789671ba217641c840e59bd219bc5b5848d01da0f4c46383e912ce1f34039864280ab013c10480c1027603941438de90cea0b8410680551a420ac408983f10b7e030c6f48303060235c46ee85a312e2128c2538d3513c2346a089c2871bd219d449288b1123a0fd41128ead07ba1edc37d89211bce0b5202aca61085e0fc448e404f809e08246f4866f05c20154076894f00a225ec0938b6a81db0bf418085b3076901566f4848d16d5013e0608de90cea013c07280ed07ea22e402a8942809f19bc1708b6b118e013c02a897b07d2253a076c7af1166013c3dd40e587ce3902061cde905fa06cc0e380e50182030c0768113026e050c09d814f1d1207144de85f91a4a0f9c14a41c58366030c6f48143038a07fc07281130cba0b044658993044a09fc0f187d1009e25640f541e3818637a40768143038e0fd40a741c581ca03040618143026e04ec08981c7036637a417e8915115a3a242fc8d25009e01543d983ef11f1053e6b88919122a196c4804143826e030c2df80e501820cfc18182fd060200442d081430f461f8c30985e7017a053c00f8c9f018a31fa0a7cd1f1a16032463641438186168409b80e5018206cc1a0832f05fa0cdc31886270ffe024209bc113018603940608011026d03b6061820901860394060801101da04de757806a81db071c0a18137115a245406180e5018206cc6f4830305fa0c0409d8afb056237742d288f9085e03b20a1c0c3027316841068840826f030c07280c103660cfc19782fd0022044c09b83ef089201ac09c80e50182044c00880c3026e0fbc035832f067e112417e88cb12a60154692842b13020a9c1624137826e039406080c302260044032813b03660bf409cc1391d1104ee19f832f088e0f9c224413981ca0a1c17e838f108904de07280c10226004403281c7065e0bf43e888cb009e09fc68f82b10f2a32ac39782c4822708240614107820e26b433e8980820f19cc33a8978818703940e381b31bd20bf409d81430226030c72a89b51d12041c155898f0a0e072c442410796d60044060833f017a375a061c14301ca04ec08988e904da04dc00880c1067e02f46f482fd020e053c6d68821013e2e3442080c30b5a04e2089c143026e071408982a503b616b442041c5828637a4337813700220394060833f027602f40e381b31caa2dac44e8ee709b6264c1558dd6828704dc07280c10276071c0d98de906060bf448881431caa24545008e89113a17cc2fc866d1dce24041c9880d05ba118c3278577096e1e4a0a1c1c7122204dc3d188410b52241427484db111d044e07280c10022044c176413780220394060833f027602f40e38de905fa050c48889190cae245409b81c5051a02420e2c1c7028604dc45689111bd2246432b891507aa03940608011087201ac13941379bd2))))) (q (q (q (ReplayFast.packedGroup 6 0x1e046e980071c0622c413488d7015e11b4408807d15fa2482003c267067e0cbc009800700221f9c221827f050609b4458886d11ae16b428d862e80bf099c00980070022017c75987e704fe22c2046c30300260c040038011080616ac20b858b0bce235c134826d1162074c3f340858cd237a4009800700221a5c49c808504ce0a14143828104de21b43f388b111ae169c031891d0eb6097440840858cd237a434b8939010a1e7c38c87990eb2175c6d8891d1c1208bc1f787b6810b3aa40a7844d08a6018640880851241014e09c8925009e23d4498867d1bd2014c35686af0b4224f41608e8b06060c047d58b570c1a162c2ea85e711ae018449481eb02920232030c5a10ed9014e0278139124a23d4498867d1bd23a2c1a0832f0606004c18080070022018449c86b11f56014c2818521028a168c41d8ddd0b1608b446b85d504de089c38987590c0215c4302859b123a109421688b1013e018c3f34053809e04e449288f5126219f46f480610d620c0c17e8b31126224a4029808d89ce20ea029c93100a6136449640619f56013c47a8139124a24c433e8de90d0a24d40e28840809f04e4492804f011a04940ae89311f5601820aec46f108216ac2d08402811b013c09c8925127a023434f8de90cc225a449a4143840620ea046c04f127a04e449289310cca37a434d8d63126219946f4869b0419018634588411bd2168433b8934809f24e402780610d2224d42c78655011a04943db81c30f020f8419f8013000e004408a811f10221f9c05c8143106a235a046c93905ee013a030c939009e04e4030883b02ba24b4263808d125905760ae8939009e05ec49e89251242114c49c85d7009e195449a86a7046a14ec37c88910f020b247b6415d927224f42eb804f0caa24940ae892d02f624d435382350a761be4448878105921b7431c814f089a0214408417b8d46071a0aec939009e131c046c6a309c224c2030c939127a175c0278655027224940b6824102f624c423786a3011a24d42c7806103fe1e0436e81b5029e22440ae881083ff070c09287b680c324d42c7804f0caa24840ff879b0f061d2437c8e610386081429288b10f6e38cc74f8061123907fe2eb804f0caa07fa0bdc939009e04e42a886a700a605140bd892c839f24d41018930829309a413588b1047621b209cc149126204e40e7820d926a080e18182ff09be07ec49641cf8272091c0e789390d321b620e7c1490272014c498892d0be205140bdc4d9125104e60a48931107605ec49a81391272013c34781c709c224b209cc17b126a052449886991bd204e449e866712d223d20bdc83b029213ac4984149840620ec0bd8935046a073c32a86a50d3a1a4c47a8939127a0b042c785cb0f121c6467281491251073e101883b02f624d40278939039e13a4494417b88de0c0c18085bf0d42013c49c85a10b16179c46b81c1039622440bd886c8407080c49a86a11106013c49c420382da02342e38203009e24e40e78524840705b404686550d4a1a7434988f5127224f4118858f0bae172c3c086dd03ff06d40dd889082930b94142828110da22c428b8148839f11bc34e85a91bd2210449e8663025623d20e2c30305fe15ec2d481c5039d07d62df8e8c83db17842d0891a83d721a41018c150e22155458f41d380c6074a0f1c5a11081017e02f85ab03a5075e2d5884083a70bf4180843f0769073e1818301039e298c2e181c70b5237da0e3c30305fe003426741498292071a0e7c211109e266c275899e801b0d040068007066e004417f8a5d0c9615120e2c1fb0389071e18182fd097d07160e2899b09b6262a0e2c87d09b2137c4c7408586020bfc04283d0838708dc2e541b58a623842026c04d009e24520a2c341065e0c0c17e81b50b4605146e141bd850209bc45441b586060bf425e41b39f46240a0d1c5690b1106360cf8e9682b317042f44155850a290a076c66701d9053e32d89de828709ec591413b86ce1332027c5f1009d04de13389e6826b3a2c2e8412986ba2542089c33118f9041e1a7880a81db154457440e59dc63b5a02ac5af060d014e18182ff03f5013e02a8209009a0154029804f120203941fb88f481cb22b46f48671121a03b448280c30f66039447c88f507be23f4253829681cb0fac47a404f80a60134027805480a704ac029409f85fa0c042d283b480a737a402981d301ca0bc402a809f15dd035e08083c6813f074c02a8341065e0cdc17f809f036a15242fa852100aa0bfc0e98341066e027c0da85490bea004c0e182f51eca068a04fc0d7013d03964d886711309035e02a82090269027e1a0832f03a6149c17a805500a60cfc0088e9b01ae1dfc04f811b021602fc592833f065e0044072409f85ea014c1a0832f03a6149c02a8e9b01ae1dfc19f84470252027a072c069088203ba06bc88d119e0a2c6ab409f867e004405e809f1aae05bc3ed409f813e1f6c13d8866813f0a3c13c87e080ab37a4083866d00a60134072891912020154243879480ab37a4083866d009a03944808117009a03946f481070cda2404090804d101a234c2ed8de90cda24043f28a0104a6027c385870d0dce035c21788f906f20b0c0ec8053009a24646f48e5500aa16da083c04d122203966f481d31095014e0268de90c66014c44380e50cae04ac48840e580a6013448a8de90c66) (q (ReplayFast.packedGroup 6 0x3845d24247869e1864123848f095e12a41828e6e851f03841478bb885870da423883430a9d0a66387815d01e20edc146cfb31b410a1e1a886cf0e3e1ccc59040e1802e0382071c34f074a038c14340e1804237bc1618c09058a301c1a684f9051a03842b18c0b031a3dea070c021058a301c161834d1bde30241468189121612a460985a90be213e459a829903be1dec3998751003e2f541d48f7b031a08c46058d3708f6010c7788be701c23df41fc428d9bde008460482c5180e13e4161834d05320d441648563181606345fd80d5006e1b143998ebb051a2f0a162c02105320b0c1a8855f003e2f541d481950d96032c7b58be685330b0c0108def18120b146018dcf0696062414c8f7a858b0b0c0ef8021166a300c16285510abe158c60388b718150b1616183a100422cd40ef8351058a1dea164c6cb003e03040658bd50f5600d2162c6cb0e661cc400f80c10e0a1c747268bd5062612741db82c5180e12bc25489a0858b143c2f88ec48587008c15f42c18aca399215fc02117f90af61a78c0d0532308a094c2fb0c7e04a435783430a0213fc2e68f1511dd0aee1b4860685631b340bd8da112821e540788ef718fd0aae7928c5c83af071c1b481d717790a9e78d8e18854b30542ee8ce0853713e43fd428d980e0a3460242998c4a304a14ac40708ea203c73e428f8abe153425287330e0a2d92146c1c7181507460e88eba850f2a34141c23904263c8213fcf311b51058e1b4816284e7307c3e38bea84df150c75d425386d2094a136c5c100823d243bf8ddd1dba0dfc7ba425d85ba36ba129c41d0a0207aa123c4f9126d090630f83a284773c6464b41878e661cc437786cd030e36841268f60846f0da47158dbf03d508c62b38230846b064401b42338c2e1ee2118c19f0c2237e2003c0070a2108b6003839e80ff001c03f4161800e0582043c007010d01de00380768453001c6da4227800e26aa112c00716e508460038c0e841b001c29f4205800e178a101c007100907fe0038da683d7001c1a44015800e00520f1c0471cfd07666f189a683af25fc23d87311f0d074e1ab856108f637420e8c6d10e61071e27c81c6839f17f423d880f1ca1071e2b28128838b03cc04241c38ab617f423d880e81531b4c05441c1880e11d421a41bd88261c3c24088ef01e20edc01c86b3062503160628a708287062c0a141b58c3a11120bdc6cd0e3a38f478b8ec082c718fc6d1415f81f210243748749077505762098dda829f159445b414981aa21520a2c5611e55050e0d58a1d118904e65ac808d1d05043e0d58f3e8187157c1b787330e0a2092057c14d02a604c42d9858a813f036c75a408d82be18b2030c5af103d014e44d8730809f001c0b181690029004e11782bf10b90046711862d15fd003603583ed00c9001e1ad800d03a2001c00680110186195417f883b126a131c274892d125214ec44e8495112224f429685650592014c155893911623834562879a800f003400880c30d46004c3508006801b0044061804f09220032027c931011a0044061804f013e2d5c420805300c10036492804f013e24c404687e3001a247400880c3067e0cbc17e8939170610a4087406192520184498404f8022030c2e6804e80c313640e3892c801b00440618931001a17342d7893509ca24a2006c00d07ce013e49a8931039e356a006c09f126202343f1801105fa249400681d7127a02bc0278d7f08a6115c030404f8022013c06140af813e24c404687e3001a00440618b57124a02bc23a8139009f013c1eb893509d6050a09cc01105fa157c6c6400d924a027c498808d0fc602bc00882fd001a04e40a284750ab2363a0a2c09f126202343f182fd060202bc21283b5124a24e421687e900c60044061811f01b6039c47a86ad106a06f443441398022030c027863d1e2502be00880c3092224c400882fd015e043e6be801105fa00342ac8d88815f249405789310022030c32a830306020bfc1d2860b1272003408783ef07ae133c3db8921009e24b42de8073027224f43488ddd11ea235c11781d9057609bc17387150992082a09cc01105fa114c2978d8e821f24e419f8a230022030c32a8303060224d435886a70c063774458829b11ad02be498809f00220bf417f8b990fc635dc00685591af1003600880c30c76003204fc93100220d0417e83370b861704715892d127a14bc5cf408d80220bf45a08b9c810b11d454a407d9d76017e686873080a70c0c17e8dde80230d6c008404f867e0cdc31e8466809b25643de401388de004a008c05308de013c09c80070022004e34681e30099004609c804f00a6001c47a8925126a19ec1188de90d0e24e400880130df21e2438c805f1022381413382811d6622c202fc139009e014c003810f0021004e49a893911ea08c4492867b123a10a472387870ebe249418082ff08fa113472b4011880623d449289350cf637a4343893906060c04008828104de22c446b85b31bb90046492893511ea19ec6f4868712721fdc0e08890800f11bc47a892506060bf449e8669058237a404289350d5608c400380110f6e100c2d582e70e2a105c3c18b570386164425b89288023249449e8011123a0f644908455021e2042008c2310cd2391c3c487191c0d001e492893d010a24d4118866908de0cfc180833705fe023402f891d1c8e) (ReplayFast.packedGroup 6 0x2cdc051801f17d602745ec40d182b601440688023183903460ba814502f630840a2805101a2061461140d1828a004c02880d106a2065427a80370d9609bc36186c50aa203e460f417b82ea05140bd817d94de308a0bdc14506a213e42b3817b06da3aec23d8c1f038e30920bdc1450026014406887330e621b14366897f006e22541b4817d06b2307a068c0d5019603446068beb02ba2f620bac15b02bf05145e3415d81323be20adc01700a105160118050825307cc073806481f31ccc7bc82ba813737b404d8edc81ef035411a40c58322249a052c9b30b1502761ce8edd1bda0ec2045c413069600cc101839b1cd50146028854d00a213d404e81450252123406280f70f46022c00987330e621c14366871d1b42394c07883b710ca2dbc66e8561003a05d4659409d828a04a42468425018a03dc028808b06a206f42b482fb16da2da42a6865506a21ccc398873511b21b3438e817b0d8222546d08e531c7618ec320815b035201d41bd83bb0e9a1d2437587070eba03e423e809d014a099455f8157006308bc018414580a21534028808b0026031427a8129091a109407b87a306a21ccc39887050e3a0c4c1db8b4702ba158400e817518ad04a6028854d02520314028808b06a21ccc398814511b23344202836914cd05161a887330e621b3438e88951b42394c2af81a902bd04a6062805101160d4427a8c5f18ba0da4243812918ca158423d81451ba21cc4205871d054e3142094c0c518be014404584f506a222ac6288dbd1f4903160288351025201442a6805109ea031407b87311dca314439b801d18ad04a60e5828681ef04a4246808b0252074c0288bb7174a0da4209829901ee3a3a0e9cba500a20a1c1a881cb91b207160e28e51152a1cc422c8f08838b1144227828c83030e9c322879c825303145d2812900a2022c5da8bb7177a13d41b484870ac2074c2028e8e82531e8c045856905f612447458129176d03de2b08bbc818b0d4402882ab018a1cc42a640c580a20a1c1a886cd0e3a3684729845911b1021632288ba80a3021400e8050810b2ee40458013010a0144013834f11ee12ac2588b27129a2e9a042cbb9051e022c27c8567176a075c14780510116159c27c8bb5010a071475d802701e22ea43988ba712fe0ce44664051851e01441618181196a031466c8da5058d03161478051030232d40628ce10e6e03dc64440c5851e004c028818116ee32d43d18655091e0ecc63a83a10e6e0a940628c8883031e8c04583110026267427c8567033a0d3c5c888f714f232e419384b10956183c2b1892f046e32cc15887311b65014614782c3058a32d46698b77051e1e8c045801306a2014466c8369090e04a4670847b06da1cc438e8e711c760cc41a1841d0836130c20888b50e560e9a094c4870ad204a2028ccd301160a3c226826f08ea3aec27887310d9a1c7444a8da11282394c71d81a502fa06040788c89076e116c26182c900a205ec3ca82e480a3113416a81cb05ca1e542a78a8506720fcc1f28121119a271454389f300a231d2172c09f058d0b560e5844d10f62902164c28f0d9a3684078808b0ad225fc19c88cd058f006463a42c58116004c1a8899d09f2159c0ce8cb1058a32cc16a836908f625fc70b42c596b613e40098351050e11d42038ebb0e621b340bd897f1b42250419683390676244c0788c7f169217840f080c101710b0e0458013177226745d7428f8026022c630828f003a2e92147c99d18ad091e2b28246847711d47ae420b928233420b8c3a91e4d022e0458def19be05c466a854d0e621c7439987050abe2dec5bc801306a212346318b3b1ca60edc27a88d908b2336c381832d151a31dc0138cb702eb0e846f54171811637bc66f854d0e621c74399855f06a2318c59d8dff1ca60b1c0afc07509ea23646de8e1b02bd038606e82590175022e6f7808b196e00745dd408b80260d342598bbb121e006463b401381c20a3c0458c990a9a1cd436087310e3a1ce43ab855f169e2d4c1a88bab1bde2dfc1898c9b098613241db8171192e314c59d8dff01e201d40d2886505863254319863f193a11ec2fc867f0d02138c0188019002505c614780e1011632645d5801d191e15343998c9906a205c464a87371e5a31ea0b8c44d19320d4411d408b81c20a3c5d5808b192a00746478171192e369400c8c6882e30a3c0708bab003a323c6298def1936022c64a8b5516a2053c39b8c9d18f603de6d9873b1281022e162828f01c2022c64b836909f2314c0e38c9d14361cc42b3897e811703841478b4f16a60d4475d84750e721cc43ab86cd0e3a0b2464e856301162eac18a831302e205d427183b918a6368407b845b04161a0c33f87150bfa0b8a027c04f0c950b2675d87310e3a1b3423a82c501c20a3c5a78b5306a219542b282c9062a0c4c26483b9011605d42708c53112a0bac24882fb15b5022e14780e11d760b2400e8c8f0e621cd436086cd006200640458c6907521ea463d894118a50b2614780e117550b1614780e11bde326a0aecc5f18ba0574632428f80360b1414780e1174a37bc5dd84f90ace0b240ebc1d7176d0b2614780e1058a2e946f78bbb0ace13e475d87310d9a25fc6d08941067203c45d488cd05910b5665981c719710b16070828f176a0b145dd84f90ace3a4c24680e3059300945d342c594de))) (q (ReplayFast.packedGroup 6 0xa1e23c84751b16008c66b426d84be0644668425f88f633740118d9084bb28b414589fa848f2c1c60b835308f208b471886cd0e6213f2116cceb0046315206dc36709f2159c71587a3014a0674584804101b608b40ec81af01fa12c41368dae8483067429181d90c6e05e44af41d983b2148a112c567035e089211ac2e115ce01ea116c0410f4606740db806b00ca00341ec831f000a00ac7c4814a844b36bc16881d483f30d9c27c85671c5607e40d7825c83f339744dd878c836f010401981f903e23b6c6a689a713760844291418d94ae296c13e8a58830f08d475d41838efe3a8c12f40d18206192423540a581a202940c38c92829f3b6c4ca40d1814a008400d8bb2814b05ec0c180a517fe005c64840a5830606345d58b5501a2140c59981b70d9a1cc400e8c8f014a325c0a78286836f060c0c68503166603446298567083231ec4a08e3d192e06940db418d81a2060c00b841917ce2cd42818b3314a22fec5e180c900462ff40528f7b180a397c01b4183803605ec0c180211761060e00d80210a062ccc0688ba514a22eb420c8ba9164e00a45d7818b049e02945db80f3081a06340d281830de21b8c056418d88322ea45288bad0a062ccc1b3824f0ace2c9c27c85491b5e132c41a818d11c623542b18247177906361b3834f09f226544a384af10a10296528856709f20894209818d036e002425784a91d2a02943078f0c836f0894004836709f238ac1a78daf0a921914265824101490636112800b00120d9c27c8e2b069e148430f860f09360292068c17b031a0aec5ff83671806159c29a8bfd056230145e18ebb080e11d41a68b350a062ccc27c87330e621d440db80f317ce0344116830e85632cd415842bb831a0aec00b8c94857706340bd80171922314c15d840708ea0d9c5aa8503166613e42b3801d191e0d3475d87330e621d4436681b7128238f40788c7b034a03446d7890b0a42067c2f88c8d0efe10d404f80d318d10aee0bd8c91192e2d542818b33003a0aac647422d8a420e2c116429985f63b7a0c6c021031a006c5da418d803606320e7c0d30fb1063614c818d176e073c1b384f90ace38ac158c50316660aae3b28325000213520c6c18d039f00a45d7418d831a2e920dbc3570d9a1cb42308e30831b0a641a6840708ea140c5998e510e6206345de83251a2a0aac5d38bad01a6073a0c6c34d06ce13e42b38e2b031a2eb41588ba900660344380890b0a42179421081b70c2a162c26585488563033436842ab869a0d9c27c85671c56067c118890b1a6e12a4257839706110a9e0cf8e66853305ec0108298854b30ac4558c308533006c5d8428f820223fa146ca3904410a1e6d98c9c84df18b42a3423b88ea101c40a8e7c846f0d4c1ab8cf8812707cc07380931c5108d63998751047508b62f8823a840718946c341eb9da23bb20efc369035e125c15041d7840a22ea0e9c0211785072e2918de31b8d05d60ba80be838f178447941c5869e2a320dec0cd190506d633b8a16835312347628faf01320e9430c8a7e82ff094c11b417d88ee333a0bdc01302f605f40bf8ed90042061e00b8c0082ff05f40bd8ed900262ecc00d8c9282fb05ec0be899d003e004c0108d1882fb05ec009899d18e20094649417b82f6004c0118017183505ee009817b195d02a607980a882f7004c00e8bb282eb1dfc6d7415f804e31c209cc4990271056e2f086890c5503e60198041002903de3448df481a300cc69d81ea8157086c31682a0813b332c1608cce811703a404c834b075e35d43e9848d03ea21cc11684108027056c0094051803e2f92009c35100a203e4009809d0e661b140ba808a813b1534009c0f914de0274009815f18910276028801f00260342045c0510e621b3400f80f9002635545f2401381ee153407b80f900a20d4439986c5003e05d407c87310e3a394c1db87330d8a027400980ab075a03dc028842706a22cb405088d917a607140458be0815703dc055854c82eb0654050803701823e5401a40ab81ee03e402883510e661cc43668da101e2007c0ba80aa82e302640b841758d8a065405088d9006e101406087c5006902ae39986c501ee03e4028835117be02ac0ca84f517a600dc13780c1030e2f8207bc013013a2674028842706a22d0c07b8c3d02f60db4239817507662f8a0bdc013013a267407b8c3d01f21cc4366871d1b42394c07883b702ea2f8c7278bf5128221946214175803e014207bc013013a267407c805106a203dc3678733050e22546d0836d18860694078847b0466312a07bc0ab01ee00cc5fa415f813a3b64009414597ae03545ef40f981f201441a88fa5032a1b140518037003e2f040608f95177d026e019809a8263122c0da40f981f22f4207bc6c5003e2f8c5a180ab17ea026c07b8c14813701040ef819b03e6026c79d84ad1c1d02ae37086c50196102c6de803702fe02aa07cc013013a0d344ce84b300a2007c04e890f01a337bc5f2409d82b605140af8c21013a303407c854c813b05140af8c210abe05140af8c2109ea01440ca8013033603441a8877b003e1ccc5ec8705013a07cc28581311e39057e0af814501a20144009831102ea30340be819d0ace2e446128191064e158c5414175833a099c53782bc81f3057c0a280d100a21ccc39886c50d9a007c3e58da117b23c7c5f5409d9672) (q (ReplayFast.packedGroup 6 0xd9c06d816f00de06bc1788daf0efe27dc583822d022207442198d3f071a3422037c04500f2036c0b780a509620d9c27c85671c561e8c0ce899d026637240b581c7048a072409f8f89037201bc6d78df515f23a642c1807711d60a144fa8a0713c6208c4df4285982e27fc2b189c1104628820e4c19d0ace0724136c51d05460814005814a83930724131c9f513e2117c4f241c9982e13ec2b189dd188e28dc2a08a34838f05bc3d189f7160e305c0e3813f1f123a440e48077045a04442b181d108660bbc68441c783aa069411681110576158c73e416b808a02946e4807901b60d9c27c85671c561e8c0ce899d16120bec4fb8b0704c6182473f81c702f204fc7c489bb008e0e040b541c7833a071a131c2fb00f20294022836709f2159c71587a3033a267474c81c7027e3e2403f80770531071e0ea81a5045a091c23a81119a4232944c48d4081b702941b384f90ace38ac3d1819d001a06bc6d78647022100363d1803f00ca003409d809680f301141b384f90ace38ac3d180a5033a23dc291833504c601e406d80ef1de609b401f88bf038e0882136c1af02060b7a107c1771f12071e04b828e81b701e402280a50ace067429188f7066a0d9c27c8e2b038e05d406d816f041d036e3d18ef3007e22fc06d810110fd071e03c8045014a159c0ce852304c6378c1b384f91c561e8c0a98179038e05bc0f686d9044e0bc47c48235879e0404464422793ee305c2b18a37142a121c33d8a2883db06ec14d41c79c1e0544007800d1cd101e602280a50ace0674291826306ce01e4077816f044e071c15c81af05e236bc4fb864103da305c2b189ef146e27f45178a15045708ac026422782de03bc107c5a70c6e072e0bc8154838f011403c80a50ace067429182631bc60d9c27c8e2b0f462c240a98f8902d705bc077836709f2159c71581bb039a36bc4fb85e11bea2c1c30a858b008e0f341c4838b086634846528d41131233b203cc567014a0674291836700f205ac0d781751b5e04640a8884d0c82071a0b5c079014a067477988f7066a159c1b384f91c561e8c01f89bb117e088404b80c9821223ea057cb1b16322c543318ada80f302940ce8ef3008a159c29185f111ee0cd41b384f91c561e8c4ce806b02ea00fc4dd816b01b622fc00a882f00f207e409e827f07160fac1f28399015e1784304854b034a00f61a980f1022a061c53b803d03960db423c8d510192335a0e5c7310d9a007475c8cf2807b305c6768b1b007905d62b381af1b5e1904457416b814a0d9c0ce806b1de601142b388f7066a13e471587a3007e26ec06d8015117e01e40fc813d04fe0fac0aac9db146213ac79b406b9e1601aa01fc003001e00fc7c4814b03e208847b7816a81b722fc058c22113760f2404b808880d70194707806b07b2003418f404586ce13e42b38e2b0f4602940ce8b09008a089c20f87c7115603fc03d84b10a3a02f412e81e10b4e1b6c32280ed0a8a17bc2388c1701620c5c1078f5518f2034c66b40bd81fe107c1b38e2b01723d243bf8121147501ee27c85671c56067429182b103b2072c136895e80e708d403d8155154a09c4560404580660d9c27c85671c561e8c052819d133a2c2406d81750b4e076405e800f008a3e240a6898309620be476d81d5000e01cc090879704be096c2b18b1684b7096c0118277803e34a2123c22d05763942039c0a506ce036c0ba81d90f4613e42b38e2b017a01147c4819d001e260c17c81d5034a00cc584814d09623b6c00381e11ebe169c4ce80730f2e04b407880b3048e17bc2a0828509f6158c13b4285850a2772039c0a5033a1e8c06d817506ce076405e800f09f2159c71580451f1205340198b0909623b6c003898305f2088c024899d11d63d7c2d3817b0a5a045c05d877f0a8a1aa40768c1700e60a167aa825b9c3e32e2039c20f062e096c4eb8a3f144e28f44e182cb00e615ba12dc25b050a283c5088a190e96274a12dc9ed13e627ac3a589d0841f287c4f48285141903b657286f315c603b43358aea83b306742b3820f044a18dc05fc1470a4502f62d3803306ce13e42b38e2b133a2c240e584b11ebe084476d80bd0212048405f8dfb0efe160c0ec40bd86ce13e42b38e2b133a26dc05e80b90b061dfc08b81d991d6151418c8402839706740ec8109039505d61b384f90ace38ac3d180a51612097415884b11db605d405283670f460ac412e803309f2159c715825b050f05e44dd81fe84b713e40528b090f460d9c2b38e2b056212c476d825d04b606744ce82bd014a0d9c3d182b100662c2427c85671c5612c476d800704ba096c06d819d133a04cc08481190242047c05f8dfb1e8e1dfc2c1854511d60a1a140c28105162adc13e8ade850f0a5c12fc28704be33440118d84852f0b0418b828105162c3c4e78b05052e2ada145c28b050a2a8a140ca6d15260a0453e42c195522a041458af2857b2c1c1a981090242047c11680bf1e8e075460b81a508f20db415dc7310d9a38f2158c25d09f2159c715819d0a46378c0a9826d02eb06bc07e817484db3e2438d8dca84bb13e42b38e2b033a003c02280490296054473f81791f123dbc6e6425b814a00cc1b384f90ace38ac3d1819d133a2c240ec84b11db6001c4db8e85017a02e43bf825b01e229742a5857d034a0be408b8f47048e0a2409b825d04da) (ReplayFast.packedGroup 6 0x8943d18523093a13e4715800d04ce04cc0bd82f51dda04241578f63018203740908119035a09942f585450d5a130c18c831704b623ec1fe8ad300f608842e382230106097c04b806100f21d8c27640838b3e07a441e87130dee374c042808314a61bfc58640839d4a020a037c13b06ce029400381a1044a1e8c27c8e2b001a0d3409980cf05e60adc157810901ba048408c8265026a17ac0374079804633c46bf86d11a8901be037825b00f23d0433a80891601033e4dd8d730441003600380e7001901ae1cc8388801b159c0068007014a07cc0d083670a3a01aa006c36709f238ac00380a5034207cc15b82b5059a0032064cd2f004e35fa02cc05915a102fe53d8a6b04d229ca05ec4b116120d9c27c817f068a39fc1e584688173077409a40b38066053a033c06710d102c61c1837f07f901b60368ac7153a09ec55640978cfa19c44e48a4f15aa38dc55240898cfa19945764085939e38dc52a40838cb219c4570407b80f6020c55b867d1549020e32c8671157101ee55d8a4b15622af43ad8ab280f3271c5268e37159901be5568aaf14922aa43ad8aa680db287c502827513f101a61d5806c80c700cc02088bf1ea5016613e826b153d00f61b38541007a0df4191404580d221a201fc2dd05b2152a01ec5ab1bed001e1b380a50ace06740318007007e08940ba80be800f018c052803d10d20d9c27c85671c561e8c0ce899d1612169c02280ef006601e425886db1db6042409080070d6201bc53480590046057a02ccd7d00b235fc2fe8477152501e60ce85671bc601ea022c03d10d2019c03185a7014a06744ce856706ce011425881471ebe1b6c0ea807913ba04442a0829900de03b428e81d680f302940318567133a00f40ce8045028e12c436d81d503fa21a403385a706ce13e471587a31612045c03c851d010622ec088820481071de435782130e8e3b6c10640798d6213ec037cccf0046360a033c067198e034c638406781aa033c69640458b4e067429182410c6e05bc0e5403f80c602941b384f90ace38ac3d1819d007e02640f889bb008a019c2b380a5033a051c084836709f238ac3d1811f00de0752033c7a306ce13e42b38e2b014a07c44dd8099033a00fc47b8335117e032411040458f460d9c27c85671c56029403181f1137602640ce803f007a21a458481b700ce37242258069008a08440448e990fe61f7c30485e10d6e206a022c7a306ce13e42b38e2b014a07c44dd819d007e23dc19a8045002901a66a381bd198d018e01e886906ce13e42b38e2b0f4602940ce8b0900c606bc1788daf05ba19043bf864713ee046403480ef04ba0ac42588f4880d301a42918bf714e9018e052819d007a0d9c27c85671c561e8c4ce8b0900c601e4258808301de00cc12e8edb132a001c05e80ef10d2047c08481211e920a047a38061004635f46bf84771b05020e05288690f4606742b383670106021438d80b1039a27da042c19d0ace3bac04b808502dd02c60ce871b04da0bec4fb4097833a159c77582631b92021612e80b8810721a408a811713ee1c6c6e480b31e8e020c140828901fe01840c8813680f3018c052819d007a21a41b384f90ace38ac3d185231bc601ec0a9871b01de3e244fb82fb037236bc11a8df480c702940ce836709f2159c715800d0f4600fc08f8109023202140bc8f89137623ea030ccc702fa332202ecedb017101660c88cae808b04f40aa403d86ce13e42b38e2b0f4602940ce804500f212c401e80ef00c201640318141028e01740f88225137608a41c08e9912ca18242f0820914ba088447d83c9021a0ff2030c0a5008a00f4077807906ce13e42b38e2b0f4601840d78daf0232191c034ce7f00860e640344061814a011401e80ef06ce13e42b38e2b0f46067401f806105f2042c08d89bb11f63dbc2e24061814a06743d1836709f2159c7158045007a03bc01f8079161202140bc81771f120a1c4dd80971d3201a410781bb00c102261cc8e7e80c313e42b38e2b1b5e37d431d810900c20222042c7a306ce07540a58109023200144d7844b049601be47d8f6e807b02942b38367007a01bc0d782f103b236bc3bf808480df011401e816f014a01e425887a3033a159c58484f91b9201bc05881470b4e1b6c0ea836713ba04444ec854102fe0c5c19887c2816301140528dc900de00f40b7807909620d9c27c85671c561e8c584808505f609140e48f8903720f3c0808daf02b22322042c06f008a00f40b780a500f212c42b3819d13ee02140bc81ed037e089a042c0a5133a0d9c27c85671c561e8c0ce81d5034a08b415d824706ae11cc1b78563182e068c08988ef0c120f2c73f406f808a00f40b780a5133a01e4258819d0ace01bc0a386db047a07f40ea8213034a04b42398491048e096c2b18a0913de09ac50a403d80f20d9c27c85671c561e8c052819d01b605040a381f1044a26ec01f80151d3200f40588daf05360212058c7a3035a3dbc08080b0807b159c052807901b605040ce87a306ce13e47158147044a00fc0f889bb002a3a6401e82fb1bea297408a80b0807b159c052807901b605040ce87a306ce13e47158147044a00fc0f889bb002a3a642f8899d008a07540d281ad1ede025c05883c904fe07e408b832307160fac2a086af022200f441741118fae1fca037c079014a01140ce899d0ace)))) (q (q (ReplayFast.packedGroup 6 0x4046809183761522003c0a5000e02262b3806b833a148a003c567014a00340ce8369000213e46d18645015602944ae817b01120824003806a811300040ea81ad0021001e0528eff000d01ae0358014800f029465580068107021c20040799e76341a039c21b05a20b3c137400d814a0674006406b8efe01ca02ac14700e500360528001001a15942918e3900f2020c3bf817b09f2266417d8327067638ac31d8e7f066a3bac0358015028e050402a81d5047e169c7b78399010e2582041c17b000213e4052800d0aca266420a8082810b008c6bb408381062ec400e8cac8107008c00f8d22810333140118d7a80f70e14030407989f20cb428a8da280eb32fc23c8cba80e32d7c0118b9a80db0484200406b855e01cc00a400d814a2674000819d0ace0cec27c85231b4602ac2588a79069e3a640bd864f0b06003201ec12302361002006c3270f2a003400a803d00aa047c092812b00da10040a08061810e0f4202ac0730f42051c53281d502ce004201ec209048a01ca00acca1004635aa006c2f51f1a0acc03c88eb0242046453f400180020d3c05288f7001a0d9c27c8d58801b000405284b1069e2c241b384f914f21e8c307884910a239fc35e800912d9001e0d08f72800300342438007001a0d9c27c85671c561e8c0528b09002a08c447b8a791cfe12c405e83cb083605fc01f8467001200041c4803d05ea04047c48f62802b0294003800d0f460cc41b384f90ace38ac0d08b09002a148c76986210c22162c1e58a3908d203443c8401586ce13e42b38e2b03422c24258851d002a3764655825903c1005677782f506620d9c715801505ea0d9c324864504ca162c15983cb021211a200ac331066a0d9c51d84670a8a0424040831b0029013600e802700462e9a021c36702760c74067400d801a0bd4003401584220ada006c0a5000e06840068a0306ce13e42b3899d046223dc53c87a31c5639fc00a83c1008600241a2808f00d6096a021cb0906ce13e42b38e2b11ee12c405982311cfe29e40d08a03132a20a41c3837f00860c640ff8211044a0994023c1210559010e1b384f90ace38ac73f83c103421e340028043008e152c0d7807b04ca07bc1564043855204740a585d307fd00560528b0906ce13e42b38e2b0f46003447b84b1016629e400382310342280c00a80430182011c2a581af04ca013415681f30109013627c856706ce02940d08a0311ee29e406080470a9606bc5848e2b0f4612c405982311cfe090c4ca8387015e39d40444047834237d43ca82010449010e052836709f2159c71587a3001a23dc00382311cfe0684501899d008e096c02180990251011e00a8567008e024404e4047814a1e8c1b384f90ace38ac00688f7000e08c473f80150486265408c80b0802b0294584836709f2159c71587a3001a23dc25880b314f2001c1188e7f0342280c4ce82090db23a4412482a70426052c1e081a50efa0014225825b002a018406480171906331c6388e2718b50056099825f0ac62c344e58a531566343c581400d814a001c0d0836709f20054308851d0a32186c006829f15f2054c0dc854a801b001c00a861b001a0d3412d8007002a18841b384f90a3238ac30880a51612186c0238df5042a162c0d08331069a147404b8795007e0b6c02683c1024202ec23981271ec605b41ba82a109860ae431985f1001a099c099817b00aa360406c85030ac60dcc39c86b50eae13bc34085c905c61c5438b87490dea008c0cc8a8b148a01d41de405580aa158c0308017190633245388c5a80c3306c0138bdc80ab28dc4ea8a15138228942e482e300e21cfc1de404d800e0054310836709f21464052861b008e37d401f87950342147404b800d069a0cc4281804d00c202ec044809100aa020c6204091812228dc33d8a14812319f40da406181ba018402a8c41003a09dc65c4061812201840118d7d08ee35fa048c47b08f2310400b8cd0809b001c00a861b001a0d3412d8367014a001c0d080150c36011c6fa82db0a32188427c803f05721e5428e8097001a0d34198804d055202ec04e809101b62b2454c8a8e81b7158c06cc023018d02765158a290cf2284a026c267055a0464026809d16222b6c547822b156501360268a90813b19e42728ad8809b27345898add156a08bc02640978412079c0a9404789f2005428c83670a96297471580070c3614743088621001a0cc40528b091da606bc3d186d9137608842c583cd008e0c7c1c483e507da23ec07d81090376055404280af01130224063801f1a7234b2044c08508f611e406c889f1a6500562b38014810b2a5c645801f1a25020e00b8cd700df11d466e4055813a352c6988d9d131233fa00ac00d06620cd4052800703422c241b384f91c56148c258806f03b607bc0a0808305220a7471f812513760054044808515f209142c1805502560ff404081150175022627c8e2b14ba17bc0f18220810b18ec3208e7f1376005402383850519020e05280070342148c0378141028e07bc0ed836709f238ac006834d066a08947b18f6f010e2cbc2a08b0b041203b412d406f814a01bc00381a106ce13e403c81bb0a9501e617a82af05ae17ac03c407b86ce06bc7b789bb010e0c7a037c0a5000e06842918367001a0d34112806f11d6160c03cc2f503d501be1a6806f014a001c0d08eff06ce) (q (ReplayFast.packedGroup 6 0x17401e8cbf080e1e3a01ec49105f615a42af836f0e661c141928071026a11d42f884f5018614246de8b07093a00f4643405d8abe004c02e807b197d017603783570abe0dbc39886cd0e661c143a8832500ba02fc2fc84f5011102fe66e894119150226284849d061a0e2c0c38089086101761ab855f06de1cc4366803901e2010c2af835709ea030c70d8b0680870d9c192831d01ba00f425684b51db601740708f9a807b0c94769830b00860cc401e40bb8002004c3d180bb19822ddc02b40bb8f460d5c2af836f0e621b3401c80f10036004c2438f2f00ae32440618ca102e20064637405380a6012a03bc0e71dde066c12b405380ee02ec6318d050026014c70980be8177000400b8c6080ef02ec631855f004233a40628d03003e01dc673817119dd03160098cfd195202fe00f8ce6817b066c7ad40bb802e004c3d18c59168e157c02b808518be02761b784071d79015e192813b06ce121c1e288df01a2132c04a818107f5014e67e800119f5012e02b80530096323a02bc05700a7014c04e80bb002e2f1c1ab8c0d01aa02f46118df1018a1cca05ecc0d0002308457a805b1e0209ca031c02b00c50276029809d0177327c62b83570176029465b40bb8002030c65a40b3803e2f62029c0b300a6057463f8c5708160d5c05d8001196e06ac6fe8df081770d5c65a855f1d7a0dba029c19b05ea3e34126815d002e2fac0658b2b1842000420a8c23184a014c2ad40b3813a02bc5d740b1996e029462b40af803231b2055cbc7030a3082052c9170e7637c204ec01f002e2f6204bc013197902461988488811b103407980ac81030d4c040406f88f601ba044c40b190d021e08c8127145102161ab835318bd020e2af86c880d307dc034408186ae3e0203fc0f3114639f203dc4f51c3501e619280e71a2a02640b883a90f620cb418684030006229c190405b880e11d402d40778bfe035414a40759cb21b0c3e5407380263162038c32509222bc2036c367030501ae07387b080c317fc069829480b703543638148807b03f412a803c80b3003c03d40578042005c5fe404f86c613dc0d5818b11a1012e00d8bae808f03740b2403d81ba02ea017c651028900561a8823680230d3c424400d855624ea005c4850f09001e11b8d9306c233d2002c07f0209000600282fb000a1594052819d001623dc19a899d0002001c14d832703760032003c0050aca13e4052819d0016244c715850300022ccc00388f7066a2674193800d00221d8424c81bb0a96190407b8f8900ee020a008c5031666001c00285650d0a06ec6d7400d92be205c0278a5e801700142b2800109f2058c052850302f600045998007033a2674002861b0aca0c9c005813f028e02347a2871b001a004419e8071002a3e244fb8077010e01b2008c001000a1594005808d09f20242006c0050aca0004005808d0a062ccc00386850079002e0bd8001014a2674193819d0a062ccc00380050c12186c2b284f903aa328c0d781ad002a00bc73f893f0e3618b46d1800d067208fc2d3822107860e644b04005814a26742b3800b0a0600045998007000a25a4052832700220734711401189f212ac258851d02fe24cc497817309be20e4046892a801702940ce8567000a140c0008b33000e13e4193800b1226011c71f81b91ea1002e2b380050a060004599800700e637d4005808d0372151a005c00109f2159c2818b33000e00140398df51b460cf40528327033a25a40088aff05ea0be40978169035a013c4c1814b188e015c02d8402800b02944ce8001014a00142b3819d064e011c2818b3300160da427c8e2b02ee077c7c48de3090e0da406b40479596054a005c0a5133a0014052800b069e23da005c00100160294193800511ee0cd42b3819d0a062ccc00385d30ec212640fd85870af216043158139076a395c093806107fd002e00280a50ace26740ce8153041200ba002c50300022ccc00380a509f212ac25984b10a261474002817f0016174c04683271266085c497400b814a140c59980070a3e13e4289851d095612c4002817f0016052c10484b3005f00040ea81ad064e0042002c02f0002001404680a50a062ccc00385130962011c246815b0079011e017850300022ccc00380050ba6029425983270a3a12c4255806b0b82178415188510d7a1dc4221402f814a00140a385031666001c28f802f00961e54023404b8a0600045998007000a023402c402f814a00140bb81470a06000459980070ba612cc19385130a3e13e403587951bea0ab47c6821d01560374025802f067a07fa035c001011a140c599800700b3144c01ec1bb0a8d00160bd8001014a12cc19385031666001c289851f09f207540d781ad1bea18b40088da304120ce419e80050e360054006c0bf031a01642708ac304e22aaa002c0a50a0605ec0008b33000e147c104814b000a3bfc25983270a26328c2588a510c22003443083e707ba01e2006c08100ea021423d84791b29001e00080a509f200341b480070aca18fc6d18088800f029453c8001014a001c0068369007a159c27c819d037205dc4b78522807b159c052806b001a0da427c8e2b00020d34193834f014a001c2588da3048a191473f8f0f077e0bd4243803d1c3225da003c00d000e15947cf400780020294003899d064d001e2b380a500d600341b484f9000e) (ReplayFast.packedGroup 6 0x308459c8035183e0afc0728beb00ea3924606403586ae000461087c71d8600d43994011975e00f40598b39002100f65d780ab184500e60068015007201443d18013176200845ff808b007901460098c28807713dc1af40398f46005400680b5176a01445e6803b000230f46538bb50042300c0b8803880772ed401d8051803e2f7a01dc03b1c2630f201dcc3f179a06145da4039976a30445f88075005a30ea015cdf30075005600b800d005600540098cad18ae0d5c0008cb516b632c42af801b06de323c39886cd007203c443b8cb3128231fc07280ae802b1e8c030800100a2016c036801500e61cdc0098cbf1902250436687311d7d01b61d0800100a20d2c6888ce30be203ac03983570026328427a81930abe1da41b740618f4602d402dc09718ba0d5c0008cd30abe0dbc39886cd007203c400d8c950e661c1479f81a500b62d9c669806105ea026c03b8c850466082a030c4f5194a064c28685f10bf6335c2b481a319a2250464288cd013e0d0c2f6806c80bf11fc72d402b8056005c0584011891a0e940d480e91d8a3ebc3a28d4f01320ccc4398aa10412038c1fe8011128a0c5c395405180263302015c02b002e01cc00b8013014a330a015c02b00a1015e07f8ef680a300343d18051002e017c03080730026330c5af8cbf09e615541d08737091a32044a086cf0e0a37ac02b406180e6017c0098cc110de32441d0848d1e66004c66181431941017e04b80131b3233dc02f81851b2d017e04b8013174233dc6cc85df1aca06cc2a8826080a3003402880b5002e020462e8cd519a215541b787310d9a25046428ca700b70064639405180a2016c05a8d9f014a340202dc203002e016a02ec65304a2186c159405b98ba029466a403f8c3600fa028c051016a005c6694051802e02d456b8ca518ba33540a18c94809722d4716402f85ee1834159402b8f4600b2006c04b001a00ac0174043975a2ea47808bb8807f15ac58540318196102c483402f805e00c40098042800b00fc002404397622f245f6840b06ae000402e8c2c8063004c017803108f611d41524031805e00046168bc90062157c1ab8001185a007c1b88bdb0fda1cca017c03100a2010c009802f179101460098c2e808700c4009801f17b6004c76c802117fd00f600f8bda8063004c5d8402f830a30b2015c04b001a1e8c017802b00a200c4029855f0ac6312c00f8be3092201e2018c7a3005e00ac028803100862f4403d803c808700b40214035832a1b140518035006d010e021807b06ae016c7748bf300bb02843c786c280b72cfc0108c05013601ba021c02d1686310c0388e7d0e623e145fa809b008500c63d1802f00a22e945dc8031005a2eda018c357013900ae0288031153600b4028802b0abe2f42015c0530abe00ac00f8ca717c5014e2af8bb8806301440188ba5178a2f440cb805b007b00b45e74031806200b601e802c80630d5c0298ca700622fa403f8b0680630d5c0298ca700ba00ac0cb805b006100ae06a8357188600ac5fa405d97722edc5d485ff019a0a52029c0531b6e2eb2029c053165201c2029cbb9176e01845d3405180022eec0008e1300a100c65838c431e022fca017c7a300620c94017805300ba017c00f818517c501764ae802100b9017e00f8bbe80bb007c5ea4053864a239c0b881d3030a010e0108c0680631e8c0218bb90aaa00c45db852d0059010e2ac803100862eda018c05f1cf900be0188053005e007c5f1808317ad00be296802d005d014e0188053175a10940b78ba908160d5448340538062014c02e80831b6d017602e8071803e2f8a02eca47005f1564212802f00ba01be00f8be080bb08ec00f838b0042248c5ea405380622eb45d380d300a62ee42aa85ff052a291c5db4053975a2e9c069852d064a00b44ae8bb71756101c0f281c3177a15ac248855908ea08ec559838b010e319a018c031194e014c0418be908162a2423a8ca9160d014e2aa8bad175217fc066829519522eda018cca706aa10947098bd1177230545fa8d43005632a4621402b9cb203cc3a780a7038209e4054400d809600c40158053001a005c2aa8355014a31542ff88251e021dac6288753148e317c0e080c101a61eac627402b801a00ac029402d864a0d943b283c5090e237c18e802d123e1344185858106621afc23381030c9a3d3404a87b480570c942aa84f30a0614b400b80a5168e006c629819b00ba319470d8c5f06ca1d9446f8b1d005a00ac48f8151029a0ba4048830a80bb14b432a847b0ab615b43988af11a1a121c62f400d80a61e8c0064043869a0c94021400d89ee005c2ac805d069a02945a3800d1c36317a02ec26118c1014e00b805280af006c64840538026029462c40318096014c01880170026330c02b8357064a157c1b787310d9a00e4078806f19b6121c3b288df00ba1afa037c06f00ad0176016891f0431015e00980171986337c56b801b1935010e1b2831d001900c600b8030807b0da402b8325063900c600080bb007a3364018801b193100c623a8001002633041ab87a31d761ccc39887350ea21b343608e3d007225040d380f101ea32240d28b7516e20c940218c1500ba338417d8491159e055c01882ea80bb17f40e7805d18e900f601e801b192e01be1ab8f2480bb23342028e351efe2e0201ec7a300260d5c2af836f0e62))) (q (ReplayFast.packedGroup 6 0x64c051400b8006001c03e80090036000c00e400580060064003807d0012006c01e800502ba002a002c003000e00640008097000a06742f885fd010a0bec2b58523161607543298054803700e40d9895d0ad60c94042872300b500160048003003213dc003807d080e3adc3a7801b007a00141c5838d1ed601ca002c00300120d8c00c84f7000e01f420387290e423adc3a7889700b6067401c8095084a0cac21b847308ee0304033808501320104032800505f615ac09e81d480371094653892300ce1f3a00cc003000e01f4203800906c602341a386d50f1500460018085000602342fc800700fa11dc00486350aa613cc20383630e4a01643b987570a66136c33f400f8006021c001800700fa101c0048363000213dc007809701ba00440c4818f011a0bd402e803f010a155c01d87270edd004627b81ab06c62342007c0090006001c03e8407009d00360508990801300040018090800f000c0038009010e1f1c005c02700e50026000800301220d8c0d584f71b7a2372003c0070002000c0488003012a00b44aa805a800f00f4001c009000e000c0548017038a015a001c01f0016005c00680610136000c1b180070062025c07382f5090e0264096809301e215cc028400d8f8e001a004c003002e00ac0414007802e007c03b807b0006001c0798061194e008a003c02b0106007c03b857300a23b6401140059d96018c07c4003802e01c4000c0010006023400b80828007027c00780111952000c0048097014a00140068007002e015c02f840b06ba39ca004c00f090e001400180a50036004404c80e7032a006400480a705ea3d0a00dc09f02e20042007c00f0006025c0cb80a5000a003401b86c30dbe006c036803500fd006e001800f012e01d400180a5000d003e0088003013e05c40ca800f0042014a007c00f01e6027c0088171000a000c05380198036015a007c09f002205c400180a5001300840374005813e00146d28010800b027c1d0848d0696029400880991a2a1fc479e8faf01d23ca479c87d303ea0ce41a1800f00120ecc1fe823904121a5c00240118152000a005c01700ed001e00b80608007027c05b8003005a0294043805b06ba001c04080890031001e000834b1b4a104c1d08d1100e60044012804310b20eb40058629010a023c1294003813e001c04580a50102021c03e8361009a01e41d48325061a026468a836701ce05c40358069000639ec25c404d80fa0294043808b013a29c2003c04d013e001c04580a50102021c044c07902e20222026c08b014a0134040408b813e02dc052834b091a0e8400c8faf1a2a026404580e91e520a0c09880091ad90136039808700fa380402d401b80360132052c0a5013e329c054c017003e01da044c04300360222052c09f194e006603980190111028e27a8de481431b54460409f803a005c011400786ba001a049c7a301ce0bd404980bd025a040c7c44035806a3c0202ccb45013d007601e801d00b1027e3b385f90aba1422015c36303560654015405980460222023c421008d0026004805880f33c0404b404588460382011c02300f10036006804480cf0034033409d801a031a04dc00d1679025e0068868812b00345b04091801a3332046c00d199502260068bb2810f00346414085801a333a041c00d186d02060068cc680ff00346cd407d801a332203dc00d186901e60068c1a80ef00345ee4073801a31c2038c00d187101be0068d3c80db00346a44061801a2fba02fc00d184d016e0068cba80af00346194053801a35a2028c00d180101360068d6680870034649403d801a32ba01cc00d16c500a60068bca802b003462d4013843a087a005c2fb00150036009801500b60032009c015001a00a401c800100462e94009804d00e1004e1ab801300ee010a01cc04d00dd00a63d1800d002a00a401c803d00020bd40118ba9174a0d5c0288043081a01842398479177a18742ee85690171014600a800d005200e401e800100462e941ab887700a603c4451836e807b00f40118ba51776043c5dc403d81d614dc0cf81070102014401e873100461b345d28941176d00f66f8836d188a11e46264039802a003401c80710002008c5d48ba51772102c1ab88d90e66014c1b74039802a003401c80508053003401e8029009b3d3c026404380462eda014c015001a01cc0148015001a008c5d48bb7049e0d4c2068ba501e6010c5dd8001177213d438486e50159010e206835309ee1c24372808c805300f424180430052037c07f80570efe28ec2358de11d9a0f6414986ba80870054039800c8053003401480150046064c5d4824f09ea140c02986ed1b8100a601e8015001a1e8c0148023177100a6014805b00020d3c241841306ca1efc1ca805f10ee222c084872e805300a429a403d807a00540068071008601b40118bb7010a01de23a840700c30dac5dc401380260182039c0231759010e0068015007a010c038c0231769010e0118ba506ae010a01ec015001a00f4000806f80da008c5da8bbb00fa2eda036c013004601865238bb0807b0054006803d00a1016e0098023176101460118ba8807b000401cc03d06aa008c5da840b007100f60118bba807325cc6f84035849e0ca200ac01d001900460758ce2801b005401c800d00263062006c01500721e8c0068c1d00222ebc5e380b30002) (q (ReplayFast.packedGroup 2 0xc00080b50039000600180810006001c03e800100120d8c0d584f7001900060018087001e010c001801d001600440048003011a154c0028033000e01f42038039012a0d8c0008f830026006404b80dd0336006c0d88f8902c2081c02484ad116a0964017401b833603f41698045008e06ec02540198bfe) (ReplayFast.packedGroup 0 0x8017000500060008014800700a4000c0030002016c4aa80088003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24227 : (runProg 6 (evenMask 217) (s24227,get4 s24227 0) p24227).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h2 h8 h21 h24 h36 h38 h52 h72 h80 h85 h88 h108
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24227 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4188,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1358,Z5125,Z1358,Z1358⟩,⟨(R u108 Z2274 108),(R (R Z6798 u68 68) u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3180⟩,⟨⟨(R u91 Z554 91),Z4356,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1513,(R Z5466 u36 36),Z1513,Z1513⟩,⟨Z2464,(R Z6923 u70 70),Z2464,Z2464⟩,Z3288⟩,⟨⟨(R u80 Z757 80),Z4528,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5784 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2740 101),(R Z7160 u71 71),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3574⟩,⟨⟨(R u21 Z1057 21),Z4668,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u121 Z2100 121),Z6179,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2939 121),(R Z7745 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3858⟩⟩,⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4244,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u91 Z1393 91),Z5161,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2320 101),(R Z6845 u68 68),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3202⟩,⟨⟨Z622,Z4412,Z622,Z622⟩,⟨Z1541,Z5596,Z1541,Z1541⟩,⟨Z2548,(R Z6983 u70 70),Z2548,Z2548⟩,Z3307⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4560 u36 36),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1814,Z5871,Z1814,Z1814⟩,⟨Z2800,Z7242,Z2800,Z2800⟩,Z3645⟩,⟨⟨Z1139,Z4702,Z1139,Z1139⟩,⟨(R u108 Z2154 108),Z6580,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z2973 121),Z3891⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4282,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1425 91),Z5214,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2376,(R Z6873 u68 68),Z2376,Z2376⟩,Z3246⟩,⟨⟨Z671,Z4454,Z671,Z671⟩,⟨(R u27 Z1560 27),Z5661,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2593 u116 116),(R Z7006 u70 70),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3353⟩,⟨⟨Z918,Z4594,Z918,Z918⟩,⟨(R u101 Z1899 101),(R Z6018 u68 68),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2850,Z7347,Z2850,Z2850⟩,Z3713⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),Z4917,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R u108 Z2198 108),(R (R Z6732 u68 68) u71 71),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 (R u91 Z3038 91) 121),Z4096⟩⟩,⟨⟨⟨Z501,Z4318,Z501,Z501⟩,⟨Z1496,(R Z5377 u36 36),Z1496,Z1496⟩,⟨Z2406,(R (R Z6898 u70 70) u71 71),Z2406,Z2406⟩,Z3270⟩,⟨⟨Z703,Z4488,Z703,Z703⟩,⟨Z1606,Z5737,Z1606,Z1606⟩,⟨(R u52 Z2654 52),(R Z7035 u70 70),(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3443⟩,⟨⟨(R u91 Z973 91),Z4634,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1973 37),(R (R Z6070 u70 70) u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2873,Z7528,Z2873,Z2873⟩,Z3763⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),Z5085,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2258 108),(R Z6759 u68 68),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u121 Z3132 121),Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4204,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z1372 27),Z5134,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u37 Z2281 37),(R Z6804 u68 68),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3186⟩,⟨⟨Z560,Z4364,Z560,Z560⟩,⟨Z1517,Z5481,Z1517,Z1517⟩,⟨(R u80 Z2471 80),(R Z6929 u70 70),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3293⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4536,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R Z1760 u66 66),Z5813,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R Z2774 u38 38),Z7177,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3589⟩,⟨⟨Z1095,Z4678,Z1095,Z1095⟩,⟨Z2112,Z6209,Z2112,Z2112⟩,⟨(R u121 Z2943 121),Z7757,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3864⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4254,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u27 Z1397 27),Z5174,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2341,(R Z6850 u68 68),Z2341,Z2341⟩,Z3206⟩,⟨⟨(R Z642 u5 5),Z4424,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1545,(R Z5610 u36 36),Z1545,Z1545⟩,⟨Z2573,(R Z6989 u70 70),Z2573,Z2573⟩,Z3312⟩,⟨⟨(R u80 Z822 80),(R Z4568 u36 36),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u37 Z1879 37),(R (R Z5958 u68 68) u71 71),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2804,Z7256,Z2804,Z2804⟩,Z3665⟩,⟨⟨(R u21 Z1162 21),Z4712,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u108 Z2158 108),(R (R Z6715 u68 68) u70 70),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 Z2977 121),Z4058⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4290,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1430 91),(R Z5237 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2380,(R Z6881 u68 68),Z2380,Z2380⟩,Z3257⟩,⟨⟨Z679,Z4462,Z679,Z679⟩,⟨(R u27 Z1571 27),Z5689,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2604 52),(R (R Z7011 u70 70) u104 104),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3378⟩,⟨⟨Z927,Z4606,Z927,Z927⟩,⟨(R u101 Z1904 101),(R Z6034 u70 70),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2855,(R Z7372 u104 104),Z2855,Z2855⟩,Z3719⟩,⟨⟨(R u88 Z1242 88),Z5010,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u108 Z2205 108),(R (R Z6739 u68 68) u71 71),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u52 Z3070 52),Z4108⟩⟩,⟨⟨⟨(R Z509 u66 66),Z4326,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1501,Z5432,Z1501,Z1501⟩,⟨Z2430,(R Z6903 u70 70),Z2430,Z2430⟩,Z3274⟩,⟨⟨(R u80 Z710 80),Z4504,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R (R Z1630 u16 16) u24 24),Z5750,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u52 Z2662 52),(R Z7093 u71 71),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3463⟩,⟨⟨(R u91 Z982 91),Z4642,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1998 101),(R Z6081 u70 70),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u88 Z2894 88),(R Z7541 u104 104),(R u88 Z2894 88),(R u88 Z2894 88)⟩,Z3811⟩,⟨⟨Z1329,(R Z5092 u36 36),Z1329,Z1329⟩,⟨(R u108 Z2262 108),(R Z6768 u68 68),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u121 Z3143 121),(R Z4152 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4216 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1380 91),Z5140,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2296 37),(R Z6833 u68 68),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3193⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4384 u36 36),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1527,Z5491,Z1527,Z1527⟩,⟨(R u108 (R u80 Z2480 80) 108),(R Z6950 u70 70),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,Z3297⟩,⟨⟨(R u80 Z809 80),Z4544,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1765,Z5839,Z1765,Z1765⟩,⟨Z2784,Z7183,Z2784,Z2784⟩,Z3614⟩,⟨⟨(R u21 Z1103 21),Z4686,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z2140 u44 44),Z6270,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2948 57),Z7762,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3875⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u36 36),Z4264,(R (R (R Z166 u3 3) u8 8) u36 36),(R (R (R Z166 u3 3) u8 8) u36 36)⟩,⟨(R u27 Z1401 27),Z5180,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2350 u38 38),(R Z6855 u68 68),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3210⟩,⟨⟨Z650,(R Z4432 u36 36),Z650,Z650⟩,⟨Z1549,Z5621,Z1549,Z1549⟩,⟨Z2585,(R Z6995 u70 70),Z2585,Z2585⟩,Z3316⟩,⟨⟨(R u65 Z866 65),(R Z4576 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1891 101),(R Z5968 u68 68),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2824,(R Z7271 u104 104),Z2824,Z2824⟩,Z3689⟩,⟨⟨(R (R Z1200 u71 71) u85 85),Z4720,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨Z2162,(R (R Z6722 u68 68) u70 70),Z2162,Z2162⟩,(R u121 Z2981 121),Z4078⟩⟩,⟨⟨⟨Z472,Z4298,Z472,Z472⟩,⟨(R u21 Z1461 21),(R Z5273 u36 36),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2386,(R (R Z6885 u70 70) u71 71),Z2386,Z2386⟩,Z3262⟩,⟨⟨Z689,Z4470,Z689,Z689⟩,⟨(R u91 Z1586 91),(R Z5713 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2642 u116 116),(R Z7022 u70 70),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3385⟩,⟨⟨(R Z934 u66 66),Z4614,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u37 Z1959 37),(R Z6046 u70 70),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2859,Z7387,Z2859,Z2859⟩,Z3743⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),Z5058,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2222,(R (R Z6745 u68 68) u71 71),Z2222,Z2222⟩,(R u108 Z3097 108),Z4116⟩⟩,⟨⟨⟨(R u27 Z518 27),Z4336,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1505,Z5443,Z1505,Z1505⟩,⟨Z2434,(R (R Z6909 u70 70) u104 104),Z2434,Z2434⟩,Z3278⟩,⟨⟨Z724,Z4512,Z724,Z724⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z5770 u36 36),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨Z2700,(R (R Z7129 u71 71) u104 104),Z2700,Z2700⟩,Z3522⟩,⟨⟨(R u52 Z999 52),Z4652,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6089 u70 70),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u57 Z2917 57),Z7695,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3823⟩,⟨⟨Z1347,Z5100,Z1347,Z1347⟩,⟨(R u108 Z2266 108),(R Z6773 u68 68),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3158,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4228,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R u91 Z1385 91),Z5147,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2311 101),(R Z6839 u68 68),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3198⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4396,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1535,Z5568,Z1535,Z1535⟩,⟨(R u121 Z2529 121),(R Z6956 u70 70),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3302⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4552,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1801,Z5849,Z1801,Z1801⟩,⟨Z2793,(R Z7207 u104 104),Z2793,Z2793⟩,Z3619⟩,⟨⟨(R Z1121 u24 24),Z4694,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u108 Z2147 108),Z6534,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2952 57),Z7785,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3882⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u8 8),(R Z4274 u36 36),(R (R (R Z322 u3 3) u5 5) u8 8),(R (R (R Z322 u3 3) u5 5) u8 8)⟩,⟨(R u91 Z1421 91),Z5188,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2367,(R (R Z6861 u68 68) u104 104),Z2367,Z2367⟩,Z3234⟩,⟨⟨Z666,Z4444,Z666,Z666⟩,⟨Z1553,Z5637,Z1553,Z1553⟩,⟨(R Z2589 u116 116),(R Z7000 u70 70),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3333⟩,⟨⟨Z898,(R Z4584 u36 36),Z898,Z898⟩,⟨(R u101 Z1895 101),(R Z5992 u68 68),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2837,Z7282,Z2837,Z2837⟩,Z3694⟩,⟨⟨(R u88 Z1232 88),Z4728,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2188,(R (R Z6728 u68 68) u70 70),Z2188,Z2188⟩,(R u57 (R u27 Z3012 27) 57),Z4086⟩⟩,⟨⟨⟨Z491,Z4306,Z491,Z491⟩,⟨Z1483,(R Z5342 u36 36),Z1483,Z1483⟩,⟨Z2395,(R (R Z6892 u70 70) u71 71),Z2395,Z2395⟩,Z3266⟩,⟨⟨(R Z695 u16 16),Z4478,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u91 Z1596 91),Z5732,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2648 52),(R Z7028 u70 70),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3433⟩,⟨⟨(R u27 Z945 27),Z4622,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1969 37),(R Z6062 u70 70),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u52 Z2865 52),Z7522,(R u52 Z2865 52),(R u52 Z2865 52)⟩,Z3756⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z5078 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2253 108),(R Z6754 u68 68),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u57 Z3110 57),Z4130⟩⟩,⟨⟨⟨(R u91 Z544 91),Z4348,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1509,Z5452,Z1509,Z1509⟩,⟨Z2443,(R Z6916 u70 70),Z2443,Z2443⟩,Z3282⟩,⟨⟨(R Z747 u16 16),Z4520,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R Z5776 u36 36),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u101 Z2729 101),(R Z7140 u71 71),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3564⟩,⟨⟨(R u88 Z1026 88),Z4660,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u57 Z2070 57),(R Z6094 u70 70),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2932 121),Z7739,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3835⟩,⟨⟨Z1353,(R Z5117 u36 36),Z1353,Z1353⟩,⟨(R u108 Z2270 108),(R Z6778 u68 68),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3172,Z4180⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4190,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z1363 27),Z5127,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2275 108),(R Z6800 u68 68),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3181⟩,⟨⟨(R u91 Z555 91),Z4358,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1514,(R Z5469 u36 36),Z1514,Z1514⟩,⟨(R u80 Z2465 80),(R (R Z6924 u70 70) u104 104),(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3289⟩,⟨⟨(R u80 Z760 80),Z4530,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5798,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2753,(R Z7165 u71 71),Z2753,Z2753⟩,Z3575⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4670,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u121 Z2102 121),Z6191,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2940 121),(R Z7747 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3860⟩⟩,⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4246,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1394,Z5163,Z1394,Z1394⟩,⟨(R u101 Z2322 101),(R Z6846 u68 68),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3203⟩,⟨⟨Z628,Z4414,Z628,Z628⟩,⟨Z1542,Z5601,Z1542,Z1542⟩,⟨(R u52 Z2553 52),(R (R Z6984 u70 70) u104 104),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3308⟩,⟨⟨(R u80 Z819 80),(R Z4562 u36 36),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1817,Z5872,Z1817,Z1817⟩,⟨Z2801,Z7248,Z2801,Z2801⟩,Z3649⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z4704,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u108 Z2155 108),(R Z6622 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z2974 121),Z4050⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4284,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1426 91),Z5215,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2377,(R Z6875 u68 68),Z2377,Z2377⟩,Z3247⟩,⟨⟨Z676,Z4456,Z676,Z676⟩,⟨(R u27 Z1565 27),(R Z5667 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2594,(R Z7007 u70 70),Z2594,Z2594⟩,Z3372⟩,⟨⟨Z920,Z4596,Z920,Z920⟩,⟨(R u101 Z1901 101),(R Z6020 u68 68),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2852,Z7350,Z2852,Z2852⟩,Z3715⟩,⟨⟨(R u88 Z1238 88),Z4919,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u108 Z2200 108),(R (R Z6734 u68 68) u71 71),(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u121 (R u91 Z3040 91) 121),Z4098⟩⟩,⟨⟨⟨Z504,Z4320,Z504,Z504⟩,⟨(R Z1498 u85 85),(R Z5378 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2418,(R (R Z6899 u70 70) u71 71),Z2418,Z2418⟩,Z3271⟩,⟨⟨Z704,Z4498,Z704,Z704⟩,⟨(R (R Z1627 u16 16) u24 24),Z5747,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u52 Z2656 52),(R Z7037 u71 71),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3446⟩,⟨⟨(R u91 Z977 91),Z4636,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1974 37),(R (R Z6072 u70 70) u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u52 Z2876 52),Z7529,(R u52 Z2876 52),(R u52 Z2876 52)⟩,Z3793⟩,⟨⟨Z1307,Z5089,Z1307,Z1307⟩,⟨(R u108 Z2259 108),(R Z6761 u68 68),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z3136 121),Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4210,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u27 Z1377 27),Z5136,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2285 37),(R Z6805 u68 68),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3187⟩,⟨⟨Z565,Z4366,Z565,Z565⟩,⟨Z1518,Z5484,Z1518,Z1518⟩,⟨(R u108 Z2473 108),(R Z6931 u70 70),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3294⟩,⟨⟨(R u80 Z806 80),Z4538,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1761 u66 66),Z5816,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R Z2776 u38 38),Z7178,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3593⟩,⟨⟨(R u21 Z1100 21),Z4680,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2117,Z6211,Z2117,Z2117⟩,⟨(R u121 Z2945 121),Z7758,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4256,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1398 27),Z5175,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2342,(R Z6851 u68 68),Z2342,Z2342⟩,Z3207⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4426,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1546,(R Z5612 u36 36),Z1546,Z1546⟩,⟨Z2574,(R Z6991 u70 70),Z2574,Z2574⟩,Z3313⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4570 u36 36),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R Z5963 u68 68),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨Z2805,Z7259,Z2805,Z2805⟩,Z3666⟩,⟨⟨(R u21 Z1164 21),Z4714,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2159 108),(R (R Z6717 u68 68) u70 70),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 Z2978 121),Z4062⟩⟩,⟨⟨⟨Z455,Z4292,Z455,Z455⟩,⟨Z1446,Z5243,Z1446,Z1446⟩,⟨Z2381,(R Z6882 u68 68),Z2381,Z2381⟩,Z3258⟩,⟨⟨Z680,Z4464,Z680,Z680⟩,⟨(R u27 Z1572 27),Z5703,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2632,(R (R Z7013 u70 70) u104 104),Z2632,Z2632⟩,Z3380⟩,⟨⟨(R Z930 u66 66),Z4608,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u101 Z1936 101),(R Z6038 u70 70),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2856,(R Z7376 u104 104),Z2856,Z2856⟩,Z3722⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),Z5038,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z2207,(R (R (R Z6740 u68 68) u71 71) u104 104),Z2207,Z2207⟩,(R Z3075 u44 44),Z4110⟩⟩,⟨⟨⟨(R Z510 u66 66),Z4328,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1502,(R Z5433 u36 36),Z1502,Z1502⟩,⟨Z2431,(R Z6906 u70 70),Z2431,Z2431⟩,Z3275⟩,⟨⟨(R u80 Z713 80),Z4506,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R (R Z1631 u16 16) u24 24),Z5751,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u52 Z2665 52),(R Z7118 u71 71),(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3467⟩,⟨⟨Z985,Z4644,Z985,Z985⟩,⟨(R (R Z2032 u36 36) u38 38),(R Z6082 u70 70),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R u88 Z2900 88),Z7688,(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3814⟩,⟨⟨Z1330,Z5093,Z1330,Z1330⟩,⟨(R u108 Z2263 108),(R Z6769 u68 68),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 Z3144 121),Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4220,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1381 91),Z5141,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2304 101),(R Z6834 u68 68),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3194⟩,⟨⟨(R u80 Z592 80),Z4386,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1530,Z5492,Z1530,Z1530⟩,⟨(R u57 Z2490 57),(R (R Z6951 u70 70) u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3298⟩,⟨⟨(R u80 Z810 80),Z4546,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u36 36),Z5840,(R (R (R Z1787 u3 3) u33 33) u36 36),(R (R (R Z1787 u3 3) u33 33) u36 36)⟩,⟨Z2790,Z7187,Z2790,Z2790⟩,Z3615⟩,⟨⟨(R u21 Z1104 21),Z4688,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z2141 u44 44),Z6362,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2949 57),(R Z7771 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3876⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4266,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1402 27),Z5183,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2351 u38 38),(R (R Z6857 u68 68) u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3211⟩,⟨⟨Z656,Z4436,Z656,Z656⟩,⟨Z1550,Z5634,Z1550,Z1550⟩,⟨Z2586,(R Z6996 u70 70),Z2586,Z2586⟩,Z3318⟩,⟨⟨Z883,(R Z4578 u36 36),Z883,Z883⟩,⟨(R u101 Z1892 101),(R Z5974 u68 68),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2827,Z7278,Z2827,Z2827⟩,Z3690⟩,⟨⟨(R u88 Z1228 88),Z4722,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2163,(R (R (R Z6723 u68 68) u70 70) u104 104),Z2163,Z2163⟩,(R u121 Z2982 121),Z4080⟩⟩,⟨⟨⟨Z475,Z4300,Z475,Z475⟩,⟨Z1470,Z5294,Z1470,Z1470⟩,⟨Z2388,(R (R Z6887 u70 70) u71 71),Z2388,Z2388⟩,Z3263⟩,⟨⟨Z690,Z4472,Z690,Z690⟩,⟨(R u91 Z1590 91),Z5721,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2644 u116 116),(R Z7024 u70 70),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3386⟩,⟨⟨(R Z935 u66 66),Z4616,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u37 Z1960 37),(R Z6047 u70 70),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u52 Z2860 52),Z7512,(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3746⟩,⟨⟨(R u88 (R u72 Z1247 72) 88),Z5062,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u108 Z2250 108),(R Z6748 u68 68),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R Z3100 u116 116),Z4118⟩⟩,⟨⟨⟨(R u27 Z522 27),Z4342,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1506,(R Z5444 u36 36),Z1506,Z1506⟩,⟨Z2435,(R Z6911 u70 70),Z2435,Z2435⟩,Z3279⟩,⟨⟨Z739,(R Z4514 u36 36),Z739,Z739⟩,⟨(R u88 Z1643 88),(R Z5772 u36 36),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u37 Z2703 37),(R Z7131 u71 71),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3525⟩,⟨⟨(R u52 Z1005 52),Z4654,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z6090 u70 70),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2924 57),Z7696,(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3824⟩,⟨⟨Z1350,Z5101,Z1350,Z1350⟩,⟨(R u108 Z2267 108),(R Z6774 u68 68),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3160,Z4174⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4238,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u91 Z1387 91),(R Z5153 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2313 101),(R (R Z6840 u68 68) u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3199⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4406,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1536,Z5587,Z1536,Z1536⟩,⟨Z2537,(R Z6957 u70 70),Z2537,Z2537⟩,Z3303⟩,⟨⟨(R u80 Z815 80),(R Z4554 u36 36),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1811,Z5851,Z1811,Z1811⟩,⟨Z2794,Z7209,Z2794,Z2794⟩,Z3620⟩,⟨⟨(R u88 Z1132 88),Z4696,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2148,Z6536,Z2148,Z2148⟩,⟨(R u57 Z2953 57),(R Z7803 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3883⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),(R Z4276 u36 36),(R (R (R Z323 u3 3) u5 5) u8 8),(R (R (R Z323 u3 3) u5 5) u8 8)⟩,⟨(R u91 Z1422 91),Z5189,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2368,(R Z6869 u68 68),Z2368,Z2368⟩,Z3239⟩,⟨⟨Z668,Z4446,Z668,Z668⟩,⟨(R u27 Z1554 27),Z5648,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2590 u116 116),(R (R Z7001 u70 70) u104 104),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3337⟩,⟨⟨Z901,(R Z4586 u36 36),Z901,Z901⟩,⟨(R u101 Z1896 101),(R (R Z5998 u68 68) u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2839,Z7309,Z2839,Z2839⟩,Z3696⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z4730,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R Z2193 u44 44),(R (R Z6729 u68 68) u70 70),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 (R u27 Z3014 27) 57),Z4088⟩⟩,⟨⟨⟨Z495,Z4308,Z495,Z495⟩,⟨Z1489,(R Z5363 u36 36),Z1489,Z1489⟩,⟨Z2401,(R (R (R Z6893 u70 70) u71 71) u104 104),Z2401,Z2401⟩,Z3267⟩,⟨⟨(R u80 Z698 80),Z4480,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u91 Z1597 91),Z5734,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2649 52),(R Z7029 u70 70),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3434⟩,⟨⟨(R u27 Z954 27),Z4624,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1970 37),(R Z6064 u70 70),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2867,(R Z7523 u104 104),Z2867,Z2867⟩,Z3758⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),Z5082,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2254 108),(R Z6755 u68 68),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u57 Z3112 57),Z4132⟩⟩,⟨⟨⟨(R u91 Z546 91),Z4350,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1510,(R Z5454 u36 36),Z1510,Z1510⟩,⟨Z2449,(R Z6918 u70 70),Z2449,Z2449⟩,Z3283⟩,⟨⟨(R u80 Z751 80),Z4522,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u88 (R u80 Z1652 80) 88),(R Z5779 u36 36),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u101 Z2732 101),(R Z7142 u71 71),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3569⟩,⟨⟨(R u21 Z1044 21),Z4662,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u57 Z2076 57),(R Z6096 u70 70),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2934 121),Z7740,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3840⟩,⟨⟨Z1355,Z5120,Z1355,Z1355⟩,⟨(R u108 Z2271 108),(R Z6795 u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3173,Z4182⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4194,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z1365 27),(R Z5128 u36 36),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2276,(R Z6801 u68 68),Z2276,Z2276⟩,Z3182⟩,⟨⟨(R u91 Z557 91),Z4360,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1515,(R Z5472 u36 36),Z1515,Z1515⟩,⟨(R u108 Z2467 108),(R Z6926 u70 70),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3291⟩,⟨⟨(R Z776 u71 71),Z4532,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1752,Z5800,Z1752,Z1752⟩,⟨Z2766,(R Z7170 u71 71),Z2766,Z2766⟩,Z3578⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z4672,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R u121 Z2106 121),Z6194,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2941 121),Z7754,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3861⟩⟩,⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4250,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u27 Z1395 27),Z5168,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2329,(R Z6847 u68 68),Z2329,Z2329⟩,Z3204⟩,⟨⟨Z634,Z4416,Z634,Z634⟩,⟨Z1543,Z5606,Z1543,Z1543⟩,⟨(R u52 Z2554 52),(R Z6986 u70 70),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3310⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z4564 u36 36),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u108 Z1846 108),(R (R Z5954 u68 68) u70 70),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2802,Z7251,Z2802,Z2802⟩,Z3661⟩,⟨⟨Z1148,Z4708,Z1148,Z1148⟩,⟨(R u108 Z2156 108),(R (R (R Z6713 u68 68) u70 70) u71 71),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u121 Z2975 121),Z4052⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4286,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1427 91),Z5218,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2378,(R Z6876 u68 68),Z2378,Z2378⟩,Z3251⟩,⟨⟨Z677,Z4458,Z677,Z677⟩,⟨(R u27 Z1566 27),(R Z5668 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2597 52),(R Z7008 u70 70),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3373⟩,⟨⟨Z922,Z4598,Z922,Z922⟩,⟨(R u101 Z1902 101),(R (R Z6030 u70 70) u71 71),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2853,(R Z7354 u104 104),Z2853,Z2853⟩,Z3716⟩,⟨⟨(R u88 Z1240 88),Z4965,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u108 Z2201 108),(R (R Z6737 u68 68) u71 71),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 (R u91 Z3041 91) 121),Z4102⟩⟩,⟨⟨⟨(R Z506 u66 66),Z4322,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R Z1499 u85 85),(R Z5379 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2427,(R (R Z6900 u70 70) u71 71),Z2427,Z2427⟩,Z3272⟩,⟨⟨Z707,Z4500,Z707,Z707⟩,⟨(R Z1628 u24 24),Z5748,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u52 Z2658 52),(R Z7047 u71 71),(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3449⟩,⟨⟨(R u91 Z979 91),Z4638,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1995 101),(R Z6078 u70 70),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2887,Z7533,Z2887,Z2887⟩,Z3799⟩,⟨⟨Z1324,Z5090,Z1324,Z1324⟩,⟨(R u108 Z2260 108),(R Z6762 u68 68),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 Z3137 121),Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4212,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z1378 91),(R Z5138 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2291 37),(R Z6829 u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3188⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4368,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1519,Z5487,Z1519,Z1519⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z6948 u70 70),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3295⟩,⟨⟨(R u80 Z807 80),Z4540,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1762 u66 66),Z5819,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R Z2777 u38 38),(R Z7180 u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3595⟩,⟨⟨(R u21 Z1101 21),Z4682,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2135,Z6254,Z2135,Z2135⟩,⟨Z2946,Z7760,Z2946,Z2946⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4258,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1399 27),Z5176,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2345,(R Z6853 u68 68),Z2345,Z2345⟩,Z3208⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4428,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1547,(R Z5615 u36 36),Z1547,Z1547⟩,⟨Z2577,(R Z6992 u70 70),Z2577,Z2577⟩,Z3314⟩,⟨⟨(R u80 Z826 80),(R Z4572 u36 36),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u101 Z1889 101),(R Z5964 u68 68),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2806,(R Z7266 u104 104),Z2806,Z2806⟩,Z3668⟩,⟨⟨(R u88 Z1181 88),Z4716,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2160,(R (R Z6720 u68 68) u70 70),Z2160,Z2160⟩,(R u121 Z2979 121),Z4064⟩⟩,⟨⟨⟨Z459,Z4294,Z459,Z459⟩,⟨Z1447,(R Z5258 u36 36),Z1447,Z1447⟩,⟨Z2382,(R Z6883 u68 68),Z2382,Z2382⟩,Z3259⟩,⟨⟨Z681,Z4466,Z681,Z681⟩,⟨(R u91 Z1580 91),(R Z5708 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2639,(R (R Z7014 u70 70) u104 104),Z2639,Z2639⟩,Z3382⟩,⟨⟨(R Z932 u66 66),Z4610,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u101 Z1937 101),(R Z6040 u70 70),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2857,Z7383,Z2857,Z2857⟩,Z3724⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),Z5039,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2211,(R (R Z6742 u68 68) u71 71),Z2211,Z2211⟩,(R u108 Z3090 108),Z4112⟩⟩,⟨⟨⟨(R Z511 u66 66),(R Z4332 u36 36),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1503,Z5436,Z1503,Z1503⟩,⟨Z2432,(R Z6907 u70 70),Z2432,Z2432⟩,Z3276⟩,⟨⟨Z716,Z4508,Z716,Z716⟩,⟨(R (R Z1632 u16 16) u24 24),Z5752,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u52 (R Z2668 u36 36) 52),(R Z7122 u71 71),(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,Z3517⟩,⟨⟨Z989,Z4646,Z989,Z989⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6083 u70 70),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7691,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3816⟩,⟨⟨Z1331,Z5094,Z1331,Z1331⟩,⟨(R u108 Z2264 108),(R Z6770 u68 68),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u121 Z3150 121),Z4162⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4222,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u91 Z1383 91),Z5144,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2307 101),(R Z6836 u68 68),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3195⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4390,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1533,Z5493,Z1533,Z1533⟩,⟨(R u121 Z2516 121),(R Z6953 u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3300⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4548,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u36 36),Z5847,(R (R (R Z1788 u3 3) u33 33) u36 36),(R (R (R Z1788 u3 3) u33 33) u36 36)⟩,⟨Z2791,Z7204,Z2791,Z2791⟩,Z3616⟩,⟨⟨(R u21 Z1105 21),Z4690,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u108 Z2144 108),Z6364,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2950 57),Z7782,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3880⟩⟩,⟨⟨⟨(R u2 Z264 2),Z4270,(R u2 Z264 2),(R u2 Z264 2)⟩,⟨(R u27 Z1403 27),Z5184,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2353 u38 38),(R (R Z6858 u68 68) u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3219⟩,⟨⟨Z660,Z4438,Z660,Z660⟩,⟨Z1551,Z5635,Z1551,Z1551⟩,⟨Z2587,(R Z6998 u70 70),Z2587,Z2587⟩,Z3326⟩,⟨⟨Z894,(R Z4580 u36 36),Z894,Z894⟩,⟨(R u101 Z1893 101),(R Z5976 u68 68),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2829,Z7280,Z2829,Z2829⟩,Z3691⟩,⟨⟨(R u88 Z1229 88),Z4724,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2168,(R (R Z6725 u68 68) u70 70),Z2168,Z2168⟩,Z2998,(R Z4082 u36 36)⟩⟩,⟨⟨⟨Z478,Z4302,Z478,Z478⟩,⟨Z1476,Z5296,Z1476,Z1476⟩,⟨Z2389,(R (R Z6890 u70 70) u71 71),Z2389,Z2389⟩,Z3264⟩,⟨⟨Z691,(R Z4474 u36 36),Z691,Z691⟩,⟨(R u91 Z1591 91),Z5723,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2645 u116 116),(R Z7025 u70 70),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3390⟩,⟨⟨Z936,Z4618,Z936,Z936⟩,⟨(R u37 Z1961 37),(R Z6048 u70 70),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2862,Z7516,Z2862,Z2862⟩,Z3747⟩,⟨⟨(R u88 Z1249 88),Z5069,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u108 Z2251 108),(R Z6750 u68 68),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3105,Z4124⟩⟩,⟨⟨⟨(R u27 Z531 27),Z4344,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1507,Z5447,Z1507,Z1507⟩,⟨Z2437,(R Z6914 u70 70),Z2437,Z2437⟩,Z3280⟩,⟨⟨Z742,(R Z4516 u36 36),Z742,Z742⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z5774 u36 36),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7137 u71 71) u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3531⟩,⟨⟨(R u52 Z1009 52),Z4656,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z2064,(R Z6091 u70 70),Z2064,Z2064⟩,⟨(R u57 Z2929 57),Z7720,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3830⟩,⟨⟨Z1351,Z5115,Z1351,Z1351⟩,⟨(R u108 Z2268 108),(R Z6776 u68 68),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3161,Z4176⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4240,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u91 Z1388 91),(R Z5154 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2316 101),(R Z6842 u68 68),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3200⟩,⟨⟨Z618,Z4408,Z618,Z618⟩,⟨Z1538,(R Z5588 u36 36),Z1538,Z1538⟩,⟨Z2541,(R Z6958 u70 70),Z2541,Z2541⟩,Z3304⟩,⟨⟨(R u80 Z816 80),(R Z4556 u36 36),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1812,Z5869,Z1812,Z1812⟩,⟨Z2796,Z7212,Z2796,Z2796⟩,Z3642⟩,⟨⟨(R u88 Z1134 88),Z4698,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2150,(R Z6538 u104 104),Z2150,Z2150⟩,⟨(R u57 Z2955 57),(R Z7811 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z3885⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z4278,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1423 91),Z5190,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2371,(R Z6871 u68 68),Z2371,Z2371⟩,Z3240⟩,⟨⟨Z669,Z4448,Z669,Z669⟩,⟨(R u27 Z1558 27),Z5649,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2591 u116 116),(R Z7003 u70 70),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3339⟩,⟨⟨Z911,(R Z4588 u36 36),Z911,Z911⟩,⟨(R u101 Z1897 101),(R (R Z6000 u68 68) u104 104),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2841,(R Z7312 u104 104),Z2841,Z2841⟩,Z3707⟩,⟨⟨(R u88 Z1234 88),Z4732,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R Z2194 u44 44),(R (R Z6730 u68 68) u70 70),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u57 (R u27 Z3015 27) 57),Z4090⟩⟩,⟨⟨⟨Z497,Z4310,Z497,Z497⟩,⟨(R Z1494 u85 85),(R Z5375 u36 36),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2403,(R (R Z6895 u70 70) u71 71),Z2403,Z2403⟩,Z3268⟩,⟨⟨(R u80 Z700 80),Z4482,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u91 Z1598 91),Z5735,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2651 52),(R Z7030 u70 70),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3437⟩,⟨⟨(R u91 Z967 91),Z4626,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1971 37),(R Z6066 u70 70),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u52 Z2870 52),Z7525,(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3760⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),Z5083,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2255 108),(R (R Z6756 u68 68) u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u57 Z3118 57),Z4140⟩⟩,⟨⟨⟨(R u91 Z548 91),Z4352,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1511,Z5457,Z1511,Z1511⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z6921 u70 70),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3284⟩,⟨⟨(R u80 Z753 80),Z4524,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5780 u36 36),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z2734 101),(R Z7143 u71 71),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3570⟩,⟨⟨(R u21 Z1046 21),Z4664,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u121 Z2093 121),(R Z6098 u70 70),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2935 121),(R Z7742 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3841⟩,⟨⟨Z1356,Z5123,Z1356,Z1356⟩,⟨(R u108 Z2272 108),(R Z6796 u68 68),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3174,Z4184⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4196,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z1369 27),Z5129,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u37 Z2278 37),(R Z6803 u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3184⟩,⟨⟨(R u91 Z558 91),Z4362,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1516,Z5480,Z1516,Z1516⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z6927 u70 70),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3292⟩,⟨⟨(R u80 Z804 80),Z4534,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1755,Z5812,Z1755,Z1755⟩,⟨Z2771,Z7174,Z2771,Z2771⟩,Z3579⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z4676,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u121 Z2109 121),Z6196,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2942 121),Z7756,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3863⟩⟩,⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4252,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u27 Z1396 27),Z5170,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2339,(R (R Z6848 u68 68) u104 104),Z2339,Z2339⟩,Z3205⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4422,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1544,(R Z5608 u36 36),Z1544,Z1544⟩,⟨(R u52 Z2557 52),(R Z6987 u70 70),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3311⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R Z4566 u36 36),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R Z5956 u68 68) u70 70),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2803,Z7254,Z2803,Z2803⟩,Z3663⟩,⟨⟨(R u21 Z1160 21),Z4710,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u108 Z2157 108),(R (R Z6714 u68 68) u70 70),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z2976 121),Z4054⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4288,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1429 91),Z5221,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2379,(R Z6877 u68 68),Z2379,Z2379⟩,Z3252⟩,⟨⟨Z678,Z4460,Z678,Z678⟩,⟨(R u27 Z1570 27),(R Z5670 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2600 52),(R (R Z7010 u70 70) u104 104),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3376⟩,⟨⟨Z924,Z4602,Z924,Z924⟩,⟨(R u101 Z1903 101),(R (R Z6032 u70 70) u71 71),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2854,(R Z7371 u104 104),Z2854,Z2854⟩,Z3718⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),(R Z5002 u36 36),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u108 Z2203 108),(R (R Z6738 u68 68) u71 71),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3052,Z4106⟩⟩,⟨⟨⟨(R Z507 u66 66),Z4324,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1500,Z5431,Z1500,Z1500⟩,⟨Z2429,(R Z6901 u70 70),Z2429,Z2429⟩,Z3273⟩,⟨⟨(R u80 Z709 80),Z4502,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R Z1629 u16 16),Z5749,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u52 Z2660 52),(R Z7051 u71 71),(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3456⟩,⟨⟨(R u91 Z980 91),Z4640,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1996 101),(R Z6080 u70 70),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u88 Z2889 88),(R Z7540 u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3810⟩,⟨⟨Z1328,Z5091,Z1328,Z1328⟩,⟨(R u108 Z2261 108),(R Z6765 u68 68),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 Z3138 121),(R Z4150 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4214 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1379 91),Z5139,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2294 37),(R (R Z6831 u68 68) u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3192⟩,⟨⟨(R Z589 u44 44),Z4380,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1520,Z5490,Z1520,Z1520⟩,⟨(R u80 Z2477 80),(R Z6949 u70 70),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3296⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4542,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R Z1763 u66 66),Z5821,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R Z2779 u38 38),Z7182,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3613⟩,⟨⟨(R u21 Z1102 21),Z4684,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z2138 u44 44),Z6256,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2947 57),Z7761,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4262,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u27 Z1400 27),Z5179,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2348,(R Z6854 u68 68),Z2348,Z2348⟩,Z3209⟩,⟨⟨Z647,(R Z4430 u36 36),Z647,Z647⟩,⟨Z1548,(R Z5616 u36 36),Z1548,Z1548⟩,⟨Z2584,(R (R Z6993 u70 70) u104 104),Z2584,Z2584⟩,Z3315⟩,⟨⟨(R u65 Z859 65),(R Z4574 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1890 101),(R Z5966 u68 68),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2811,(R Z7267 u104 104),Z2811,Z2811⟩,Z3670⟩,⟨⟨(R u88 Z1183 88),Z4718,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2161,(R (R Z6721 u68 68) u70 70),Z2161,Z2161⟩,(R u121 Z2980 121),Z4072⟩⟩,⟨⟨⟨Z471,Z4296,Z471,Z471⟩,⟨(R u21 Z1455 21),Z5266,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2383,(R (R Z6884 u70 70) u71 71),Z2383,Z2383⟩,Z3260⟩,⟨⟨Z688,Z4468,Z688,Z688⟩,⟨(R u91 Z1584 91),(R Z5710 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2641 u116 116),(R (R Z7015 u70 70) u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3384⟩,⟨⟨(R Z933 u66 66),Z4612,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u101 Z1939 101),(R Z6045 u70 70),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2858,Z7385,Z2858,Z2858⟩,Z3742⟩,⟨⟨(R u88 Z1245 88),Z5040,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2214,(R (R Z6743 u68 68) u71 71),Z2214,Z2214⟩,(R u108 Z3094 108),Z4114⟩⟩,⟨⟨⟨Z512,Z4334,Z512,Z512⟩,⟨Z1504,Z5441,Z1504,Z1504⟩,⟨Z2433,(R Z6908 u70 70),Z2433,Z2433⟩,Z3277⟩,⟨⟨(R Z722 u70 70),Z4510,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u88 Z1634 88),(R Z5769 u36 36),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u52 (R Z2672 u36 36) 52),(R Z7126 u71 71),(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,Z3519⟩,⟨⟨(R u52 Z993 52),Z4650,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z6084 u70 70),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2915 57),Z7694,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3820⟩,⟨⟨Z1344,Z5098,Z1344,Z1344⟩,⟨(R u108 Z2265 108),(R (R Z6771 u68 68) u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3155,Z4164⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4226,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u91 Z1384 91),Z5145,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2310 101),(R Z6838 u68 68),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3197⟩,⟨⟨(R u80 Z603 80),Z4394,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1534,Z5504,Z1534,Z1534⟩,⟨(R u121 Z2525 121),(R Z6954 u70 70),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3301⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4550,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1799,Z5848,Z1799,Z1799⟩,⟨Z2792,Z7205,Z2792,Z2792⟩,Z3617⟩,⟨⟨Z1115,Z4692,Z1115,Z1115⟩,⟨(R u108 Z2145 108),Z6494,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2951 57),Z7784,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3881⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4272,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1404 27),Z5187,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2354 u38 38),(R (R Z6860 u68 68) u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3233⟩,⟨⟨Z665,Z4442,Z665,Z665⟩,⟨Z1552,Z5636,Z1552,Z1552⟩,⟨(R Z2588 u116 116),(R Z6999 u70 70),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3331⟩,⟨⟨Z896,(R Z4582 u36 36),Z896,Z896⟩,⟨(R u101 Z1894 101),(R Z5990 u68 68),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2830,Z7281,Z2830,Z2830⟩,Z3692⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z4726,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2170,(R (R Z6726 u68 68) u70 70),Z2170,Z2170⟩,(R u57 (R u27 Z3003 27) 57),(R Z4084 u36 36)⟩⟩,⟨⟨⟨Z488,Z4304,Z488,Z488⟩,⟨Z1477,(R Z5317 u36 36),Z1477,Z1477⟩,⟨Z2392,(R (R Z6891 u70 70) u71 71),Z2392,Z2392⟩,Z3265⟩,⟨⟨(R Z694 u16 16),(R Z4476 u36 36),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u91 Z1592 91),Z5724,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2646,(R Z7026 u70 70),Z2646,Z2646⟩,Z3432⟩,⟨⟨(R u27 Z941 27),Z4620,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1962 37),(R Z6058 u70 70),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u52 Z2864 52),Z7519,(R u52 Z2864 52),(R u52 Z2864 52)⟩,Z3750⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),Z5071,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2252 108),(R Z6753 u68 68),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u57 Z3106 57),Z4126⟩⟩,⟨⟨⟨(R u91 Z541 91),Z4346,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1508,Z5450,Z1508,Z1508⟩,⟨Z2438,(R Z6915 u70 70),Z2438,Z2438⟩,Z3281⟩,⟨⟨Z744,Z4518,Z744,Z744⟩,⟨(R u80 Z1648 80),(R Z5775 u36 36),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7139 u71 71),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3563⟩,⟨⟨(R u88 Z1016 88),Z4658,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u57 Z2067 57),(R Z6092 u70 70),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2931 121),(R Z7733 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3833⟩,⟨⟨Z1352,Z5116,Z1352,Z1352⟩,⟨(R u108 Z2269 108),(R Z6777 u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3169,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4242,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u91 Z1390 91),(R Z5155 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2317 101),(R Z6843 u68 68),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3201⟩,⟨⟨Z621,Z4410,Z621,Z621⟩,⟨Z1539,Z5594,Z1539,Z1539⟩,⟨(R u52 Z2544 52),(R Z6982 u70 70),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3305⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4558 u36 36),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1813,Z5870,Z1813,Z1813⟩,⟨Z2797,Z7238,Z2797,Z2797⟩,Z3644⟩,⟨⟨(R u88 Z1136 88),Z4700,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2152,Z6564,Z2152,Z2152⟩,⟨(R u57 Z2956 57),Z7840,(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4280,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1424 91),Z5192,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2374,(R Z6872 u68 68),Z2374,Z2374⟩,Z3245⟩,⟨⟨Z670,Z4450,Z670,Z670⟩,⟨(R u27 Z1559 27),Z5656,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2592,(R Z7004 u70 70),Z2592,Z2592⟩,Z3341⟩,⟨⟨Z913,Z4590,Z913,Z913⟩,⟨(R u101 Z1898 101),(R Z6012 u68 68),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2847,Z7343,Z2847,Z2847⟩,Z3708⟩,⟨⟨(R u88 Z1236 88),Z4906,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u108 Z2197 108),(R (R Z6731 u68 68) u71 71),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 (R u91 Z3029 91) 121),Z4094⟩⟩,⟨⟨⟨Z498,Z4312,Z498,Z498⟩,⟨(R Z1495 u85 85),(R Z5376 u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2404,(R (R Z6896 u70 70) u71 71),Z2404,Z2404⟩,Z3269⟩,⟨⟨(R u80 Z701 80),Z4486,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1603,Z5736,Z1603,Z1603⟩,⟨(R u52 Z2652 52),(R Z7034 u70 70),(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3441⟩,⟨⟨(R u91 Z971 91),Z4630,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1972 37),(R Z6068 u70 70),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u52 Z2871 52),Z7526,(R u52 Z2871 52),(R u52 Z2871 52)⟩,Z3762⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),Z5084,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2257 108),(R Z6758 u68 68),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u57 Z3123 57),Z4142⟩⟩,⟨⟨⟨(R u91 Z550 91),Z4354,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1512,Z5462,Z1512,Z1512⟩,⟨(R u108 Z2462 108),(R Z6922 u70 70),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3285⟩,⟨⟨(R u80 Z754 80),Z4526,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5783 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2738 101),(R (R Z7151 u71 71) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3572⟩,⟨⟨(R u21 Z1051 21),Z4666,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u121 Z2096 121),Z6170,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2938 121),(R Z7743 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3854⟩,⟨⟨Z1357,Z5124,Z1357,Z1357⟩,⟨(R u108 Z2273 108),(R Z6797 u68 68),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3178,Z4186⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24227 ok24227)
