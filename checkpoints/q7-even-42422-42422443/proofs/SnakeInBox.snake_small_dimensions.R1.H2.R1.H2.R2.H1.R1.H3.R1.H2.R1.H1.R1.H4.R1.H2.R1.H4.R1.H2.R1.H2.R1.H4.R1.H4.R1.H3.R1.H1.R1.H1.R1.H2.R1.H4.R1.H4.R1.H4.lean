import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s33810 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309885) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 8412616103305648078876) (lf 1351717) (lf 1351717)) (node (lf 17248559295) (lf 7231763262812585050120) (lf 17248559295) (lf 17248559295)) (node (lf 15772442787) (lf 1153042461221421082) (lf 15772442787) (lf 15772442787))) (node (node (lf 22541666164743) (lf 1116999920173121560) (lf 22541666164743) (lf 22541666164743)) (node (lf 1417261) (lf 9371954890327439704108) (lf 1417261) (lf 1417261)) (node (lf 1925325) (lf 5460875833932270125068) (lf 1925325) (lf 1925325)) (node (lf 1067481769849749676) (lf 140753461870660) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516339658901) (lf 1026916381881040942) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702322458773) (lf 1112473779885522958) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330785941) (lf 8191345237617185357836) (lf 121510330785941) (lf 121510330785941)) (lf 8523833403)) (node (node (lf 51129237069837) (lf 1144037459983581280) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311931) (lf 891820490371940420) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810525) (lf 8117261028144852451348) (lf 1810525) (lf 1810525)) (lf 1157564758855778496))) (node (node (node (lf 1335431) (lf 3342663) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 7379535385880762466334) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681115941660810297348) (lf 6051225685288554807304) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1099004218327990436) (lf 130855843692580) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 147336437276676) (lf 1116999920441557020) (lf 147336437276676) (lf 147336437276676)) (node (lf 129754989961380) (lf 8486529204579442917448) (lf 129754989961380) (lf 129754989961380)) (node (lf 14832738501) (lf 7305577262904345001996) (lf 14832738501) (lf 14832738501)) (node (lf 2007267) (lf 130856649359452) (lf 2007267) (lf 2007267))) (node (node (lf 10671562903) (lf 954870335869190202) (lf 10671562903) (lf 10671562903)) (node (lf 1466535) (lf 114361222987796) (lf 1466535) (lf 1466535)) (node (lf 14967038163) (lf 1153002877996924942) (lf 14967038163) (lf 14967038163)) (lf 141304224768221)) (node (node (lf 10537312397) (lf 9297861658262689251352) (lf 10537312397) (lf 10537312397)) (node (lf 68723570745373) (lf 140754065850436) (lf 68723570745373) (lf 68723570745373)) (node (lf 8265136760400524181660) (lf 1071964473386369044) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3178765))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 3154452519) (lf 7379562412976084877352) (lf 3154452519) (lf 3154452519)) (node (lf 127008023060679) (lf 8117414143935113560072) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121016421) (lf 990906279848017980) (lf 8121016421) (lf 8121016421))) (node (node (lf 9597722761) (lf 878296496611885096) (lf 9597722761) (lf 9597722761)) (node (lf 4362461229) (lf 882803942382665736) (lf 4362461229) (lf 4362461229)) (node (lf 16040714439) (lf 6936714439023520940044) (lf 16040714439) (lf 16040714439)) (lf 8121131061)) (node (node (lf 10268893333) (lf 1116999922857476160) (lf 10268893333) (lf 10268893333)) (node (lf 8120639513) (lf 1112496870435356698) (lf 8120639513) (lf 8120639513)) (node (lf 16711868569) (lf 936852086116024334) (lf 16711868569) (lf 16711868569)) (lf 9445872513900345000124)) (node (node (lf 10551960982613777367054) (lf 7379454319987958022172) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 139100905971885) (lf 15973613619) (lf 139100905971885) (lf 139100905971885)) (node (lf 9371954918371161194702) (lf 130857722609684) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3408153))) (node (node (node (lf 1543577607) (lf 3441021) (lf 1543577607) (lf 1543577607)) (node (lf 101716168319113) (lf 7379481350381815316524) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512009) (lf 1071965572092706824) (lf 13490512009) (lf 13490512009)) (node (lf 1925227) (lf 1071965576119238724) (lf 1925227) (lf 1925227))) (node (node (lf 10403111059) (lf 1144021519011135528) (lf 10403111059) (lf 10403111059)) (node (lf 1466531) (lf 846775145632071692) (lf 1466531) (lf 1466531)) (node (lf 14430134419) (lf 936856484028383244) (lf 14430134419) (lf 14430134419)) (lf 991351)) (node (node (lf 10404368998033204142098) (lf 1035944475614822484) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 67624059232283) (lf 990882084149420068) (lf 67624059232283) (lf 67624059232283)) (node (lf 1117015867118911640) (lf 990906276761010190) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 9445881518900173848766)) (node (node (lf 1843359) (lf 7084333436405832597532) (lf 1843359) (lf 1843359)) (node (lf 8523341871) (lf 5460866824533992112136) (lf 8523341871) (lf 8523341871)) (node (lf 15101321425) (lf 8117450182627737239578) (lf 15101321425) (lf 15101321425)) (lf 3195179)))) (node (node (node (node (lf 286727) (lf 3440961) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 9298113862040845713436) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027620231151800) (lf 8190993954647226564616) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 936852087592419364) (lf 7852564549) (lf 7852564549))) (node (node (lf 9740205152083657170950) (lf 783712101566103580) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 4094009381) (lf 7822284277342989189172) (lf 4094009381) (lf 4094009381)) (node (lf 1925327) (lf 7231763265011608305676) (lf 1925327) (lf 1925327)) (node (lf 140203773452495) (lf 130855843971142) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117110136348821) (lf 878307492533633076) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 891811142040076302) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832803989) (lf 1062971567246131212) (lf 14832803989) (lf 14832803989)) (lf 16980599003)) (node (node (lf 51131384569877) (lf 1117018061242564708) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064438813) (lf 114362363600964) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718556701) (lf 1071946881200062484) (lf 68725718556701) (lf 68725718556701)) (lf 3227907))) (node (node (node (lf 1597579) (lf 3375445) (lf 1597579) (lf 1597579)) (node (lf 125906229469349) (lf 7084324435803647606824) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670172896167502018) (lf 936833394015420424) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6913024071) (lf 130857722740772) (lf 6913024071) (lf 6913024071))) (node (node (lf 11611119757) (lf 783713205909569566) (lf 11611119757) (lf 11611119757)) (node (lf 1433647) (lf 135799215906830) (lf 1433647) (lf 1433647)) (node (lf 14832738445) (lf 1062930885315297292) (lf 14832738445) (lf 14832738445)) (node (lf 2023651) (lf 140752388227166) (lf 2023651) (lf 2023651))) (node (node (lf 14429642899) (lf 1035935129162006586) (lf 14429642899) (lf 14429642899)) (node (lf 2023615) (lf 990890334245060628) (lf 2023615) (lf 2023615)) (node (lf 14967038103) (lf 7305604285601620901902) (lf 14967038103) (lf 14967038103)) (lf 139105067049149)) (node (node (lf 14832345229) (lf 9150395792063801491480) (lf 14832345229) (lf 14832345229)) (node (lf 106115557187765) (lf 135803646296134) (lf 106115557187765) (lf 106115557187765)) (node (lf 9298167940976408625308) (lf 8191246162823429537812) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3293453))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 11745419427) (lf 8412616109902717845544) (lf 11745419427) (lf 11745419427)) (node (lf 8486430125394151096454) (lf 1153024867827154952) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 843849) (lf 140751448539196) (lf 843849) (lf 843849))) (node (node (lf 14026924169) (lf 837761898996252712) (lf 14026924169) (lf 14026924169)) (node (lf 532527) (lf 990866690986631176) (lf 532527) (lf 532527)) (node (lf 16040714383) (lf 8117306059743079727116) (lf 16040714383) (lf 16040714383)) (lf 7852564565)) (node (node (lf 1253527) (lf 963880284506996808) (lf 1253527) (lf 1253527)) (node (lf 16711622837) (lf 114359545028634) (lf 16711622837) (lf 16711622837)) (node (lf 16711852233) (lf 7305793436785970806798) (lf 16711852233) (lf 16711852233)) (lf 1720444884563509310)) (node (node (lf 14966579355) (lf 8412471988117571960860) (lf 14966579355) (lf 14966579355)) (node (lf 9298023808194401697964) (lf 17181573299) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9371954918370892693662) (lf 936838892781600794) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3162395))) (node (node (node (lf 4764852231) (lf 3408255) (lf 4764852231) (lf 4764852231)) (node (lf 101166412513416) (lf 9297969755648862617644) (lf 101166412513416) (lf 101166412513416)) (node (lf 14027399305) (lf 129756331835400) (lf 14027399305) (lf 14027399305)) (node (lf 15906726115) (lf 129756332326980) (lf 15906726115) (lf 15906726115))) (node (node (lf 1220629) (lf 878304193461829676) (lf 1220629) (lf 1220629)) (node (lf 33538661720085) (lf 114358604947468) (lf 33538661720085) (lf 33538661720085)) (node (lf 51132995625029) (lf 1153029266142167052) (lf 51132995625029) (lf 51132995625029)) (lf 2040055)) (node (node (lf 102814874558611) (lf 1008923977362178134) (lf 102814874558611) (lf 102814874558611)) (node (lf 138001528627387) (lf 882808893070671932) (lf 138001528627387) (lf 138001528627387)) (node (lf 6241869851) (lf 140751448162318) (lf 6241869851) (lf 6241869851)) (lf 141304359002305)) (node (node (lf 1843357) (lf 8412526031313100505116) (lf 1843357) (lf 1843357)) (node (lf 17114341567) (lf 7231754255613330292744) (lf 17114341567) (lf 17114341567)) (node (lf 1843421) (lf 936857584479551514) (lf 1843421) (lf 1843421)) (lf 3391797)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195205) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274414891845003001860) (lf 9150611967044938924060) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630403) (lf 5682263782215928414216) (lf 1630403) (lf 1630403)) (node (lf 125909316706469) (lf 1071964474460110884) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 11342651529) (lf 878307490923020316) (lf 11342651529) (lf 11342651529)) (node (lf 3020201997) (lf 9298059832039456702516) (lf 3020201997) (lf 3020201997)) (node (lf 1925339) (lf 8190993956846249820172) (lf 1925339) (lf 1925339)) (node (lf 1144045712696983726) (lf 1071977670881542214) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7822230218758660702340) (lf 1026927929504596020) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516119) (lf 129754385727502) (lf 516119) (lf 516119)) (node (lf 134705007206597) (lf 140753327194124) (lf 134705007206597) (lf 134705007206597)) (lf 17114816699)) (node (node (lf 12684861595) (lf 1144039659006836836) (lf 12684861595) (lf 12684861595)) (node (lf 35738221977629) (lf 1112510067393658948) (lf 35738221977629) (lf 35738221977629)) (node (lf 12839492372788973043740) (lf 8117414150532183326740) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3326211))) (node (node (node (lf 7158066364012550996100) (lf 3277149) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 6641611585233067819048) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 1153006176129204232) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 127008828350631) (lf 1071964476070723644) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1216014783430647814) (lf 963877533244899358) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 131403384938639) (lf 639585917299965960) (lf 131403384938639) (lf 131403384938639)) (node (lf 6375989319) (lf 7231817308207136849932) (lf 6375989319) (lf 6375989319)) (node (lf 2056371) (lf 1062971572614840412) (lf 2056371) (lf 2056371))) (node (node (lf 7895918115861830975622) (lf 1144021520219095098) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543157) (lf 135805659152404) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 1071941383239188494) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304224653533)) (node (node (lf 121508719730837) (lf 7895918118056491204636) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100906021045) (lf 120960238452787) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825498701855) (lf 999913476418420756) (lf 69825498701855) (lf 69825498701855)) (lf 3244303))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 15503515783) (lf 8265096200508301541416) (lf 15503515783) (lf 15503515783)) (node (lf 4899528773) (lf 8191237149027105013768) (lf 4899528773) (lf 4899528773)) (node (lf 827465) (lf 1153043563014766652) (lf 827465) (lf 827465))) (node (node (lf 1712269) (lf 900827139132686376) (lf 1712269) (lf 1712269)) (node (lf 1369129474180087848) (lf 130853897306120) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 14027432137) (lf 7305757406889440149516) (lf 14027432137) (lf 14027432137)) (lf 16712114357)) (node (node (lf 101715094446217) (lf 1035937878545055816) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416524441) (lf 135805524983834) (lf 12416524441) (lf 12416524441)) (node (lf 15101141145) (lf 1071964472983715854) (lf 15101141145) (lf 15101141145)) (lf 141304358887615)) (node (node (lf 14966579343) (lf 6641602571436743295004) (lf 14966579343) (lf 14966579343)) (node (lf 9298023808193998979228) (lf 129757271711838) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101321437) (lf 7305757414586021543962) (lf 15101321437) (lf 15101321437)) (lf 3293467))) (node (node (node (lf 13355786375) (lf 878287699444989976) (lf 13355786375) (lf 13355786375)) (node (lf 3959791651) (lf 7379562415175108132908) (lf 3959791651) (lf 3959791651)) (node (lf 876623) (lf 1071977666720792584) (lf 876623) (lf 876623)) (node (lf 139104127639781) (lf 1062970471492583492) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 46732801155093) (lf 1026915282369413164) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025196665124454420) (lf 990890333708189708) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 51132995510293) (lf 1062958373106401292) (lf 51132995510293) (lf 51132995510293)) (lf 2039929)) (node (node (lf 8043618172539944263818) (lf 1117010368419266646) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1126004373065261234) (lf 114361827221564) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16846135515) (lf 1153043559927758862) (lf 16846135515) (lf 16846135515)) (lf 141304224751841)) (node (node (lf 1335331) (lf 7379535384781250838556) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 8190984947447971807240) (lf 12819226783) (lf 12819226783)) (node (lf 1843409) (lf 1153030366593335322) (lf 1843409) (lf 1843409)) (lf 3408183)))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 7379454321087469649950) (lf 99517145063587) (lf 99517145063587)) (node (lf 55531042054213) (lf 936830095480487944) (lf 55531042054213) (lf 55531042054213)) (node (lf 134705543946405) (lf 1071965573971755044) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1155211) (lf 1008913529384468508) (lf 1155211) (lf 1155211)) (node (lf 130304812884133) (lf 7822320312737077985344) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027432133) (lf 5682263784414951669772) (lf 14027432133) (lf 14027432133)) (node (lf 9372022478413690945710) (lf 140753327669318) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5838675991) (lf 1144021519816441908) (lf 5838675991) (lf 5838675991)) (node (lf 1515687) (lf 1112473780288176148) (lf 1515687) (lf 1515687)) (node (lf 1761367) (lf 936830095883141134) (lf 1761367) (lf 1761367)) (lf 2072701)) (node (node (lf 121506572230805) (lf 1135043458626453624) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311901) (lf 130855037599795) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053766813) (lf 7305793440084505690132) (lf 139103053766813) (lf 139103053766813)) (lf 3178761))) (node (node (node (lf 2483101701) (lf 3440993) (lf 2483101701) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 8486313014205142695976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217785703672605851654) (lf 1071946880394756104) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108012517094375590) (lf 8191246184813662093372) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 11745222791) (lf 1116999920575774750) (lf 11745222791) (lf 11745222791)) (node (lf 130853629116558) (lf 693629112828510216) (lf 130853629116558) (lf 130853629116558)) (node (lf 14966989007) (lf 8191048000041778364428) (lf 14966989007) (lf 14966989007)) (node (lf 9224480056518695862450) (lf 130857723215966) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1261038683667218452) (lf 1008913531800387648) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362543129) (lf 846761396367941658) (lf 4362543129) (lf 4362543129)) (node (lf 14430150809) (lf 936838891976294414) (lf 14430150809) (lf 14430150809)) (lf 139104664527037)) (node (node (lf 17044242358287) (lf 6420223628153316507676) (lf 17044242358287) (lf 17044242358287)) (node (lf 106115557138589) (lf 15839395891) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202833862863) (lf 1071977667526098964) (lf 140202833862863) (lf 140202833862863)) (lf 3195157))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 335909) (lf 9298167911833444024360) (lf 335909) (lf 335909)) (node (lf 114912455614661) (lf 936857583271591944) (lf 114912455614661) (lf 114912455614661)) (node (lf 991305) (lf 936857587298123844) (lf 991305) (lf 991305))) (node (node (lf 1812111379) (lf 1026913083346157608) (lf 1812111379) (lf 1812111379)) (node (lf 417827) (lf 1112467182681440268) (lf 417827) (lf 417827)) (node (lf 14430150867) (lf 1062952875548180492) (lf 14430150867) (lf 14430150867)) (lf 16443547861)) (node (node (lf 1253513) (lf 1144024269602144328) (lf 1253513) (lf 1253513)) (node (lf 1531963) (lf 114360215560228) (lf 1531963) (lf 1531963)) (node (lf 1008923978503880856) (lf 8191246159524894654478) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 140203773386943)) (node (node (lf 1302685) (lf 7895981168451274506268) (lf 1302685) (lf 1302685)) (node (lf 8523358271) (lf 140754066063454) (lf 8523358271) (lf 8523358271)) (node (lf 15101321425) (lf 1071960075742445594) (lf 15101321425) (lf 15101321425)) (lf 3195173))) (node (node (node (lf 13355901063) (lf 900827138058944536) (lf 13355901063) (lf 13355901063)) (node (lf 1342104577880981538) (lf 9150485875051465343020) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1486246157188972610) (lf 1153043559525105672) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 130307497500845) (lf 1071978770258968644) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516071190675) (lf 1135001673426501676) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025317) (lf 140749501988876) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832804051) (lf 999913475881549836) (lf 14832804051) (lf 14832804051)) (lf 1153058410315284664)) (node (node (lf 15944730714125) (lf 1026943873429831776) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548349) (lf 1112510066856788028) (lf 1548349) (lf 1548349)) (node (lf 14967070875) (lf 6936669407425293664276) (lf 14967070875) (lf 14967070875)) (lf 1157564759124410592)) (node (node (lf 319523) (lf 7822284264148849655836) (lf 319523) (lf 319523)) (node (lf 4362592317) (lf 5460875831733246869512) (lf 4362592317) (lf 4362592317)) (node (lf 15504023779) (lf 130855843610650) (lf 15504023779) (lf 15504023779)) (lf 3391803))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 8486403079600620503068) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559225) (lf 7305550239107557474312) (lf 12953559225) (lf 12953559225)) (node (lf 8634112179769926238370) (lf 1071978767440396314) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 9740061028098481635332) (lf 878288799225069596) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 368677) (lf 7084387492795500675124) (lf 368677) (lf 368677)) (node (lf 1679499) (lf 5682236762817187397644) (lf 1679499) (lf 1679499)) (node (lf 1135037413930401964) (lf 990906280519106630) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 99516071190661) (lf 1116999921649516590) (lf 99516071190661) (lf 99516071190661)) (node (lf 6936804533563976614036) (lf 738668407637180430) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 1062970467734487052) (lf 117112149942421) (lf 117112149942421)) (lf 8255266875)) (node (node (lf 51131384569883) (lf 1144037463741677664) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064504365) (lf 1112497972765573188) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725987057749) (lf 1071941383641841684) (lf 68725987057749) (lf 68725987057749)) (lf 1157563659344150720))) (node (node (node (lf 1597575) (lf 3162443) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 6420241649148895789096) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940565910645915652) (lf 6936669400828223897608) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9003074083391570215076) (lf 140751448342564) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 147337511018500) (lf 1135014318951071772) (lf 147337511018500) (lf 147337511018500)) (node (lf 129753983254668) (lf 9150611991234194735176) (lf 129753983254668) (lf 129753983254668)) (node (lf 15906480325) (lf 936830095748923404) (lf 15906480325) (lf 15906480325)) (node (lf 2007251) (lf 140752254009436) (lf 2007251) (lf 2007251))) (node (node (lf 10268893319) (lf 1008913531397734458) (lf 10268893319) (lf 10268893319)) (node (lf 1466519) (lf 114359142375444) (lf 1466519) (lf 1466519)) (node (lf 14430134471) (lf 6051225688587089690638) (lf 14430134471) (lf 14430134471)) (lf 141304224768189)) (node (node (lf 12684861589) (lf 7379454317788934766616) (lf 12684861589) (lf 12684861589)) (node (lf 95507501207548606221221916) (lf 114362497417267) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9298167940976811344028) (lf 1153029266679037972) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3195149))) (node (node (node (lf 2483200005) (lf 3359091) (lf 2483200005) (lf 2483200005)) (node (lf 11342766243) (lf 8486367057400671240232) (lf 11342766243) (lf 11342766243)) (node (lf 127008023109831) (lf 8191201120230085984264) (lf 127008023109831) (lf 127008023109831)) (node (lf 6913040457) (lf 999913479102775356) (lf 6913040457) (lf 6913040457))) (node (node (lf 1171597) (lf 783718698635870248) (lf 1171597) (lf 1171597)) (node (lf 385069) (lf 1112496869227397128) (lf 385069) (lf 385069)) (node (lf 13893165199) (lf 7231862344203410636812) (lf 13893165199) (lf 13893165199)) (lf 8389566565)) (node (node (lf 84122774184073) (lf 1135014321366990912) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526453) (lf 1112497969947000858) (lf 12953526453) (lf 12953526453)) (node (lf 15101239497) (lf 8117414147233648443406) (lf 15101239497) (lf 15101239497)) (lf 9335178535360133824700)) (node (node (lf 10671579287) (lf 7822176177757792567324) (lf 10671579287) (lf 10671579287)) (node (lf 139100905971869) (lf 15973613747) (lf 139100905971869) (lf 139100905971869)) (node (lf 8265145767599913156766) (lf 6936714446720102334490) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3424537))) (node (node (node (lf 2617319431) (lf 3539325) (lf 2617319431) (lf 2617319431)) (node (lf 828755251310133384) (lf 6862999537914772619308) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14027399365) (lf 1153030365385375752) (lf 14027399365) (lf 14027399365)) (node (lf 876643) (lf 1153030369411907652) (lf 876643) (lf 876643))) (node (node (lf 14161207443) (lf 783720902490964012) (lf 14161207443) (lf 14161207443)) (node (lf 1466515) (lf 1112492471449255948) (lf 1466515) (lf 1466515)) (node (lf 14698569875) (lf 8191237151226128269324) (lf 14698569875) (lf 14698569875)) (lf 1040503)) (node (node (lf 10404369013426501156891) (lf 1117009268907638868) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4228341787) (lf 135805525065764) (lf 4228341787) (lf 4228341787)) (node (lf 1794139) (lf 999913476015767566) (lf 1794139) (lf 1794139)) (lf 9408965512754617893054)) (node (node (lf 1286297) (lf 6862999529118679597084) (lf 1286297) (lf 1286297)) (node (lf 8523341855) (lf 5682227753418909384712) (lf 8523341855) (lf 8523341855)) (node (lf 17248821471) (lf 1062957274534281242) (lf 17248821471) (lf 17248821471)) (lf 3309867)))) (node (node (node (node (lf 286739) (lf 3522881) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 8265105201110486532124) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 565315) (lf 1062927586511929352) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 1062952877158793252) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740205152083657170948) (lf 878300893853155356) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 3020201997) (lf 9298023803242437673012) (lf 3020201997) (lf 3020201997)) (node (lf 1695883) (lf 7305550241306580729868) (lf 1695883) (lf 1695883)) (node (lf 140203773452463) (lf 140751448621126) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6641530511650192507012) (lf 900827139937992756) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857884217955877012) (lf 114358739165198) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443416773) (lf 1071978766500872204) (lf 16443416773) (lf 16443416773)) (lf 16980598971)) (node (node (lf 51131384569869) (lf 1117018065000661092) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860077) (lf 135803646279748) (lf 68723570860077) (lf 68723570860077)) (node (lf 12839492374438441861204) (lf 7231970434992514236436) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3252619))) (node (node (node (lf 1335443) (lf 3391829) (lf 1335443) (lf 1335443)) (node (lf 125905424130181) (lf 7379472340983537303592) (lf 125905424130181) (lf 125905424130181)) (node (lf 7822338331541218279556) (lf 8117261021547782684680) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6912794663) (lf 936856487249608764) (lf 6912794663) (lf 6912794663))) (node (node (lf 7527046286980775231620) (lf 837756401438113822) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 385063) (lf 16577593395) (lf 385063) (lf 385063)) (node (lf 15906480269) (lf 1071938084570038284) (lf 15906480269) (lf 15906480269)) (node (lf 2023603) (lf 15973843152) (lf 2023603) (lf 2023603))) (node (node (lf 10671546503) (lf 1116994971498381370) (lf 10671546503) (lf 10671546503)) (node (lf 1368215) (lf 1112510064172433428) (lf 1368215) (lf 1368215)) (node (lf 14430036119) (lf 936833394418073614) (lf 14430036119) (lf 14430036119)) (lf 141304224719085)) (node (node (lf 14832607389) (lf 7822284261949826400280) (lf 14832607389) (lf 14832607389)) (node (lf 106115557187757) (lf 130855171833907) (lf 106115557187757) (lf 106115557187757)) (node (lf 1826911) (lf 1071965572898013204) (lf 1826911) (lf 1826911)) (lf 3326221))) (node (node (node (lf 10000343173) (lf 3375481) (lf 10000343173) (lf 10000343173)) (node (lf 15503515811) (lf 8486403086197690269736) (lf 15503515811) (lf 15503515811)) (node (lf 8486466154191170060422) (lf 7305793433487435923464) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 843817) (lf 1062970470955712572) (lf 843817) (lf 843817))) (node (node (lf 1712271) (lf 878304193193394216) (lf 1712271) (lf 1712271)) (node (lf 368681) (lf 990890333439754248) (lf 368681) (lf 368681)) (node (lf 8781650092566125265038) (lf 1062939681408450572) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16980582645)) (node (node (lf 10268876937) (lf 1008916280780783688) (lf 10268876937) (lf 10268876937)) (node (lf 12953526441) (lf 135803645935642) (lf 12953526441) (lf 12953526441)) (node (lf 14295834777) (lf 936856484162600974) (lf 14295834777) (lf 14295834777)) (lf 141304358985967)) (node (node (lf 10671546511) (lf 8486258964412544385052) (lf 10671546511) (lf 10671546511)) (node (lf 9298023808194401697948) (lf 17181573239) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1843297) (lf 1062939682347974682) (lf 1843297) (lf 1843297)) (lf 3195163))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9597689991) (lf 9597689991)) (node (lf 101166412497032) (lf 7084387488397454164012) (lf 101166412497032) (lf 101166412497032)) (node (lf 936859236700815496) (lf 130855843463176) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16846266603) (lf 130855843954756) (lf 16846266603) (lf 16846266603))) (node (node (lf 29138736029715) (lf 864785695783780396) (lf 29138736029715) (lf 29138736029715)) (node (lf 93091568025198314593337380) (lf 114361222922252) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51132995624981) (lf 936857583540027404) (lf 51132995624981) (lf 51132995624981)) (lf 2089207)) (node (node (lf 120407060603027) (lf 1026938372113596502) (lf 120407060603027) (lf 120407060603027)) (node (lf 138001394393243) (lf 1112496872717058108) (lf 138001394393243) (lf 138001394393243)) (node (lf 6376087579) (lf 1062970467868704782) (lf 6376087579) (lf 6376087579)) (lf 141304358969569)) (node (node (lf 1581209) (lf 9150395794262824747036) (lf 1581209) (lf 1581209)) (node (lf 12819325103) (lf 7305541231908302716936) (lf 12819325103) (lf 12819325103)) (node (lf 15101305041) (lf 8117459189826991996954) (lf 15101305041) (lf 15101305041)) (lf 3424565)))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 9150620974244193681436) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 6936642379230459625480) (lf 1728707) (lf 1728707)) (node (lf 134706081079493) (lf 1153029267752779812) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 13490135177) (lf 900805696709787676) (lf 13490135177) (lf 13490135177)) (node (lf 4094009357) (lf 9298023806540972556346) (lf 4094009357) (lf 4094009357)) (node (lf 1794187) (lf 1062927586780364812) (lf 1794187) (lf 1794187)) (node (lf 1076488969238724782) (lf 1153042464174211142) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7822230220957683957892) (lf 1035935128759353396) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123072213014) (lf 130853897355278) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 121510330671253) (lf 140753461411852) (lf 121510330671253) (lf 121510330671253)) (lf 16846250171)) (node (node (lf 14832345243) (lf 1117019164512288870) (lf 14832345243) (lf 14832345243)) (node (lf 68723839311925) (lf 1112511166905303108) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103322218715) (lf 1062952876085051412) (lf 139103322218715) (lf 139103322218715)) (lf 3514795))) (node (node (node (lf 1089541) (lf 3342685) (lf 1089541) (lf 1089541)) (node (lf 125906229436549) (lf 6862972514117985091624) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 7231862342004387381256) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 1153029269363392572) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1216014783430770703) (lf 1008893187278503966) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 131404458745999) (lf 639585921863368712) (lf 131404458745999) (lf 131404458745999)) (node (lf 5302181903) (lf 7305604284502109274124) (lf 5302181903) (lf 5302181903)) (node (lf 1859795) (lf 1071978771869581404) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 900827140743299136) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 140749502054420) (lf 3825639449) (lf 3825639449)) (node (lf 15101255893) (lf 1153006176531857422) (lf 15101255893) (lf 15101255893)) (lf 141304224653501)) (node (node (lf 121508719730829) (lf 8264852999531353325596) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916399599773) (lf 120960239165532) (lf 103916399599773) (lf 103916399599773)) (node (lf 69825364418591) (lf 129756331933716) (lf 69825364418591) (lf 69825364418591)) (lf 3260687))) (node (node (node (lf 11074117765) (lf 3506553) (lf 11074117765) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 8486457129393218813992) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 40136939708425) (lf 1062957273326321672) (lf 40136939708425) (lf 40136939708425)) (node (lf 827433) (lf 130857722937404) (lf 827433) (lf 827433))) (node (node (lf 1712265) (lf 954870334661230632) (lf 1712265) (lf 1712265)) (node (lf 1466419) (lf 140749501956104) (lf 1466419) (lf 1466419)) (node (lf 15101206729) (lf 936852085981806604) (lf 15101206729) (lf 15101206729)) (lf 16980549861)) (node (node (lf 10268876937) (lf 1117002668079775816) (lf 10268876937) (lf 10268876937)) (node (lf 16711622825) (lf 130852218888218) (lf 16711622825) (lf 16711622825)) (node (lf 16711950489) (lf 1153029266276384782) (lf 16711950489) (lf 16711950489)) (lf 141304358756543)) (node (node (lf 14966841503) (lf 6862963500321660567580) (lf 14966841503) (lf 14966841503)) (node (lf 1564735) (lf 135805525540958) (lf 1564735) (lf 1564735)) (node (lf 123710025212113) (lf 936852086921330714) (lf 123710025212113) (lf 123710025212113)) (lf 3326235))) (node (node (node (lf 10134610055) (lf 878294296514854936) (lf 10134610055) (lf 10134610055)) (node (lf 7181131821) (lf 9298023798844391161900) (lf 7181131821) (lf 7181131821)) (node (lf 745539) (lf 1153042460013461512) (lf 745539) (lf 745539)) (node (lf 139104127639725) (lf 1071977670747324484) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46732801187861) (lf 1026927928967725100) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447589) (lf 1112510063635562508) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327672045589) (lf 1071965572361142284) (lf 64327672045589) (lf 64327672045589)) (lf 1693419988264583224)) (node (node (lf 8043618171440365453450) (lf 1144031962425442390) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 114361826730044) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853147) (lf 130857722560526) (lf 14832853147) (lf 14832853147)) (lf 141304224751809)) (node (node (lf 2617548835) (lf 8412553052910864777244) (lf 2617548835) (lf 2617548835)) (node (lf 17114325167) (lf 1062926487000285192) (lf 17114325167) (lf 17114325167)) (node (lf 2105569) (lf 990906277566316570) (lf 2105569) (lf 2105569)) (lf 3424567)))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 7895981169550786134046) (lf 125905424130211) (lf 125905424130211)) (node (lf 11953940565910847266882) (lf 1062930885046861832) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1099008066820260036) (lf 990906278237405220) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1171595) (lf 1026906486276390940) (lf 1171595) (lf 1171595)) (node (lf 130303739076749) (lf 8486457146985404858440) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832771277) (lf 6051198665889813790732) (lf 14832771277) (lf 14832771277)) (node (lf 958547) (lf 140753461887046) (lf 958547) (lf 958547))) (node (node (lf 2080563207) (lf 864793392365174842) (lf 2080563207) (lf 2080563207)) (node (lf 1515671) (lf 846758097833058324) (lf 1515671) (lf 1515671)) (node (lf 52232641470535) (lf 8191020979543525720078) (lf 52232641470535) (lf 52232641470535)) (lf 1711436586065756220)) (node (node (lf 103914386186381) (lf 6346382606463792283672) (lf 103914386186381) (lf 103914386186381)) (node (lf 33538661785629) (lf 130855038509124) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103322218701) (lf 936856484565254164) (lf 139103322218701) (lf 139103322218701)) (lf 3211529))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (node (lf 8412526037914533249156) (lf 7379535391378320605224) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821732469624815622) (lf 7231970428395444469768) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108016365720617126) (lf 1062958376327626812) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11745353871) (lf 1144001176099864606) (lf 11745353871) (lf 11745353871)) (node (lf 130854635823246) (lf 806229004821676040) (lf 130854635823246) (lf 130854635823246)) (node (lf 16040730831) (lf 1062934183850229772) (lf 16040730831) (lf 16040730831)) (lf 2007157)) (node (node (lf 10330428896601853558792) (lf 1026926277485690944) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8120705081) (lf 846775146571595802) (lf 8120705081) (lf 8120705081)) (node (lf 15101255881) (lf 1062939681542668302) (lf 15101255881) (lf 15101255881)) (lf 139104664395965)) (node (node (lf 52228882915351) (lf 6641584557038233780252) (lf 52228882915351) (lf 52228882915351)) (node (lf 139101174472885) (lf 15839396019) (lf 139101174472885) (lf 139101174472885)) (node (lf 123710025097375) (lf 1153042460818767892) (lf 123710025097375) (lf 123710025097375)) (lf 3227925))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (node (lf 2751766537) (lf 8486529186987256873000) (lf 2751766537) (lf 2751766537)) (node (lf 13490512069) (lf 8117459179931387346952) (lf 13490512069) (lf 13490512069)) (node (lf 991273) (lf 8117459212916736180292) (lf 991273) (lf 991273))) (node (node (lf 10134659219) (lf 1026927928699289640) (lf 10134659219) (lf 10134659219)) (node (lf 417811) (lf 806225706555179020) (lf 417811) (lf 417811)) (node (lf 14698586323) (lf 1071960074802921484) (lf 14698586323) (lf 14698586323)) (lf 16443547829)) (node (node (lf 1515673) (lf 1008922877850550356) (lf 1515673) (lf 1515673)) (node (lf 34638710399003) (lf 114361223118884) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117015867253227672) (lf 1062958373240619022) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 9445881521099734106334)) (node (node (lf 12953313437) (lf 8264916049926136627228) (lf 12953313437) (lf 12953313437)) (node (lf 4228341791) (lf 15973842995) (lf 4228341791) (lf 4228341791)) (node (lf 17248821471) (lf 1153024869035114522) (lf 17248821471) (lf 17248821471)) (lf 3227941))) (node (node (node (lf 13356032135) (lf 954870333587488792) (lf 13356032135) (lf 13356032135)) (node (lf 1342130966160048162) (lf 7896161321232462676012) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1695949) (lf 130857722511368) (lf 1695949) (lf 1695949)) (node (lf 139104127393965) (lf 1153043563551637572) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516339626131) (lf 1135014320024813612) (lf 99516339626131) (lf 99516339626131)) (node (lf 103915996881045) (lf 666610813599121422) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916741) (lf 129756331868172) (lf 14295916741) (lf 14295916741)) (lf 2056315)) (node (node (lf 33537051025429) (lf 1035951072684589152) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738222026805) (lf 130854500663347) (lf 35738222026805) (lf 35738222026805)) (node (lf 14698569883) (lf 7231817312605183361044) (lf 14698569883) (lf 14698569883)) (lf 1157564759124410560)) (node (node (lf 11208532131) (lf 8412580074508629049372) (lf 11208532131) (lf 11208532131)) (node (lf 4362575929) (lf 5682236760618164142088) (lf 4362575929) (lf 4362575929)) (node (lf 15772459235) (lf 140751448260634) (lf 15772459235) (lf 15772459235)) (lf 3440955))))) (node (node (node (node (node (lf 286725) (lf 3375425) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 9150485866255372320796) (lf 55528357437477) (lf 55528357437477)) (node (lf 17248559293) (lf 936826796945555464) (lf 17248559293) (lf 17248559293)) (node (lf 1876069) (lf 130857722658842) (lf 1876069) (lf 1876069))) (node (node (lf 9740205143286557491204) (lf 756690503801831452) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 499757) (lf 7379535397975390371892) (lf 499757) (lf 499757)) (node (lf 1695939) (lf 6051171644292049518604) (lf 1695939) (lf 1695939)) (node (lf 9298226494919463764140) (lf 999913479773864006) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117110136316053) (lf 837768496066019380) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 846754799298174990) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832804037) (lf 1071977666989228044) (lf 14832804037) (lf 14832804037)) (lf 17114833147)) (node (node (lf 33537050976269) (lf 1035953267949748324) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504349) (lf 114362363183155) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555767837) (lf 1153006176934510612) (lf 53332555767837) (lf 53332555767837)) (lf 3162371))) (node (node (node (lf 1204363) (lf 3195211) (lf 1204363) (lf 1204363)) (node (lf 95119098552453) (lf 6641602578033813061672) (lf 95119098552453) (lf 95119098552453)) (node (lf 125908377215173) (lf 7231817306008113594376) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099008066820014244) (lf 1153042461892509732) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 147337511141389) (lf 1144021518205829148) (lf 147337511141389) (lf 147337511141389)) (node (lf 129754989961356) (lf 9150620998433449492552) (lf 129754989961356) (lf 129754989961356)) (node (lf 13758931085) (lf 8117234002149041668108) (lf 13758931085) (lf 13758931085)) (node (lf 2007219) (lf 129757271949406) (lf 2007219) (lf 2007219))) (node (node (lf 14429659287) (lf 1026922978950807610) (lf 14429659287) (lf 14429659287)) (node (lf 1564839) (lf 135803645886484) (lf 1564839) (lf 1564839)) (node (lf 14430134423) (lf 6936669404126758780942) (lf 14430134423) (lf 14430134423)) (lf 139105067180253)) (node (node (lf 14832345237) (lf 7084360455804573614104) (lf 14832345237) (lf 14832345237)) (node (lf 95509714830349899919622172) (lf 114362498310214) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9298167940976811278492) (lf 936857584076898324) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3244301))) (node (node (node (lf 4630683653) (lf 3391859) (lf 4630683653) (lf 4630683653)) (node (lf 11745435815) (lf 7822320299542938452008) (lf 11745435815) (lf 11745435815)) (node (lf 8486466157489772093634) (lf 1062952875279745032) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6913040425) (lf 129756332261436) (lf 6913040425) (lf 6913040425))) (node (node (lf 14026924173) (lf 878297596123529256) (lf 14026924173) (lf 14026924173)) (node (lf 4362461225) (lf 114361222889480) (lf 4362461225) (lf 4362461225)) (node (lf 16040845519) (lf 7305649320498383061004) (lf 16040845519) (lf 16040845519)) (lf 8389566549)) (node (node (lf 10268893333) (lf 1144021520621748288) (lf 10268893333) (lf 10268893333)) (node (lf 12416622761) (lf 114359544471578) (lf 12416622761) (lf 12416622761)) (node (lf 16711950549) (lf 1062952875682398222) (lf 16711950549) (lf 16711950549)) (lf 1720444884832141374)) (node (node (lf 10671579279) (lf 7895963154052764991516) (lf 10671579279) (lf 10671579279)) (node (lf 139100905906333) (lf 15973613687) (lf 139100905906333) (lf 139100905906333)) (node (lf 9371954918371161194654) (lf 7231862351899992031258) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3490073))) (node (node (node (lf 4764803079) (lf 3359103) (lf 4764803079) (lf 4764803079)) (node (lf 101166412513444) (lf 7084360466799689891884) (lf 101166412513444) (lf 101166412513444)) (node (lf 114912455598217) (lf 990906276358357000) (lf 114912455598217) (lf 114912455598217)) (node (lf 1007723) (lf 990906280384888900) (lf 1007723) (lf 1007723))) (node (node (lf 14161240211) (lf 810742500255236140) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 882803942651101196) (lf 1482805) (lf 1482805)) (node (lf 8043744303020015894674) (lf 1062957273594757132) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 974951)) (node (node (lf 10404369013426366930962) (lf 1135023667417153620) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 94905178124558541550665754) (lf 130852889976868) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376104027) (lf 129756331884558) (lf 6376104027) (lf 6376104027)) (lf 141304359002361)) (node (node (lf 12953297049) (lf 7084360458003596869660) (lf 12953297049) (lf 12953297049)) (node (lf 12953575611) (lf 6051162634893771505672) (lf 12953575611) (lf 12953575611)) (node (lf 15101305041) (lf 1071964473789022234) (lf 15101305041) (lf 15101305041)) (lf 3178801)))) (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (node (lf 88255274414894044227608610) (lf 9371909845535072895004) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 581699) (lf 1071934785766670344) (lf 581699) (lf 581699)) (node (lf 130307497681093) (lf 1153024869706203172) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 11342520455) (lf 837755301926486044) (lf 11342520455) (lf 11342520455)) (node (lf 4094009357) (lf 7822320306140008218676) (lf 4094009357) (lf 4094009357)) (node (lf 1794243) (lf 936826797213990924) (lf 1794243) (lf 1794243)) (node (lf 140203773255855) (lf 8191345269503022563398) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 7822122132367603810436) (lf 954870335466537012) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 516153) (lf 114361222938638) (lf 516153) (lf 516153)) (node (lf 14295802005) (lf 1153043559793541132) (lf 14295802005) (lf 14295802005)) (lf 17114816747)) (node (node (lf 10537361557) (lf 1135032459752079460) (lf 10537361557) (lf 10537361557)) (node (lf 68723570860061) (lf 990899676335603763) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839366271999406669852) (lf 7305757411287486660628) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3293443))) (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (node (lf 99517413499013) (lf 7822194198753371848744) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 1062934183581794312) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143526599) (lf 8117450201319434911804) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1171471) (lf 900827138461597726) (lf 1171471) (lf 1171471)) (node (lf 516143) (lf 16577839155) (lf 516143) (lf 516143)) (node (lf 8707854109071898083468) (lf 1153002877862707212) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056419) (lf 17181802704) (lf 2056419) (lf 2056419))) (node (node (lf 14429708439) (lf 1135009370007896122) (lf 14429708439) (lf 14429708439)) (node (lf 2023591) (lf 130851816235028) (lf 2023591) (lf 2023591)) (node (lf 122609976631495) (lf 8117261024846317568014) (lf 122609976631495) (lf 122609976631495)) (lf 141304224719069)) (node (node (lf 103914386137229) (lf 6198817663272125448220) (lf 103914386137229) (lf 103914386137229)) (node (lf 139101174472891) (lf 130855172726854) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825498701911) (lf 1153030366190682132) (lf 69825498701911) (lf 69825498701911)) (lf 3162383))) (node (node (node (lf 11074084997) (lf 3408249) (lf 11074084997) (lf 11074084997)) (node (lf 11745419399) (lf 9150485872852442087464) (lf 11745419399) (lf 11745419399)) (node (lf 8486466157489704943750) (lf 936856483759947784) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121016393) (lf 1153042463503122492) (lf 8121016393) (lf 8121016393))) (node (node (lf 1155209) (lf 864783496760524840) (lf 1155209) (lf 1155209)) (node (lf 532525) (lf 129754385678344) (lf 532525) (lf 532525)) (node (lf 14027448521) (lf 1071946880663191564) (lf 14027448521) (lf 14027448521)) (lf 16712114405)) (node (node (lf 12416393365) (lf 1026930675532202056) (lf 12416393365) (lf 12416393365)) (node (lf 12953526425) (lf 990876586591281178) (lf 12953526425) (lf 12953526425)) (node (lf 16711852185) (lf 8117450176030667472910) (lf 16711852185) (lf 16711852185)) (lf 141304358985951)) (node (node (lf 14966579351) (lf 9150341751067296202780) (lf 14966579351) (lf 14966579351)) (node (lf 9298023808194401632412) (lf 17181892816) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 193520556818524) (lf 1153011674895384602) (lf 193520556818524) (lf 193520556818524)) (lf 3244315))) (node (node (node (lf 10134560903) (lf 3506559) (lf 10134560903) (lf 10134560903)) (node (lf 3959808045) (lf 7379535393577343860780) (lf 3959808045) (lf 3959808045)) (node (lf 647235) (lf 140751448113160) (lf 647235) (lf 647235)) (node (lf 16040943843) (lf 140751448604740) (lf 16040943843) (lf 16040943843))) (node (node (lf 29139004497941) (lf 878307491996762156) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593337364) (lf 114358605504524) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 46734814781461) (lf 8117459182130410602508) (lf 46734814781461) (lf 46734814781461)) (lf 2023655)) (node (node (lf 6862900449933387776138) (lf 1026938375871692886) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 138001528610971) (lf 1112497972228702268) (lf 138001528610971) (lf 138001528610971)) (node (lf 14967087323) (lf 1071977667123445774) (lf 14967087323) (lf 14967087323)) (lf 141304358969537)) (node (node (lf 1843393) (lf 9297969746852769595420) (lf 1843393) (lf 1843393)) (node (lf 12819325087) (lf 936825697433911304) (lf 12819325087) (lf 12819325087)) (node (lf 17248821469) (lf 1062958374045925402) (lf 17248821469) (lf 17248821469)) (lf 3522869)))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 1138821) (lf 1138821)) (node (lf 88255274414894044227608580) (lf 9298275991627431346204) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1859779) (lf 7231790284410349322248) (lf 1859779) (lf 1859779)) (node (lf 134706081079461) (lf 936857585150640164) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 13490266249) (lf 900827138327379996) (lf 13490266249) (lf 13490266249)) (node (lf 33538124849165) (lf 8486403096093294919738) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925259) (lf 1071934786035105804) (lf 1925259) (lf 1925259)) (node (lf 1144045712696787118) (lf 1071978770393186374) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 7822230220957885309060) (lf 1116999922052169780) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515699) (lf 140747018231822) (lf 1515699) (lf 1515699)) (node (lf 134704470204565) (lf 7231790287708884205582) (lf 134704470204565) (lf 134704470204565)) (lf 16846119099)) (node (node (lf 86322065875085) (lf 1135033563021803622) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738221912093) (lf 129755526881348) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103053766869) (lf 1071960075339792404) (lf 139103053766869) (lf 139103053766869)) (lf 3547567))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 6641602578041397330052) (lf 7379481348182792060968) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821735768226848834) (lf 7305649318299359805448) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1108016365720846534) (lf 936857586761252924) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 9961593105864873598982) (lf 1008913529518686238) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 104465350049934) (lf 1112467182413004808) (lf 104465350049934) (lf 104465350049934)) (node (lf 6375989263) (lf 936833394283855884) (lf 6375989263) (lf 6375989263)) (node (lf 1859763) (lf 130857723199580) (lf 1859763) (lf 1859763))) (node (node (lf 31337759285257) (lf 954870336271843392) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120639541) (lf 140754065457172) (lf 8120639541) (lf 8120639541)) (node (lf 14430150857) (lf 7231862345302922264590) (lf 14430150857) (lf 14430150857)) (lf 141304224522429)) (node (node (lf 8117414155484147122316) (lf 9371657643955939688476) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139100906021037) (lf 135804451684444) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025195735) (lf 130855843561492) (lf 123710025195735) (lf 123710025195735)) (lf 3293455))) (node (node (node (lf 13221601413) (lf 3539321) (lf 13221601413) (lf 13221601413)) (node (lf 1384489) (lf 9298113868637915480104) (lf 1384489) (lf 1384489)) (node (lf 4899528713) (lf 1071964472581062664) (lf 4899528713) (lf 4899528713)) (node (lf 8121000009) (lf 140753327587388) (lf 8121000009) (lf 8121000009))) (node (node (lf 114358739894408) (lf 963877533915988008) (lf 114358739894408) (lf 114358739894408)) (node (lf 434227) (lf 140754065358856) (lf 434227) (lf 434227)) (node (lf 1008921229322191048) (lf 8117414146134136815628) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16980549845)) (node (node (lf 12416393365) (lf 1117002671837872200) (lf 12416393365) (lf 12416393365)) (node (lf 16711622809) (lf 140747823538202) (lf 16711622809) (lf 16711622809)) (node (lf 16711753881) (lf 936857583674245134) (lf 16711753881) (lf 16711753881)) (lf 140204578824415)) (node (node (lf 122606218076303) (lf 7084324429206577840156) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592315) (lf 130856782643251) (lf 4362592315) (lf 4362592315)) (node (lf 141302345490653) (lf 8117414153830718210074) (lf 141302345490653) (lf 141302345490653)) (lf 3359007))) (node (node (node (lf 11208351879) (lf 878300893584719896) (lf 11208351879) (lf 11208351879)) (node (lf 3959808035) (lf 7822320301741961707564) (lf 3959808035) (lf 3959808035)) (node (lf 876611) (lf 1062971566977695752) (lf 876611) (lf 876611)) (node (lf 139104127590605) (lf 1153042464039993412) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 83417800140907063963435012) (lf 1116987274916986924) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916265447573) (lf 130851279364108) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308438262509879364) (lf 1153030365653811212) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 17249018101)) (node (node (lf 8043618172539877081226) (lf 1144031966183538774) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1126003273486450842) (lf 135803646214204) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14967070931) (lf 140753327210510) (lf 14967070931) (lf 14967070931)) (lf 141304224555201)) (node (node (lf 303139) (lf 9297996768450533867548) (lf 303139) (lf 303139)) (node (lf 17114325151) (lf 1071933686255026184) (lf 17114325151) (lf 17114325151)) (node (lf 17248821457) (lf 999913476821073946) (lf 17248821457) (lf 17248821457)) (lf 3522871)))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 1138823) (lf 1138823)) (node (lf 99517413499043) (lf 8264916051025648255006) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953868501719538221060) (lf 1071938084301602824) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1099008066820260004) (lf 999913477492162596) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1269899) (lf 1026927927893983260) (lf 1269899) (lf 1269899)) (node (lf 130304812884109) (lf 9150539933640156676168) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906513101) (lf 6936642381429482881036) (lf 15906513101) (lf 15906513101)) (node (lf 111830139851395718072385586) (lf 999920077514719324) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5838725143) (lf 878307492936286266) (lf 5838725143) (lf 5838725143)) (node (lf 2023609) (lf 882803943187972116) (lf 2023609) (lf 2023609)) (node (lf 52232641372183) (lf 1062930885449515022) (lf 52232641372183) (lf 52232641372183)) (lf 14020088513050675216444)) (node (node (lf 121506572230797) (lf 7084252369413516525592) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570810925) (lf 135805659545668) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103053717661) (lf 8117450179329202356244) (lf 139103053717661) (lf 139103053717661)) (lf 3227913))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 7896044225443127574568) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 7305757404690416893960) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870067985174806694) (lf 1071965575582367804) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13892837519) (lf 1144021518340046878) (lf 13892837519) (lf 13892837519)) (node (lf 1071961176664227982) (lf 1112473779482869768) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027448463) (lf 1071941383104970764) (lf 14027448463) (lf 14027448463)) (lf 8389599349)) (node (node (lf 1261038683667218440) (lf 1026927930309902400) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 3825541145) (lf 1112492472388780058) (lf 3825541145) (lf 3825541145)) (node (lf 16711950551) (lf 7231970431693979353102) (lf 16711950551) (lf 16711950551)) (lf 139104127525053)) (node (node (lf 52228882915343) (lf 6862945485923151052828) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557073053) (lf 15839395959) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202699612375) (lf 1062971567783002132) (lf 140202699612375) (lf 140202699612375)) (lf 3277077))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (node (lf 335881) (lf 9150611973642008690728) (lf 335881) (lf 335881)) (node (lf 110514274869385) (lf 8191246156226359771144) (lf 110514274869385) (lf 110514274869385)) (node (lf 598057) (lf 8191246189211708604484) (lf 598057) (lf 598057))) (node (node (lf 10403094675) (lf 1035935127954047016) (lf 10403094675) (lf 10403094675)) (node (lf 1482931) (lf 1112470481216372748) (lf 1482931) (lf 1482931)) (node (lf 14295916691) (lf 1153024868095590412) (lf 14295916691) (lf 14295916691)) (lf 16443416757)) (node (node (lf 32437673631771) (lf 1026937272601968724) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124059) (lf 114360216117284) (lf 4094124059) (lf 4094124059)) (node (lf 1117010369560772760) (lf 1071965572495360014) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 9445881521099734106302)) (node (node (lf 1302681) (lf 9150359765465805717532) (lf 1302681) (lf 1302681)) (node (lf 8523341883) (lf 17181892844) (lf 8523341883) (lf 8523341883)) (node (lf 1843423) (lf 7305793443383040573466) (lf 1843423) (lf 1843423)) (lf 3309861))) (node (node (node (lf 7305658333200028598407) (lf 1026904287253135384) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1342130966965370924) (lf 8265105209906579554348) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1679555) (lf 140753327161352) (lf 1679555) (lf 1679555)) (node (lf 1135037413930598604) (lf 130857723002948) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 117108525670547) (lf 1144021519279570988) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702859460773) (lf 693632411363393550) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295916693) (lf 130855843495948) (lf 14295916693) (lf 14295916693)) (lf 8523849851)) (node (node (lf 51129237069845) (lf 1117015865977405536) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738222026797) (lf 140750106288188) (lf 35738222026797) (lf 35738222026797)) (node (lf 16846119067) (lf 7305604288900155785236) (lf 16846119067) (lf 16846119067)) (lf 9482770506747171569856)) (node (node (lf 15235063971) (lf 9150449837458353291292) (lf 15235063971) (lf 15235063971)) (node (lf 1441187619047702584) (lf 6051171642093026263048) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15772475619) (lf 1062970468674011162) (lf 15772475619) (lf 15772475619)) (lf 3195197))))) (node (node (node (node (node (lf 155655) (lf 3408193) (lf 155655) (lf 155655)) (node (lf 55528894308389) (lf 9298059818845317169180) (lf 55528894308389) (lf 55528894308389)) (node (lf 17248559289) (lf 8117206978352254140424) (lf 17248559289) (lf 17248559289)) (node (lf 6778806341) (lf 7305757420083579682852) (lf 6778806341) (lf 6778806341))) (node (node (lf 9740205152082650513412) (lf 878294296783290396) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 368653) (lf 9297996781644673400884) (lf 368653) (lf 368653)) (node (lf 1794255) (lf 6936615359831718608908) (lf 1794255) (lf 1794255)) (node (lf 1135037413527748780) (lf 129756332343366) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 117108525670533) (lf 878304193998700596) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759956) (lf 891790796242968590) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443482325) (lf 1153042460281896972) (lf 16443482325) (lf 16443482325)) (lf 16980599019)) (node (node (lf 51129237020685) (lf 1035953271707844708) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860085) (lf 114362364092484) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057693) (lf 936838892378947604) (lf 68725987057693) (lf 68725987057693)) (lf 3195139))) (node (node (node (lf 1335435) (lf 3342667) (lf 1335435) (lf 1335435)) (node (lf 125905692598437) (lf 6862963506918730334248) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377247941) (lf 7305604282303086018568) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 1071978768111484964) (lf 1892455) (lf 1892455))) (node (node (lf 1206988891270258692) (lf 878294296917508126) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1062952877763625100) (lf 9150621013826612281444) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15906611405) (lf 8191020978444014092300) (lf 15906611405) (lf 15906611405)) (node (lf 2056439) (lf 130856783577182) (lf 2056439) (lf 2056439))) (node (node (lf 10671546515) (lf 1026927929907249210) (lf 10671546515) (lf 10671546515)) (node (lf 1564823) (lf 990873288056397844) (lf 1564823) (lf 1564823)) (node (lf 14967038151) (lf 7231817309306648477710) (lf 14967038151) (lf 14967038151)) (lf 139105067180221)) (node (node (lf 12684861581) (lf 7379508360984463310872) (lf 12684861581) (lf 12684861581)) (node (lf 95509714816837451367415836) (lf 114362497818694) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9298154428528259072156) (lf 8117459186528457113620) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3260685))) (node (node (node (lf 4630814725) (lf 3539315) (lf 4630814725) (lf 4630814725)) (node (lf 15503532199) (lf 8265042157312772997160) (lf 15503532199) (lf 15503532199)) (node (lf 7896134315035445444742) (lf 1071960074534486024) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 991335) (lf 130855843889212) (lf 991335) (lf 991335))) (node (node (lf 1171593) (lf 878300894658461736) (lf 1171593) (lf 1171593)) (node (lf 385065) (lf 135803645788168) (lf 385065) (lf 385065)) (node (lf 14966972559) (lf 936838891842076684) (lf 14966972559) (lf 14966972559)) (lf 8389566517)) (node (node (lf 10268893321) (lf 954873085252239432) (lf 10268893321) (lf 10268893321)) (node (lf 12416622745) (lf 114361223036954) (lf 12416622745) (lf 12416622745)) (node (lf 15101239449) (lf 1153024868229808142) (lf 15101239449) (lf 15101239449)) (lf 14093884496544902398014)) (node (node (lf 12819095707) (lf 8264898035527627112476) (lf 12819095707) (lf 12819095707)) (node (lf 7084401006900703232156) (lf 16577839312) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9371954918371161129118) (lf 7305649328194964455450) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3522841))) (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (node (lf 92919873962120) (lf 7379508371979579588652) (lf 92919873962120) (lf 92919873962120)) (node (lf 13490495625) (lf 999913475613114376) (lf 13490495625) (lf 13490495625)) (node (lf 16040960235) (lf 999913479639646276) (lf 16040960235) (lf 16040960235))) (node (node (lf 7748434236364146507923) (lf 878300894926897196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 1112497969007476748) (lf 33538930286629) (lf 33538930286629)) (node (lf 1744981) (lf 1071964472849498124) (lf 1744981) (lf 1744981)) (lf 974935)) (node (node (lf 10404369013426501148690) (lf 1008923973604081750) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 105016045559963) (lf 140754065588260) (lf 105016045559963) (lf 105016045559963)) (node (lf 8255152219) (lf 130855843512334) (lf 8255152219) (lf 8255152219)) (lf 141304359002337)) (node (node (lf 1581213) (lf 7379508363183486566428) (lf 1581213) (lf 1581213)) (node (lf 12953575599) (lf 6936606350433440595976) (lf 12953575599) (lf 12953575599)) (node (lf 17248821469) (lf 1153029267081691162) (lf 17248821469) (lf 17248821469)) (lf 3309873)))) (node (node (node (node (lf 548899) (lf 3178821) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 9371954881531346681884) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 1152999579059339272) (lf 1614019) (lf 1614019)) (node (lf 130307497681061) (lf 936856485638996004) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 13490004103) (lf 878304192388087836) (lf 13490004103) (lf 13490004103)) (node (lf 4094009381) (lf 8486403092794760036404) (lf 4094009381) (lf 4094009381)) (node (lf 1925315) (lf 8117206980551277395980) (lf 1925315) (lf 1925315)) (node (lf 1144045712696983758) (lf 1062970471626801222) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 7822230220957885309074) (lf 1026919680415924276) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 466967) (lf 990869989521514510) (lf 466967) (lf 466967)) (node (lf 16443416725) (lf 130857722544140) (lf 16443416725) (lf 16443416725)) (lf 17114816731)) (node (node (lf 10537361549) (lf 1135032463510175844) (lf 10537361549) (lf 10537361549)) (node (lf 35738221977645) (lf 990899682174271556) (lf 35738221977645) (lf 35738221977645)) (node (lf 12839492374438441861148) (lf 936852086518677524) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3318163))) (node (node (node (lf 1597603) (lf 3195229) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 8486276985408123666472) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 1071941382836535304) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526567) (lf 1062957276815982652) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1216014782356905990) (lf 963857191004717086) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 385039) (lf 806221308240166920) (lf 385039) (lf 385039)) (node (lf 1695823) (lf 6936669403027247153164) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 17181819088) (lf 2056403) (lf 2056403))) (node (node (lf 14429642887) (lf 1135014320964337722) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361316282518) (lf 130853897404436) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 118211661586583) (lf 1062934183984447502) (lf 118211661586583) (lf 118211661586583)) (lf 141304224719037)) (node (node (lf 121506572181645) (lf 6346391615862070296604) (lf 121506572181645) (lf 121506572181645)) (node (lf 103916399665325) (lf 140754065866822) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690001951) (lf 990906277163663380) (lf 53332690001951) (lf 53332690001951)) (lf 3211535))) (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (node (lf 15503581351) (lf 9298059825442386935848) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 8117450172732132589576) (lf 1646665) (lf 1646665)) (node (lf 991333) (lf 1062971570467356732) (lf 991333) (lf 991333))) (node (node (lf 14026907785) (lf 878307491728326696) (lf 14026907785) (lf 14026907785)) (node (lf 532521) (lf 130851010928648) (lf 532521) (lf 532521)) (node (lf 15101206735) (lf 7231970430594467725324) (lf 15101206735) (lf 15101206735)) (lf 16712114389)) (node (node (lf 1253525) (lf 1026930679290298440) (lf 1253525) (lf 1253525)) (node (lf 16711688377) (lf 129754385825818) (lf 16711688377) (lf 16711688377)) (node (lf 16711950537) (lf 1062957273728974862) (lf 16711950537) (lf 16711950537)) (lf 141304358887647)) (node (node (lf 12819095695) (lf 9297915703657241051164) (lf 12819095695) (lf 12819095695)) (node (lf 9298010295745849426076) (lf 130856648409139) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 23623114846) (lf 7231970438291049119770) (lf 23623114846) (lf 23623114846)) (lf 3277083))) (node (node (node (lf 11208302727) (lf 3539327) (lf 11208302727) (lf 11208302727)) (node (lf 7181033517) (lf 9297996777246626889772) (lf 7181033517) (lf 7181033517)) (node (lf 745551) (lf 1062970467466051592) (lf 745551) (lf 745551)) (node (lf 16846282987) (lf 8191345268403510935620) (lf 16846282987) (lf 16846282987))) (node (node (lf 46731190542357) (lf 900827139401121836) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568007182266614972436) (lf 135803645820940) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 64327672045637) (lf 8191246158425383026700) (lf 64327672045637) (lf 64327672045637)) (lf 2023639)) (node (node (lf 8043492070650799079562) (lf 1035945575126450262) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855787295844221082) (lf 114361826246707) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832853203) (lf 1153042460416114702) (lf 14832853203) (lf 14832853203)) (lf 141304358772929)) (node (node (lf 1008911880251736216) (lf 7084387479601361141788) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 17114325179) (lf 8117197971152999383048) (lf 17114325179) (lf 17114325179)) (node (lf 17248821457) (lf 1071965573300666394) (lf 17248821457) (lf 17248821457)) (lf 3359031)))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 6862945487022662680606) (lf 95119098552483) (lf 95119098552483)) (node (lf 1613893) (lf 7305577260705321746440) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 8117459195324550135844) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7379454317793297612932) (lf 954870333855924252) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 103915460010125) (lf 9298059835337991585850) (lf 103915460010125) (lf 103915460010125)) (node (lf 8634058124478226382986) (lf 1152999579327774732) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1144045712428351662) (lf 130857723019334) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 2080579607) (lf 1135014320561684532) (lf 2080579607) (lf 2080579607)) (node (lf 1564857) (lf 140754065408014) (lf 1564857) (lf 1564857)) (node (lf 9003002017000365523092) (lf 7305577264003856629774) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9372081034554964132026)) (node (node (lf 103914386186389) (lf 1144040762276560998) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311917) (lf 135805525327940) (lf 68723839311917) (lf 68723839311917)) (node (lf 121510733455517) (lf 1153024868632461332) (lf 121510733455517) (lf 121510733455517)) (lf 3383707))) (node (node (node (lf 1409359877) (lf 3375457) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113757855906) (lf 7379508369780556333096) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98530627489893313900199942) (lf 936838891573641224) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720846502) (lf 8117459208518689669180) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10671480967) (lf 1026907585788018718) (lf 10671480967) (lf 10671480967)) (node (lf 130854635823270) (lf 806225706286743560) (lf 130854635823270) (lf 130854635823270)) (node (lf 14027448519) (lf 8117261023746805940236) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 140753327849564) (lf 1728691) (lf 1728691))) (node (node (lf 1261021641035644936) (lf 963877535526600768) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4362543145) (lf 738675004706947098) (lf 4362543145) (lf 4362543145)) (node (lf 16711868629) (lf 7305649321597894688782) (lf 16711868629) (lf 16711868629)) (lf 139104664527069)) (node (node (lf 1302559) (lf 6346436651858344083484) (lf 1302559) (lf 1302559)) (node (lf 106115557138605) (lf 122059750793310) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202833862875) (lf 140751448211476) (lf 140202833862875) (lf 140202833862875)) (lf 3326223))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 2751766537) (lf 8486511172588747358248) (lf 2751766537) (lf 2751766537)) (node (lf 4899512329) (lf 1153029265873731592) (lf 4899512329) (lf 4899512329)) (node (lf 6778593321) (lf 140753461805116) (lf 6778593321) (lf 6778593321))) (node (node (lf 1204243) (lf 1008913530189774888) (lf 1204243) (lf 1204243)) (node (lf 483379) (lf 806222408020246540) (lf 483379) (lf 483379)) (node (lf 5839167571) (lf 8191201122429109239820) (lf 5839167571) (lf 5839167571)) (lf 16980549813)) (node (node (lf 12416393353) (lf 1135017070347386952) (lf 12416393353) (lf 12416393353)) (node (lf 9150449853405299277976) (lf 140747824095258) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1117015867253227720) (lf 8117459183229922230286) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 140204578824383)) (node (node (lf 8191210140077751713934) (lf 7379472334386467536924) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 135805659758686) (lf 4362592287) (lf 4362592287)) (node (lf 15101321437) (lf 1062952876487704602) (lf 15101321437) (lf 15101321437)) (lf 3178789))) (node (node (node (lf 13355835527) (lf 878307490654584856) (lf 13355835527) (lf 13355835527)) (node (lf 7181131811) (lf 8486403088396713525292) (lf 7181131811) (lf 7181131811)) (node (lf 876635) (lf 1071978766232436744) (lf 876635) (lf 876635)) (node (lf 139104127590573) (lf 1062971571004227652) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 83418980840616371454885892) (lf 1116999921515298860) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101716973625493) (lf 130853897338892) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308434414017740820) (lf 990906276626792460) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17249018041)) (node (node (lf 1286173) (lf 1026943869671735392) (lf 1286173) (lf 1286173)) (node (lf 1126004372998078618) (lf 990895278289027123) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16846151899) (lf 140753461428238) (lf 16846151899) (lf 16846151899)) (lf 141303956119745)) (node (node (lf 6644080675) (lf 7379562406379015110684) (lf 6644080675) (lf 6644080675)) (node (lf 1581121) (lf 1152998479547695112) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 129756331982874) (lf 6913040483) (lf 6913040483)) (lf 3359035)))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 9371720695450234617886) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940559313576148996) (lf 1153002877594271752) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1062975421309026468) (lf 129756332064804) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1155085) (lf 1035935127148740636) (lf 1155085) (lf 1155085)) (node (lf 103365704188044) (lf 8486511190180933402696) (lf 103365704188044) (lf 103365704188044)) (node (lf 14027432077) (lf 7231790286609372577804) (lf 14027432077) (lf 14027432077)) (node (lf 2056437) (lf 129757137731676) (lf 2056437) (lf 2056437))) (node (node (lf 10268893331) (lf 900827140340645946) (lf 10268893331) (lf 10268893331)) (node (lf 1564851) (lf 114359141818388) (lf 1564851) (lf 1564851)) (node (lf 12618104422856248672278) (lf 1071938084704256014) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 141304224768237)) (node (node (lf 121508719730843) (lf 7379400274593406222360) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570810909) (lf 140750643159108) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298167940976811344076) (lf 1062957274131628052) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3326217))) (node (node (node (lf 2483134469) (lf 3539297) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113757855876) (lf 8264979106917989695528) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127007486189767) (lf 936852085713371144) (lf 127007486189767) (lf 127007486189767)) (node (lf 843877) (lf 1153030368875036732) (lf 843877) (lf 843877))) (node (node (lf 7600842271574514024582) (lf 774711504212951080) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1071961176664227982) (lf 806234502379896840) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14966972615) (lf 1153006176397639692) (lf 14966972615) (lf 14966972615)) (lf 8121131093)) (node (node (lf 1261038683667202056) (lf 1035935129564659776) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 8120639529) (lf 882803943590625306) (lf 8120639529) (lf 8120639529)) (node (lf 16711868617) (lf 7305757407988951777294) (lf 16711868617) (lf 16711868617)) (lf 9445872513900345131196)) (node (node (lf 52231030431771) (lf 7084306414808068325404) (lf 52231030431771) (lf 52231030431771)) (node (lf 103915996946589) (lf 16577822928) (lf 103915996946589) (lf 103915996946589)) (node (lf 140202699579551) (lf 1071978767037743124) (lf 140202699579551) (lf 140202699579551)) (lf 3375385))) (node (node (node (lf 1006706695) (lf 3416479) (lf 1006706695) (lf 1006706695)) (node (lf 92919941079177) (lf 9150620980841263448104) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027399367) (lf 1062958372837965832) (lf 14027399367) (lf 14027399367)) (node (lf 8120770601) (lf 1062958376864497732) (lf 8120770601) (lf 8120770601))) (node (node (lf 14161191059) (lf 1116999921246863400) (lf 14161191059) (lf 14161191059)) (node (lf 1532083) (lf 806234502648332300) (lf 1532083) (lf 1532083)) (node (lf 14698602707) (lf 7305793435686459179020) (lf 14698602707) (lf 14698602707)) (lf 9298276040562678857908)) (node (node (lf 10404224882845128286226) (lf 1026937276360065108) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8254890043) (lf 135803646017572) (lf 8254890043) (lf 8254890043)) (node (lf 1117015867253129368) (lf 1153030365788028942) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 9445881521099733975230)) (node (node (lf 1581215) (lf 9297933718055750565916) (lf 1581215) (lf 1581215)) (node (lf 4228243487) (lf 5239505895649074839560) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490641) (lf 936856484967907354) (lf 141302345490641) (lf 141302345490641)) (lf 3162411))) (node (node (node (lf 1122313) (lf 1035935126880305176) (lf 1122313) (lf 1122313)) (node (lf 1342130966965354530) (lf 9371909854331165917228) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1794253) (lf 140753461379080) (lf 1794253) (lf 1794253)) (node (lf 1135037413930598572) (lf 140753327652932) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117110136283283) (lf 900827139535339566) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702859460757) (lf 806229005224329230) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510330785989) (lf 140751448145932) (lf 121510330785989) (lf 121510330785989)) (lf 8389615675)) (node (node (lf 33537051025421) (lf 1135030264486920288) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222026781) (lf 140754065784892) (lf 35738222026781) (lf 35738222026781)) (node (lf 9224371956933029675162) (lf 936833394820726804) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1157564759124213952)) (node (node (lf 1017911383462019235) (lf 9298023790048298139676) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12953575613) (lf 6936615357632695353352) (lf 12953575613) (lf 12953575613)) (node (lf 15504007331) (lf 1071977667928752154) (lf 15504007331) (lf 15504007331)) (lf 3277117))))))
set_option maxRecDepth 524288 in
private def p33810 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16821b8c2df0afa0dc27fdc1c51ff5412e387875e9fe300d47f850498ea20acc34a5047a01a16921b9c2df06e541161728110a087097401d8ef0a08300d481fc0a5207b1e8c42c879b206d40ee26c86b8a07317447ce503784ba3bc2422c8450d3940d60b2800b04fd40ce028819501ba044a818c35d185140be1ae8dfa8f73008411c408b90b21ee2044c08b000202227f0c05f1fc140b607b87bb90921eea815c0d902c91f263e48857101d40a612282b6a04f0b7c1b84fbb8ada3eea812c5e70b49408e24b90218cde19b435c501f83a21cba80ec01300420a9411c501b881e013c233842c9e9308ec17b832e90573d24415501980be00dc7f05017805a125a80ac13302191cbe2f1872ea0271d642e350118e9e1a52807c88303be22423a1c6cb0e853c662508f18a01b1c2c1b8500b882a1ae23fec8590ff940261728214a00f144c086500586961022801c2f702213ea62378fa88fff21043ff47ab90061eaa800c5050b4120be42c882e9fff15b43a785d50b8d3ff636a873e9ff703747934ff9806a028a7fbc47f08f63fd637786eb0b813fce19086b50c6d3fc605087a10f46215c42c87c90f36058400380869fdf05e47d44fed806a021a7f5c1e30ac11f3e42087ce8e5f1d3c2e347238e461cbc35c4fe980e211741354fe7856a1a627f2c6f70abd3f8e01a87a310b21e6c7f0c25d010d3f7e2008407065d3f7623e84831fb70b8c17080309fb3095c1054fd783963b227eac6f50d713f4e37b855a8fcf20d43f34fd183ce1e0a7cdc0411f353f3e02c84a10a2610aa0e5c1cb039e0cba7e6c4a50155172602d842e8b8b172424385c49f97122424885c29e7f1bac1f78f3e8ebf1bac3af4fc986a609a27e3c6fd0e8b1b8c3a24fc585ba04041a383069f8702741b7c2df06dd3f060a781ee9f7f07d477a47ad8f5a215c3cc4fbd86360c5c0eb4fbb8bae16927dcc32b064a075a413c82708f10dbe1f6836e9f6f3d34085488d86ba05fc4464fb581463ece3d280870f3b21243ce4fb1856a093c347436585ae05741b24faf85ae0d92455c3d507b222ac3f688ba9f5b2014432c86710c93eae2b581bd02c13ea606c81609f4f3e640514fa58f5e204642c88109f470fcc15a4fa182c23e7e76d87a09f373e6c0504f9d8a1216827cdc41d1f331eac40188189f2f207c42487b09f2b3b7c057480b9016203443147eb90a21faa7c9c0f105d91fde43387f69f23088c14f4f8f87e20ad21d8c3b11e493e3612386389ebb009400a8f5c9f170f9c7c14f3b8dd23cea7c4c5270b853e1e0ac81ee9f0b13e435c4f83848a0ad27c0c025002a3dca7bfc55f0aae054c28b42bf848a0afa7bec1a50b413dee37483531e753de61f986929eef0c9418b82688df31ba41a986f89eeb1ba437c4f73829e042a7b4c3e9081132de0c48cb68fdb0fbc7b447958f2a1fb2176c2d505d93dc637587050eb53dbe3c9813a9edb0b741dd83430dae0c1a7b5c07f01a93d0e3768f429ed302747b3c2df0e220dda7b2c809109f214442748538da61d023c9c79310a50c2e16e830a9eab027416f8f549ec70b741a183069b231fa44264d799af206046c84f618dae1d027afc79510153d760a7810c9eb717a42d04f598bca16827abc5f90c353cf679e813c8f8721443e14f5587ca0dba7a9c0e902713d461a184089e9f1ba43668f4306321be27a6c6e90da20d2437c4f4b81e204e27a4c85f0f81210e3df81388f2f1e5c421869c9e8f124c24181ab0b413d1618c83170eba1ab431b4f438bf218e27a0c8070fd3217c3f44f3f8e221d7a3f7c7970fde0c4a774c13906263ba43df4f3d8f8621444044f3b8d961be279cc6b1065d3cde38286b89e6b1b6c1844f3382b2025a3e2c131065d1e4e3c987c49d9b0b7c7664f3185be1bac38886b8860b0b74182430985ba0c22797c5370b853cb60a980969d9b1c447664f2b81360264794c15901a920b6433882c85771c143ae42b985720c9415d425383f6094a3dec8410f793c9e2b9816e86070b741814f2585be1c2c1ba4f238da61d0c790c6ad0c393c7e16f836e9e3b1b543a14f1b86263ba440246258dda092c2ff86368c3f187c35086249e33069428985a09e2f1b6430d4f1586a209a2789c527088d204e42488129d8b0d2c13483250811112602a8ec484d71044224426784ce0c641354f11849e17e431b4ef188aa3bc23efc8570fbd1e2e05187a50f16204c20f4f0f8f4e3c3642088309e17096c1074f0989b61ae23f1c03904b6021a3c7c78f0fc53c1e24e802f004e12ec782c667092d3c0e0a5810a9e03084c77fc8170fbb20d43ee4efd8aea1ae277dc6670d011f8642c87e09df33b743eb4ed79dae1f8277bc579092d3bd601f8ed501453bce023825708a63bc603280869ddf011c12c860b041d3bb642f88449037215c40d4eeb8fb221643cd4ee990ce1fba773c7df10ae1e82772c06901613b8e0588ee188e209ea76fc7a11dbb215c3d64147828e0cba76dc8570f913b663e58ed790b21eba76ac20f1da71e943edc8490fb520f62c186c50e3920ee41e883a9da3135c28f4ecf8dda091c1974ecd87de0dda765c3ef0e220dca764c4c9017d3b1e10d822b00613b16252842c8c7b093c31e4ec38c7e194c52f4ec1848e18da092c531024a158275fc247088218e275ec0a9054d3aee10b8225006126a619883391351) (ReplayFast.packedGroup 6 0x334a889c7830f021c143b1510183b202fa87cc3ef0e221d8a364c27102ee30fc669803521f238ac05387a510261e743d4878f0fce39145b78b73221a38d48878d4100ee391c88982a92202129c720845704ba107420f808701120b4436484e909e2181c0048061067209ec09c866510461f02880c667006a115c880841ea227076476451118bf218da887c0ad01a94436138817720810d8e09c82790f7e0d8c3f74ee19dc2423a885c7650e81442623d84890d0143e672284a3187e334c01a827102ee43e470481f5014e1ea43ee8f0b1df6391a785c6051e15441e2868430a20b1f6c3d280a6a1f33914251805b0c2e10b422d90f8a2071c642c850f9987e00d41388177207e38d2138d0f9019a30fc13882831c1144063028680a1ff102c03284530f22206420e4271a1f239140618d4100be06846c78037031e374c06c81a91c8215a40bb82af04e238d487d8e2b09e243f612e8457010e422420e50fb8c2e437a138c40d1dca1ebc3e5801104e2059287cc28719a543de26385c6a1eb19ac33490f389f6142c35c50f18ad205920a3c157028d43be3d580a0a1db14ac09850eb8c16115c20f50e98082114c8348205083d439e25186130d0a1b5421850e58c1a1ae2865c04f0a1a432a837d06f1039438e36a8740a1a3434486d50e180a2044a86fc45b089143763a785c0a1b703640be81608257049c0958030a1b33b7405747b38f9e1ecc05750d78ad215946e981c91c85435676b827aa0ef01542549076a1a71b6428b50d18f9242923e9c80f0ad21fc213ac03b00be102c0bb818f0342374c6c7856901b211e441387af0fa61e4484f827501613bde2628ef69e370ce41fe81171e35433e01c87850f321f5c043820f089e181421650cd8db21872865c46708554326021821501ee18142738430a18f01c401850c58a4e1112861d089083d430608686db045e42fe1a38304a17b030c6a050bb8ca2194c04350b9831a427285bc5dd0b8510f628c843ca16b07ec01850b38a061ae2858c187007a029a857c059086142b60c6901ea157184430c86b8a15315e439750a79e360ff2852c4f10845428e36685f90c39422e02b908aa143060476d856902ca00343f8509f8ad240aa84ec0dd02dd426e61f9099806a028284bc4a100b2144c21850958ad6215a849c05f015d05360a0814d065d42462608446a11f017c0585049898601dc05f50479ba6407e06e810ca02715bc2b886110d714046056809f01a9403638883ef204d3ffe0de8fab000e02ba7fdc02b02153f5e02f87a11dba02c27d0c0c71a813d1676e8f13855e3b92768cedd10cf017c42fc2af0161217616f904690b3026c7eb478b80821e2a092c6ef0249215e01e8fa090a313248244849898a4042397c4c50e5d211e264901e908b131480948358dd63d123a3c4bf1e251076205841c8843102c21044238816108a20dc40b0835107e205841e8a3f1b9c28f46f38dce3b42370c6e10de51b8e37187468e931b8c3a4443d881a10f221ac40d086910ee206843a8873103421c42f185aa0bc2175c2d505d50bbe16a82ee886f103421b4825831a3fea406c2df2019200e2628ffe8f8f20343e3431390a20c4a3c8c8030f211f4e40187d28f6f200c3db447990b211e2008c85900211f6642c87d89047217c422481f90be21723fcc85f0ff11f5643387d4900320d4400478990921e223f9c849103d1fc642b87f08f0b215c3c2469d908e1a7223cc82508f11fc6411847886271fcc18947878fe20c4a008c78700211e463c880108f1b1e3400847898f1200423c2c78500213b962598ee4a10f013c2164fcd81323f327e3c3e11f8d3e363768f8c85771bac15d45c9881e1722793c09d1e4d3c463768f1082e302740b8416d813a05b20b9c09d02e505d604e8174889b1044226444588221112764c09b1d9102fe04d80be8eb71bac3ad49a9867626a21bbc2df06ed0dd616f83748ec71bac3b1475d8dd61d720b7c09d02dd139620984e481570264055442b881e10aa3b0c6eb0ec1039e17180e6860f0b7418346398dda18e231ec6ed0c7918d637686349d831bb476046378dda18da31dc6ed0c75112e208844a888f10442234603882a180a214c40f085110c62078430885f103c217442d881e10b20ffc2e103fd3afe3778ebe8a631bbc2984ff3881e421a355c6ab1fe53f3e2078fce91570f5c4554449881e1122846c4e70b413e860bc80d91f42029a845c32f029a0bdc085508990221e6a843c05b0942144430c8430a10b17a480050838982125a832c57120c94206208845b1f9d41fe22b8e2aa0031284800507d897e3e227fdc09b1ff541ee23d84870b4141e62509077881e14142185075809e1284207850508ce10aa838c06d20e141ce066846aa0e301bc197479f90061e7a837c7a3014141b6369873ea0d7103c250850500b610aa834c0651fd93bb62ed8780847f0c4c34e8eed0fe108de11f8019046d0d361a1834d0215419e26d857ea0cb15bc35c50639d1212c475347f5862620343fa47438efe1d0c3c047cb90b21f2a830c02b0221417e20784990855417612e8088a0b71e6c3d1c8590f4541661138266a0af104c24b50558f4621643cd904ea0a7176426a5051881e016c216504f806a40da81ed03d01413b2e16f8eca90830114237846d09e2164420e88319062210440a504d8ada)) (q (ReplayFast.packedGroup 6 0x39048238e35082201c404b91811ba6060405087a11dba460c3a38e42a30712d40de80b2a303027406e810b043200c2823c4511dca411c3d7517f8082182c148825922e2028c3d487a50fba204c8048422a2fb334c8bb8e2b0082102c8be8e41030e446c05087a510261944852517d9a82334c8bb8e2b008207c472284a722f63824305829104b23bd405180090f421e9476e88130bd245348468422a2f7350466991771c5645045b7804d22ce38d4038809704c201040f88e450bd245ec273828701461e94409841d0ca2108a8bdc4a70b5215843988f3aa2f3042c36e810ca2ef334c722914120a238242518b6f210e18148bac29122e709647df5141a282031c5b750478816446c6c780410f462044050841d0302139c823514196de11848a0517180820a44305916f814645b67cc841ea2d71ebc3d180a2a2d319ac33486b8a283350466991411c5638d48b3c041214f0abc8538ee4a2cb042c08686dd0609458e34184970e3245862b18590a2bf03640bc8faaa2bb08d411c8615060d456e21c82a922b3189c349514188ce2dba89ac0df0d71402627384192012043a08ac11504153c2e2be909c96e7419435c866b092d2dbe06a8b73187e334c8a08e4104ba456471a8f0b1c56115c5b74f0b9c8a456471a80770986111c61f825d006a07c425190511c12099c1488ff90f521e943ee879d1e1644d4216842900b214dc6c78187139219544e64f0b9c8a414470484a3006a07c44e08fed030e00246c78f0b00b210b28aac40f0946125a8a0cb73187e334c872915b1c6a45548a08e2aa2b7334c8accc3f22af44c48275155987e334c5b9825d21ca39148288e0904ce0a448a9c29f14553d6e2738f5aa2a3148c272514f88ae4222828c4a320a145362b685731c86374c87dc4b521f5452e06f84e4a1cb391425381f116e22dd422b8e2b0bd2421428285a90ae215bc214873721c945260158238a0a3185c8285147a09e44f67a28798a24f10e47cb8ee4822b0b94087c115002e043a86bc29104ae3fe482d8feca14f1ebc84dc7a322852dce893844f187e334c89e8e2b04ba2dbe8a3840b2282390461f911b1b1e053c12e909b1a8201dc01a81f116de2dcc02b82871ff21ea43d28e470fce1e3c3ce8813083a139c853810d055203747648dd3036e435c0c08ff0a28330fc12e9141228f3824148860b2112002477a5141987e2dd45b881f10bd200d4722912d2282139c20e914590321eac8a1c2870145450672284a703e22dc45ba85a10b5212442b8856f0e6e1ae40fe86030c5a391a84dc40b187e00d40f8805f211238248a08e412236363c0a780572286097487e8fed09ce1e6c08687a321360a04051509b80ae30fc02f802b01ba08e46e9825503023fb482d909aa287102c88d8d8f00ae053c20881f11c8a2dc45ba86050c2a183c20f88190f5602840c08dd3013a0374086810b09fa088435c80310afa01ec03c90b9038e422a8a0cc3f00be00d40f88e45094e17a412e90fd055e3fb427387990b423b742b680b1096a390a844c03504b643ac8448feca25b129c30a860f225944fe39286b8a27b116c893513b838a02fa89cc4a30c1a184c21290650b4e19c424b513785223fe289ac1f51e1544ce2bd86b8a2631e6c3d19128a24f334c893846aa0af1cdc392906520ae1ae2897c1c5217144b683285a50b421c947c24fb584ae3ed2895c3eb1019449e8938e091c6a30fc148911fa23e413a894c2871ff1449e72286170946016c2188e35187e00d483c850d1c82363c0c3903ca24b20743d19123850e42c2890c2911de6447e82d8ff8a237061c2788f9aa1d31ebc3d887a310221e748748ff8a1f706f4057427180b6185c83c41f183e203341384fa184ee38aa76ac35304c9165e22890ce84e307c47d08cd303e209c40bb8e450b2e38d41578e471daa38ac02080a70f421e9476e8edb102607c403884c121f609ac31684471c8a2dc45ba81e703d2392488d81d9096a447a88dc1f100e2130487d826b0c5a111c722866702ee2dc45ba80b10166001c0db911b1b1e06346e98fab223f390c296872f0e9e15dc3bf911d8e561ae288dd0fb03e201c420881771c8a446c32890a50e8e390472181931f56374a88dc41d083e13c43028e41221b129c87fc7310cf943ee23081f09dab128c22e90d5210e3824302803f03ea096476a80a6a1ab128c22e8617210d433e305841e8b2f334c138817704e909de278841c84eb3c4c3d787a3014907c62cb80c30b2e06a472081a11b1e35040f88e2b09e230fc02f803721f907c60f88e35187e165c0c78dd30342363c06c8e45095609c402a90fb1c12095c02f82af03ea433c236847521aa02c20f8c4b3187e165c0d08d8f006e063c6e980d9035239040bb8e451c8e199c0f88e2b08a613c413a90ff083a09dc4078edb213d07c6206805f1b1e00dc72280551e261ebc00881f103ea382414d8617047208f48738345060d1b262f987828b2f1b2461f8cd3006a09c40bb8b6f16e6443406a84c300ee440415485971c56029c3d487a50fce1e3c3ce90a788ae097404482d11fda0ce4004806100c609e41ea90a68b2f130c04d841119a600d413881771c8a128c7238667092e0a7c2b1805b0c2e029c21887a709ce165c7868e410b22446638c867ca22f1e84053510d9c6a443461f511580b6185c218510da21a) (ReplayFast.packedGroup 6 0xe6c1c48a8294c7298c53289d106f62752532ca6306fe0e1453250d9a4aa29343238a4a94df017c86c8086944306f41ae8a208f9f036401e87cf02c929a616e8a6f24b629a41c689d094c7274c531839114d5496e5378387070a277a537c2df05ba29bc531839f13a529ce16f82dd24d1048e0918a7314d20dec5374123824629ac1c38a6482470e041c98a62820b041492d411f8246047c0185275834a144c02c8112a4e7215c59052718082028a870c2dd05c64382937d257189949b60d5926b8e6a168a934c1ab080a1cd41e54fff9db63b7425a8ffea4cf09641748214a4cb0d040788792a4c71f6c3e6526180be01a45f54b6f80822dba92fc12900611f3e3e787a7014d497637686eb0d31496e36e83089c170a4c1488e0a8de716b4379525990ca20da05ac069096602d292bc45708aa396254bc39f070a2a5a91fc29324a548ee91f923a90c7124423f867c8f2b1e5443152558cb6192c5524a5f8c92196432e8a5ea4a701047d3841ca4a31244243924f8dda1bac347524d80be021a925c0570215492606d810aa48f00ec87e5245808243f23c5c40b0f15490e8c192419db23eaa8e3c057021e043416e91c6a47f196432e865114b948f68388096a47748ec329865b154548ee526864f149148e63d080a2a46f14c42208560a46b12ec26a523380be3e52918c1b70b8548be0d1840503dd48b60c0856902c148ae0c391230b1b3c3c2c652298a6e111a2d4c0690871168e2d1847f0b51489e0c98f26a44b01a421b52238af207242e15221a13e03dc1c38590a1b715a486d521f9062164290ec2f502151ed63d487b501460004057521b80ca10da3e3c1810f830104050468788c2025c2a084468cff19fc24086868d37093c31b451f8f8e20fa176c119066604e43df87c1105a1fa428f869b05d948662bc8170a42f00c47ed8249065d1c1e3838709092d4856310861d22ef016422d9176a427004c010823ca42312a40d485a09f271c047d746c58d8a0ce41c98f928f271afc09c87930dc1483e1ec83fca41b0f5c1fe520b8932421a7e2c6d71f893d2e08b8f4a9ecb0cec3708f6507f948263338682a40f1c143af5205893a1352901c56d2403131424b51ffa0ca1c942cf501f829e407a8fec3f50ec547762f391dca3f73f2c2e083f50eb947e6333867ca34f469c84e51d78ada475a8fbc4910d0147d60c991f38ae616828f8c4910b4147be2ea90dca3db01440d780aaa16713e428391688a2b145485951eb832a42728f4c3590ae605ca0a4c15b02920cba86ec4c521b9436686c8798a3cf06340e4909c8a2319ac334851109fe1ae28f2c26f0161478e3a785c4a3c30a2c7df51df84b60a2c77a51dd8e62167a8edc80d02e9083e3cd87990fb2206c10791d98c7e10e28ebc4c70b8543de0e890f6a3ab00f405147e59dba1f92811c4112045474e0fa80470c163bbc77f841ea3a308bc08751cf8cce1a528e6c487017a4272819c055206546c636d91b0a39707d410751c984c2097c75d91c781b60cba8e2c41f102e20643ee879f2387083c00480869dd73bac10751c18c0a11228dfc4a5219546f63cf8086a377007c08851b98bf21ae28dbc5770aea468a8dac069096602ba8d9c52b088d405601d841d010a139c80a518b8f2e462a860c663104540e62b681af207140ce06e903321823f328d8c22f0609467e286919ea047130481151af855e09e26c7c1731b1e05ba8d6c071082211843a34f4584ee3d1440751ab8a4e18dc22651a983ea00421f7c71107de1d728d3c3ed02e509de0228276a34b15f42bd91a38c1a184c35c51a18a0a467e22d842aa33b17442cf5191809e103c25190870856183487a919121e5466e27286b8a3330d1c1835197a2da029a28ec51d047d465615882b3065d464e2e885a0a32315f424b518f892e05cc3899026a31b1e6c3d19098a317216c38d518981421e943ce8c3ea30f088401850038bce167a0aac155200546160398075065d45fe8b48496a2fb128c865517b80b245de251916b8a1a10aa8a6c0210475450602b8304a0f3104483c4f2d80963cb2872c143065d42f603d832e9f533ea40574a799456196c53c507f81ba411e025850902a604327d0c3ed204d3bde29084e49c8f02bc76f80a09c8b199c720c09d1ded38262d381731b1f0fb44064c3f84b63bc25b8c05f01092dbe8b680a083e307c45b88e4083e32dbc85e8d8f089e2dbc0668c3f20fe39140f88b6f16ea38240668c3f04ae450402a84491f9a181414081f5041e1f5c76e87df1c8d363e5b790bd1c8a07c45b78b751c1212ac0668c3f04ae450402f80870f361e643f088111dba391c055805100aa3e846c74e479c8a07c45b780cd187e017c5ba8e09050238d615781f51dc503ae0fa8283041603ac3c44b7589560a6c02980aa96e32dbc85e8b6f019a30fc5b890e504ba450402f8e47010e44f471a4b719c8a07c45b780cd187e09745b88b75089e411c85e8e4796de033461f914100be391c3d68086a28339145b784ab03e200cc01c80ab05363822723c4111c8a2dbc0668c3f00be12ac04c914d1c8e41e63339082a08f033404c846b081e01548429079090e44e2721cf99214938ae3de87a69ba70a440514d41837a215a669d16b1dc92dbe5b780c716de05646698d4122ee38ac020914116de07c48be8d8f009645fc70482af22f6))) (q (q (ReplayFast.packedGroup 6 0x9d468888f10906005444d80a7078a06ac0d187a5131a35bc69088131eca160c852898912ba354c2a4842c82bb09d468888f1013a026404d82af12023e7445b874900fe03542f8897702ba24ec45583b303f232fa1d9c1bd0b9e20dc41f88651ebe4c54906889b06620efc48741f98e9200d415789011f3a09d445b815d127622ac02f8d1111e202745aa8b5710da226c05383bf0766078c770890f0ff621f40fc833124b521b601a8099013601fc06a85f1092602740bb81ef029e36140c38e0120023d1c8778de682bb3444478809d004e005404d8f8b0756079c1db88d9124a226c11d825702ba37323a4c2af12023e743a4483b822e0ce479e920c8e9322dc04d82af1202027498f81bd18f2236412282b507d60fcc492899102ba1d2444d886d03d220ec2e78976a63f30c40698dfa98f34c7c63c80d31d514c7e04d82b90926122c2ee85c70d16192c4c24f9d81363e3c12288d903be0b3c49d42758926120c04e80991bb6337413a81d903c2226c0c081791c9a3e746cb42758136351c04e8ddb055e240497c8925013233746888493091622dc0ae930f04ea17747aacf891c7d0eae1d58f54a6271ea405143b387660f14492931313193446140849509061a0404c82871a2124b61bd931e875f1fb44c8930d131a026415282a306f20eac1d782011276243c1ec83310d8e24b2983c099260d4cb63ee878ca653026499482a2a6570cc41fe532984024ca41e08765121e26241989322a65308044c69329077e243c19886c705d54ca61fb83cb059e088c46c53278e020f543a2480b86761af41c086ff07fa202c38d53259ebe0ff2991c6c105d54c861a183058dae0c1298fc393124a4c344c6531d83564c2298dc6c125454c660ae889aa62f027404c809b1a66325c0bc8d20a5f3027497c531582ba06f449287ed076a2644988898ca6271bfc7d753118dfa1b8a496c92d05d54c3e6a381bd1ca148ce1f58694a13348cc84c530d813a0ed47924fad9f5a4832496c7e9100e0ff2482c905123522a60de88a8920b24141c9892ca6171f7c76d827d04f211dc00581649da73b4c1094f658d7a3d92962c569258a3e7c05253098e6a1692803c015004a401a8c6c03500be46340435307876e0a92982c60516dd3b863d08edd0f521e3c770530386920c1a980c3490da20c128adc4b322b51ffe05383a70ffe1e9a97fc46f015d3e4604c8f90a5fb1b740848f62a5f7124c2418f58a5f30fac78f4e2b9c56029a97bc73d0d054bd614382af10be02cc004815d04f14bce1438274915f16b42d888ae9ed30d3c3b68f68a5e31d4c0e985c6a5df06cc96e52ed8526062c05252eb8e761ae2971c56d09724b8a974d1230f423b74973c4b510cd4b9603b8030a5c7174c2e352e18a5618cc1975093896a424a96ec05325b94b7e35c9021082a480a96ec2970155217642e817284c70d4413150c5897e431294bc527252d4b462b492d0a52b423c120805f015e00d4042811707be4a5296dc3551e751ee600987b8a5b30084312826a987f00e461f52d780e209aa96ac5f90c69215e01f8dd288e715a442b400d88e6003423a92d106ba1f44969c78f04fd4b461ae818302c94b3e07081c302dd0c0e1a28302a59b0bec11a52cb834610141e852c984be07ec11a52c781b6050c08852c583020582961c6150c1e1ae2960c1e1017d47de23f91f6a57f013c21752bd83f6422a3a4c3e30e914aee26480770c5a09aa95cc1e916e9405e04e857d06d6405a844c4b321114ade24e873d0bd606ac34285a50c2a183c832515b80d23b7440d915b01614ad611c823703fa0bf435c523180821072912c49908b210a2844c81b1dba01a491280af0a3248c281ec45700be422221cc06508711d1e3a38db508c6117c6d0903d1b551d1e3a38db5095e4ace24d92b18bd61352957d0650b3d42360bb908ca07b1d1c6da85e51b6a12cc68f80c9183a00ec03280c5195640f4877c4e721f940f63a384b11b7e15b46da849b0b4205dc81e47479b6a1d1c6d584b30196347a2c5c41d1062162a3a3c7471b7e12d468f80cb1b692cc624c8459085527e62c790ef10651d1e2088db5095e2cbc598852708be1d1c222801300f627e431b86b30d424abc24c8516a55f1acc35085f9085a145a4fcc45f08221d1c29385d913f215641aa90bd03a6170c956c47f09a94aae24e85df09a94aa6208845b0e8d4a9e2088746a54b1ccc33f458d8b1a02928eec56d027f129c8ee4137827e0c3c09b52a3866a1b8285ec0792179450608780dd0da20d248a0810ca543129421551f3833a47ca94fc32b04d14a767ff87a0a53712dc25c853083ab07540ba529985d20a3c4e852978ada12fc2e05295867a3ba2949c17f1ffd4a4602a8430a51f054c2b049f988be27e2092c1250aad420e032845301094186015801902212a2602b9061047927e62938556934b02a4152499d93f2267407780ed151126764d2899c9357104484149a5934a03cc4d5528d80ee130c2235017a02e05ca945c45b08513646009914c85df36441775289894210c27d0c1731f4205ba875c04721d54a1e02b8111250b00ac11d5283896648924fcc99d13ca03c44fc52818ae642e2849c1bd212549fe0c280a0a4fb0a54053527b894210a293cc1b1021d49de35f86e0a4d334ec3058d4ea4b7045c1895255a156016c2184395872a) (ReplayFast.packedGroup 6 0x4aca21ec627087a170a403cf99216113fe020914288e7392440384ff1c66115c72485f11c9211cc72680cb1a8e017c27f8e330816446c6cb803b207a097487e8e0d231a139c02b81770302407c6ed44739c92243c23988f11c1a13fc81e8e3288e7392427f8e3302ee06940c987c11b2e376c3d08edd1db6032c6a3805f1f5211cc0db84b90ada42247aa48f19c92395424e84ff1c66102c4808d9711e2376c0bc87c11f361e842738edb0b42158c2b68fef01964c3a478ce491caa127427f8e330ae6168427388f12461243e0658d469203392472a849d09fe38cc01d8b7f16fa14242d185a10e4a15b42b78573258639446ed91f701960a046a380a31dbe424a478c8190f5613fc719803b2285236682d8088916f03e401845938b26125a455c4e724a5226e0fa860b23bd21f6209900a90df115c7f0486d895206bc06e85731c1247aa435c0f3134d21a614d868490cb456c3cc44ff89fe395242dc07725512156206856509621fc241fc605085120f602c9106907715e48f344ff89fe07c2416c5730326421240fcedd10bd13fe27f880781a2337227fc09f08c613fc03f90511c1a0a0c12d826722a513fe27f84551c7d16362b2859089ff07c427f8e4d094612dc22c90511c1a201c26a85cb050620b440f8015013202742158cdd1bb6139c2b481810b1920b625192091cad207e25b840f0e0e1d0487186d32449201e068845920a20a7a27fc50509464a2c27f8b7f16fa184c306916920ca07c425b8b31002a455227fc4ff0ade3924598801722a11fee2d381e90b3d1fe625191148fd7013c22e842a8ec312848d04749895247ca38ec2570506017c01c83dd010d1bce13b81388d7f015428292a08d2f149c2ac469188c63f3a239c0ad1ca24c3c213c4b5015d0f8602880aa87bb1e6476e879b0fc238d21dec2af1dc50ed68de881887570ed4895433f897e131431a433b8d2e12243484337895602aa178c0dd02d90b06208807b216909d60c38185188109b6213861b094e145a0fcc7611e7e0fa41e6415d8dfe1c7209ec09d02ba04f44c681f906f23c94492826d11e20df41c183891276243c44d877304ea4bf47e2898910d6257443e884f068249da136c1f906f204f44c6815d04da24ec3b9898904ea21ac427865b11b23e4498d890e84eb027409e898d03f20de47928337124909b609e898d03f20de404e8f25124a0dec13a41f986760cfc49d81f9124a0f54160880510ca09b4178899084db0cec19f893b03f2249416088090fd6057409e898d0e66026c3b289892652196c32388f111b2261413682471f46240219dc33f127604f44c6815d013a3c9449283d5077a26443b283ab1312215419d9324877b0cfc49d809d027a2634792892507aa0b3416788f111b24c9c7c8886f121e3d7c99543ab827a26340ae849509061d94382898906761b8435d86c10d7e196c487895d11b20d141838f910a121a0478e433f82ba04f44c6876913220cfc49283dd066e21a43fc8f9303be079c98c88b6867f02741d68f24866f057409e898d0ed226441ee82f18e021d12160c3d5027a26341fe8331121e0f0416688f083f304f44c6809d261a1c2c1bb88f107d60b04480413d82ba07e4375813d12760fa43b689890d7a0cdc1788861109e1b849518341067e191c487887d11b2261416e824702910cde24a8719090607e433e87ed124a02641bc838b054a23c2178c1f902ba04f449d876d13121af43f689250dfe1c6a09ec47312ee1c642498483002a007424582f1027a21f42a685410aaa0564218895d0b3e111c4a684d50b063994741845318c904f62398977090607e417887ed124a0f541c086ff002a0074245833907fa202440387c3103e20f44ae85370a9225ac223842d129a135408c925702790bc60fc87ed124a0f541c08f65131107e6178893b077a240419b8379070207e219bc3bd12020bc449d871902ba11cc3be86f707c20cdc19c88d910fa09141d543e187c211ce2f9815c877b0bc449d815d077a11cc2f986f288e70e5c23988f08de7057417887190efa25dc49d89910dfa0f84187833910fa15342a0895d12d620f4379882d10b50f861f082f11276483c4c843e182ba0bc438c877d12ee264449d83d9100a0f84432895d262214dc2d6896a88e70de41c98f91121d0f864c882f112760f6437e8805100e219440f9311107a16c41bc8381116e3f0c49243bd85e224ec16288d885e30ef41788900877b0f9c1d7c4950916026c7d882b885e3264437e8719092a120c04c83e10cfa3f1c43487e90ff2207c16188f1075e4c1c15283bd05462494487837911360804363871d1f5e05f417843b3825a075a1d5c09104d10576249809d0916026c0ae8379076624041578d3307560d7444d89250fda3f0c4c888b703d225dc2e385b11ae10ece04c8d1111e205741bc829f004e005404d83b312763e2c1f38f5104750ece1bc892d04eb243c7c882cf11b107e697c892482bb09d4688809d0132026c0ae8c971a6607e41d5889b0356068c6b784731a410eae04d809d1a66026464b8015004a05dc98b8181029e04342848d6e83f3026c04e815d1a6609d468888f103f20eac1de9319124907e60db8099013624ec0fc80d51e5601fc41d887c83f324ec45580990136057464b80d30be2303c4bb803503f205dc7e0931683f3026404d815d192e)) (q (ReplayFast.packedGroup 6 0x28c3d2881315f61a14302821308462c0c27386150c1e4aba57dc73116292ac64c8849d129a1fec4b58b0505260b5c16a80410316029c3d48801074e1c644c28682932325343fd8b0a92d725343fd8aa905a60b6416a804112d62c3c253873d03562c2c2f585a50b46124427392b70d0a2c0c30282911e02108a4b5c94d0ff62c2c16d82d90082102c23a8c4915fa2bec04e818d050e037405183670f521e843ee878512d6034c558496b95520b4c032896b160e2644581482585b60b540208825163e2d4c0c28e2b01ed1fee06587fa966f2cdc23a818b16712cde5bb817f16992cc62f784d495571cf424e819f0fff15cc2f285a48ff70b4c02087ff0c0a2d5455581f104260a4c5ac80a30c2a183c3d487a5173220044098c791762108c598906509ce2cdc3fd4b558ffe181416980411556084c5ac86150c1e2e6463c8bb10e7a06ac8328b550b4d2e6655582d308ea31245a28b1f225e2dfe2be913296c3451420f4b5589ce45142114b31904a2c7c5a9818516612cde14982d705aa1c6439883a702fe2d52596c16508ee2dfa564c2db05ae0b64020840b050e450c3d487a10f1e1e14596827900ba0aa47644ab9959211d459b829110ae1ea43ee896b018e2ae2564cb610522215c3d487dd12d6031c5644b2785ae0b640208b98963711fc24886848fff47dc33f87191ea23e8c593847518921ffc58d912f16711ffe16b82d500820a4c0c587fe9f470b5c16c8041094e1a043308b99850e2e62593c2d705aa01045bb829301461ea440083a7030a05fc593912f16993d4633f91f70e7a2ec423a8c491ea126160208661051a26145bf4f9f8a461ae27cec2f3046d3e6e0c883769f271a7c3568620965b2f3c6248b2c9f231bbc096832e9ef31ccc9034f5f8c9e27aa7adc4a70e7a06ac7dd4f558da618827a8cb45225e2c7a7a5c04324cd3d1e02290d087bb0a0c1ee41f99ee207e2532c18125890e561ca8a648d0f01c43434d418ad635023e7c1790f9d1e4e1a087929e7b0ccc7a54f0ba0660d1a77bc4bf235525ae01c896a801f178c978400d801e0032773c04524fd297e52f90d88b2f011c2cb4ee38816446a76fc04521493b0602592c69caf0cd49914e55809a4b222d4c4b30b51394625c92aa9c9b17b49364e498aea3bda721c4a9207138fe02c919e9c6707248544e0d82fa427a704c4a923d9376e25492ee9ba70eec9904d9780aa4a821a3c4a5252104161a3810499bb12243414c79893a129c5d84bdb8c16084e020821297ab129c97b4bab8ae626aa5ccc0a31dce09fa5bfc2d705b20a3413f4b7b833241fa5b2c573032616925a9c1930ae63d6a598c04105b60b545bf87c0929b01044a687a92285084e6e982910f521f741094af580e2118479684110096027406e803104861e42567c7890f612ab62f884d49323015c66e493b831a071c17883e503dd209e36d861a8f23012c06e814b031a025c08583452302099223ac1810f8e3e7c23a46918096052c856447585b60b5c878446d9ef21a3a137c99115ea0b6c16c8bc104de2e64205804108da24ec3e0446d93222bd41378b990082102c5e082db05b21a443c487b108da2d4c23a81b7015e12d40e48bd488eb11d4596846d16a6264457a826f1732010420582db05b22f0434887850f42028c3c487b10f2205dc84e85630af22f5425a91e5104d11b64c88af504de2e64020840b05b60b645e086910f121f343d887850f4205dc3e3817f179e2dec24d8aad037a2f542368fba955b0b6c16b92ff02cd11d60bb899115ea2f040c3818502f22f3c5bd8b53093617ac23a493b8f421e14348c05f01a62b3a23ac5730b4a11b639e8bda88cb17e4760426f84de2b3c5e084650932264463c8af484df2f044c88af505b60b6416a805f006a1a445e7826f165a448c0c387a90f421e943ee87850f76103407b8bab09ce4894598860500b62d92137c05913222bd43488bcf006a017c5e0849905b60b64137846d096612d43c28bab17aa1e843eb8b3108b20284281842d03022ab45a9857723cd09be02c8691179e264457a803500be2f0424c82db05ae0b6413787a90f421f743c2893b08ea10340db8bab16621164281842d155a42845a9818d1e152ab63028aad05a60b6416a90ab16cb2d9412d821084df01644c88af50d222f3c01a8bc1093202847fc818103162d4c5bd80dd121e2f542b2826f081a467c5d547b3829a4872137c99115ea00d402f82db05b200443c888270f5e09bc847469197821ecc3488b2c8f67017c4c88af505b60b5c6cb85630ae615b45a98bd502f2059425a81bd0f65365e4c88af5006a2f04842817703562dec282846320d649ec5b28605052a44141094d7188c23cb2624c04105b60b5489184f11891351e02b92cc9a230104721912299bb0bec160814d2495084e16c82d5007e084a63cd075009e2f3c63c842a929b1e3c143894c98f30b6c16a84e70a1a2cb4891803d1893061c5bfd02d0f492df6918908d0f812d5e2058f9a934f01648b5499181a22f024c6c0551f99262622e9086930b1e3c989497788ca482a4b5c2d905aa3f624aec2d905aa00fc105494d85ae0b648d7493b85b60b6476e878508da02ba496c56d233924962b9819f0b4d0d9e0c88367038e05b2487c1c90af206440b7483390661eac891490188a22dba239ce4908e6034c62448f18972) (q (ReplayFast.packedGroup 6 0x46060c08ffea17f01c423080970df215822e9c4b723d50f7e08990bf02190cf625c85d32301090619e805f211e02bc12083dea06b03740c6817288e300ac00c906103c6044a237c46f08e240d28c9c56d034a464a34bc5dd0d2d3e2639885ed0efd3ba62ec84b71f110f7e08b83df1dd141362e9904ca4db0374935c18d0215499e0a988d8a4b71cf425386849ae301c46b8525987d21a5286cc2e321b148961bb83c8a43b0b741708234a41f06dc8da520b9c363b8c6c351ed896e47b28f9c17301ca1ae27a4c057179e00840398f48a3db117c95951eb88be13528f3c5db21b94796745845318d9478e22b91df88a2318a8e9c18b02fe37ca8e6c57f092d422e0c6908aa163117c1354f99a1623e6476f51bd839241f23f8c4b50fe146be22b8c6ca28345042b051998db646623e9c7d304ed46ae2f5849b0b49468669581791a313f0e17d8fc2a33f17a4860519d85ba0b7c1e35187830a062c6dd4fc7829e06942848fc72291422e06e908a9f873f0c6a351818ada42228b7c60522dd45ce37486eb0f0145ae26087830efe1bdc3a890bd088e4b841355159a17a4a9a8a9c5490f05454640c87ab24e1446e02b90aca12b2dfc0ba500b901a40343bf4ffb829e3fea7f7d1fd03dd3e160c0918c96fb0d740bf930b222d2ce63d1881116f92c3e2838f84961701042cf85a509ce05dc403419f8ae6067c2d248d985f62c3a08ac00902291c0e12b88d910ad181e1ae930a89db09147e441b1836249aa1b1c5f30efd09ee0c98b0a847f10140c881ee826b4294063911b1d5631a45de8bb900822ce48b8825d1c3e450c14387a90f4a494c3f3878f0f3a139c0448fed026600240308063026a36cc02b90ad1bee08fc15482d106720d8a11fc057215a37dc26180772092428488081b71d4a043c2b582fb1fe205fc0f841358082450c3d28813083e181c304825d0f3a3fb4031806100120224143925309ce1ea43c787e7177a2ee426187ff09da04d474f85e920163a947f782a905a209ec13c870307aa08fa7f7c07720923fbc0db90951bed45262f485090b450eb61f283ad101945160d285a29ba7053c2f481a50b4607bc6e9810ea267036c2985033829e1424819512b88a641a20aac05702a9446e06390a518d23a1c88ac041220f41548a15105852243f63059172a1df10540fe8030a1b30b7408850d18bb6478a867c4511d111b8e127863a8b9b1b8c92c85cca01701dc80550c18356168a805c1d10a4e402a85ac5170ab92ec63d2881317613d1e2b48f46a153175c2b68844a14b030c67d50a1898e074405f509f8a1e0c04088508d85ee043a842c6ef0dd6171283fc0d725a1407e03b901ea0733db411d5033834a0432816c14f03460bec087501f8a4e07442ee900b8b8a113434580bea0033f7c0f74fef838a064c83d80be85470a8c1e84fd987ce10227e6c6e90abd3f1e182810e9f8b096c8e54b2d835a0bec5968fc38056492a7d1c4fd1f452d562848b548e5b1c8439692de85431cd41504fc18e260dd27d8c59f0a6e1de27d7c63308993ea61ae817b20553e8e06f8e489ea31e6c40890ea9e03456421c48238782043a155c82305553bb60fe86028f0f148486e435f8f0e09e413d835f218138ae293844c99bb181420d4c7982262dde015823c82a305445bb4c498506474a5edc0e100612f3e16e82e104752f063a78eec9763011c8674bab85ba0b8435286b50c3608ea156c26104be0cba155c2ab055a1e1a5ccc19702e52dde17b924a8b7f16fc3be4b15809a098458a4b73805608d25aac2fb24f12d4e1599048969b0fcc1f3877c92d7130c4b54b4588a22ea259cc45718d12cde2288ba481ef002c07b486d8a1221b2596c2971a8d2c9e0708174962b0bdc11a4b0f81ba065c9254b0b8ae605c2583c5e715912c16228845718b12c0e2288cea95fb12a45d5473b9592168439d906495f72b243969064959316942d1850720c92ae604d806b009a3f6a558c233230d2aa600b914893230b74170823c930b11fc248868292d71bb43778077089925360e28170904b05fc0c28c10900f029c7cc841c8fff201c13b47fb8dda11323c2c4a716e511d6253867d0922167a1d1c47b19b90b6e22b8c6685b315a42b28df485ab0b7416f83ce85a70b8c16f81728243049c090924a8427253416982db160a2c2c109828105ae0b6416a804101461ea43c7880104f211d416483a288eb12740bb818b02fe2c3c57e8afb0ffd0b6e4a682d304260a645ed8b0285a7032c23a82d3094e084c14082db05ae010405187a90f421e3c76d81f1104a2d140bf8b2c88eb0b4c109828105b60b5c16c80410816028c3d487a10f1e3b6c3c2805d164e09e423b8661055211d416d82d717822d1476481b702cd11d610982810082028c3d288130e7a129c49284e70846181433e42d38ff6010416c82130502028c3d488010f1e0b5c16a896b08ea0b4c59b8b3907460b2413c42d38082102c16c82db01461e843c2805d0f521e3c16b81c504f22b24154818d05a525ae020840b05b20b6c109828101461e843c2805d1db61ea43c782d7164e09e423b8bcf05523b240db81c502ce2d323fdc21305020a6455c804108160b6416d80a30f421e1402e87a90f1e0b5c0e2819104f22b2415482d3a39a02fa109c9910ff625345588b0f0bd612744b58b0505262aa41698041130a) (ReplayFast.packedGroup 6 0x3c460c1835d13793b6628491928483115c5ab4085a31a1e843d28edd0f3a09040424ec9806a41bc2d44e4b8cce13148aa4bb18d2a1a3c1278638950f121c7254a839e9a1582540d15f1db2424a53fc5dd0af246f253ec4b909a9267e25e92b290d7267c077886a933f267c07889e6943f2ec493e492d8a0e24b250ec2b31d910f86255829d07c126060db90da92e74d0c0c0929c92cf3d449264305868a0c121d0c68b1e210e6e16e8345065d0e2e3b28f7087130e241c1839d073627d21c4c38913c60e84543438987160e244f648bb873a0e2c54148b3a5620352457c8af1302259c2d988b2915f22bc4b985af1175286e50d8a7d143a16cc5404a1b94fe286c2d68a1e94ff16bc2d88a7ea71f0df41cb838f150d4d56207860d0f094d160d48b74a64701dc8504fb189423ec295bc04f08ba01c404b52b5894e40928d3c05b264505761c3815ca31f0ce49064f55881e3d5280fc4bf203d427e02b909e9ba714246e94afd813a2bf2405c3d510153c2e0ca8f0aa293175c9c751398c1e4d12883c0dd234d42a62559354a137074c854506b834a4522804c09d231d394e02390089c97103c89c4e3b85324ada717cbcf2569375e38684969a8b118c8354c45988a336606581f0988b07c462280d119b131160f88d4508c638bc2348c450076117c8838e3a9b27426c3cd4d459ca635140f884991c5e127c66c849b1c964e6c62285f1273a364c0a7805f08ae0974923918d09ce05dc8a08dd6a73b115c771539b81a607c29ccc5f10ba5394e0f885f1246a394a8e0cf131df247029cbc4e7272b017c9235393850e02929c8c059029e1434856538f8ada48429c6c05121594e2e034874f098a449e34a868f0552189c8934c43988607c29c4c7a10f4a206c40985a90c7e107a9c3c7510efd4e1625590ca8b1f107c418858ea68b07f43169228a6630a6c9a251c1a662095c141844f2382472a775c0391dd6493230ec6b30c39335e14d86809887310c66b538388da0ad29c0c68f08da412a727c45310c938e629e928c98870a1c0698c431c9e3fe43d2879d209e38e425b845f26f611ca9bfc5f524694df6234937b8bde48129bcc45322b54dde32585a8a6d701649b55375903e1e8282ec45720b9335e0688cd6a6e7139c9234f979f2e4a0a31ec63d049e1ad4197537187e20af23f2c2af0fca217a9b5c46326d54dbe0de90db1db246d29b6c05f010e09045b8536b8a1a417a978c07b25e14da62b981990b410dae2be836aa04b1cc481253678a62156a9b2c347131a19dc2d35363a34611229b0c5052166184c3069065027d4d7e2fc826aa6bb1314349535b826a03529acc6050cfd464604e91909f63144c8c9472d8baa15b486e874f0a421cb47d85357829e1a5a8dcc5750aee1244262874f24121a04347872b23714d5614e93538e6648229a8c5df24694d3e01a80a694c7066c96e45ff849617fc31c49ef893a1a0a4bbc61712ed0e56531839513de278c1be89e493df0e3c1c189eea69b0a3c091534b80ae0bec11e534999aa32740be8caea45319a4301514d8a9248a22dcc04d229a025a2dbc5b90b6e125a9a3c4a70e6248229a2c1a113194d0e0c080a0a68305fc14980a6a67f138409480e6a613179c984442780be109a99ec077098609aa999c1a5029e4cca99dc7cb02c149ae02582dd05c6052c935533184ae4cc2994c321062a09a49945339834e2dd299bc2dd05c63dca99ac04b1e054cce284810ea663017c1ee924ca65f1cf48604eef80123bba995c2e105ba015c11d532985c20b74029829b04694c7e14c931ea5cb026c17082e308224b92993c19325ed4c9633384a724054c8e190831504d24c8a55fc259157d4c8e17082dd0c2e08ea98bc321062a0b8498b408180120202990c2df05c607140c8816ca63f0b7c16e873d03560f3a97fc09b25fd1f963f282d095c30a1c1428ae0a63319dc311531785ba09a411a530f80aa0a6c98750e18a264382988c09926214c5604c840f00aa3f6a989c50d1b2d4c4602490c6a61f0b8416e861704794c362539078a60f1d3c2ed877ea18f0b841718411218d43860d790e0a5ff01ac95549ff93fe0e1c4f752fd8096054c86c415d8d8e057297cc29d066d4bde2b982d297330f0c11b436b81ba0dac5cc52f18bfa18da977c6db0d714bae227917aa5c3185c96fc4a3107947ee24485d10a4247ea8eac035010a416c8ea52cd8e6211d2859c5e70e62129c23a90b30cf9067e253819ea593028c963c7a50f3a30fa962c37707994abe30291caa557103c0278fdaa4fb00fc93e4f998ca6082a479c6510cba472a103c8e7040e23ca769c18505d23b4c0534f7d88a23a1a7aac41508fa123c3418f550d0137560bc8dd49b031bbc2ad4d799af205fc0c58d80924b1cf425389250a86067a79cc17502de0644813419f8e7a067a394c72925d51a9e3538f3893b30e4c4ef49af93b626bc2d789d898273e6459045018a02037c086427f85f609fa412c4a71ef910764128c2302f2304a13fc0570839058e0d1873d2291057e0af8163001611dc13f52a38c7e16a26ebcdd702fe062c6fe4dd79bae060472552a18ca62702948c35904f131e622f92a6883b107c20e860509ce31e293fc14f16a906c628481b0a4f3126c2b98f598a123d62126c45f0d2d03d690b824d065d02061058007010203d28f5c28d08e5))))) (q (q (q (ReplayFast.packedGroup 6 0x107455e8c2d0e7a4fdc8608c2109ce1414612860b0522108a354c179030a05dc6ff86a9167a2bfc0658d2495ff2bfc0658d2e95ff17ac39e91ab2182139c248850501962c0457f8d271c76348c1488b3a967b37fc0bc818502ee07c42f48df70e7a430427385051bbe29cc59dc45724a529ce5a58b47050229cc9f846a99bfe05e40c286a903e237dc02f8f5b1bea12d414393751ff129ce253873d225a2c6c2d246a982f205dc0c28dff19a635143548dcf16762cf42f5805f08ae2d0462280ef225a47546ec828127a51aa60bb8179007a37fc6698d45093617ac03f8b511b8629cc59f86a927ee017c12e8de308ae021c5a187990966207a5a0c05f24892cfe02f8b3f0e761bbc37493730aad29ce18a83210d4a1ad4539931f04d23dd431c861b14192cfe59f8b410e772b2439d84f90e512d0e5a78b4327ee37b26e1d1ed1bfd2d460bc8dff19a635142f5805f169e370c5a08b51248e1cf427390c0969f4c7c5a74dc382ee05e46ff8cd31a8a117c9fb8de3222a37b2669cdff02f206146698dc31f6a3714282919f0e7a372a7dac45700be0a1c9fc4cd39bfe05e401e8cd3007a3ed29fcd25301de47527dac05f05223ed2669d3f9089e02b403f809f27f612ec14882af19a637ba9fdc49b11654fe624d85eb089e12dc26a53f78e7a38ec24891aa888b1bbc37684449bff061c0bc8df31bfe032c6964dff82f2061c6f985f1007a09746fe849d0ba637ac22a8dff0976199c9e653f586a20d4c2af53f38ce219d424b513fa1b241942538501227e169a9f8c2911b914fbe8db8e4aa7db06b496e53eb8af64b0a8b7c04122dd4fa614c934aa7cf11448b853e58e3e1cac43e51c580764712910c6d7060d1ef606c856909e209dc40788151db61ef478692209ffb1c1c7fe458f8d061a0438c86050b1d4f8e020873d17aa4f8633e916f850245ba9efc60b23954f7624c8428a63b15b498e47f18aca1fc2996c0d926590d9637f8364878f0da41e3533ba482424a706d093037a15ac06c933b0f5d1f2670687c91dbd4f6e35c80e521294f6625c8575092d4f5e26f92c2a7ab118c82851f18baa47c291cc04124714f4e24e8efaa7a301ec319826aa79f3c142b8856f234641da91cd15b2471393e727924ca21b181488652c9807e4b229e6c06510ca021a7b2c0df2495166e39386b887c7160c1f145938b36164a3c9c3f30e0a481c15d8741264a1cfa188c0ef1eca0c443c953cb869e3dd2175c6c707260baa9e4c5770b814f1e1e18f60a78b1da41dd8408a6071b44981525f8da20d24184412f825e497a09dc119027514465ba84a90c2e1fe4288859d10d14f0e00b816ea783181421153bf88a610e29dec79924994c4657593111749414e25c90528e871d3c3a153bb8a92150c3c141d583aa15945db53b989ce2d5a5d5c321062a09a45d54fd79fae3fe29dbc45f2679416e01a905b01454ed618a912b812a09a282dd05b22554ece0268bcea66b0b7417193348c9b19344c54abf84ba2afa0eac2df05c6158c2b481d5168d4ec61578b0c9ea3184c7a84e7b916e39ea7d3cfa7139a19745024fa78cb619644e0442380823e9c21153af8826103c23e85a50a2d188e207847d0d06188a37ec2870df94eb61f4875ea7571c3c77e4d79809a35e2937cb0524dd4ea622b8c6494b30a0c70f4a55897e11aa4e1c49f0155162652a85890b0e160c4e14a5594aa29642c289ce8b1316244e34dbb892612340184d7984be35e2664ccc9030205f46564cc99a0e05e46dd46fd850633222e6c171267d0f8e37e85b107c617321b2c3db06c9224e449889500614e9e25190ae9393272432789cca74b194c50853a3939219745005349850a311252dcf8d1493296c5245193895619f27d7c48309261682620c1f10312060c6bf4a5198562fbc0bf8c408b1329442c48a589d8711ec23f85c696fb0a345be4dd580f613047d74d7983f608e265bc47d091a1682525ca4b196e35e40c38dd4996f292c9a44ca59c5a333c0c38d8a99331ba43758778954f0d7414689d2954b103c30d4a13858218da4e5ca130cb6191c4e54a13939a192c5094aa38b8a22dc6214aa1888e3d0a52ec4110c71296e31f86510c9e2a92507c6050c9e283a525ca4b14b632640c18ca494b705ec65b4a4b830a35e2524ca490c9219645534a499546191c5504a0f91be194c4c54a0da3263b0c52e8aa6941716242c3895a936b26d4505864b0cba2a82505c9b51492192452d49b58c7e194c3288a4a93671a0c30d49b187ca409a45bc8b71362282c2d98a0e936316c42d78a0c916f26cc4d885ad1369040e08188b6a6e3091405d9370a52b00ec25a918d1dc602843d2879d0f423b7494a532d83ea4cb48e553a18cde125a9cfc5792737114484452b180a2068419b528f84b6436a86ec4b325064e2c28c849121b945b601d916d1ff1449e03484b3224d0c161118304a3e3129c2b6873123ba1694273817716ad4736286928ea38301040c591969e0b026c2648f049daf17b439885a2842b1d4c1f885c6841b12048f84005842a001410640b5816a3b5c13c4f218d3e3c828dec6b30d5a15fa7e2c0391f89180601781ff0d661ab430091cc94bb192c52e517f882245fa8c9c65b0c8e193c52d517f896e125a1f0c1ad07c1457e78f902701ba15f480450db837a29ba837c03923813d4620791b722fd) (ReplayFast.packedGroup 6 0x14f493786ed00ae014c3388443225a3e9c5758b2125ee1aa2221c01b002a16742cc84430aad14f633a83730bd208ac15e8a5f06aa1bb4392804d00a6183c30b860526aa2c3c7f5912c86ab135425b84bb25a90af62f4853d06e61c943988233009a08ac029801b002a005c30786170ce219d433b86d30c0a1ba479d831506320d54896906525862c3c2ac84971c92148c31c873127961cf415e82c508e619743248a43071e28e2162c65d0c9228ba15ec73d0e621c949e58f3b06320c5c2c984bb0b2a11cc67382c505260af453042c5a5960a4c1628a70933f0abc6a845958e6205dc5b78d128b2705dc93781d923ea409c0f8859316de32d467c8a211919164e6a58e671442377a29ec373009a014c00d80150c2e19c433a8605133e14f424b85932402165430786d324fe419464ec6e90aad14f61b9899f0e4a013411580530c1e185c30284c9098649bc96a93550a7a2c3c565c6e914bd14f626484c325aa185c1b9899f009a49bc24387250e6208ac02980170cea297c37492c309ca14f42d0817719fe267c9828e6c94d73c941ca4373802e1cf41b985730326363a514c4cd01a916de25e84c308d50dce30286d30cee185c02685b70e7a0dcc792832914d628a21b9c73d0e4a0dcc33b86050da6185c02685b70e6228a4204831d14d717a40f3912c94531cf433b86710cea185c00a801b009a08cc398822b08e60e542cc8f71050a31fc35b825d144a0dec51446b7944e0b3c53545b7889e1cc435b8ad2871708cc026801b002a185c33886750cee1b4c302838b089e16dc18f8acb14aa1cc42b98f71057529560268a5495970b7c227805700a62b2c39987310ed206d4420839516d12b2e18f844f0e0a013400d80150ebe0aec9928a5590821adc560484180ae013402986b7155e2adc3e9cd11159516de1c5844f0e0a1bac1198057009a08ac029801b00660054009860f0c2e19c433a86770da6181496185b714aa3dc4243856324fe15ec26d87d3209611b419283f5143a21047a14a7b80a6341a420c04d00a6117c06a47d38e321ccc3988769036a3b2c1ca8c4304e6362c6e78ccf18762a0466c8d3c84e7292c2058b6f19aa32bc64e88410b1e1f243e98f4709e209cc2d78a7a9ee3125c4d584bb08d5295638286eb00ae014c00b93731ee247f43b190f90e661cc484a9245036a28b652589ca8b6f1bac9d593d914aa125a1c5c22b0c1e16dc51687670ed21d941c5921d22250e2e5168767009a014c30b86750c0a48d41c5920195d62e1c562845725f50e2e33a85b70e0a1bac115860f0ce21b4c1c54a2d8b6e1c14375822b0c1e19c433a86d30ebe0c7c1c5c38b258516de382804d00a6006c00a80130c1e185c33886750da618142db9201098a1d643a79205092e28b42de8aeb170e111c5628b0525f5480633886750456183c369920114be4dce3b28f3b062e0aea900c6eb00360054355833f2756125a1c5c70524020e2c7b88763243b491452f520180ae014c00d801515e2480439987310eca297c34484970af606d45258fa6a4031c145168325062e18e479d8a5e95f30c9431c846c95e3005400984c1088e137c83c4a2da40e006c00a86eb0eba4eac90046b780fe0c54190932904d2487402b937304ba1adc570873315f11ade5728adb0d6e2bdc57c93470a2e2bc42788a2ca6e70c8403f831504d20b7c16e92fb163a0a1c12e8a27144a2e7c3998b69030a0dec4db81e714514d565628aeb170e4bee143916ca59728ac1668a40a4ff1bbc38493d6a4f34fbc251842ca48b0c943a8863692a704f4328864f12a547560c78cfe8e7f1c1436587650e7d467e14b898c97b71b3430d4b15962a00ac0a8482b813a01b45ed44f7822e0f5c3f7413b89ae04ec41584f6a30b1af4370514587723d8a430c77327950576430815c8887110c24b50c18be63d32182c3c10609404e28285a29fe7079c0ef88b69f9b09745374875804a005408540bfa30a02fa079c0f301de21d27dfc07f04cd2186430884f26353ed6376824f065d3d66347824f0d293c662518e3b8c2e1a0254fca470c962a7a6ffc03f052a028a6fac4a3085537b62ff8639082a00c26e5c19924f1371624d8f589b87011c8e54d23808e4f7a615c2870506332a611c451189130861c389d098231bbc7e64abd8cce129c264924f10fa419478248b398622af461281770d52304461488b31856062c61185f5185a1ccc6698c2104ce182c14882590846139c2c44cd38e660bec14c92ca957b1aa4608936b18512aee14c867e9167032c6698c21093617ac55e8abb013e30b46918c250a1241ec459844f22e1348e2f590970a263c6430992fb20f615bc9aa4cd3985a49fc611829315762af42f58b51184a010424d80cb17f6028c3d08edd0a1245142d0873720ca3c4c6179139184d2d4684b8f191fe6404a2d3c5710e0e169a5a1c1d103dd29ce282919e8d531aa40bc841d185210740bc8df7083a05e40bb8b01030a07c483a8ddf0bd22d2c5a384a70e7a29cc2d2873b233e121c2738b43169e2d046f44b4f88c218b496b4b438e7a467c27385e9094e1694248848716962d1c39d8a7320ea377c5a08de908c24b5c31891110cf92d062289252967f10149834b3d89ce4f02580c179030e10746f94aff8c0a3efa20ec6a902f2061c20e80d3185510760bc85eb0d5203a40bb80d31576)) (q (ReplayFast.packedGroup 6 0xcfe0f2844f0c0a00cc5b042db83ca113c15e8057009a006c01980150c2e19c433a86770da618142e58439067e1bb42a9846b087e125c3838563258615ec16d841f10321eac1b985570b172c046bf81811b5d155e16d81e5089e18140198553057a014c02686d30cee19d4338861708720cfc235801b002a10fc24b85630b96015c38c8a7b0b1613c4656437383ca113c15e80330ce219d433b87c10b1e29ea16dc617057a0b6c2a985cb00ae00cc38c83730c2e014c67085538c0a1b4c33b86710c2e0af40f28439067e0e2c307853d88be133c31a4439889e295219fc1e509a6079415e8057009a014c00980170c2e11ac2a1853b089a121c26084e5067e10e4525872725862bbc5808b2b03022c6221cc17703ca150c29d801709ca05cc3858bc725850cfe0f2854f045607a44e542db83ca113c02680130c2e181416d85950bb211ac25f8e2a85b7013402985e126a90796115801b002a004c30786710cea079416d85e308720c541908f3b14be0cfc7a184970b6a111a21cc4390e4e08ac0f282db0b3a005c961859514be1514724443980a608ac02b82bd03ca0b6c2f1859d009a006c00a80170c1e185c33a86d30e821ac4383870b0b2a12fc25c85bb212a49bc52581b51406192c4e042db83ca17cc16d435582ee292c2bd8d8e85b7015c026835505b6154c21c845708a22adc29e8c168873015c0268617182a2c7422a853d1b310b6e1aa804d00a6185c16d84390aae2fa457284550a7a337a2abc04d00a6115c2288aaf0a7a2faa21cc2db06aa0af402686050872115c22887d30a7a318a21cc2db06aa013430b84391cc6115462b443983ca172c15e8033002a185c33886750e3214f48bf8b8f0ac6290a16dc35503ca172c15e8057009a014c01986170e32181416d843906e6115c5178c6488732fb422b8ce086ab07942e582bd00a600cc30b871906aa155c21c8ce119ee33e427885650b1520ce029884115c9155e1c5805700a619c46518adb0a7a133c655455380ae185c4198d9a86ab07942e582bd00ae00cc30b871906aa0dcc21cc5f103c90dce7328d9b14a6399a1aac1e5057a0e2c119804d045600cc30b86710cee1b4c302841f16de2104407817710360dcc53585530c4e155c1aa8a75099e12bc63284391d05155e15e860f0c6a14f4751455394be15142a9886b0aad29ae15e838b00ae19c46d7853d1b72133e25d8a7486e718145b7818103163444019841f10321e7c4078edd02ee1b4c33b86710c2e0af442081e50716015c0268a6b06aa133c53a84bb06e529d67ac8f430d1d133e60c8c17099e032c8938bf894d708ac2ce81e500ae005c6ca8d830e4e4b0c2bd81e102dd295e9ec84b90e0e4b0a29ec015002619c433a917f096e14f2529c5651487061c4fc4a2f830e13c42b28a388b3b1bb45654355802a19c433a89ab24a228ba0f2c2bd0716013401986170ce218140f2859d06aa1a3c19d84af0982132425d82a924de35847328c65083e3e9484743558b3a079415e804d0066185c33a86050c4e1bb41aa8bb31cca31942ca8457083e3a74407881b145e3a0c2588438945f0054338867515e226ac38492c28b3b079415e804d0456185c33a86770b3a174c750459d8da64b5452f88611ce631c422b859c83cb015c30b867503ca28bc6cd84d509763682517c1e500ae013411586750cee1b4c41985d306aa297c430859d08a2115c60b483380ae013401986051832115c20f880f10323b743cf8db500ae013460c8b210716006c0198015002619c433a8373092e3d64347927f15410dce5918b1f095e13249b68d1883cb0af41c5805700a6006c00a80130c2e19c433a86d303ca145c26d84d9092e0dcc4198a2f1486414c25d8e789487399c2628e6a945f18145178a43098a294a521ca43098e3a9a521c60514864a9c529cd1119f1290e30284cb0b8a06dc7a38ee3039232d2517d05309763b8c685483386e619d4369861703ca08ac02986770c0a20cc1aa8a5f10c21672419c56509ce1c64517873303e2062451c8ce11066164251cd21f1dbd28be7368cff1dbe061c90f48158e6639b21b9c67500ae1b4c30b82bd03ca145c26c804d0456014c33b837306aa49bc94680d485b70b6c733437394be0b144308a2e83cb08ac33a86770da60dcc1aa8815058a28e45218a2f0b0a0792521c65d0c92295a51cc65d0c92294a517c65d0c920b345214815953e155c2c281e50b3b4b2c32582cb14ed155e54d864b14890dce119804d0456014c00986170cee1c64302855709e23b7c40a8f0d145e4d5452283730c962a6c51c8f4f0e661dcc2ce81f094731ba4029860514424b0c38f8d1119fd28be278926f08ae4a9c5f68c67030e16322abc04d0456014c30b86d3170e2e2c670818703ca155c9378a391443004c00b852309ca121c22341e590c215840f28fa68aaf185c0268c4d00a633845c58b87003600543388675145e07c43998727258628842ac92db0aad28be30b804d189a2e2c5c382bd0466015c029801b002a005c33886750cee28bc51cd2c30e3e39b2517c37919c22884272857b036a29aa510c51909be148c24b8e59095e449490d459d94ea2a341c78a988b2b1bb400d80150c1e19c433a833f092e1c1c2c9c575258514f693f8446888715dc9614373948a196c54e42bd8c2e19d41b985e904560af452f8355009a) (q (ReplayFast.packedGroup 6 0x104474d91150f55107620887bd0fa6478c0208411128e31f44a587e90f3610723f4c48d08fa1e8c59c87c10b0a3ada3e9c48f090a10442278c7d0fa61e6474c93791ae91ef62428411240a113c3de879b0f5e1f4c6318f13181d1f4e0208411083b097420e47bd80821e8c4089271083e0a0430293d28f5710442078e6301a6315c22a848f090a032c0688d5319d2097401a93cd1d01107692690691abd0906120841d01a2344a20ec41d04821ca6069848f090a104406580d1192e33d45fb84530076097472746cf80ca491a338c17b0f791076120840f01a233a2120c4e7003600b43679033048211cc33880d3081e315c2088e63083a0a4c8204671805a006c819824108e6272c20ec1770ce1090624681ab23561cf420a841304822f743944241891a06ac8d587ab01a64bdc5698b33083a09023d5c415081e104c5cf8ba10e511b3e069840f08221eac3e98e6318ae39d436781a31b46415489146cf8f561f4c2078e7510ba0de420989670a2e1b74367888b11424c6c42687e9121e395a4b3c40f003600b40a7810b05f6384c487c0d3081e315c01a84112312398a42ec40f17422e7c247847d090a05dc0c381811b46259c6f347d38f56027c27380d3091a00b4208885d02ee27443e98e9308a648c44078edd121e3324700816f019606dc8da8d6e921f1044749801b005a053c08582fb224238923e9c177003600b420881870302243c3e98df1029e042c17d91211b99243e273848f091a11f4242802d08220b4c0b780cb202e06dc4878dad1a42114c8da8fa52461243e016890f0822053c28788d910fa2ebc5ec8b67162e019425890e9015d27460bb848f08fa12146398ad515a6061c0c08c1f1862259e287901710f92176273824110ba2d5a3d5c4e701a6104423989d10ce2259c06587ab1d2631cc2298b5692cf11cc338896693a305dc2738967139701048f580a70f4a204c120885d2461259e069840f0822398c62b803523d640fa435c79d206d2176069841123bd1ef602287bc90831b4c30d47d3883a36123d5c67106f2103c20891eb01a602943d08edd0f56354c7898e628f5702943d2879d082201043d58d5f206e303a3d5c0a50f4a204c3ce801b005a10443d58c6300be115c77190151b591eae228804127120292338c379091a103c0168411030a05fc0c580cb0ce21eac0b781b70fa639d47498069096620ce02082931f2a028a3e9c02d091a06140bf818b0f5605cc169847d003646ac2f5870b0b421b5443e903316691eae00d802d1c0240cc6c24671891a11f40168d6f1a4234cc2f5910710b916ee263809b0aee4e822dbc4a31ea116d612d845712cd165610e822d0061155e08c83411ede1b8229ec74b0f01147e65a8ca302fa33da266c9ff06f60e4c4fa443f93a227644ea438b830a49f21b9c4a10a0a4a2a19fc09d0ae64c3209bc51f026d0b6e1398fa0857b053c28481a5227d09d68dd8f2c84e70b8c07292c284570c641838e5483cb070c59340338066079c16d80330ee609d439982bd00ae08ac02981e50dda2bcc56e8ae30312272a0f2c2db00661dcc30286d30cee19c430b82bd03ca113c13a8833002a006c33a8373099a125c399838b00ae08ac029860f087e292c19f40338c0a1b4c33b86710c2e0af40f2844f04ea20cc00a801b0cea0dcc266849724fe158c26982db0e3e1ccc119805700a600cc38c91732586155c21f84db036a3c941ca8273199d0dce16d85f303ca0134029801b002a185c338867506e6125c2db8a2886e70dcc02681e50c2e11ac30286d30cee0af4227827510660b6c38f8013090e49fc22686ed2586136c29e437386e6079430b86050da619dc33882bd089e09d441982db0e3e1ccc1c5823300ae014c01980170cea1c643c091730a9214fc96184e50ac610fc0da8f2519c20e54139c2731885163e278939484eb0054338801b0cea185c02681e504ea16dc24b82db0e3e1ccc22782bd0466015c02986770c0a032c235935512d64b0c93f843f09b606d4792853d0aa70e540f8453d8be61dcc1aac1eb0ab50cfe29e89ca84eb09d419f835505b61ccc0f2844f057a08cc02b804d0456014c00d8033002a185c33886750cee28a42a9818b01421e943d3879d1e1a458c12e8293231a022451280f11a29154e6528d3d087309748c64275867e0b6c39982bd00ae013430b8c1504ea0b6c399804d0c2e30ec5618ac103ca014c06a8a2909a6155c21c8c5086ab0b6c38f873303ca113c15e805700a6005c30b86050aa62cac5948d9d25860d545b7455385b61ccc0f282bd00ae0134029801b002a185c33886750cee154c5c78b911c5a06142c785b7092e10fc79281b5154e37822c7c2bd0c2e0b6c39985531c5a06145c7871f17224b0c02681e500a6006c00a86710cea035451493d909a610e4737455383ca113c3028b6f0c0a079422786d30cee185c15e884105b61c7c399805700a6005c0c28b7906aa4b0a21cc0150ce2006c33a849705b61c7c39982bd071608cc02b80530cee4b0c2bd84df1e4a06d47f9839485b710e416d838b00a619c433a85530ba6133c689455780360054338867514ad154e21c82db03ca113c1c580330c2e19c433a860516c2174c2678e808873185c21c8e6c887f1c249f5443980a60cfc67f43738c0a185c029804d03ca113c9aa846b002612fc29385950899) (ReplayFast.packedGroup 6 0xe7e15f847d090a104426a8b3684c7105420983d905ca0e7c38087bd04c616fc4b186d91e6207a41e545bf8cb20afa131c2bf073e1c0413186591281098e15f83d9073e1c043de86e105920b3c166865911ee240c46f8245044e098c44085bf1e821b12131c09104c516fe27383791102463c45c85bf0ab91ef61ec839f0e0209043de89430fee0dec806892e8f7b1c0412082e50f7a1fde2f781f0873b0b941ce88e68e8b08d430f47018ede09021cfc2bf0dc209043c18405073d1b6e2028782877f12341df439f84821e0c242847d09aa0f640f8839f070e07ac36d81e7111d1b6e20a84131e621b642b043d9857e0f6432c891487b3105420786db07b208bc31046e18cb226621ecc6db091e11f420a840f13650efe36c93ae87570efc4d2437d9242106449343658da6190a198c8ad1632252215fc3651266256c247848504820afc3bf895907b20b3c16482cd11a223fc47788c107560c14347891f12164dc4380837d066222b47d68744857f1b843fb836512b624cc120878322e6121423e84d5091e105420982cf0592234447f8b0107e619f409a82bf0e963f523fbc36512b624cc1208783090a11f426a848f059e2344580867d17751b861b2893304821d944aa82cf0c8d1af63b482408c8f191c468436586ca09043b9896704821dcc639436592ae09045ee876d12aa1af460f81eb10f21b8442587f7091a00bc00d8023005a077c0f388ad112605bc1b28ecb123d307e202824097bb307c5ee88d098632ce44a84c1f8482256c3bc88c11602307c4a8437d86f60df4485830511dd256e4ad8c3118e72554323c4150822191c7c6895098af089c3414c3192b60d4c61889570ee23cea618c95b1182254438c8b01183f18fc4a7495b91a2256c4aa82410ed62f7659c864b12a12f6e3b8824097b3089c98c4bc985ba2ebe36b86b891d30e3c4744ba18dd236025cfc7050d96442a47ec93106fa23f2453c8a711c12e4600d802d112e0434525434d803600b41a64b79881e006c209802d1ee6145a5b3c6d50c852d8620a84131652081c3768b390da63cda59cc41508222c8c31a48a7967216c44534b4f865a0c849f24b398b5616b458c88d4966b16ac2d68b1912dd2cce247847d0cfa46c43414b2b8082465a360c6c105dd2ca642688dd0cb6264a104c209109a2372591c48f003600a40118485005a10447ac8ded0d1d23b632388f690ef105420982dd25dd0cd643b8909128224dc19a89348f7b40343de48e791da0e4c47347bd95f61ef258fc6e90dd61dea326c64d131718fc323898a94bb105452e4b1d826a39a22abc31b253d0cd6078855685df0cd4177931a9633104c208812d0a611b861a086e0962f190451489510caa264a2dfc2410826104409685310bb616fa580c48f08fa105420789d10d9a089c4d949758b5e25d257dc3930702241a4c3c64b130d274620a840f13a1082632d8208953f15bc54f4a9d80862a72579c03b21052bc60d5930895cb104c9ec45d587d24f121ccc5d526390c461cc83108a234c3c2884869895621a2571c46723992b7624e85d291770e5c45d4adb8082107a56ac4c1169d2b4e25b90b086cb0e341b24acb89764812561c49b209921863658860956f13049e84aafa2e645aa075c7db01d50206259938a800300040404aa788fe2bea552c45127112a8623f91b8953f1abc8fd4a9d852a3b4a54dc0751e912a6623391908c7b1bb431e4a8d89424d92136c6d904d929ee1478f4a918310542088f8c84131054208884d0c72264a101c20311b6231c10488c085db03c41764a6b891a11f400d802d0222167c0da489983da079c44c487b844e187a079c40f082249ba076c0f3121a03b443d4a5794ae1aa4667817b1961295e6c58d7b02fe327a52ac9cb0c85209e20a840f104d294e20a840f17b5290e20a8aa4941f0f9c92c47ab8036008c0f58096840f283c3d5420583e20d746ef4203840e080c1028910945f123c23e8415081e1a0c33e829913a1197e1fa82ba8caf195c32f898a9453105420889871f1a236a326c9930c9e261a321c6eb0e0a21f2175c33105d51906320864d129d19063218640827703c409d4a258b062262501c1e7079d27fe0d392f893eb103c208809508d527662078b9c93a31b3431046418c8225524e5c3150d4a3dd24b3c95512b7196c468415f86ba057a487c95b09a6251a42ec89909a62252426c6470c96237a3f4c63f127d1ef6484838712391eae46d865b13151ca639488ed07062422394c37d06f6239a1b5c6ed06520cb43758fe684831044120872906d61eac8f280cd19fd1eae120840f08221eac066846b0fd21ef41338e2304b223423f4c2411d591ef614d8b7511de063c0d381e708e624cc1be8397071e247c4ab83b112151eae1b5824119fd19168c68ec90c8a2dba1b5c7ab0f7a0dac0bb92f28fa7002c105436b8f561ef4979824117922f34246847d082a00b43f481f106d636dc354818702de3a8c0f0873a86d709043f481f117922f343e9801b005a40cc8bc8ea310fa06041b58dfa8fd3090400d802d0316061475190331b6d1f4e04f87ab015a090479447bd8822090474547ab8e5209042088e8b1ad2031c1438c6d04ba416a394c241081e39b220ed30b0fad09063d580d104821ca4689424181a609042f887ab0196107463f85f101a609043d580cb083a)))) (q (q (ReplayFast.packedGroup 6 0x2c7c131841508221e0c3bf86f507b218e431a83210e9621f21ecc3d90c7e194c46e47ab805e090422780f381e617bc1d5462389a61e0a131c02f0406090413189d10d91098e131802f04061b24120434d92c6160c4cc426384c61eac4fa854f0aaa00bc10182410dee1bd4521834d091a11f4801848f082a104c016877f145e1a0c79891b10536188a3d5c2630a9e1554017820304821bd4521834d091a11f4801848f082a104c01689ef0efe2c04517829b045e3cc4311c6230cab29ac0ec81748c4700b400d8111040612340b98a4b0ca9098e0178241082a103c242826301e61bd49bd861a869b103c20a8f17005e080c1208485069a4dec2f79152869b00bc1018241277603ca101c1e704061eac1d5854b005e1054207801b005a1fdc36c83bf02160d343118b331e2d188e2478415076e0bec31147f78f560eac1b2854904050eae017847d090a0eaa3d5c2030a8a150c1314795912e03b443880f111151cfe32083648e03091434945b38b662594451858512fd16ce5058a25112d080e60f81e7091a00b40ef816f003607ac086802f08fa07b42cf870104060fdc3ca82630e7e292c80788711142045c2d9864f104e22723cac76d04811c06101802f0e0228bc7b4470188fa123c017848d0e0219f40f3802d03be05bc00d81eb021a07b42cf83f704c60904202840723621cfc525900f10e2045c2d9473f881e104406890728e0311f4247868284070904101877704c6134c4fa86e196722ca2101c02f08fa121410183ab89aa03ca101c40f08220eac101809308d5080e1d5802f091a11f42cf840f003600b420881e7021a080c23545b3914221c444b92651115080e12083f7091a00b4066840503ce077c0b78a4b17222264101900e87c71ba4247848d003600b416e86d110fa1c5c1d4930303ce04321ecc98711b50eae017848d08fa167c2278241091a006c01680d103d610140f381df021a05bc5258b9111062174101c8a507c6228a017c02f040608241b2c415082219347c6820685db03c43604209882a103c420402f90c21c0412082090dd2080c017841508261dc43918321062a11f424284d5091a103c00d853f08d22c8c13485c117560bb455f88a71d71082638586cb040600bc23e84850e7e09043b884d5148614fc6228209128a24c41bd88fd12320c1416788e084132c8c59c820912f218fc4bd4209891a12142e08eb907b216b4104863f12d90bb649c82cf11ad082659a897a840700bc10184d317b6098a101c24104061bac017847d090a1d945a793e509aa11a400d802d004600a42088ded062a09a45944203805e11f400d848504821c7c26a8b4f04061ba43b9870b0e8a1af418a84690a9214fc2aa8fc921b21e545e78abf11ae232c46a88cf118e234c43988a706f60bb2101c02f04822d3c23e848509aa2ce410493e5062a080a104cb3908fa121426a831d040744ac594402f84820824101839f06ca1b8422785b322e61eac3de870b005e1cc438f93e50d7a07c45d987290a924bf40548b211dc62baa017c39f06ca08242d986e10f7a02543658203005e006c3fb8a4304760eac11c47f7873e0d9410485b30e161eac1019301188a3af4394470b85be1c2c3a247ab84120e7c8b9841508261ccc425420983ce080e20784110dc241cc1cf86e10f5632dc2a487ab0fee1b84246847d0412090457886e1073e09043988095196e1b54017801b005a411c443831d0f2a488411d82a504062d8a443c87d0e420902104c09504111fde3de86e08f5709041cf8365091e123424288870fee1c7c399872b111e16cc0f581df0b8e1eac9f286ef249e0f645eb47ab80360b7499b8b7914961eaa447c01b0dd21d1435e933716f22c845d98a4b09e2225a443c48d005a0b4c0b9816f0e16077c3a285b28fef1b841b2935b0fee1b849ad809501260d9459c86e1082a006c209802d16521ba42a4810d1496212e5dd87228fef02544438b390c96227a3dec40f082211aa3d5c02d0036042c44b888b10e203c459047958da61054207802f0036186c31087330cee45723a2c6e90d9621f2394c729123a23a4483437f8e8a222c1bf89068e8b0e441bd888e8e37482c66343658dc227d4380820906ca081a104c01b0052008c0168411064237b410447018d961d9452a46e188220afc13186cb0dc22cdc32146e1857e1044582848f0036008c2428159012e230434782bf0822433a362c2b50d2503ce079801b00460afc2088159012e098c247847d160219f47be439d891a12143a685c085d71b1c17587950e350e5e1cb8943073a24221cbc397122e0e3c47d4397872e239a32bc19b25f1195644382cf11211906413840f005e006c3a245bf881e10442f7926e84c7098c15f8b390cb219244c945b38f02090220cc4150822195c3208b1714523e3432a88de87b30df44c1897511790df61be88b50b5a22c21bec5b10b6625a2131c39f06fa098c20a841114b50df623e837d090a13541208783057e10443d58b04873f17cc12040f381e60afa1bec37d0ece09021bec3d904c61bac15f847d082a104c24284d5048210641cf8b670e4607c41bd900d06f9106637587050d7a098c15f8411122210644868b3716cd0f662df83d88d7b10542098bc887b31af44a04263857e1964131836507b225040f6839e87b31b4c20a840f059e0b3446f8bd911ed) (ReplayFast.packedGroup 6 0x11f42cf844f005e103c73985b302ee39ac23480d10196315467384391aa1008e07680f3005e123c23e840f090a00b4011868314a604ec04a84ed057d00b61fb80ed01e600b43668a43145e15242a78555005100b614080ed01e6123c23e867d027615544fa854909a6006c0bb80a9005904ee01183d8805b00bc207854519c900a620a841304821dfc798848f08fa00a43418397188900a600d802d091a02a432a401b805a006c088848d08fa167c017840f06c9008e07686e90482105400d8029004600b42088b391bda18d4190874b02b903b6079802f0482123c23e840f082208240768203040e0b5c37683110aa2134c33e877b25aa14ec3a5846b10fa21dc03f85430d760cd44d4835506fa220448a813b12c50df616b86ed08fa123c10482030cfa0904076877b082203cc96a874b10ee0c442a8840f09a6150c235807f0a76081c43e86bb066a0e84460865b059223121aac0f3062214ec16b88c111aa196c4b84311840603b43c1824085af080c07682410f060b5c4c980ed127e080c4ca80f30aa221fc2a1896106220d52103c20301da03cc0178241081e188c5c3420381da082416b8331040e24fc10182dd05be244c1bd892884070b5c103820312f6082401782410e561234207848527ca190c3778ff5132e25bc2d68b9284070824017824101e6103c2698b8704064f92103c20904822d3c52e40ed8412090420880ed169e0df44608f43040d0df6017824101da123c3b484850d1e0b5c4cb82090eea103c1be8b9b27c90df6017848d081e12143778ff51726077c1be40ed841203cc247847d0d0619f40768419165103b61cf847d041200bc12083b70ede1bac2468415081e006c0148023005a104431a8ded0e960c8443e83ab0b3e079c2d983fd1b3a07ac07643b78686123c23e8683076e2cca1cfc587073e151a2c3c0f30482134c3bc439f81e60254370436581da16cc6ce435583d2227a104c3550e7e0b5c079802f0482123423e8415081e10447c689f509a625ec1b282091e2e265480189610b0639c21aac41308220e7c59c8241082a18d43a7801b005a008c0148ded065614c4190840f01e623042c384d306ca2d8478b83550f050e7e326839f1651161e017840f1cd1151e207841108d603ca2a2c40f082200bc72f80f3089e095404a8c5300ca0c4e01a8fb3269d0b5e189840f05ae262c426861f044e23b2189c98b01e60c4c4268419812a41621fec0f3003600b41dfc1130a96042a1d5c48f08fa1b5436c867c81db03b43ca439f881e21ea1a6c03527990b5e16b898a866300bc1208733081e2da45b593e485af0a0416b8313805e0904247847d082a103c2098485109a1a0c7aa86d30e6608a4189924f16464f943b48f310e522da2189c02f04822d3c07989d9276a4f9216bc2810c4e03cc0178241091e103c24282090c8202544fa85ef0f060d2c1348245057f1a4c73e415d8dea21f208cc99f1dc903ce15f811902ba03cc120876b0625046620a84110cb2192432e89931f1a237a079c119073a11f424284d501e6090419886f510fa098c16b433188fa121426a82bf04820464246839d01e60cc48018659005e103c4be834d1cc90e763778c9c86630afc198887d0e8a1b4c20c433188fa121426a870506272c8c16bc02f081e39aa15fc241057e17cc18942bf82ba03cc12082d704064f943218209057d0c4e4a5815d0232251c0178241091a11f420789572006160c73242bf857e253a16bc2410dea0b5a15fc63f1861046612082bf02321bd436c89550c9e253a08cc2bf0232151416b411984060afc0ae80f310fa00bc207894b02322d9c4ac83131cce16b42d88330862709041ce853705af255432d86468233080c15f815d01e621f420784130232160428b894b12ae161c44a81090482079c0c681a312661dfc7658afb03e10576120847d090a2cc208cc2410be600bc23e840f090a135473282bf12960e7c120841508261044284872112ae098c0ae854d0a6e18d443c8949073a25443738119075625643b68f311266247c19c82d707aa0e041fe88090c560c4a1d5c02f081e16b473c415d857e255c24693af0482105420989550f061de48a28f311216057448f439f805e1044207847d090a0e7c26a8e58857f103c23e8485057e151c26a841102b249ba15fc47d081e1214208839f09aa49bc00d8023012e11f4242839f09aa080c0178241091e10542078b87057e143c43e83ab1e2e188438f8c568757103c23e8485073e13540178b87040609041d593e51cd10eae23e848509aa00bc247840f077d098e1318240857f103c23e8485073e13540178b870036008c04b8203091e0afc1d583bf8cfa39a21d5c241077e2c047e842bf8482103c20986d50a2e1c8443e42638e962c8a101c02f091e103c242924f173903ce017840f170d00be01782410f56080c04a80f28407090410182bf0b7e0eaa101c7ab005e080c120848f090a113c46087f70f061ef42a4853f0bee13b437282630d26160c361426384c600bc4c7863f13291b96131895f0c7e2582361c02f040609043fb87830a92123423e9003091e098c33e8eb48bef1054101802f04821dfc20987830dea3cc41318979127225fc4bd890f12d2248c36186e50bee135c16b86ff0702462a3fbc7ab09a627d23d5c2630f560afc3fb854f040d1fde01782030482)) (q (ReplayFast.packedGroup 6 0xa042478311114a22b42cd8c0a915b25dc0678c92914b0a046468c051aca20c44c690510c2e199c04a8b9910d10c461408311018a03245f9859b8c2e4f4a188c05b0502229441888a717da31a45638311094a185c3fc866721ce195c2d6886909f646f42cd48a7882a030467d448f914e123c4568d61191e033c60348ad915a03140648bee915b31940608cf6914f229c41888ab019e0a145ff48ab850a321a453c0cb10630a140f8448f891e10cc2288831191230040678d4a906320c406280c917d120c693780c119c1123e14088a7115612ec4568099093e033c96e8c0118162fe40bb827709e2199c418848e915b324c24e92090e66325a455cc8d019a3012453c281114603240628bf3093a48243998bf6914b2bac2a293291599228e06380c317d9144e67d92a519fd12860d2814f00b612842898501200e17a45d0907b0b4e4952450c66705323c6244fc8b30302294244ec18111652266270853081eb03d405f4897829e236244ac0e30a8d224e14088aa91230bec0d1924a86d30da438b488f83560ffc0f7488b89f610aa443c29924b5220e14c92a48c131824277841a910341442a187f890ff43cc3aa93c88c9b129c326487d8bd241ac99985090e621cdc17b8f750ab521ee84488798f3240da3b9c0370ee521de37b878090e71c9c1e8487185f6068c925810f0056139c66e93e890d7005c942465d8cd6197242ec6691dd9159e1038dec86ab32446478355192d11e62b38478909b468c214484b8946406a401c80306aa06dc28c8f972369210e253850926d21bfa420c60515b520ae2848ed69053468c41e47c5828e1f12413c1ab0e7510f621e8692901303641f747f78e3e1dea3f4cb7b094e058c06386fe8fa71e8489147d18cce21223e6c405053d1ef64ff81e127851eae0c78b748f2f03940ba479580ba1cb23c9c79915e51e463368b0e8f1b19b439d478998a23d6c61d47438caa1d0a23bc78d08ee4b4a3c2c0370eef3c4c3b9c86b0f61069e0d3919e8ed7010c0c4828f05d21f4c14782e921911d160fa804301b20d7496882e90fa21f743c7820b058e09e239fc04323511cb60bd80d903ea0d743c487cd20550fbe03483ee8e533c4c0fa8ace8e17140489947079c1212a4999906b07821bfe76c86e79ba63ef47e346e5901e09da370c79b0fb23f1236ec1f51dd51b660d08b748d8742348e3437d898a0df235ec3dd1de51aee967908a8cab131432a465d8aee11f232ac5770cde11f20d7c099035d193633390fe8c931cc464c90b28a3b19a428e464788d61562321c7371259134e06e910709a5190626292511fe911e633284788c6b131427b85948c47001c9684595898a493c77e847c8037006c2ca461f803620aa2ddc01b0b7517de00d8f708b7f006c9f945a78036169a2d9c01b1ff904ae00d812a81eb006c07a412f803604ba2d8c01b0f25047e00d811e8207006c08145ad80363c122c3c01b22bd160e00d8e448aa3006c992454780362ac22a2c01b1571147600d87848a37006c3c8451180363f6a27bc01b0e0d13d600d920289af006c90b44d38036402224bc01b2391123e00d9162891b006c720448580363b1a23ec01b092d106600d8eba8063006c018441588ce414211cc01b0d0a1c1c11c4413a2b6203a208d35916dd103e07192c287fb3e647a543efa48243ea1f1c2af02cd0eae5838aa70e422c3c2d0416786ba15ac0de91830f5e1f2c3f083ab02cd09f613e847720550f6678e8560876f199c04043ab801609e21d0c01b094a4f3a1bac71506e90e7e0bd8e0c872f00e42da437f87d21da4903437d8e9e29d21b2c49509021cb21aac56d23dd06be7e78513035e425c5438a8c86731a8c2bf43358e3e4472198c5610482157a188c01b16ea0a6c3fc86170a22129404c805b0cce392c2dd8869154243cc9e381fd047908e611c823703fa1b7435c4305831a0bc2175d00d0f010b5e1238f4281ef1eec07b42bf8922443215dc1bd096a060472342638dba3d8a125c4df09c241e450942418db240ea104c01b07de4c9479f42078036092c12880308407006c1f980f482bb1d9415d40f38036412c6eb875e81db0ce427b8842805f1b3428592be805b48ec7a18a5e80531264231937e80470e4c175401b81da0904014801b0eca2c8a00dc02900461aec07686e9005e123c23e840f003619f45ca826310f9006e0768241091e12142088a750ed6006a014c0ed0dd203cc0178241091e11f42078e7d17364f9433e854f003703b401480230d7603cc5218a2f02ba09042a486f71666006a014c0ed04821dcc016401b8036079c014402381da090401182030eca1dcc016893d16721fa2101c0ed01e609040ae82030eee1db42a483e303ce006a101c023128603b437480f3005e0904246847d082a103c20984110a92153c37a853f0b3e24d449c877f126e135c2c18f310dce13d472d8b8f171a2474414887d0dfe1e5c13186290c6a24fa0aec0ed0aaa03ca011c0ed005e090420780230eca2c8c5cd802307ee057412080ed0e161ba420a841327ca1c8c1018305188a26941bf420381da09043b28b3907ee00b41ec415d805e0904076848f005a11f43408765081e2c8c73e402d81da1b2c38586e90482290c38f83310cee1af43944023805a008a09dc51b0a3900b616e80ed0dd21b4443e826301e603b42a4854f091a) (q (ReplayFast.packedGroup 6 0xa1c8a192530f521e843d284e70f1e3b6c40d8813215a2b6c4388d2b03e206041ae92d108de001c8ec4435808a027c219876b018e11ac2f98287223e3134771925324e2306427387a90f421e940a7805719a642b43c78edb1036204c2ac81f11852227c56d851906ba18fc23784348ffb03ec00d476b808a031c143911f18d91d9e148825915fe212a37ec0c71a951b968ba8d388dc331348b88c368da7275c0f38a708d8b13344fe8f4d13c91b060638d4b22e234e2300cf930c0118ae14182af144518a645090e30ff118263498245011518068de857f0d4618822ddd35322b916c612e825917c916a606f80dd0afd166e04e80dd006115563b3920688f3456c372413b8c72022a060c0ad01aa030425190cb0276328c20a8cc708e3010c1d3c25900d212cc42f87af0f621f643f991cb0ca24a8a09dc4150df903062198ce1160603045f6825d007644f492640c1886633845818cf7074e03040f88aed15d201a4259840d10be11c43d787b107f20fec40884790fe633fc30492830b520edc3158629027633e2238c0690966217c3f287b10fe64dda060cce108662c0c7a28ca300d212cc62480c1198d0e9e4188cf719c210cc5818f45194601a425986fd0183052c438881f101d022e9c18692808b011446983a701820114068808a867313dc19c87408117022c2aa93311a7212ac9c28471180915560458d4b08a206845ba8c491a71022e6b084ab0cce34640668c0500ca00dc12e88b9206e01543cd808b0fb227fc0f8876b1a720a6c71d43a7808a03042cd8c8f0aaa32349b58bdf08aa0194646849d0cce3224456803b248e1814305903709ce4f4c33e8c850f360a6438c80570f961ff4643814f215a320c0c192d106ba035c82283a68b370114646855517be019445e859388c617c4565455581a63232107c09d234a11f2055c201094a20f402880e90156416411789c11376109408786c10aaa2732022c04501964292022c0c1041e0112267cbed198e096c61f80390f361f6469191cb19c2181496f420f8186083c0658cc708660cdc67084a322fa2fb4238c83d00ca11543f186050dc10cde5818c48841f030c065820e820707f402b809b153643bc11d810301f603fc361420fa5c233dc02b8667099210cc6708b03041e07c40638bed00ca00ec923903709ce1e6c3cc87cb0fc2206c0a790ad196a0d740c1930b08de0aa47804239847617fc506420f818e0bec2198ce116062fb403288ad248e1814273847127d1011606180448407097412c8c36835b1804018819589c6039a0a2cc4d189230da022c0c10196328c02284a3028a331c0638bed187e1e6c22a80650086096420681f50e7e036465a858319f212c410741458136199c264804522aa158c2518cf715d62bbc65186170ff2139c0a2829903e2062420a8bed006e40dc3cd882f02ab440c8fc41458136199c26491550ff2136c02d86170946229c342823909ee155c7bb88c121e501166518ce1008a10cc5818cf704ee20643cf9037018e2fb2067c60b0769030606080cf028a05549b58d6482ab4dac2cd4145850205140aa8c2b131a06b40628c45051e387a0aac14502aa12949f6934882ab05149b58cfa828b0a040a2815507c2031441841558866133a0a2c6671e31033e06082810b26033c6498d6500a2270c0d69348819f03042c982810866199c2cd84bb093a4f4c9278a7524121b4c06786210d6a17e43498145013201441f0833708fa16c40ca8aa1237905160608593114a033e140859b27a6127490486d3086612ec3338a750e0a22c492780570b7602641f080cf08fa2e7c3a093170ece4b0c06f84db09be05542ad8145065e080c10386928b770a042cd93d30c0a10cc25d86671162322422888ad17be22ac17d8e551e861b122cdcc8d07c220c22c9c5bb163a164c0628b1d118a166a2c9c5bb163a0a040628ce526920bec22880c90b262fca2ddc0c3050216ec37e859b27a6019430288c704ba232a2ddc0cb050210cc6708b03050a07c417d88a300fe164e03288ad248e1814273934b046e41840fd8f14862316b42dd859281830c4406088cf11a2234e64980d11ac92346452805501a234e414789ff03e1233e46788d1018a2962468cc2b119f10cc06184cf8cce128c264809b05021bf49e9924f2412133c458828315be4fbc1428f79198122961418c848dfb0a0c66340c18622030437e8455114a353c93488ac914b019445c828127a6181412e8065114a232e22983b4914b0a0c69a43b580760ed420f46fd8dfa2292462cccb19ca114c30588ac8dfb031437e806504ba231401b88c708a60ed413b48c78506330a462c283193522d612e88b50506386a45ac8b5006e021c3cd881104ee0a0c70748b58506361a060c0c1116a2314067828317f923166448c23190922d66a58c231a71030606080c50b3703241418be48183166c0608283186d166e6708c23198d0c461408311116a2314463859b01a2324a463cc8d034e20c2462c0cb00fe030c14084c90136016c5778cfb15d6185c3fc84a30cce439c8aa82850d0a136c0f884f71c5e1ae42ab8f77118307f4301862f073608f245ac31100ca22d445c80d1117b3224640848f191d22e66b08d4b091e346245ac0cb114922c61928f4308d9229603280c3114922b601d90c3206d22966708ca319ee123e27892468623) (ReplayFast.packedGroup 6 0x129c02380110ae616b4646863f0169004602383dd066e00441c280c31a710e461ae826724de11ac51d43858cce129c1ee8047066e004404c84f50186129c2068c051a56358c032803904ae15ac141838502c60a7492d8d190c0a4cb21c2cd2b03e21bfc3968d18802310346638bed196a019401c90370f3607d41418011099e0364651433787ba03342198cc7066e41d4670419d850a2282023c3dd08661614023910f016b067410182670ae6027425386670bd21b94908882d033e169428385f724de07c41858a3713820e441c28a41075a28ea023c573094e41d45bd80470092067432b902503e20a1405a8e22808f2dec83a8cc719c2328c228860b008e129c2f491f5033e139c0f884210e533bfc53d40b5816a011c0218d9a816b01a42068729236a1ebc0fa82af002202d406b91e88e5301a420681b71e4e035c3944585815a129c33387cf0b0a13d435ec09901a916163e780690966103421986e50b0a319c70e881f1b6116163e783dd0cce16141408bd51061161621985e90dca161443e86bd131a404c33b907690fb331c5f68cb5187e1eb484947cf894e0f7433390750f9e13d404c8cc719c20a0c43e47cf80d20f7421987ce91430f8c6e4487d808e0e9a3e7d075015a129c2f480cd198e33e465a8ce1008e43ec581860b0f5e1f64408842109ce4cbc0f886ff14f6328a35ec6bd18ce387473384530e391af63e786bd10530a745ea46bd80d212cc05684a7081a07c437f86bd189a383c6cd881f8072020a35ec3e300d230a435e8dc88f9f33842598cc717da32d401c825708a6436a2c2c17703522fb465a8e0d194510d6354817f1afd0f762c28435009a20a440f8045094e10cc33390750bd2056438583dd1a96358c22887cf23ea067c273923f03e11f3e68c8d2b23421f3c2b587c10c0a1e844438edb1f5207c21eec4330b0a01144148435009a056438585e920ea129c45091f5033e139c0f8829316820f746cd470b834a40cc385887c91431614022907522ce4bcc6ef81791b3510d640f8585008a41d445084351a95228683a843527ce34e244fcdc921f63872438c4a70cfa2cf42cf482fa2ce2c32414c81f0b0a01147ad81f10526175c33384a7091a027c83a8ed91052352c52b92f2905313142b68667094e123493887a127361f3c6b486050c99207e06385848f9f468448046fd894e16b42b8864d0c1e185455e46d3853e4d1a2c2c6d30522161402286fd189a2b14563936118d91bf603286d3052200fc1008045086617a413386e50dfa1414416932f03e21f3c22787e30f361e8c9a79341030a35fa3e7c1f10a0a095c01f8201094e10a4309830b08aa413c51b879b05d21e8c9a08d7e8da701148ab8c3704e210cc626846b0ee630643698c37158a2b1c25386670b5a0a1c2b1856f0ae615c49618c29110e1f3c1ae81f08ee717a48359333029e14243988a828ed72c9459086b88dfb011404f8d9b209e1e6c3d180d5094e16b42b982870d524d3a372c5e9094e14248359333029e20945d087250e620b742b78f4d0ac220a423545158a2a42ba370c299112200ac9a546d3a2ce3012360c1c5060916560e988448a2b13dc28a43dd830a4bca041c25710be0f7404187b081d719542ca408381d6020a31fc0c7019a3232077c0ef246116168a8859688e340348e743b789463bea060c46b13ad014e2288ee2808b03041db8053008a11c49988e1b20de0334632447180d212cc42f87b10f3a36bc23781f1050a11c470d9051082a113c80c8c6488df01544ff40c1808a03041db805300d212cc42f82870f621e748278c65082a386c01f83a6876f161404c846f00a6128c02280690c7e0f8486593130a1a20f40f8844f1e160a143608f130f621e743f18c6d18520edc157816718cd1b061428b5b16be37249f782af02ce387231fc0530b0a01542378045019a18fc4ff81f1051e41bc1d38043183118fe03484b3186e361c3b9885e8b0b0114060846f00a6128c143911f00d212cc42f92f30f5e061c3d188571b0e432c61b446f80a611bc333829b1e3111be0228053015a105406a414590be3e9431f4053808a014c060814522ce39920a2c04500a603040a28435a2ce383c01f8291074d05160228053018205140f8818b25e505160228053018202b406a916725e6061c0c08d9b24ce377a029c053008a051470d8e65008e10d40f8828f074d10d68548ea2828b014c0228433019a11ac9378267040610d40f88069028a0a142378a2b0be602a452389c10b0a491c38e8e0e8c7f312413b8d8688df388c38e8144886b080c219926f08d6099c034829d07c228ac45a814480a72dd40bb829b008a02b42198053019a11ac93786d3059e0b245158a611eee3e0a029c05313fe20c2022c435089e11bc828804488df10d4219926f08a21bf221ac43508de011631f80450cce0a1c88f8c3710ae1ea43ee8c37007e080c251809f23961814340867d053e1ccc636463f808a10cc0278467109637d430284fb0dca128c33384c90b5a4bfc9278a750e1e46dc8d2857e88df10d40228287223e1b8402286c1086b0114333843509464b8420a861711423c6433e81f105021c642378daf18ca0614820446f83e21fe427384a30316447c9c98c050f4e16b47869160886b011421a8d61050e447c0638c64886b011421a8d4b1dc634640a780570082)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cf433387a90fba20121b9c4a70b5a15bc2b8896b06e50a2e005828b01a9161e6b48fff1d51145619f8b4716960dca14ad29d26810a2e0f882950002002c10181bf8016099c369809b0aa207c419f84a7117a0acc78f829f205e289a000c00b01aa21f40008ce10016080c13381bf05060a2c65a8cf717da14548bb851e8a2b01dc25184c10cce14540f481e70b0e1ccc67f458795d6116c5578cfe8a2b33fc3998405139e19f44df860505923f143eb930b06b2202c1e589cd218245342c4428b95d622d20dfc00b01aa07c41478cf700ee06fc65a81830a2a07641454515996a07c450e804285170a7c4db41bf89462bbc57584c10cce083c3fa40018016000406a40058946145433e40018002128c005826704060a2c0028c65037e30a40c087bb0b0d1ece0d187b28f7700fc05387a90fba2054636458783e2002c61486670b0e31b20dfc00b00020a2c0028ac511690016000800b04ce080c00281bf11721eea45ec09b098222f245cc4a311723a8a45ed049239e073c07947bb9be6199c0f885871d4506fe5d988b50001001600280010016099c10187bb06f200fc05187a90fba2574251885b117a22e46fd8bcb037d22e601f80a30f521f743338733117122f601f80a30f521f7440a8ea8917319f43028fc4902b199c3998805a55e19f23ddc1f103160a7c4db917703690016005800104ce080c002932111691c0e03b913a800b00fc05187a90fba1f9c25185ad0afa01dc26081f122760aa41599027053e289c251866705a21a04302837b00090006005820310fa399462682911ff21ea43d0878f1dba00043818d4b00be38d2381c00b189a0a447fc87a90f1e1f743f3803f26460aa473682d103ea082c13c837b0bee07c2000c87d001631341488ff90f423b74733800125ce352a199c4b510bd000643e800b0522099c10180010f760de46ef8c4d170a2e240dfc2911ff21ea43ee803f03ea23cc10582911ff21e943ce87a90fce220c7f68703036e06fc0dd8063066641243f782a9100a483416847bb9bbe199c0f88e6d0b0f2144021c35d053e3c7c513400190fa002c62682911ff21ea43ee84c10002010c333887d007e002c1018c4d05223fe43d487dd2396181440a867c8087199c0f88e6d10a2161c0218d9a800301dc62682911ff21ea43c784c108fe00040f881f5227606441549291129900061488ff90f4a1eec3ce87a90fba00fc0c5912f1b3629ec1748001217522d622d88ad89461304333924f013a083c8aa867d085a10a400986d504d618b45bf487d801621f45f688a788ae312243ec00b040621f2452c5ad0ae215bc1b948a38032180a1b9d1a306e52286291852b0371220e0c085691fe11fa68d193a68ecf4aa422d8013003a49e2394c1831ffd188639988628017031c005419d9a72067470e44cf8e523b7a0d6d091156e14ac0d644238bce2aba1b0c04b0b350d6e29c90908093012432b400b819a199c3b3800b235a2b541ad84a7067e1fa41b0873d03fe1a94310867c86c307c43698e6d099e010421a8293014e1e842118d391c3a3ffc6e4435b801601c423090910a4614ac55b8ad500220d6c1b081b919fe4414711487d8522010442b87a90fba4f7a1adc00b00e2118484885230a562b543b3835a8847182c6ff87a90fba29ec6db4361862a2ecc9888b5b050e09943058d7118250d6e5c381b91cd90cd62788a3883ff06ac26085e908c22b54222873a83ef4a743e341f39baa0cba0dcc4c1088a2adc2f98fdf066a2aba023c1ff090600c2005c00b00221d9c70a8ceb1cb20a44305927108461ea427387e90bd21f749978da514f607c2005c0110ece38545d18ba71aaa33ac7418e5922e20a4412c860b24e234442118ef502b21ea43d08da509ce13bc274800b03e607dc3ee8edb009642b40028e531bd205dc0d190f1245a07c41b0835b0372011a3b3d0750ecd1fae7a1833a8ecf1d9c22e8071254e1d9c25187eb08ba01c484889890c1a184c2608445156e199c29c92b71daa099418d8315062e0d2c299820f0482075c90a81ef036a1c9c3c18cff1c4636dc6b48ea91bf60a446a04767802238543b38cea8feb0a7c1db47e1809e119c27d8df48283015c17d81a3028249223e7c2990cce220c3998a7507a20f243a58f9a8e5b1cf453946c186ba289a2c3c18d0b0e1b02385cb0319c11a760208b7c8c7f062c0c08d2487fb3e4c458875f14e90e2e83880e30061010e0fa828905d2010c1fe40f785d20e2c54e80f70f4917de3998b3e8b0b060c7d544cf991a331c65a8cf91946182c0bd80d914f6498c7d5447785323e72210c67b09ee3d821eec67f23ee476a1cfc4a70ae616b20eacbb303aa49cc5a34337808607d41ae82890e5a036423b427d9d3a36bc1cf8df2816b00fc01e8d86808b0fbc7ff8003222d004600880b516ea06a402240b5816a09f404e8551008909f61ee8cb504fa02d419b8044870b053c3704337894e3b6213ec0b507ba199c0228ca3094e13d404d8c8d1e260abc3d787cb0fc209f47ad81f084fb05ec1ae828504f90b9e0c18cb4816b01141ee82e719f202d421986e485cf0f7467c80b5002201140a5805708661c2a05ac3dd0022199c0228ca3016a0f7457580110dfa33fa05acc8d016a32d42b98193256a33fa05ac0d907de05ec0f8829917a9011e34e82e70fe9004602283dd0866) (ReplayFast.packedGroup 6 0x14540bd8b20837f020c333800101520264255907915fa0dd40f880010106002c1018267013212ac83c856f0ae206a44de835d0a2906be87081ae8153002c00080830cce2bf404c8551095641e402183750152080c7078d391c3a00ec22b81ad855e1eb2054c1f1035a02a40b281bf02f6115c6cd41bf88ae377a0b2c16502f61c7468c41ad83e2080c13381a9137a08141ae845702cb1c7469540a989561bfa041c0010016020c054816508de31320b2c00b00020f8460c8c65186e182c76f88170fba080c1418dc28153002c0418c65186e000404c84ab20f207c41338203051e0594614818301521d1460c40a983e24ac41ba903101510596005820304ce06b40218164835b07c40058083008630146328c37189a182c101828f037e30640d68c292062060c157841d1b8506fe30584ce835b010c0058083158a0dca041c00101060f840df8e1b1b0e010c69c89ff00be01540d641bf8002020c02189ff00aa1eec000808313fe015400981bf053a026425590790982113c84884df254e18042bf84f7163506fe0008083053a002c10182670cae005c02a804306ce1eec2278457156e352c15a862a828b115c13b40838106386c0f8800b0406099c0008099095641e40a28dc9030606fa13ec4570ce106fe6e481f106ea0a141ae83de815302a44de41ad891e383a0a2c0830002026425590790af238740218d39096a017c70d8b5b116a0dcc70784570289020e1c78001010601540218621007207c4005820304ce026425590790ac61304333836b06ea06b432a8575037e113c55b9279063e4ec498a8b4716420ad44618794837f199c1b5800103e220541db871d037d06b60008099095641e431083750016020c02a8043071e07c41018267098246f486f86050c260c2c2da844f156e365c0d684db00f215fc358870f09ee06e413e898d03ce4d3213ec61303e2002c10182670002199c0df80a904fa1a5432c8c41056a273418b8f748b6b07c42da86c103ea0a1477546c183e234ac41886c08b6b0a0436e81bf815206fa1c7d177010506fe6b08f111a55065e5158a41071e28da041c19700022014021862103e2002c10182670f76020c2da81bf08ae39b2041c7bb0106115c0bb8ddf1a9638346cd4197800220140218197037e1f920cbc001013212ac83c862100a2130430081a1032e218a3f2c8a71cd91886005820304ce010c3fa8165800205941408099095641e42bc81f10c420b7416f831f06424ec498a8b0d176e0ad402e84b50fca28cc1bd8a308c43199c260800106d60264255862120f1205638e8b0c8feb1fd4402c8a7170d1fd60218001013212ac83c85790b6a07c40c7800b0406099c1b980828f5b017c25a924d0f5a02c2041c0390f76115c7328d4b1b36017c25a8189110a020a3ddcc490e3a352a1b9c001013212ac83c866706e516d601c8d630b6a399a1f1c28507c51d9e135871b8a6a113238ac7390d091b4e38a9026876f468c1db4621a34a437a1efc9bd0152289a1edc1d90b890de68069233204d0dce260924f031e014406e814f22f245945bf83190c5a022a107c1d30eb217120dfc4c10cce493c04c84ab20f215d432a87d10e9e1a3c7ac862d056a1ae41f3872b0ef61b348c941ad898206b20cbc4f7067215fc2d4872b09b60f7a0b2c18f1319010e0618001801603540218011000238545ad816506e6383a0b2c1650086129c0058001198e30dc333845727c505960058011000238540218203198e07c414981be8087002c06a8011000238540cb8e0f198e386c5ad8043030222d46e440438002331c0058c371c36065c70784a30b5a158c0088e150406010c1bc8b5916ba2d6c45a8dc902ca113c95d928d1142388a0b2c03501421e943ce87a11db61ea43f38fed0112220c0038063036e059482483db05520a1c78d82d0832f000400581971a7230dc663803522621d9a0cbc001001630dc0218e1b0022385422b871b032e0004663800b186e115c38d80431c3606046e4912f050e45b430286211c45065e6638c3708ae3b8c133820309822d645ae87c116ae2dbc3d487a509ce18143f3879d1fda417403080630266065c6e48883036e4124154828701da0b420cbc703032e270408789c90176153c11f8f4c82ab0fd490340438002331c70d800b186e00d40f8818b01421e843d28edd0f3a1b4c7078203008634e40aa924c80870004663800b002238540f882930406388c13384a309822d7c5ad866710a20a7c340820f00863722369c0011c36331c0f8818b001630dc01a80a10f4a1e743698d390ecf30dc101845724991b4e0008e1b198e07c40c5800b186e00d405087a50f3a0a4c10184570e3645b40438605000e331c0f8818b186e00d405087a11db60a7c96891f7225e37220aac00b000230dc02f8b5f002238545ad844f115a1d9c44f40f1852207d41578ee08003002c008800118b233ac0788e8301aa004425385ad0ade15c45d48ba5113639648d1864d1d1503c6000800b01aa00446758c59052200e405187a5102643ac72c84a30b5a004462c82910072028c3d2881321d6396425187a71e1a1e743d487dd04b607d48f0820b0c0a20f46d2815509ce03c4214844f011105560c3856302a90a2e5bf90788003002c43e80010516338406a8aef15d6129c452428b850e00fc051800b000200fc1458203094e)) (q (ReplayFast.packedGroup 6 0x39b20f0c1cb0cce19f423f800101aa00140f0826b03be3b14824886b1fb205bc1a78a4b029909ae06a84c10cce07bc05d81c50d26292c1b78633066e1bc47e48473099a1b1416789ba83c3072c333867d094611fc33f800101aa01dc04d8005098207b40f092c1143a09ac20c84ed05da3c7c0ce42ed8cce19f4251847f000208044a680e506f21a7c239851700860bb41c383930d8e267417789fc85db27b45048a1505da26821c9c393070f3d7c4f4426b90d605bc0ea807704d643b47da83570a9e38e20e5c6670cfa11fc00080d500ee00142608851039606d40f381d903d244043c1900b09da21ac0ba41cb8cce0354428867f000201dc04d84c10be6072c20c8557044a0b8c20e83751f921e0a0e5c001000a035433f86670cfa11fc25185f3050225ac03b81cb03be101c824886b02de0754237427d940e27c41c389e683ab2e1c5628b47164207c413e8bb28397199c06a896b09821e0c0f781b701760714349863303aa1bdc0e541d583aa2baa1c0c4cd13c627b41c089e48b6b270416789f68b0f03540ee8b5284d7113429d826a8a2b0a1423945038082201a267c50f021d0f9601592bc8767015c04e80dd0582422a193c6ef0ff5002e230800a828713044b5836a81f31fdc88e877a800b0004002866700e203e402b83b3000a01c40a1809521220f9426c800121aa03e433384c1064e0634927831f2272228428786b90eae123634a82a907bd0f9600280710286025407c866709820c9c1c88a1d031a052c000831f02ee2a2414080712122000489c91ad114233fc05287a10b0e37ea1d9c0fb07650ede03884c1249e022c22087c4864f000402b84c10cce493c00280710286097c1308095212214ac19790c725fa14dc4a941439ae200162608667064e0012080c36d06f10016000815101f21304333924f076e001417b80fb020242f40a143a18cfa19fc241801a82871304333924f01aa11bc880400580020544260866700ae053c20e80051f92050c94340058002054407c818d000a0f941d0441d863207ec185823a87cb130406a81e703d201dc88082a907ca1a2c20e446fa1da465220ec78107bd0f9603b871b26790e86000805701f206340a88005029e0444943801f01b6037c33384c106160d2c000913901aa07a4880855b07421a3c91b8ebf0d2d0e8615484c10cce493c000913907420f7e0f88dfb1cda1a7467f4151864205421e7cf59056a1a521dbc1d901f10e863c1874b2239054618a82692655050e7e48d91229903e62608667249e000489c815105ba0c040a1839116a60e841db80d701ba037c07f80f90d721d5c34a82a907ce07bc86087f71ae202541b993571ad237ec9218ea8876f00040a88667074201c402b83b39ae20864111803109061a021d0c1430cce0e7e260832787222d4c06a4143800205442608667249e0c9c0a18d7086e70a0c0f8414385ee0b7485e805704320ab411181430d02120c06d812b21d900162608667249e44e425187f9000a19f42818367075e1a52193c00102a20bdc16e80d501531304333924f000202a406d832f232a18cc34940a98136015c16081cb01510c2e2ab837304d1054600080572272054418f832682a300042608667249e05441cf855703e2015c89c9337029e49b443a924b021e0a0c00f802b01be453478f823d06ea0c2c33d86d509ee1ae21cfc00100ae0e7a0a8c05702a2097c1308121065e0b8c781412180e204820a8c057179e08ec01581fb0216054487243278742052c925802b01be08ec04a814b0372043a0cec473033a0c2a0dcc0712122199c2608391062e0c9c92781b90a1e14cc35c8f870eae3f6434a43a1862e0c9402b8269073f3fec11d439187ea0fc434a438f833a11ca1c4c543088d0dd69279005080e3f7c1b9cecf0e0106761b9819d1a0d0dce0c5817f1c010d9e36a8f36866f1e0c239830b899a27ac4f289ed1016278a090c0db0a56050c090813085cf33fc7518db71a2239b2144c28919ee06246514289831606146d74283a3a60b9c67b4205836a05dc0f381d903d242548058cff1cda2dbc9d48d111b6d06fe06f84fd022106ce27e92c2835f0e244ef8c2113a506760c18cbe829b272432d93a48107015c5bb80828153015c160832f217a14ac0a681308107015c9259213022614e41df84468087461c65681891a0d0036006812311762a2c1c18a92801b0fdc9c7812280173e4485e90908003199c000800d105200440418001001a002c62c8e150086355438e844f0d7e495a021c011010638540058c5904b607c40068ba9174a0004255839f0b5a0e846f48375072100360068011010638540058c590002010c6aa89ff0e3a015492b400d83e200440418e831c2a002c62c82890086355402f80a91bd2003419b8da50e3a4bac92b40a9801600440418c5900be07c470a8289007200042558667091a3a1425a871d10be1ebc3ec88f2810700040418099095641e42b8866715fa02a41f0829d03661cf492d816582ca0ddc0b2831707ca3cd41e84165879e0f341a18f348153002c00080830406099c3338afd01321544255907903e202a46148c67008630140de83752062285c1578a331f1e0fc41d98dd4815307c400080830cce2bf404c8551008606740418667098200040548043013212ac83c8afd06d606bc0f8856f0ae206fc0b2844f26c6) (ReplayFast.packedGroup 6 0x78c002819d035f00340f8419d8002015c2608667249e185489c86750b7e18d427b85a9036604420b9c04303ce010c0009139000a18542608667249e181430b828103ba19e413e81b50cee08c410f80d503d2026c03b91010b5a0c4401882a90b521c3c3bf83de82df005c5b940a99eee0d2c1854043833a000400286150982199c06a809b00ee02a40ca8043069e292c0b79303060e46647b1854706364cfc07384e309ba16fc2ad81cb0be614520b7c0a9000200140ce80d5032a010c525866709820d3c04d924f0c2a44e40b781eb02e619d42df863510c213dc1b7833882e71304333924f130a06bc23981df20920ac40f680770982211c7ef8c430a5611343458ff282df02a40008005033a03540ca80430cce13041a785528087026c2608667249e185489c8b7f038a25342df92cf02de40340b9801700560a2c98182291ec61dec0218515136e0b3c4ea428b846a0d4c1a5877b0086145421f84728153199c06a81e100020674260924f00ae4cdc054814f06360bdc93683e5069e0dd411a419d8cce13040009139000a185492786790c0a185c14081dd04fa0d3c33b8231045e087c11380d5013601dc0f085ad062200c4271857f0e1e1a5405d828b267e039c86990910636113c1768f7508120672176ca4b0c2e18142f9877f1fe62a8c1768e6f18a209742c442ed965632e46808671194d0a2e06a86670982001433c85ad0002087c04d823100ee00c427191390c2a493c30286170502077413e83110afe1c3c34a80bb0d1e3d640f0834f0cee08bc11380a9029e1b0c273914d06ae101c0f8826b020211040f6838f1fe639ec2818d0c84fb027414541dd970e2bac56281db88ae45b2021c04308e505ce1bc871106da3d6435340e19f92002e3c1877903b640340ba8b2705c63f7a002c00b02b2199c260924f000a002c00080d50b0e06540ee904905620522005c00502e606d404e81d90016000433382ed009a01c406380e104fa09848fb9221047a00ac17c42ed8982199c92782ed000a05cc0f481d9036a002c00080d50e0601dc0f082b1101a0e1c2ab839b04fa0f741c6c01716ed09f604e86670cf609f420c4387800200140ca84c10cce493c04e9139070e1b5c2108aa921290e1e0008005032a1304333924f227208dc435867b212a05d42c186a30daa1b2c9c0855b0a5648da176c00502e606d404e81e903b2079c0058001227245cc395871f05da0134038838d012a431c1c3438da272130433393b316fe1ae41bc879685db07a40f3917303b206d400091390cce03540f0900b27b606568d38b8715d62b14590939d176505ce0b9800b05da065404a8005071a010c0f8438d9ef60e3432c865114210656005817305da001426080010cce03547bb85571d8a01dc4068393032a3c640ea830b068a154a1c9c0011eee20347628719000a25340e285630e1207bc31485cb03e2010c7368cff1d4601044fc4289851207c21c6ca010c9e2812176c1730016000489c84c10cce1cac38f82ed00e2025412f92d721220e341c98b9f10c21dc434a8f8f03dd0e4e000804d00e2424489c8953218e22821c6c2610982493c2a281e10d7214bc76742ed801613043338173000a000489c80d51eee155c03b880d05da065478c81d506160d141bac34b0aa5065604d867b032a1062176c375038a0b8c0b64173800205cc17643758cce493c395871f16fe0de48f942ed8982199c927800b000a000489c80d503c220341768a4b06ea19ec11b930302990e1e450909086eb035404d800b0982199c27b8375173e218436586950e8202ec3b881ee86eb026c26084f70cce26ac00280012272493c0f0880d05da0dbc80f833886df1cac1b791a71e121fe21b7c1d50d7217cc19bc4df09b6156a176c1c5129a05b42bd870905c62ebc435427d82d626aa080c27d152e2a141c68a9081c301c4000804d05dd002e070800121aa001433f828100160404176865105cd0bb617681b485f313041608175201a0de434a836d05690406000867f01c201c402682f901c2031c000867f009a01c4333867d1fba11fc241800502020dd400080e102e7013403882ee820313040388327009a199c967817310d60ab41c8810102e105ce260816f02e60b047c7847083c313041c88b5280170004070804d00e2199c33e8fdd08fe13041938005001606d40f381d903d21e0c3bf93030ea240343a58f3903ca0782005c0010cfe038402680710cce19f47ee847f090600140058401080e0be40ef80c700e2130419b836f06eb106404a933f21210dbe038804d012e21ac16083b6866f4b3c0b7837510d5002e002800b26061b22163c33705920b1c4df433793720b3c4f0400b81c24c1c0638001009a01c4333867d1fba11fc2608327066e17cc3bf81ef0ea2075c7de832b00150d3e80692331e3d0cde2608071064e4b3c2f9877f0ea24034156886b02e50be611182ef88c2025a0f0c2ad10d506560ca85ac8397277c4e989dd10162752070c00101aa25ac03b809b000a44e426086670cfa19fc23f81cb05ba4c0c00d822305de0cdc0f081b5220203840b480e5232a0be435c87170d1628320f0d30303c10cde98187830ef2079c13181df201a17342ad42ef83d217cc0f0c473008605320e5c1cb03c2199c33e80050cfe0a0425181b504d60bb68ea8e6d1d461ffc6db426ba35e))) (q (q (ReplayFast.packedGroup 6 0x1340388fdd0cea11fc26083270cce118455b81132122148c961875706d1020e0218001062e0c6402680711fba120c260832708c205a2021c0830bba010a041c001000a0a6433380830d020014000933900020014041804302e600042608667249e0c4406a41318aea110a041c001000a020c255817300863fdc23f82992272130433f87390e4e1ae429685c303a20352041c001000a12ac0b980431fee11fc26080830eb21d54961852d1baa170c0e6832f080600140008043095605cc04187591fee1d54961852d1baa130423f85c3039a0cbc17992230cea0a64912408388fe13043338f591d861a5487b8f8e8087010c0f680828247130455b84450225020e00080052672010c00080050532020c9a984c10cce05cc09886850e4e0eec9d68123046d04c6000800502e6010c14c808326a644e426086670c2a4f2c098872700660eec9d6924f141e02a411a8f590d1e1ae41e78027049616b426d81490ab504c6000800501060a6490441238696048a021c0830002001414c86670d020004002829901064d4c0ca86050c2e06cc0988727006615fc27189ff05ce0bec0d180428263001400093390002001414c808326a6185c302813105cd06ce0418667135616b435e41958002001414c91390cce02745319079028615ec2be817316fe4b0c38a417385320b8418a8321032a09a46a341719ef20f3a098c2fb03460f42090c14f1121020e00080050532130433381210e4e19d4399808307764eb411b8f59069609a2041c00502421ccc255866701060e7c90340838982199c090924f000a19d43938739010612ac23f8001053244e47ac81950d7204c429181710aae3ddc1cd9213088e150c1c684e482e311fc55487b9071213920b7cf4d0df208da098c00502421ce42608667249e1c9c00091390956020c0ca86b90d2a19d423f82990262048c11b8aa90f720f0c291844709ca152c0f780bb01a904c609086750002001414c84c10cce3d6423b8f150e663dec39c924f0e4e44e42558083032a1ae434a84a301aa02ec0f781770a464fd42ad844f09ce144c5ab8e6c82473ddc2ab82691d9e091434c4121810611fc2418001000a0a6489c84c10cce493c33f861502420b7417982210466048c1d483b9141e07ac85e8031026205bc9d693cb0d5e09b40f6855b267e077c0b841318cce493c7ac8717081e0cba091c001000a0a6433f81210466088417982dd0c0a1304333924f0106128c2558483024604c40b7c74b0ea24b0c85e803101c613840f941318cce001400082990956128c041867f0c0a048417982210466048c16e91391e7e3d341e6819103d21304927839f090642f43af80310d5e4cfc13680e7023e156a091c1230efe43043bd41239e9a048a090c001000a0a6433f86050982199c04184a30956065409080a91eee0c2c1e4835302461b2479f41238ef60b9a090c001000a0a640b784ab01060654333812107fe100c20281231e7e280a091c4c1249e3d64347832f217a048c220814903be04c2091c4c102250486002800105320f440c883c902423b341b14121800a000414c84ab010619fc30284a305cd044e85e91b3065d020e00281a30226001400082fb0532130433a808282271304333800500020bec14c82d507a202a40894005800a03340008667000a0a6c255809920f22dd40c784c10342048430b81d50c2a050c34184f72586136c26f8719227203ac0f181d9257218142b181770ab62e7c0f88123050a286a091cdb11d3a0cd47334121800a12ac000829b1df5002e5388a6706f629b2002c1730002002c02680050982199c50781eb02423da434a8461075e431c091412182420004002800b02e607ac0f68617033b01c423085612122136486941738242002c0388001009a00140b9822923320bba07cc0e504e61d2c07c41738016056409084c1001601c41938001009a001430a86170c0a44e4008866708c2424404b852b0a46089c869817311420ab496190bf0eae07a434a83eb072a11ca0b9d311170e2ecc5708c1282d3051c091c4c100e20c9c02680972122086c09782ac8243002c000800502d2048c260800b00e20c9c0008667141e07ac0f38121249635c417182ac8247048c0058001000a05a61148d70804723ac01188f88247048c0b48001000a185c2608667031a05cc0ce88530e0a12320cec4c10cce0d3c0d741738016031c0a58001024639542608071064e013400281730e3e0674961831f218e4ec457082b511c5067602681be82e705a40f4800b0296048c2608071064e0004026800524121dfc3c18fdd0e964b0c06f914d0221048e0058001024600120b4c005001600040b48e55162a05cc16f855282e7000409084c100e20c9c89c8667065e0e440a5924b021e07bc06f8543037105a60008123844e35c2089c16f0087015c08983bf24962adc78a823500420d6a005c04303ce002a070d00d079d002e02184c10cce493c00080050c2a185c302913901aa07a404d807722020ac40ce8195036a2dfc2df80e12606002c17340e1800a035404d84c1000244e4333924f033a065430a8043036a2dfc2df81e100ee44040f481d902e6185c30281f101c205a410240e196fe0ac484a812302de038428a419d81aa01dc04d8043000a00040ce80fb0a8d067633384c100020354021818d069e05cc02b93170136) (ReplayFast.packedGroup 6 0x14008844f033a1004203813f82b248f205dc0bb02ea2c7c0118001043e185c3028083009a0a6414d8005002205cc9dd85f30f061dfc29f86f70ea21d2c83892c3032a138c13980df027e06ce5258204832b36ec2724173817600040118175163e0a640f88227045e020c02685f30efe1d44806810103c6078205dc00102ea2c7c0118227010601340ff80b98be64e1a041c00100460a640ba8667010641647bb82230cfa11ec054830b03e20d4c3bd8783201a0014333867d094611ac000815103d20402041c001000a05440118299053605d43338083017619f4251846b03e20354333867d08f6283c9278863080e079c0ef80bf017246549678f1f02020e8406d9303247502ee0418001000a008c14d81750cce183c30b8615046219e423580d50136132437e85ad249e29d43878b7f0afe138c3b68a5f040e00b2041c1750002008c14d808301aa0a6405d86c90cce214458f86d121824c0c1a4877f153606543a59135074102ee00080050cce19f4251846b02a20a6405d877b0f0640340b940bb80023644002829b0532199c33e84a303e2054423580d508f6193405d900d0202440434589b4832b3bb4317868b10b102ee00286670cfa128c23580bb0001020e0008023053603542648001004619e414d8083000205d458f80050cce29d43a592c3004608c410f829b09c603546dd80751e8602e4349402382ea001400086670cfe48241d1924f1162008c1108237090606543a592c30c2a031c20381b320e23d8c06f8546846f088400081750cfe482424186670746493c00288b1032a1d2c9618023018e06cc0f686c8836739540d94221800205d433f92090906199c1d1924f000a22c40ca874b2586008c1198405044108ce026826104360e2c15642218002008c02681750cce0e8c927867f000a48240ca874b116212ac24186051e3200440ff87cf04420bcc838803104e608140bb92c4840b33ac5b78e5883ff113c2f9815903c307843c14023800a05d433f9209032a12ac1d1866700023c64008815108d607fc011876d015206fc53c402383fe001433f800124120654011822903fe00140ba867f0cce000478c846b0746493c90481950e964b0c2558483040a1e0c0168a5f04a21a2c96080d4840b199c1d1924f0cfe0004002802304664c0c1a4820501be1a4c1038f428047403401141ff82ea10140ba80050cfe199c90481950e960e8c45884ab090607fc00082f30cfe08cc33383a3249e4b0c00282050d263d0c128820704e60ddc1e6910101a9081606a80b9112a46520ffc001000a19fc33383a311621f3a0f9c0df22b907b6981834901be41c42a341e18dee48f20eecd551ffe37a20eac17f030a35f20e6c18b1d05072e6768ca102fa32ca0dfc285050e33420d9cf43036506e6375870f0d72137c26d855c8367199c23d808a835f138400a419d968a2e0a0cac66708f629d20bac00500223a2a0b9c1e9032902ee14c81730002199c43480d509921ba400281510cfa1a3c7ac869508fe18e47e480bb0566040c4358175036a065608081f082e71324333867f0d1e3d6414c86390d5a0de20a8c44f20a249ba011c3c9035d00560978530800b00148d68014800b000400a804d000a0cfc0118323063e0c842a290c7176e2d1c58693b103ae0ad445440238982005403883270002001425391390cce008c0a887370e4a415c83286b9004e01c402684a703ce07ac0f685a10a0213647b68447012a08ec33b823482e3079c0f685a482a300142538001098200540388327004644e40f381ed1591008e260801500e20c9c00280230e6e000489c872502e21cc402685e91e562c3c85f4023800a005401184610845008e00284a70cce19f4000861502e2054400a8005227213040388327009a08042f4815902ae42fc1148227161e145447286fb004505c60008015098201c41938005094e199c89c9057135615c42b792c30d0a0cfc0b88419012a4244835933e82a3005400284a703fd050e50783ce802b000400a819505360014253864d0cce221c19f8143062a0c845758151139609a433e81f1086a05cc2cc814c82e7000414d84a70105050e002801500020654333829b094e050c39b867c828700040a184a7227205ca0cac0050cce129c34041438652065200ac0010c2a185c3028005094e44e4333801505020a6c0ee814302e74194041c5ad01a900560418173000a0ca400091390c2a0c7c832930d004e005418b82bd1eee45720b9c173032b1304333832d12d60ad492e41738106000430b8605000a05cc9948ae103b905ce2f480010c2a129c89c9065225a16b40d480d481070004002931f1bb6185489c85e903561cf425385a520ca25ac06a404385fa1ce436f40058002010c0268083000a0a640b98991098201c41939139012a42440ca800101062aec00241958e721c9c7cf41738002010c0b8c04d02af01c42308f328107010c8d680050106010c0ab80010982031c1ff82990cce05c434141578002001414c84c1008601c4193804d02ae11840ac909103d2025c2958523233a08a415683c7258505a62608071064e2adc0a3809682af0004002829901064d4c02186150982055c7ba8071064e013486a8299227211840ac90bf033a424417d81a3266a21cc1204157809a0984343826105e6100c0ab83568107000402180050106)) (q (ReplayFast.packedGroup 6 0x5443958731001619ec11282170b5a11ac04d8a491f1a1acc8de801508d649b485a41039eee155c3b283531f923b3c122833a804f040c0638011000a2e9401181750e66199c000802d0466040c0df871f09920de4927809b004e1cc438c813f0ff241448aa84e70a8643cc3c08eed0e9e1a2c8de913b038a007c0b6817719d631647428e83269e3c3c2c6413f800a00b401382208207040c0ba80271781040e0088005174a008c0008175005a04040ce867b009a199c11980270e661cc40f8923b141a3a1411c85ff011e17cc3c086891d06040c0c4818b030632841b08cb282070534081809d08fa05ac00d4103850233ac05281dd0f4104063338001005a024611980d4804f00b40088005174a008c0ba87330002199c37487650122013401384c910a23d6434785ff0c7208ec0819302804f00040168091002200145d2802302ea199c1198733033a19ec20a80270b061f44154806d83e233ac72c869d1bd1009e0088005174a008c0ba87310cce000401682330e66024402681f10ee21ba4036815903de009c0478d91040a071c14180ffa746194495040278cce00040ba802d046602440368011000a2e9401187710e5605640f787310e6601340f8819d0e3e025c2a4853f004e21ac98181ff215a0fc416380fb839a3a0c037c1831965009e374810d02024c0c013406d800205d40088005174a008c399877103c6076407d80ff00de01b40478d91136a4c0c08486390ab21acc29840ff802200145d2802302ea199c000804d033a1d943b886e90e3e1cac04b85490a7e03fc08040fb90d603ec98141018036040424381e081ff22bc7424091802200145d2802302ea1d943748667000200b411987330e62054406a84c910a23d6434785ff0c72040c981823b00b60242049c1b5149627c44f3837b13ed02466758e591d063b8c6d2402d802200145d2802302ea1c7c000802d0126024406680f996ea185c3078ba508d608f495c81e3066102460028093000205d40088ba500461ba40484093800200b4002817500222e94011871f0e66033404940df81be13f42a381108173183c37686390ace4b0c06f822a81272dd404c80330cee185c5d2815108d61b640f9818f26063c9411a85ff017207c2016c667000a05d40088ba5004619dc00086170e3e1ccc01682290126026c2648851249e20340cb815108d6002a049c005005a0b5c000822902ea00445d280230cee1c7c3998ba903e2024406a825f0126122c0cb87510f020cec1f581e90729024e333808a81231c7c96182d70436199c1be80330ee21d9453a833b091609147e48091011a025424281af09ba1562016c2510cce00140ba837d00222e9401180010c2e181438f87330e622ea4961802d089e03fc09f87510aaa07b4243868d0d122034049808f04a603e4197852503ca156c27e81b281f300b41288011000a2e9401181750e62000430b866706fa1814399871f17524b0c07f813f0ea215540f6808f0126122c227860f06ae0bdc07c854683db19dc0df8093066e16fc47a865b117d04fe0008617000a113c0088ba5004605d438f87310cce18145d492c30c1e1ccc53a8781090e14ec2a184e5229603e607c81b281ff19d401986770cce1d942a4853f0dee29d424384e5229600ac2dd402d802200145d2802302ea00043998251006619dc39580ff005a0c9409f40ff802200145d2802302ea000433387330e3e2ea496182510cee1d9453a848b01fe07b41928f43037e28ac3258a7683db19dc5d281ed101a002a07fc011000a2e9401181750002185c39980330cee1bdc07f83251e8606fc16242518cce00140ba800100222e9401180330cee185c38f873308d6035404d84c903e61d9453a41f38b3a00b452f92c3063207ec0f98206849711ac054923a804f009c11d42418d421ab43a0423d863a0cb41344237a212199c11e85ff011508ce2558cd6844311ac91d419d809a199c884868115521ee42418d790ace022a005c1bf001607c20a5cb8316da052c573419784664b0a0a5c2930f1504fe2ce802d0632052c11540ff833a04fa05cc00b032e192c54a8383151d008e00286670046131405c81750e9e283c53a8863108e0f3a070ccd11ba2060471b40bb83a242da05cc023260e05d2041c7fd250d008e04180c702ea02ec05c80010106008c00280e1012a199c33e847b141e0f3c3b7876d249e120c0268299080e056483881e1043a0e840d7855b01fe098a0f0c86b0476159c0fd808a81c302e40ba86670002008c05d867d08f6283c1e7876f0eda493c2418083009a078412f8217055a051c097855e8173020c063800100460a640ba8667017619f423d924f0906218c041804d01720f3c070874b277617cc0ac87830a7e1bd437b9071020207fc04a886a83ff4c0c06d90ad01f6075c0f74101a1de466a070c00100460a6c14c81750cce02ec33e81f108f6493c241864d01060134070810104c2085c11182ad20e2187c24b81b514960e02080c04d03fe48ec0808205a6060d240a5c14b247904062dc81e3020105ce19283e907ce1faa05dc1750002008c14d80830c1e185c11380bb02e600440028679045e181414c81e10be6056464c81e703be0eac102874b0eda4b0c19b82db1eca06ca102c7790a9214fc0878289116e3a120f0c59d080e1004000804d03d648f20b9c001009a) (q (ReplayFast.packedGroup 6 0x17e42fd8a5f1d561bdc2608ab708da044a033cea5007e31a404a82811d5a069c0f88067014a030c6b282af02ce20b46fb40a598d2025474f8e8718d2115412e81a703e2015425280a50f3240dc0448037026636cc0d0883d015608bc0c1926d1bed029676e8f130186359204ac98d018605dc0d0818f1aca36cc7068df680cf129402a809917762efc22d85f30892365c308861909f60534879816b1d5500fe756806719f602540528e871c3e33ec01f8291018e0e9c6b240a59d0e387c148911f18d10256052845d00e2013c5dd8bbf02b2055c2f98eab15aa424455b85230a5609947ef86f7027e158404a8780814b33ec70f829118d23fe405280f11ac9029622d928d0a56148c2f98cfb1c3e0a446348ff90f521f7412b8bbb177e099c7558ab7033a4aec7ef8db302be07c41538a7b0ca228aa033ccfb1d5a3a940338e87014a051c74f40a59d4a3ab467d80671d0e455c0ba8c6880cf016c03387611d3d019e7558cfb032e05cc038845d018e2adc6b280671b66146c6fb8fff0f42028405280030586490a033c0c71aca12d42608fe90c5a117455b8071212205cc2b2805b177a2ee45dd8bbf22461ea43d087a70fce1e3c76e8f0d02ae17cc295852304aa0ab47ef83d3155e057c38c81f1050e0abc42f859105a202cc0048067023613cc27583fb06bd065e67d8eab18d200d40cb8d6500be0aec6fb92e9272236ca0cbccfb006a2eec5df91430f4e3c340cb8db3033b130422d85f31c7e14340a78ab70902158442886f70225065e2b284c100b62eec5df818708b617cc9468ab70a56148c7ef8aaf0e321644273842b0b92120485588510e9621dc0894147977e2eec2f68b511b66051c0f88293030a410483a8c6882eb031c6b292f302e7062c0c38181188a36cc9338df682d71304810874b09ee050c3bf414d92d64b940a6415f8e462aba0a9c5ed0e6a1b6a0a8c6a30c3905362618077251a4cf48a685330a7217e40a68330822b04cc08a40f7830a03da054c02b0151053627b85330ef21c340dc847c8297179c0d841478e6a29ca09fc45d155d04be3f091a3109504ae146815e825317a442140ed822e03b2081cea109e236d2080c3271f3e1132072ce8901ca39aa07dd2c30cf903e667f8d6922ce39b2072ccfd22ce359a071c6d31e3e027423e40e18bb61e1a05cc5210171002e0e5800b0d52369a06fcfc1069d036e0c787bc8177179c32440b9898e02ea054c017035d010e30a8042812b1bac1b34093869644aa048c4a70c85023e3f68208805f119c017408d86861752037c5ef15b901b6307885c80d7129c82b402d894e4f8a013c4550c89008e04e8b7f08f9004609581d68017072c0c086a91af90016070818b00dd00060088005174a0004333802302ea002c3b4802700b6185c01684c90d1e105497085ff015240e2016c001004e185c42586670002009c30b8090804f009c063800502ea00445d2802300161da433384c914ea21841254027800200440028175174a008c398800b10c21dd401386670466035402687690e5600b40a18f8b09161314884833b042e3e343598015012a3dfa016c001009a0044002866702ea08cc5d2802300162184399873104720eb47b681e703be0c140a680fb03e1009e0ba8011000a2e94011800b0ed2218438f87330002199c0b98a750916009c0168605174a065c5c18b45019a052a016c011000200145d2802302ea1ccc38f800b10c2199c3b48a750916009c0668011000200145d2802302ea1cc4399871f00162184333876914ea122c0138487006619dc3958ba903d62e9496181f3011e079c05c80df05b628b2013c0330cee2e9406a846b01f207ca005c1750be6002c0ba9173004e00041308011000a2e9403587810ea241c4156802d04be01340a3809512a6157c52481290acd01ae00080270016097c0268011000a2e9401181750e561cc433386e90ee21d9420a806d01361324428806b0d1e0ab40a385670bfe038c09780db0a2e02542ac406d800200440028ba5004605d4399802d001610543b287710cce08cc04684c50fa20f3c15482150af201b2046c011000200145d2817500461ccc016800b004e097c080866704661cac20a87650ee2013439881f102063a1409f8237011a054c93681530126139c04a8150812733ac72c837316ad02360ac804d012a02340728f250125039610b809d01ca1062081c011000a2e940118175000200b4399800b004e040474287650ee20134081813f8cce088c10c86812212120c1e78af907221acc00a8a1a820700040028011174a008c0ba802d004e002c33382330e66097c0f88731027e05642278e850eca1dc4026823724da3c940a885370506040c04681d901fa22bc20c41518ab23b0444c8110827f1cac0ac844f082a1dc412f804d0cce08cc3998731260608dc10b813f013a0394046841881cb02740d780e50a2e156209fcf25036a292c081c65113e627a41bd89fa8203199c11981be8017009c12a8667000205d40168233002200145d280230e3e1ccc3988151047a3ddc08181010136132418581bf06a2002c3fc9155110243cc3c08eed0e9e1a2c8de81c5227607bc02e817719d60c4c62c400b804e00440028ba502ea008c0818bc1000a11ac01386671eee00445d28175020213241858351068a008c3998001005a08cc38f83790206) (ReplayFast.packedGroup 6 0x1df2027c1310b7d00fe0e4823e805f033401f8097005d00fe017803f009e05dc0388f5b0ada07c495a80f880e3013c0178001007e02d47518187030201c46fd40b5820a178c2028177016a07247c340b580021aa4750818101c1013e017803f009e011483a80c71eb6175c0f891dd0ada46b404884f90e62326414980011cd621c40b59168809f00bc0008eaf009e00bc01f80c70bc61ccc2028c990efe1d3405a91ad025e2e949798b0c816b039401f802f235a00047508e891cd6014c6da404f805e00fc07281f10002040c02784151096119c3028df509ce02d471080f71b69040e8d6810281cb00bc8be803f005e46b4063800101c904161b9883b051103e60bf81851bf620ec6db40e19bf201c641d8db480970d7435b402f9d5600fc2ee80c7098a19040178ead17761d3c74f909b06ca0f3a017c03f0bba190426291ad018e00bc756874f00e210145e093070dea1c645dd80e1079e012c1be8391108a083c0bb8ec30ac614fc84380f9191a33ac385808081f3448c3d38f0d0b2213c473440e1892202c6070902080e300fc7568e33005e03a42c081b5007e3ab415281f10b02177432084c5018e1d3c025866f0cda01c4240804f08ce10ac8798f1d15d60a3453440718bba031c262874f0096124439784950b0212b40ef874280970f3c0a183911f0d00be6d98581007e02c402585dd235a056423390cb0a1a2b8c217848100e200bc1be8f74816300fc7d185dd0c8213148d68159018e03e43a780b1080a068c7c39335008e074c81083ce816300fc06391ad01f212b441d85dd02b216ac03f8373054a04149a480b0820b17740ec81e70e5e124c3a140f981f23a2a058c9db133604dc2e7407180960d241a98274808f0bfc267403f819a005c01f804508ce031c0ac80010be630440388046812f000467e407188ce05642f98c11009e37d442586130c1a1f8420a84a3256e01c4232844b25ae14dc244848b25561ae438f86830f9a1e0a023c0010996128c86590751ace3a247508ea71b6a2f0c9b78a991bf100fe01f8045002d00fe00b803f000233f40008e6b0be611840ac8001012e129c39880470ee62d940f880c7086a010414980a70f4200046b38df925263a9a04bc5f30002025c20287330f061dfc37a86f721f202c409381770322031c02080a10f42359c6fc8ea123023a9a058c4050be605646b88cd30346031c57a82651f7207ba04bc1f1012e0a241498041014e1e9440980011d4236d413b86511a21025e0f88293008200040638af501461e846b38df91d421ca4753403f802e00fc022c0011d5d00fe0ac8001007e0114023c4a70be62bc420281ab0ae23fbc7c440458be600fc253873116ca41ac0f880471cce295c022404783e2000467e85f3094e1cc45b2906b000210d41498047018e114404b40478e62129c58582bf165500fe2f9803f020a02c420287330f061dfc37a86f7008e399c72c8e651bbe366c063936f1a95011e0008cfd0162000487c812702ee031c0008047012f355404b8e84808f011c2288281082102c60f88a4b0162399c022c0c70089041601f85f302b20004082840503221ccc052877f0dea1bdc87c812787960f3414c8308820b00fc081c0011cd602c6000828903e233f41498e89008f11440818502807f17cc0008159007e02c40238ea681632bbc5a58b8b176a32645d08c1103021ccc273844f03e20a4c2814047807e0004063804702ee068c05881f0808f00fc2f98159266a031c0258001020a10143998cd303de1dfc7de91fd07ea41c4356866b1f26075c33e832b024e011a082c1f106e602c6058804599c239646ef8d4b05260112058c3731ace33f404bc7c10f423ffc6fc403f80022f1c93585f302b224ec34880dd009649b404e8001007e077c0e1911306921524838832f012e090c018403f927603740c6816d213a08fc3694017807e39a475281351aca12d475680b1002e033463481051bee06f40ab4105826a02c47528ead002e033463481a9095217b46b284b50ae61d245b28af1020a06dc0abc03b08ae3f32082c7210bda09ec0b983ad0a9a07ba026c45714dd005e09a8d6519f6010400b8df7050e06f425a80a30f6a1e843c78edd25ea3ffa00bd35b032615cc9678cfb026a359425a8bbf1776005c0268105036e071c1568157188a39342739167050e3aac7439253089e05a20abc04d106601a40ab8e86820b064c2f68105188a10147c34105a50236cc773804d00822efc5dd815f02ae2a94743401799f604d46b284b51c3e0a4442b87a90f421f7476e8017036e3bbc05740179c3e064c04e8cfb0bda4a049138db3002e393439a8405047e04141514017802e0a440f882a7030a4a644d7830302ae02a20b9c9b105d505ae4178ba482cf0c8c190807d0a21057e12f85ed032615cc96782ad1fbe071c7c340b1807e39a474f8ea5026a359405880cd18d2053601d8147855e097422b87ac827f0e440eb40b38826165a058cea5026a359425a8cfb00820a1c8a182af0f521e843c78edd230202c40598df7001206dc13c8359060a36cc08dcd110ca23b8a089c78307d21de2055c98d23a20d1a052c78122260fd40f740959b5603746f74067a20e1aea01fc03f019a00fc7568ea500ce02547438c6900ca12c470f8c3f0f32030c76e885f1ac902561338bbb177e116c2248d97219a))))) (q (q (q (ReplayFast.packedGroup 6 0x414c2e9844f02f6027c01681ad26f2002c21c41ad8f42203c1088ff882f700042ec849d0ba600ec0688ca102f308a481b40ef8162009c05780ef038a1aa4000849d04f2414a077c0b1004e02bc02f8001093a176482985d3089e034413a800101a2176424e9053089e174c0e2803b0ada3d6c0778cb3037e334412e82af02f64934303879881df00042ec803b097605e2013c0ef004e02bc0588001093a12ec33385f1038e174c22781ad02ea36a20d6c44f042900b6000849d0976199c104802d04ba46341a681d51b1903be01380af007602c4000849d0976199c2f880d1038e174c650844f028d009e0578221007602c4000849d04f617c40e385d3089e3b8c013825d035a3a32013c0010976199c8ad8265101e03bc013427b8002127425d866704124acc3548279889e10e2110c0af0076017c0588001093a17c406881c70ba6113c110827584ea123c6764275807609d2110c001093a12ec333820904ea33bc65984b5044109d600084bb0cce051a132c0010976199c13240af815e02c413a8001093a12ec33380d30be2071c2e9844f182e09de91c915b0502203c42081c884eb02c400080d301a22f8212ac469256502be0588001093a12ec33380af038a414c069844f04aa1aa477187c10f42456c13a845f18b509d6000849d20a6113c25d86670f821e848ad80d30bc247c4000849d0ba6318a12ac001093a414c22780d30bc203442e9825517d6200c5fb40af816209d4057425189e23b8c128922a84eb09d4000849d01a617c42e981c7089e3b8c8b38c5a84eb000424e84bb0cce4acc104844f01a61aa43e087a122b6117c62e8fff184d02be20580b1000212ec33380af04ab000424e84bb0cce034c2f880d10ba6071c5f78beb089e11e2057c49d0412034c0688be317e203640de91ed096a2fac93080af07de1ebc0bd8be717aa0a6439f8be484a3172c22781c6816309440588e691b3e09542f8827504ee397c29385d308fe479c73f427784ea339473480690f32413a13ace6919ca2e5c5ca8e77096a2a046f182611ce209b6891825f9da21e8212ac0b101a239a2114c79900d3131411480690922097a0bcc45510f5051e43290368163094402f803b0162051c22b825d02f2364c7f6417981a232a20a3c147016209442f084bb0076017c22b826d1dc609d412e8087231a1e64354817914fe0954747427584da115c13a426d81a200ec22b826d0b1e340a136d1ed01a233c419e8878828f094401d826d028e36f2136c0b104a20344136814d17a22f4c22b8ee304ba3ac48c682610d5109d62f8849b04e709749ca918d09ce47d4354426d8076051c68440b184a2017c6d9826d098a115c0588cfb1dc63a7c2ee856d04ba3fb48c687990d52422453f8e8681632eec5df80b10b1e3a7a136c251029a3a9210ac03b042909969bc879284c717c422f8ab70292048c20386f707b22aba130c5e5093612ec04e8b6523ea082427b879084a306cc62981b304a2317c130916717e509860d980d118d108a62ec84bb2112113c03440b18bba12a40d480b10f1a08a212fc44f22b509569cf8dfc80d3176425d905308fe120403484b31dba206c8da8ee5036e0aa421e425184a2092412a8c53183647b408d8c6e84ab034c124425381a22fa2128c2490497034c0688bf2849300bc634424381a62fd211fc6ad0e0a2ec211ec241176108de53a88b101e508161028237059a22fa11dc37f028508e60c6810e846f0b3c102422b83060892114c099095213d2112c2af0c0d03de0d0803b052e09fc40c879f16e203dc92642238026007c3d990bc8443097486d421b99de33441f18cb2810312ec3a785df0101086627f805f1fc5085e04e81e10b7d085612e81ac84232b6c0f2c28103c9082604e857308f9081646682cb11d507fe000849d0cce07241e2867c83f3000425d866703e60ff414c81ca83e729d4458920683db459c74841e58c0a07220bac25d0699038624d84bb02e9020604090dd0922208407085c683c315ec2be92c323ed01f604e807d0b350036084800c83bb00bc626413385264d3a07bc13301ed045601c811481cb198c07241578dde055a095c17f0255075e1f0886c817315d405c41cd83624d4a0e5c1b1241102a601280a883934f4c00041c7959600020e2c1b10b05047e783800080cf063403340058b02001203ec11f00f906e6752928f1bed06ce069802e8363127400041af87c637da0cec19d0b85069e25f856d08f9067632f85c0832f3b0c0cb4199a69611946a341978b8e17142ba857702ad06460788856822b095c3f18115011105b63a7816c82eb15cc0cc84d282e705fc45940db8ae6036c0cf40b1895206a47dd91490daa175c2b68099098a13d47fa80b10b6505b62e8929682d7072413d4169835617a41ce873b20f64d7a0afd0f903f21ccc1e641598c1a184c28284a3073a47fc8d1415780b649548558535085904de12482b6824f128c33590f5109900fe2f1803e80230e4400840f981f2049a071d0270e26038a097c45b1115049e22d84bf2552149c2ee90c5088a004c03d91110c6e10b4356847f20fa17040e9875d22b205247f2410584220e0c87841039e460d1a07cc4c501f2116c22240f988b62adc26085dd0a4e4314107862d029221fc34b40f784aa3f0a072c665055503863db920e816b0f8c65840719fbe) (ReplayFast.packedGroup 6 0x7140158ddd2686396a00dc03504ba49343cc8edd00be0ccc72e4015800a02cc0338667000212ec001800b0be2071c227915b0f320054015904f038a313c44e92f2802b019c00084bb0cce000c05980050be2071c227915b0f42002c92780ad002a05d46278857186603bc9768c3a800b019c00084bb0cce02b400283210d6a04ea002c0690166019c33380010976493c24e8003013e002c056814f0be2071c22780051f460714015801b00ae013c0df927124a61e94273881315b6181433e823f004a1cac35c87d10e9e01b4317802d82863e3c3c0853f21a1009611f82411ec21d045d881110d9600942ad85bd08f9006e00d9171186a371c12e8f84803745c470b400580ce00042f881c7089e12ec005814f00d2000c0598667249e02b400a802d019e03cc002801b01c1001604f8005031630f49ca917109ce446c703401b8f822d5c5b787a109ce18148c081c9087230f46138a1f013a063406e90ad186a043c009801a81e7071c22780010976127462d8e8d1c6e06b481e92931c2e011c6f540cf800212743338733039a45bc33e402d838e113c04f800b016a3a4c0678005005a038621c8c5c819f000425d849d0cce027449d823701e608f433e402d800212ec24e86670f822d5c5b787a109ce181433e823f005a3d8411c40b583f202d444981c8802b17c40a781a52666142483581631dae3d746e28f4d00d604a42b7855b03fa015c00a40b58002127433381f9039219f40ff882280d3019c03480028167019c069800080d3199c00084bb08a209da033c0671cbe000c03381b3228e314a033c0030366459c03440118be21424015849b00224da403386e68023053c0158b55002101a6034821918bd01a622b8c5e805b46046f84003801600b42f8800300d2117c040847f14f9020622f92a70026007c0a785f10a4e157c77491e703b23eda034c0cf005a000c2f880d301a212ec05a8667038e113c2d88081016600ec926879b0f32204403490eb1989020601685f1016a071c227800301a20202067c00b00ae000c01685f101a603440a78641019e117c2938697156e43140e392a7041e157c2878f571756088c8ac83532039033e001802d0be2190400580d301a212ec05a81c7089e013c06780e10076020666f808119d1038606880d3107600ac2f881c7089e033c0708ced19a206fc659800504ba08949de40e18be2071c22780690f323f82067cbeb01022fda027c05703460a6417d8385266e072c7c0804e816b00b400180d119ca03441258cf1007605e2015c1a50a122b0a001c02d0be2034c06884bb000616c40158ce517d2330c333849d038e00e42e9844f249a219466f402b800600b406980d10b6217c425d802b0cce12740e385d3089e4984059803b249a1e649bc80cf198902ce5f280b317d500ae001802d01a603445f983971995000e01685f101a6002c06884bb029e02b40018ce519c612742e980ef199e055405a40038016015c01685f101a6034425d802b093a174c07780e1038e199c0a780ad000600ec0a5815580ae02740b380468297086c9bc8878808f199c9278057031a037449d804724da45e407181e105ee46c45bf8305043a48a431781c32115000e930844f0cce015c0a78bf117de2f9c5f584b522b6217c40787af0f621f2c3f992a3000503862f881c7089e12742e9866701a212ec05680e10296449c10d414b8cce053c0d2850920d63b5c11d815503dd03be1c28cd303f100ae06980d1029e34245f984b50076097422b8a6f037a32ec9cb90ac8007107c20d800309ce16148568be28023015c2f884bb029e069428480e120d640cc1068faf005608ec00881ee80cf068c2f8814f266614246e28dd302963d342b7855b0ac204b422f8530808f493c0339035201a3d62016c0ef01ee0004734802d03e2002c0a78e4303420144017883b00023a7c6348df700be00ec12e8457248e4934273879b021a1f2c83f402d800239a4023802f000200b463440478016053c0d080470bba000405692dd052e2cb4448847f090200ac2ca934b1eae3e0c9ae40f7800233ea077c001015e39a407780f703e200040d78ea481ef002c017800118d203dc0164147815a022a07bc00118d2115c07b40ef8016053c0178001271a139c9ca8c6881633be410540af805e443a016c3971c3d009e01d886e801702bc013800b0162000424e84bb0cce176482985d3089e00b40a380b1000202bc016849d20a6113c0e280270d5210e2016c0b1000202bc2ec849d20a6113c2e980d1005902be013800b0162000424e84bb0cce17c406881c70ba6113c01680ef015e051e0ba8d98815f009c00580b10002127425d8667150202bc10481471cb605ee0c38438828f009c05880010976199c0ba40ef8162000425d80d10be212742e981c7089e00b4013800b0cce05d472e40af804e002c05880010976199c0ba8ddc805b009c00580b1000212ec3338c9f19be00dc0a340278162009c0e285ab0016000424e84bb0cce176482985d3089e11a46258c15184a456c3d080d117d200f489193410f12313a013c00b0162000401380d31829009e00580b10002127425d8667004e034c2f881c70ba6113c625802d22b61f4c627402d841247b412a8c250d52312c4048c50804f002c058800101a6094a005c0b1015e009c07781c50002127425d86670bb2)) (q (ReplayFast.packedGroup 6 0x39e2076c0ab001600d402f82bb00b2048c73c40cfa29e389a02cc0ab001600d402f8003019e016415d8dbf26d63a9a02cc0ab0016033c01a80ed26d601647538bc31d421d848498e890f621e7477884a101dd03b606780031b6a36fc5978db908c6424c2f28d450a0a1ec46c4905f27ba1e746e08159144230fc6d540cf8006033c6fc936b1b05033e00193911b6a118c06787af0f46215c6c490511b81033e001874710cd02ae00580ab019e000c60e8c6b029e4dac62a810f01da236414390fd1871043e0018c1d18d6372c638818b18fe01bc081d2f318c1033e6358003183a4dac62a804118ee02ac617897318e2058c076817305290076953801d019d03d624c846320a503be12d8e2081333a247538bc301f1000e04c800300fe4042067d0c5254e4bc40d340038132000c2f880cf01de03d408191230f423b74157908f095e4812081c00b007a3acc157825d093a002c3d684550ba63a4207ac0cf0016026407a84b504da3ad207ac00b1d7203be07780cf0be2002c001803d0206448c3d08edb01ea414c23f810f214e3982087ca7f20fa26046f240f5800603d2081c00b1ce603d624c905281df000c25c85f1240a033c005811b1d69033e00188f123da033c005809901de20b46a286a91d2a389c14892c7269d03be07780cf001639e2077c49b0be2026422b8102819f03bc99380ce81df000c07a84872565033e2d5849b0be2002c04c857316ca064c8fa92cf019e067c39887250eb611cc0c280ef0f423b7421381b7244e22dc00f84f909361bbc94d80a9161e08242fe8ad281eb026454084b5093617c400580f50b4206ac6ec825f01dd03d6005809909ce14149ca8de4819f002c04c80f5188a0a1c0c280ef0f42033c1128e04819f126c2f880ce81eb126c2f88099019e126c2f8800b035602643548e0515023ae425c856d1f760e640ce852725e63a5a067c00b23ea20b427393951cf9000e07a80cf08c6000c73e40f5819e113c07a849b0bd6040e139809881eb113c771841700063ad2077c1850265033e22f84630016113c04c80cf01de3b8c0f640ef82f639ca067c45f08c617c40058099007a02b40678e61206e1e6476e8118819f002c2278099019e113c492932f0d524ee2067d1571c7a09740c2918c8133035406980cf01aa127404c80ed030a4bcc00585f10ba63182076c00b188d026604c80ed00063152076c0cf01aa002c9ea872d08c600f405682b904ce31c48918c390f520a4412c82af0fba23cc51a40cf819e03560058084819f034c055c00b18f5026620b8003010a02640698c7122ce47b46304099882e000c771844f22461e9c78680991a2218143d0849d0be2034c0558a7d18ed02ae24e818709e2102c3f8858d0cc2446204cc417000602140698c7a810b00bc6354081813603d2033c25700721e743ed91c280ab018c076400b8006002c25d849908c62ab201bc16902490046231905f27ba15842ac801302a21b347ba90a306362b4c298400b800600040088bbb177a2ee46fb800b0bba00bc07c8c691d0e017c25980371b663ec474f845500aa33ec01a8181010a028202ac14f0a1a06844c6810f0156080c1338066806f00040178c69006e000c0008bbb001603e4743802f0eee31a2005c011000237dc5dd8bbf00063a9425a800b010233ec0178c6900be00d415d8e9f0bd23f3c5a8844f00a902060a7850d1d4a12d498981a1237e02ac2278c6900ab387c01c81b88017000475280111bee36cc0058cfb15020922005c011000237dc06c8ea5000602b40178c6900aa002c74f40678b120f040814055894a015404c802f000217a428281a90ec24a2483d9211131a08342d385a302ce15bc03382a103e5019e1b590aa802302b4008804d813e005601780d48023000c04e800100222efc5dd8cfb1d0e015425284c108b62adc0978d970a1640848118b7f0c5a051a008c0032722000467d8db3019a1e14634400b82fa4cea002c1bd0099000e00580050982053c0018fa30bba149c04080668007005400284c10006002c056806708be17c40e38011019e017c01a8e771ce2135425a82bb08fe378c85c80e1036e31140c59098819f019c2f8800508be071c069801518a5019e00a8003013e02b47b581dc802b002c0a78005098200547d185dd0a4e019c040c45f010211149ab90c50abe11fc2bb850f0c5a4dfc4e586b8804f46b402b8bab0a4e17740a79357218a4a9c2af91590a1e3d5c11186f7054a05ba00ac003000a002c03380d308be17c40e380ef019e009c00a8123830203ce22b8438802b115c00a4027815a117c2f881c700223ac46fe90930f621e7401340cf88be17c40e384c1088a053c0c6893b01c2033c091831b0766382c8a084e7167503be056800b00ce001422f85f1038e0044069800301de31d46378c2d113a07da077c0ad08be17c40e38011156e130422280d3029e063449d80cf02460c6c0708c7d1fbe098c37b853c81c317c40a7893b0982117c0c680cf088a048c18d83b3156e034c111840305ea043c133914d06ad033e95682d281674c9c13040698522387a033c0010006027c017935a804b0a1c1578fd6803700047344015843230b2002c00300ce199c00084bb0166001400a8b81158211540ba4015800a02cc03380010006002c00a8c4b006a17c40e3844f04ba49343cd87a30036) (q (ReplayFast.packedGroup 6 0x1a4c04f8ecb05520644045800306ba091430388c9144e05dc002420980f212ec12a4201a3da01e2058c0790be202c4094846304020562058c0b10412308c0c44209824201e4037814a840301e425d9205024107fe24e8499037107de4b58ba8818349bc06041f5803639aa001c003115507ce001863e83db000c1aa41e180062c420eec0031901075e0018d3283ab000c60541d3800630320e1c0031ad507060018d2c837f000c0e041bd8006356a0dcc0031a9d06be0018c8e835b000c68e41ab8006346a0d4c0031ab9069e0018d268343000c641419d800634c20cdc00317f5064e0018d288323000c643418f8006350a0c4c003191505ee0018d1682f3000c58441758006300a0b9c0031aad05be0018c0682d3000c5ff416780062aca0b2c0031569058e0018bfc82b3000c64a414d80062f7a0a5c003192d051e0018ad88267000c697412f800635ba094c003191104960018d148247000c68f41218006324a08cc0031921043e0018d768217000c6b641098006359a081c0031a7d03e60018d3c81e7000c6a940f180063542076c003180103760018d5881b7000c60440d98006352206ac0031abd033e0018d72819b000c5fc40b180063212057c0031a7502b60018d368157000c6ba40998006303a04ac0031a9902160018d6080f3000c646406b80062b5a02fc0031ac901660018b1280a31a8c435830101cd012603287e30f361e8c89b8cfc805731ac0008c688017176c0e8814f245d001656487250ce601ac587907a8007000c068802a8007000c028802b00b20254555872d1eb6034c00580490402000c2d88bf5197a342c6738039096a001202cc049040202b401580d30016000c2d8826719b60a3c15782b9053e288a015c0af009202ac005802b1d4206a4255820100b207c439e83e1053a036c2f485a50ae2059458d405980160804056808500f20a3c02f803904ae07d46da82e904161f5c76e87df0779012602c8049013202ae0058eaa813f17a44134099815e4d14005802b1d41016602c804880f72a7c572405981a2016403d8095801600ac0018d0480f7002c001824327aa000c0058ce708ae00ec24e805f0016000c12e80870f323b741578f130f5a33cc685801d88be0072024c0490016388203cc1d70e0d0126068800300163332015c04901a200aa02cc00b0006343a024c003009201460058d0e8093002c015849d0006012467380591a1606cc5fa93d5199a4dac65584b500be17c42e98cf3081a207a024c00300b2342c0d9814d17e900ae005800319fa01e46fc807b1c4200ac75384b51d5601441f0829d033601246da898d18d639ac02f840b103d0146005802b1d4e12d403d8e2100f237e40018cfd03e2063c0668c6b0072095c147809500a203740a7810b03ea219c17280b0812b002c03d8e21000633f40f880791bf2063c0668c6b00be00ac75384b5015a36d40c482b9055e222440f407b8016000c67e80791bf21eac755407980163aac005807900b23a9c005800319fa0f841f181f080f3002c6da80d902fa00ac753800319fa033499d8c6a8057002c001802b19f901660158059015d00ae0d980590056002c635858f1b6a06841cb8eab16ea388202cc0d10056016401d805f0016000c687845704ba4e541cb83b5249a13c466686050f3232ac1c2883b19b632f4142822a80b3034c001800b17e900ae01580f50056035400585ab000633f45e18bc71d56026402c8e210ff2185c87a823280b3000c8378cfc8057002c0018e6b01a2339a013c1a305f621d4370865d2585009628687e88007002c01381b318f6009c0d98059004a12e4001937b18fd000e0d9802700b200940018c1d005631c441d889d08be040a013c02700be01640d98025000601e403d8b2f1b4203e49ea8dab1b12115486b407b80b206cc01285d909724dac015883b1ce6379412e8181231a113c90240799b824dac73e40278156000c04a81b3004a016422f92a70026007c86285270bb2053c9ab855f0a1e009c0378f4d1eea042c41a83da804f06cc012805908be4a9c03d90c50bb2149c0a7855f222212e42228417013e1aac7e48027207a38a2013c527029e157c9ab92a700f201ec0138d9103a604248008f4c815700d400180ab214e36aa055c0ab228e06cc0128e911076115c12e8f851bdd02ae02c81b30056009202cc1b320210096055800b00b2033c0128eb2819f02ac00580cf004a3a9a067c0ab0016033c2848dcb01da380c01a82af228603c45be8e27205a310a076c0ab004b12d401240598156002c02c80cf800602563a3802480b30164055800b04de00d404a8ea7178a39ac4b98df908ae40f494a8e210316225c0f84095801603b404a8e050156002c02c80cf012a39f4079810f10ae38a2087c5f10f423b7421381b7217211fc71491210ba63a5a079c0ab0016016406780951cfa44a406e818d0be2015c02f87a10f4a3b743ce8813084e40540db844f213a121c9564095812a03be24e9398812b02ac02f80cf096a03b402c800b000603bc7308def012a03cc8a78e1881e717c40a7893b031a224471e818b213206dc84e837105e103be05580cf096a03b402c800b01de459c0568de5112e267c71882931fad03be8b381911c21033e02c80ab0016017c73c80cf01da002c70180dd01de062c0908c4281df02ac005805901e6) (ReplayFast.packedGroup 6 0x945d9400f801a006c06181f5026a47742948527017242840e885e3210a031c263804308fe3b0c007874d00a2007c15b405183a2178c84281f5026a02e40218ec30e9a4b0c850847f03a242e42f18ec30e9a131c007801b20520324554886b053219ec981902700e1010e006801b018607d409a91dd0a52149c05c90a103a2178c84280c7098e026c01c80510af211f400791690dea1cac02180e300e31e0c0f3921880a3007c15b83f30c7601b435c86f50e5601c200fd2c30136091412781fb00da1ae437a872b00a2010c36f803103e20dcc1168301050a06d4060400d83a2178c842801b018e131c91191d70b86171423f85770aea1d4c006805b24aa007c06190a1019601cc02b80c5056e40a4127844d24de11ac2ac81e303d616d2039c1d10bc6131c06390850b8611fc2e28753001a488c02d85750aee495400f80cb2142026c039832b0632093c26b844d01ce053c3234073803607442f184c7210a17143a9800d00b6007c15b90a0803f007c009807500e60204066c1491fa5016e00d80cb1785009635a83210036026c06185111dee2bac02d8057174a2e1c0358b20801b178c0e884c70b8615d48eb809b001a0094352851100b6015c28b4025803607442f191d7001a032c06390a10186131c2e185750aee158c23f8fcb2446421401280cd26b639a485590f310b61b8c77640cd85324b0c3404025855233f427381f1005600d41b9802516fa37ca012c03503e20a4c05387a71e1a164438c80fb1d5500362f181d1098e170c2e2875300e601d403b85751f96421400d80c7019600345e18405065e052437b855f277611ac31d8723084a3bb2006c1d10bc617143a984c72446006c84291d70b8615dc0618f67019601cc03a81f117863f7c0a4802516860a9478e800d036900960e885e323ae131c2e185c50ea6030c039807500ee15d42bb9223210a031c7ef832f02922d0c37b81b50abe009423540c98af23ce2062c58b0a3d006e0658001026a006c06180cb000203141438cfa818b030c0658001018e00ac42d8cfb223e3a1a059c0cb0b26074a058c5f108c6481204fcc4d019603b2045c02d0299009e2f88026800b1144002402780b2009c045809f097602c48ab81d4816311448b880b102c6001612e911f03ca0012058c667042611447718433008202c41408299223e49c492980db02ce03340b487a90f4213bc274814f008e062c8e0878f10023b6c42a819b0c0a04ac1ae8b7d0cfa06ec072871907f60e92058c667249e105c0e581c9013a181410b81f316dd027e8ab81d2811701040459142813b07340fc81c8811711443d2879d1026413c56d923103aa05bc30284e7259a0262013c45122e2455c0ea8163004e05bc8f88098804f059425c804100b23b8c066814f10763e8c013819b02d22df4154808b0fa2026202cc05909761ad419080cb03c2199c0d893990275024e068800280b317c402c80c9018a12f419083150d564edc1348bad15a22bdc82780930f36118c3d184ff1735024e35a86a509aa48144da84990c3501f625e84b7097606a425e84bb00fa022a046c0d302e9022e06981d280fb00b48ab800280f30a1c88f8e8880cf269c41e844f0c0a019a035c4531dc5012e06981d48073131c32e4033818600b6068802380020422004c0390c16115c12d90eb238a0ed440b880f0012001c3ee8edb0209001603283b4800704840ac866700f212ec24e80b10126000c0e48299032200cc0d080df06ba001423e813d0ca62322002c0b102b2000c0e48299000a00cc03c849d0126199c33e802d004605643338079093a19f438484930162072414c8191000a06840a3806b0976037c3a086b901d6137c08c85f500f20d7400281af0306034c0a6825d147e26f451e81d90b5e285a016c66709761274036862f048246f442493510bbe1d3c01640338162056400181c90532199c03c849d0cfa051c03584bb013e04a400281af013a11f427b802316fe1d0489c81fd00da18bc9be85ef031213c40ee805700fa0552011c1590cce01e424e867d0e56052a001c1590cce01e425d849d016201ac0a3860f0c2a008c05886150c1e18140a3806b00f212740ac84bb012600140d7809f0252199c0d0800303960a64118822f043e064406f835d0f920774019847d01d6052c025937f0bea034c227877f0f0605343a5825d076a4b0c83385a900ba14fc0ca404b8976050c3a581eb20ce16a40884033920a23240a1865b1ed224aa001c0b100f212740ac84bb0126199c01986770006047c23e8235040a02340a14003800a06bc04f8129034215a4302871902fa077433b80b10066051c035807902b212ec04986670e1204c4961823b09be022c17d83b10322000c025408b816201e40ac84bb0126199c11a802103f6022c7a1845f2121024e0ac80790976199c30481ed016212740029399048e127405984bb1f1a0b5c35981c9053209049bf937d0bde024c2ab8f151f922f049b3417d82fa0cd20f6c4e70296062604f812900f2056425d937d00de053436781888167199c0e582270cf9027e03c93d5016100160ac8581016201e410081890412053422a80651a8a04a401d90370f32206c0028627277e10ec258851903d9001605880791a8a04a41008209097606240a681210cce00ec81b879904ba051c05981a10bca126c035806d0d1e)))) (q (q (ReplayFast.packedGroup 6 0x6c25d937d209e003200cc01b030e024a002c01b0056004400e85650032000c00a8021000a0944011400582f600140d6401d8032000c00a80110356014c06e40158036117c0088021097603442f880d30006071c006801b08be005422b8ee30359004600d801d01de00440e1401d8026004404a81730366070c00d802d093a009c00140138042006c25d84170be2118c00a401180160074010801b093601642f28d4500521414231927b20be071c0088f2102a2004c0f1815b20263cec01b906c8043006c00fc0d3001d007600e801b003e0074092801b0bd6006400181b9004200f400680390cce071c01f934f0f4a1e7422f903701b100fe140829317aa03e201cc01d01e100863548185033e03e200fc07f0041007600e801f004900ae069800c803f007c00d849b0096006c88f939903790096049801a803f006c1438092803b06cc00e802d0006006c24d8026803b00b40018287036600748f6801a803b00340bc802d0006076c30280bb01a9006e084800100bd00560ff84d4801f003c00180d10211003e0678109093a043c067800f01e201f4058400f819e01bc01381a8801b00ac00680cb03a9003601580cb011612740599399013e009c0ba400b8016003c00d801d002a003406c806f01e50036005801d005a000c007801b002a008401a800d209e03c43cd81c50f464d0c0d34015801600740168003001e178401281c7089e45c432081c5002a007c24e84b9001a009c9cc817b032605d405687c704ba013c3d087a502063b6c3ce86231fd90096005801d005a000c00a8025001e1274013808d00de0262012c015003e002c00e802d00060104007849d001a048c41d819d0f8e1e943ce825d08ae009c04381a900ba31e200fc00d00160074016811b00050076005801d003e000c41d801b001e003453f81b9035a012c011c06b03790076005801d0265008606980ec803b002c007801b0372007422b804a803b002c00d800d001e0074068800303020084273804b029e455c12681bc804306e40688b5700050076007800b0126003c005800d003606e40d6939d0095006e07a800e802b034c007c00b002a002c00d400d801600840058023004a012c011800d001e009424d82870016447c0de816d00390096005805f0047002c011800d001e15b495a873123ba178c25c81e703b23cbc3c1400d801600e400182870016003c0428039000600fc0128095001a097482d806f02e500fe00581c28073034404240258016070c005808501a605bc01a800f1ca211640b9810b209e17dc0e2879b031e07043d19340801f002c097800b001e0086001801f8016006200dc02d00bd006601680d100bd003e00580ab001e12e42eb856d1fea00647ad8473001e002c7ad801b02d6034c14681d7013222341ae817f03ce4d3c48d87a10592181a00cc5510031006e24d84b9011e038c1f692e28033024402c849b097215b423e807b0a39003e005804c801b034c0b7400b8196002c00d8eae8017016c06380cb001e002c29385ab03a2178c29c85350a6e00341018267004249bc2859085098e02e400d809b003e3aac01c85b7024e1ae421680130032428437186028043293450c89a3148e0d0408b85cf107220dc42787c30faa4c6c8c28139037e28dc52780e907ae3db4520400f8016149c065800d0bc6031c0e885ab001e0084101826708d649bc5268a19148e29142e78839106e213c3ea9277061a0c3c0df40218196006c00f80cb001a031c0058527017207442f190850036131c04d8eab006616dc0158429089e38840248e88801f002c29380b9019600340e885e3210a006c06385ab0a7e15041018267001e49bc263809b003e10a42db8eaa803f128c755400f9432268c5238a45022e173c41c88370f861f5479e81bf146e0c347a9925e8017006c0e885e30b8a1d4c005904900ee131c226869b0c620ada005c00f03a2178c2e28753098e170c2bb801b01963f2c84280c70016428405f802100ea033437b855f0c7611ac212860321e5002e0e885e3210a131c00780c30b8a1d4c2e185770036032c0638fcb001a0094005801f1d56057414f8984804b07442f19085098e003c2e287530b8615d42bb847f0036032c8eb80c71f96026c371801f0dea057435c80250ab2145c75585b70cf900962a4846b004a468c7554025914610c200fc6e30ab6157c235842521e604dc301400f8036032c0e885e323ae17143a984c70b8615dc911800d210a031c2d5814f02b602fc1bb90290186078c0f580c5040626fc4e389bd138a26b42e783d5023a20dc3ea81be801b032c021803f001e00340128539003e13640e885e3210a006c263809b0a5214dc02885171786015c038871f0d7201b40398b4301fa081c31d40738802101c31e80be80e3006c012800d001e136401f8537178614a40e885e3210a131c3bc878302261d3420386b9017e18f403640518bc615b4253873102e21e0a01fc00f001a009429c80c300860244287803f018e007c93784e7003633f45ab8e6a807f031401f82888087007c58e40258a4e003200fc00f001a006c285852709b207442f19085098e2f0c0cb874d0ea6055c85586b909023bb4371863b063202fa007c01b001e1fe4755400f8186031c0078077003607d40158cfd0076450c3d2879d20863a22007c0c703ea04d48ee802b001e) (ReplayFast.packedGroup 5 0x6400d8766803b000401580110be6053c00e8021805e003412e803501461ea43f381ef07ee0b4415480291d11007600e802103be00042f9800b1d124534052402b8be6053c005800100220a04149829103e2334c202922f0e6638540af801d004245343be400380060044743802f0dc9000e00390810a1207d40158011000606942f4814f266641ac3b98ed7104a0b747a686d7089e41942ad844119fe01b48b88e22802300b40088031006f002c00b403180024b84735402d805601140a7802d082e00ac019800b08660004831802f001a114c01d801100ae01942f98cd303e200c4856837308d6156428c8285086e20743d180a719f900c6017800d00ca139c0179247001900b600881a5005a07d4015882b006100b601684a080630114015402d85c60b7493a4011802207d4017800d005600040198e21224233f2008c011000e03dc67e4011805e0034003843300220194000917b1c42113c86b401180d20042001c1f70005001600290ee805704d40014029a092000a013c005058100968808002804700140184021816e000a00fc1cf0005007605e80028037130c001401980ee000a00ac2d91d3a15ac6f9401388ae0032008ccfb1d0e4b2470f400f8196000a003c0c30005001604d80038036007c001800f0155000e00d849d2732006c2f8800b002200b4001800f000a006c9b581c7089e11a4003814f01690046008800500364dac0698012802303bc00d400f800a006c9b5800f037201bc00884bb26fa004e00680d9005a000c88f800b05020a4c04e80f88023001400d936b01e2003e00d801f0036034c0078013188a006c00885ef000a003401d845704ba00940c58015050e45c43e08b6f16ae120c268911f015e053c3d2860509ce06f43ce8561156e021c7e4805d1456020c07f4013803612ec2f7806f26fa001e002814f001a006c25d81c7089e00b4001849d0022016412e802722e2040c056818b008e1f040c987a10f4a0d7476d879d21e2001c7f6400f803600ac00d8005001e000c016849f27da229c057400f803601fc00784bb007617bc0028457002645c405780150902455c0de800b029e48bc0708141027d005600d85d30029004e00d849d0cce1ccc9f089ee8023004c0088005003603440019333034a034c284849b26d63d3476b81b923da005601381bc80270044002801b034a37142b7814f001614242f2855b0ac2117c0548531206604b402b8dd28023006c015801b01a2001400d936b012a01fc00181c3093a004401381728023070c00d806f025d001600580130042004400a8005024a036400c81b9005a000c01e80a10f4a1e74079802d0006)) (q (ReplayFast.packedGroup 4 0x2ec5e64011801e1cc4022400d83660032004c01f111d000e001876a800f006c8a640059b6a000e01b8003000e0044017800d000a128c8bb92e1272233ac7418e151bd200d4148806703021e940504005800e025c00080111d1200bc00681f5042600ec00180010036006400a8177031a068c01281f105520a4c05087a90f4a1f9c3ce88131d42001410182d107f20fec00980870112018c03086f30f7e1fbc5a4800916b900160018001002a068c0f8801b003200941548ea1031a05dc0fa80e9000a035c0104005803a00040a7805721b2006c00c8015004a07a4011909f000a009c96c862502020adc226853f008a1c7c5a64021805e003401d80a10f4a1e743d487e70526084c0008bc51bf2097422b905d14ca0c4c02a82d0802b00bc0fa80130006000400e80450be600bc0fa80150406099c0108293052207c470d87330b110086017800d0076028c3d487a50fba1e7408a8e20802b000c000814f003a01142f9802f001a001c0fa803b0016004402b8cd3021a42b40f880d7002a0dcc14980a10f423b6c6fc8161036e008200ec02f0002001c00884e7005600747368cff1d1609ac014917124a618947118281033247aa015c4e7000e00440bb810701fa00ac6758e5924de2d5a015c01900521894011401d800e000400e8cfc8053) (q (ReplayFast.packedGroup 3 0x1e00b80010946004c8288fbf04ba00248ab8e21000e4784302923a8027005c000803308b633f400b800100f1004600480168007000c74f800300023a82004c033012d0016006800522461e94409814503e9001e7108e8922ea006422d8007107d000e001800f006d000e00780450002000c39e84a70022002c0a98e4d15e217b42a685710efe00243b14011880a000e2f4800f000200cc67e801303e20a4c0008011094e404c282827102ee167c23a85710ade1814309860d000600349a78bc70f52468c3ee8a7b16b5004e0f882930022004c30281f503b60032009c001094e19f423a866b0cd213e42838bc30d72) (ReplayFast.packedGroup 0 0x1e002c0068017000e000400180050021)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33810 : (runProg 6 (evenMask 217) (s33810,get4 s33810 0) p33810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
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
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h24 h38 h52 h56 h72 h80 h85 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u55 := (R u56 (R u52 (R u24 Z2866 24) 52) 56)
  have u54 := (R u56 (R u52 (R u24 Z2872 24) 52) 56)
  have u64 := (R u56 (R u52 (R u24 Z2877 24) 52) 56)
  have u40 := (R u56 (R u52 (R u24 Z2878 24) 52) 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s33810 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3603,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,Z5151,Z883,Z883⟩,⟨(R u80 Z1642 80),Z6738,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u121 Z2532 121),(R Z7387 u64 64),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z149,Z4112,Z149,Z149⟩,⟨Z1095,Z5493,Z1095,Z1095⟩,⟨(R u101 Z1892 101),Z6884,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2802 u120 120),(R (R Z7768 u55 55) u64 64),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z497,Z4398,Z497,Z497⟩,⟨Z1353,Z6108,Z1353,Z1353⟩,⟨Z2150,Z7022,Z2150,Z2150⟩,(R u57 Z3118 57)⟩,⟨⟨Z680,Z4670,Z680,Z680⟩,⟨Z1504,Z6534,Z1504,Z1504⟩,⟨Z2329,Z7182,Z2329,Z2329⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3651,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z918,Z5248,Z918,Z918⟩,⟨Z1736,Z6765,Z1736,Z1736⟩,⟨(R Z2591 u116 116),(R (R Z7544 u40 40) u55 55),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4180,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1143 u85 85) u88 88),Z5774,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u101 Z1936 101),Z6908,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u121 Z2932 121),(R (R Z7806 u40 40) u55 55),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4480,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1384 91),(R Z6202 u40 40),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2197 108),(R Z7052 u64 64),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3187⟩,⟨⟨(R u80 Z708 80),Z4919,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1520,(R Z6568 u64 64),Z1520,Z1520⟩,⟨Z2377,(R Z7255 u55 55),Z2377,Z2377⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u27 Z941 27),Z5363,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1799,Z6833,Z1799,Z1799⟩,⟨(R u52 Z2649 52),(R Z7706 u40 40),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u72 Z380 72),Z4256,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u24 Z1203 24),Z5990,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u101 Z1996 101),Z6948,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u80 Z592 80),Z4544,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u27 Z1404 27),Z6256,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2259 108),(R Z7120 u40 40),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3207⟩,⟨⟨(R Z749 u16 16),Z5078,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1544,(R (R Z6621 u40 40) u55 55),Z1544,Z1544⟩,⟨Z2429,(R (R Z7290 u54 54) u55 55),Z2429,Z2429⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3876,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1029,Z5421,Z1029,Z1029⟩,⟨(R u108 Z1853 108),(R Z6854 u55 55),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2700,(R Z7739 u55 55),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z443 65),Z4312,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6058,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2106 121),(R Z6993 u40 40),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z640 u5 5),Z4604,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1457,Z6377,Z1457,Z1457⟩,⟨(R u108 Z2275 108),(R Z7146 u40 40),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3262⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5104,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u27 Z1571 27),Z6714,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u80 Z2470 80),Z7356,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3616,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z901,Z5163,Z901,Z901⟩,⟨(R Z1654 u88 88),Z6743,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u52 Z2555 52),(R Z7514 u40 40),(R u52 Z2555 52),(R u52 Z2555 52)⟩⟩,⟨⟨(R Z166 u8 8),Z4135,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u21 Z1100 21),Z5599,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1896 101),Z6891,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2849,(R (R Z7774 u40 40) u55 55),Z2849,Z2849⟩⟩,⟨⟨Z504,Z4428,Z504,Z504⟩,⟨Z1357,Z6134,Z1357,Z1357⟩,⟨(R u108 Z2156 108),(R Z7028 u54 54),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z690,Z4682,Z690,Z690⟩,⟨Z1508,(R Z6539 u40 40),Z1508,Z1508⟩,⟨Z2348,(R Z7213 u55 55),Z2348,Z2348⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z924,Z5316,Z924,Z924⟩,⟨Z1759,(R Z6771 u40 40),Z1759,Z1759⟩,⟨(R u52 Z2597 52),(R (R Z7564 u54 54) u55 55),(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨(R u72 Z287 72),Z4198,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1148,Z5882,Z1148,Z1148⟩,⟨(R u101 Z1940 101),(R Z6914 u54 54),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2936 121),(R (R Z7811 u40 40) u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4496,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1389 91),Z6210,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2203 108),Z7059,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3194⟩,⟨⟨(R u80 Z712 80),Z4988,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1527,(R Z6572 u40 40),Z1527,Z1527⟩,⟨Z2381,Z7260,Z2381,Z2381⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z973 91),Z5376,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1814,(R Z6838 u64 64),Z1814,Z1814⟩,⟨(R u56 (R u52 Z2653 52) 56),(R (R Z7711 u40 40) u64 64),(R u56 (R u52 Z2653 52) 56),(R u56 (R u52 Z2653 52) 56)⟩⟩,⟨⟨(R u72 Z386 72),Z4266,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z6005,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u101 Z2000 101),Z6953,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4560,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u91 Z1424 91),(R Z6263 u40 40),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2263 108),Z7128,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R (R Z3236 u55 55) u64 64)⟩,⟨⟨(R u80 Z754 80),Z5082,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1548,(R (R Z6626 u40 40) u64 64),Z1548,Z1548⟩,⟨Z2433,(R Z7312 u40 40),Z2433,Z2433⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3882,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1040 u88 88) u116 116),Z5441,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u108 Z1862 108),(R (R Z6860 u40 40) u54 54),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u101 Z2732 101),(R (R Z7745 u40 40) u54 54),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z459,Z4324,Z459,Z459⟩,⟨Z1324,(R Z6069 u40 40),Z1324,Z1324⟩,⟨Z2122,(R Z7000 u64 64),Z2122,Z2122⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z650,Z4624,Z650,Z650⟩,⟨Z1477,Z6494,Z1477,Z1477⟩,⟨(R u37 Z2285 37),(R (R Z7151 u40 40) u64 64),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3294⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5121,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u91 Z1586 91),Z6721,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z7362 u40 40),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3633,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z907,Z5180,Z907,Z907⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6748,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2577,(R Z7529 u55 55),Z2577,Z2577⟩⟩,⟨⟨(R u72 Z184 72),Z4148,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u24 Z1107 24),Z5615,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u101 Z1901 101),Z6896,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2854 u120 120),(R Z7785 u55 55),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z509,Z4448,Z509,Z509⟩,⟨(R u27 Z1372 27),(R Z6158 u54 54),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2160,(R (R Z7035 u54 54) u64 64),Z2160,Z2160⟩,(R u121 Z3144 121)⟩,⟨⟨(R u80 Z700 80),Z4690,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1512,Z6548,Z1512,Z1512⟩,⟨(R Z2354 u38 38),Z7242,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3746,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z928,Z5327,Z928,Z928⟩,⟨Z1763,(R Z6778 u64 64),Z1763,Z1763⟩,⟨Z2636,(R Z7695 u55 55),Z2636,Z2636⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4224,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1193,Z5957,Z1193,Z1193⟩,⟨(R u37 Z1969 37),Z6922,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2941 121),(R Z7834 u54 54),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z560,Z4512,Z560,Z560⟩,⟨(R u27 Z1395 27),(R Z6228 u55 55),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2222,(R Z7066 u55 55),Z2222,Z2222⟩,Z3198⟩,⟨⟨Z716,Z5065,Z716,Z716⟩,⟨Z1533,(R Z6605 u40 40),Z1533,Z1533⟩,⟨Z2392,(R Z7267 u40 40),Z2392,Z2392⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z982 91),Z5383,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u52 Z1821 52),Z6843,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u56 (R u52 Z2659 52) 56),(R Z7726 u64 64),(R u56 (R u52 Z2659 52) 56),(R u56 (R u52 Z2659 52) 56)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4276,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z6022 u55 55),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u72 Z2050 72),Z6983,(R u72 Z2050 72),(R u72 Z2050 72)⟩,(R u121 Z2976 121)⟩,⟨⟨Z605,Z4572,Z605,Z605⟩,⟨(R u91 Z1428 91),(R Z6284 u54 54),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2267 108),(R Z7135 u55 55),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3246⟩,⟨⟨(R u80 Z759 80),Z5089,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1552,(R Z6678 u54 54),Z1552,Z1552⟩,⟨(R u108 Z2462 108),Z7344,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4052,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1047 21),Z5454,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u37 Z1880 37),(R Z6872 u55 55),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2784,(R Z7756 u54 54),Z2784,Z2784⟩⟩,⟨⟨Z475,Z4346,Z475,Z475⟩,⟨Z1332,Z6078,Z1332,Z1332⟩,⟨Z2135,(R Z7006 u54 54),Z2135,Z2135⟩,Z3052⟩,⟨⟨Z668,Z4640,Z668,Z668⟩,⟨(R Z1495 u85 85),(R Z6502 u40 40),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2310 101),(R Z7166 u64 64),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3302⟩,⟨⟨Z830,Z5128,Z830,Z830⟩,⟨(R u91 Z1596 91),Z6726,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z7369 u64 64),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z911,Z5198,Z911,Z911⟩,⟨Z1726,(R Z6756 u40 40),Z1726,Z1726⟩,⟨Z2587,(R Z7537 u55 55),Z2587,Z2587⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4164,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1139,Z5708,Z1139,Z1139⟩,⟨(R u101 Z1932 101),Z6901,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2858,(R (R Z7795 u54 54) u64 64),Z2858,Z2858⟩⟩,⟨⟨(R u27 Z522 27),Z4468,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1380 91),Z6172,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2170,(R Z7045 u40 40),Z2170,Z2170⟩,Z3158⟩,⟨⟨Z704,Z4724,Z704,Z704⟩,⟨Z1516,(R Z6561 u55 55),Z1516,Z1516⟩,⟨Z2365,Z7248,Z2365,Z2365⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z932,Z5347,Z932,Z932⟩,⟨Z1788,(R Z6804 u55 55),Z1788,Z1788⟩,⟨(R Z2644 u116 116),Z7700,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u72 Z332 72),Z4244,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5965,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z1986 101),Z6927,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z2945 121),(R (R Z7846 u54 54) u55 55),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4528,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1400 27),Z6249,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2253 108),(R Z7087 u40 40),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3202⟩,⟨⟨Z735,Z5074,Z735,Z735⟩,⟨Z1538,(R (R Z6617 u40 40) u54 54),Z1538,Z1538⟩,⟨Z2416,(R Z7281 u55 55),Z2416,Z2416⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u52 (R u24 Z1002 24) 52),Z5401,(R u52 (R u24 Z1002 24) 52),(R u52 (R u24 Z1002 24) 52)⟩,⟨Z1845,(R Z6848 u40 40),Z1845,Z1845⟩,⟨(R u56 (R u52 Z2664 52) 56),(R Z7733 u40 40),(R u56 (R u52 Z2664 52) 56),(R u56 (R u52 Z2664 52) 56)⟩⟩,⟨⟨(R u1 Z411 1),Z4290,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6032,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2093 121),(R Z6989 u54 54),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4588,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1447,(R Z6369 u40 40),Z1447,Z1447⟩,⟨(R u108 Z2271 108),Z7140,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3257⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5094,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u27 Z1560 27),(R Z6688 u64 64),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2466 108),(R Z7351 u55 55),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4084,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5470,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6877 u64 64),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2798,(R Z7761 u55 55),Z2798,Z2798⟩⟩,⟨⟨Z488,Z4362,Z488,Z488⟩,⟨Z1348,(R Z6098 u64 64),Z1348,Z1348⟩,⟨(R u108 Z2144 108),(R Z7011 u40 40),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R Z3100 u116 116)⟩,⟨⟨Z676,Z4652,Z676,Z676⟩,⟨Z1500,Z6512,Z1500,Z1500⟩,⟨(R u101 Z2317 101),Z7177,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3311 u120 120)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5139,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u24 Z1608 24),Z6731,(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨(R u121 Z2516 121),(R (R Z7375 u40 40) u55 55),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z894,Z5152,Z894,Z894⟩,⟨(R u80 Z1644 80),Z6739,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2537,(R Z7390 u55 55),Z2537,Z2537⟩⟩,⟨⟨(R Z162 u8 8),Z4124,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u24 (R u21 Z1096 21) 24),Z5587,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R u101 Z1893 101),Z6885,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2803 u120 120),(R Z7770 u40 40),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z499,Z4412,Z499,Z499⟩,⟨Z1354,Z6113,Z1354,Z1354⟩,⟨Z2152,(R Z7024 u54 54),Z2152,Z2152⟩,(R u57 Z3123 57)⟩,⟨⟨Z681,Z4672,Z681,Z681⟩,⟨Z1505,Z6536,Z1505,Z1505⟩,⟨Z2341,(R Z7186 u55 55),Z2341,Z2341⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3661,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z920,Z5313,Z920,Z920⟩,⟨(R Z1737 u38 38),Z6768,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2592,(R (R Z7545 u40 40) u64 64),Z2592,Z2592⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4184,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1144 u85 85) u88 88),Z5776,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u101 Z1937 101),(R Z6909 u40 40),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2933 121),(R (R Z7807 u40 40) u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4488,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1385 91),(R Z6203 u40 40),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2198 108),Z7054,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3188⟩,⟨⟨(R u80 Z709 80),Z4942,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1521,(R Z6569 u40 40),Z1521,Z1521⟩,⟨Z2378,(R Z7256 u64 64),Z2378,Z2378⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3833,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z964 91),Z5368,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1808,Z6834,Z1808,Z1808⟩,⟨(R u52 Z2650 52),(R Z7707 u40 40),(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4259,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5992,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u101 Z1997 101),Z6949,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2951 57)⟩,⟨⟨Z593,Z4548,Z593,Z593⟩,⟨(R u91 Z1421 91),Z6260,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2260 108),Z7122,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3209⟩,⟨⟨(R u80 Z751 80),Z5079,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1545,(R (R Z6622 u40 40) u55 55),Z1545,Z1545⟩,⟨Z2430,Z7309,Z2430,Z2430⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1036 u88 88),Z5431,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u108 Z1855 108),(R Z6855 u64 64),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7740 u64 64),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u65 Z447 65),Z4314,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6060,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2109 121),Z6996,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z642 u5 5),Z4612,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u21 Z1461 21),(R Z6392 u54 54),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2276,(R Z7147 u40 40),Z2276,Z2276⟩,Z3263⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z5115,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u27 Z1572 27),Z6715,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u80 Z2471 80),(R Z7359 u54 54),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z904,Z5165,Z904,Z904⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6745 u54 54),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2557 52),(R Z7519 u54 54),(R u52 Z2557 52),(R u52 Z2557 52)⟩⟩,⟨⟨(R Z167 u8 8),Z4140,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u21 Z1101 21),Z5606,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1897 101),Z6892,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2850,(R (R Z7775 u40 40) u64 64),Z2850,Z2850⟩⟩,⟨⟨Z506,Z4432,Z506,Z506⟩,⟨Z1358,(R Z6137 u40 40),Z1358,Z1358⟩,⟨(R u108 Z2157 108),(R Z7029 u55 55),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z691,Z4684,Z691,Z691⟩,⟨Z1509,(R Z6540 u40 40),Z1509,Z1509⟩,⟨(R Z2350 u38 38),Z7238,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z925,Z5317,Z925,Z925⟩,⟨Z1760,Z6773,Z1760,Z1760⟩,⟨(R u52 Z2604 52),(R Z7689 u40 40),(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨Z298,Z4206,Z298,Z298⟩,⟨(R u24 (R u21 Z1149 21) 24),(R Z5922 u40 40),(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u101 Z1941 101),(R Z6915 u55 55),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2938 121),(R (R (R Z7815 u40 40) u54 54) u55 55),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4502,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1390 91),Z6212,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2205 108),(R Z7060 u40 40),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3195⟩,⟨⟨(R u80 Z713 80),Z5003,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1528,(R Z6593 u55 55),Z1528,Z1528⟩,⟨Z2382,(R Z7263 u55 55),Z2382,Z2382⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z977 91),Z5377,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1815,Z6839,Z1815,Z1815⟩,⟨(R u56 (R u52 Z2654 52) 56),(R Z7720 u54 54),(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4268,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z6006,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2009,(R Z6956 u54 54),Z2009,Z2009⟩,(R u121 Z2973 121)⟩,⟨⟨(R u80 Z602 80),Z4564,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1425 91),(R Z6264 u40 40),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2264 108),(R Z7129 u40 40),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3239⟩,⟨⟨(R u80 Z755 80),Z5083,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1549,(R (R Z6627 u40 40) u64 64),Z1549,Z1549⟩,⟨Z2435,(R Z7317 u54 54),Z2435,Z2435⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1041 u88 88) u116 116),Z5443,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R Z1867 u116 116),(R (R Z6861 u40 40) u55 55),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u101 Z2734 101),(R (R Z7746 u40 40) u55 55),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z462,Z4326,Z462,Z462⟩,⟨Z1329,(R Z6070 u40 40),Z1329,Z1329⟩,⟨Z2124,(R Z7001 u40 40),Z2124,Z2124⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z651,Z4626,Z651,Z651⟩,⟨Z1483,Z6496,Z1483,Z1483⟩,⟨(R u37 Z2291 37),(R Z7160 u54 54),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3296⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z5124,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u91 Z1590 91),Z6722,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u80 Z2476 80),Z7364,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z908,Z5184,Z908,Z908⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6753,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2584,(R Z7530 u64 64),Z2584,Z2584⟩⟩,⟨⟨(R u72 Z185 72),Z4150,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u24 Z1109 24),Z5661,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u101 Z1902 101),(R Z6898 u54 54),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2855 u120 120),(R Z7786 u64 64),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z510,Z4452,Z510,Z510⟩,⟨(R u27 Z1377 27),(R Z6162 u55 55),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2161,(R (R Z7036 u55 55) u64 64),Z2161,Z2161⟩,(R u121 Z3149 121)⟩,⟨⟨(R u80 Z701 80),Z4700,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1513,Z6552,Z1513,Z1513⟩,⟨Z2358,(R Z7245 u54 54),Z2358,Z2358⟩,Z3337⟩⟩,⟨⟨⟨Z35,Z3749,Z35,Z35⟩,⟨Z929,Z5328,Z929,Z929⟩,⟨Z1765,Z6796,Z1765,Z1765⟩,⟨Z2639,(R Z7696 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4226,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1194,Z5959,Z1194,Z1194⟩,⟨(R u37 Z1971 37),Z6923,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2942 121),(R Z7835 u55 55),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z565,Z4516,Z565,Z565⟩,⟨(R u27 Z1397 27),(R Z6230 u64 64),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2250 108),(R Z7067 u64 64),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3199⟩,⟨⟨Z717,Z5066,Z717,Z717⟩,⟨Z1534,(R Z6606 u40 40),Z1534,Z1534⟩,⟨Z2401,(R (R Z7269 u40 40) u54 54),Z2401,Z2401⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z985,Z5385,Z985,Z985⟩,⟨Z1822,(R Z6845 u54 54),Z1822,Z1822⟩,⟨(R u56 (R u52 Z2660 52) 56),(R (R Z7730 u54 54) u55 55),(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4280,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1254,(R Z6026 u64 64),Z1254,Z1254⟩,⟨(R u72 Z2055 72),(R Z6984 u40 40),(R u72 Z2055 72),(R u72 Z2055 72)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u108 Z606 108),Z4578,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1429 91),(R Z6285 u55 55),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2268 108),(R Z7136 u64 64),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3247⟩,⟨⟨(R u80 Z760 80),Z5090,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1553,(R Z6680 u54 54),Z1553,Z1553⟩,⟨Z2463,(R Z7345 u40 40),Z2463,Z2463⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4060,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1051 21),Z5462,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 Z1882 37),(R Z6873 u64 64),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2788,(R Z7757 u55 55),Z2788,Z2788⟩⟩,⟨⟨Z478,Z4348,Z478,Z478⟩,⟨Z1344,Z6080,Z1344,Z1344⟩,⟨Z2136,(R Z7007 u55 55),Z2136,Z2136⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨Z669,Z4646,Z669,Z669⟩,⟨Z1496,(R Z6503 u40 40),Z1496,Z1496⟩,⟨(R u101 Z2311 101),(R (R Z7170 u54 54) u55 55),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3303⟩,⟨⟨(R u1 Z833 1),Z5132,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1597 91),(R Z6728 u54 54),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 (R u80 Z2480 80) 108),(R Z7371 u40 40),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z913,Z5214,Z913,Z913⟩,⟨(R Z1733 u38 38),(R Z6761 u54 54),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2588 u116 116),(R Z7540 u40 40),(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4166,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1140,Z5756,Z1140,Z1140⟩,⟨(R u101 Z1933 101),Z6903,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u57 Z2917 57),(R (R Z7796 u55 55) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u27 Z529 27),Z4470,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u91 Z1381 91),Z6189,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2181,Z7048,Z2181,Z2181⟩,(R (R Z3180 u54 54) u64 64)⟩,⟨⟨Z705,Z4906,Z705,Z705⟩,⟨Z1517,(R Z6562 u55 55),Z1517,Z1517⟩,⟨Z2369,(R Z7249 u40 40),Z2369,Z2369⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z933,Z5353,Z933,Z933⟩,⟨Z1789,Z6829,Z1789,Z1789⟩,⟨(R Z2645 u116 116),(R Z7702 u54 54),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u72 Z334 72),Z4250,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5966,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z1987 101),(R Z6929 u54 54),(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z2946⟩,⟨⟨(R Z589 u44 44),Z4530,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1401 27),Z6250,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2254 108),(R Z7092 u54 54),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3203⟩,⟨⟨Z737,Z5075,Z737,Z737⟩,⟨Z1539,(R (R Z6618 u40 40) u54 54),Z1539,Z1539⟩,⟨Z2417,(R Z7282 u64 64),Z2417,Z2417⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u52 Z1005 52),Z5403,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u108 Z1846 108),Z6850,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u56 (R u52 Z2665 52) 56),Z7735,(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4292,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6034,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2096 121),(R Z6990 u55 55),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4596,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1450,(R Z6370 u40 40),Z1450,Z1450⟩,⟨(R u108 Z2272 108),(R Z7142 u54 54),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3258⟩,⟨⟨(R u80 Z806 80),Z5095,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u27 Z1565 27),(R (R Z6701 u54 54) u55 55),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u108 Z2467 108),(R Z7352 u64 64),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4088,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5473,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1889 101),(R (R Z6881 u54 54) u55 55),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2799,(R Z7762 u64 64),Z2799,Z2799⟩⟩,⟨⟨Z491,Z4364,Z491,Z491⟩,⟨Z1350,Z6101,Z1350,Z1350⟩,⟨(R u108 Z2145 108),(R (R Z7013 u40 40) u54 54),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3105⟩,⟨⟨Z677,Z4656,Z677,Z677⟩,⟨Z1501,(R Z6525 u55 55),Z1501,Z1501⟩,⟨(R u101 Z2320 101),Z7178,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3312 u120 120)⟩,⟨⟨(R u65 Z859 65),Z5142,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u24 Z1617 24),Z6732,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u121 Z2519 121),(R (R Z7376 u40 40) u64 64),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3614,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z896,Z5154,Z896,Z896⟩,⟨(R u80 Z1648 80),(R Z6740 u40 40),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2541,(R (R Z7395 u54 54) u55 55),Z2541,Z2541⟩⟩,⟨⟨(R Z163 u8 8),Z4127,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u24 (R u21 Z1097 21) 24),Z5588,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R u101 Z1894 101),Z6887,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2804,(R Z7771 u40 40),Z2804,Z2804⟩⟩,⟨⟨Z501,Z4422,Z501,Z501⟩,⟨Z1355,Z6125,Z1355,Z1355⟩,⟨(R u108 Z2154 108),(R Z7025 u55 55),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z688,Z4674,Z688,Z688⟩,⟨Z1506,(R Z6537 u40 40),Z1506,Z1506⟩,⟨Z2342,(R Z7187 u64 64),Z2342,Z2342⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3663,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z921,Z5314,Z921,Z921⟩,⟨Z1752,Z6769,Z1752,Z1752⟩,⟨(R Z2593 u116 116),(R Z7556 u64 64),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4188,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5780,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u101 Z1938 101),Z6911,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2934 121),(R (R Z7809 u40 40) u54 54),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4490,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1387 91),(R Z6204 u40 40),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2200 108),Z7057,(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3192⟩,⟨⟨(R u80 Z710 80),Z4980,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1524,(R Z6570 u40 40),Z1524,Z1524⟩,⟨Z2379,(R Z7257 u40 40),Z2379,Z2379⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z967 91),Z5373,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1812,(R Z6836 u54 54),Z1812,Z1812⟩,⟨(R u52 Z2651 52),(R (R Z7709 u40 40) u54 54),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R u72 Z383 72),Z4260,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u24 Z1206 24),(R Z5998 u40 40),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u101 Z1998 101),Z6950,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u108 Z595 108),Z4552,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1422 91),(R Z6261 u40 40),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2261 108),(R Z7125 u54 54),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R (R Z3233 u55 55) u64 64)⟩,⟨⟨(R u80 Z752 80),Z5080,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1546,(R (R Z6623 u40 40) u55 55),Z1546,Z1546⟩,⟨Z2431,Z7310,Z2431,Z2431⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1037 u88 88) u116 116),Z5432,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨Z1857,(R Z6857 u40 40),Z1857,Z1857⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7742 u40 40),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u65 Z450 65),Z4318,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1307,Z6062,Z1307,Z1307⟩,⟨Z2112,(R Z6998 u54 54),Z2112,Z2112⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z643 u5 5),Z4616,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1470,(R Z6393 u55 55),Z1470,Z1470⟩,⟨(R u37 Z2278 37),(R (R Z7149 u40 40) u54 54),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3291⟩,⟨⟨(R u80 Z815 80),Z5116,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u91 Z1580 91),Z6717,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2472 108),(R Z7360 u55 55),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z905,Z5171,Z905,Z905⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6746 u55 55),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2573,(R Z7521 u64 64),Z2573,Z2573⟩⟩,⟨⟨(R u72 Z173 72),Z4142,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u21 Z1103 21),Z5608,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1898 101),(R Z6893 u40 40),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2852,Z7782,Z2852,Z2852⟩⟩,⟨⟨Z507,Z4436,Z507,Z507⟩,⟨(R u27 Z1363 27),(R Z6138 u40 40),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2158 108),(R Z7030 u64 64),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u80 Z698 80),Z4686,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1510,Z6545,Z1510,Z1510⟩,⟨(R Z2351 u38 38),Z7239,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,Z5318,Z926,Z926⟩,⟨Z1761,(R Z6776 u54 54),Z1761,Z1761⟩,⟨Z2632,Z7691,Z2632,Z2632⟩⟩,⟨⟨Z300,Z4216,Z300,Z300⟩,⟨(R u24 (R u21 Z1150 21) 24),(R Z5946 u55 55),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨Z1957,(R Z6916 u64 64),Z1957,Z1957⟩,⟨(R u121 Z2939 121),(R (R (R Z7816 u40 40) u54 54) u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4506,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1391 91),(R Z6225 u55 55),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2207,Z7062,Z2207,Z2207⟩,Z3196⟩,⟨⟨Z714,Z5057,Z714,Z714⟩,⟨Z1530,(R Z6594 u55 55),Z1530,Z1530⟩,⟨Z2388,(R Z7264 u64 64),Z2388,Z2388⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z979 91),Z5379,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1817,(R Z6840 u40 40),Z1817,Z1817⟩,⟨(R u52 Z2655 52),(R Z7722 u64 64),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4270,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z6018 u54 54),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u72 Z2044 72),(R Z6957 u55 55),(R u72 Z2044 72),(R u72 Z2044 72)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u80 Z603 80),Z4566,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u91 Z1426 91),Z6269,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2265 108),Z7131,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3240⟩,⟨⟨(R u80 Z757 80),Z5085,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1550,(R (R Z6628 u40 40) u64 64),Z1550,Z1550⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z7319 u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1044 21),Z5444,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1878 37),(R (R Z6862 u40 40) u64 64),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u101 Z2738 101),(R (R Z7747 u40 40) u64 64),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z471,Z4328,Z471,Z471⟩,⟨Z1330,(R Z6071 u40 40),Z1330,Z1330⟩,⟨Z2126,Z7003,Z2126,Z2126⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z665,Z4628,Z665,Z665⟩,⟨Z1489,Z6500,Z1489,Z1489⟩,⟨(R u101 Z2304 101),(R Z7161 u55 55),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3297⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5125,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u91 Z1591 91),(R Z6723 u40 40),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u80 Z2477 80),(R Z7367 u54 54),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z909,Z5190,Z909,Z909⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6754,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2585,(R Z7531 u40 40),Z2585,Z2585⟩⟩,⟨⟨(R u72 Z186 72),Z4152,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1112,Z5667,Z1112,Z1112⟩,⟨(R u101 Z1903 101),(R Z6899 u55 55),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2856 u120 120),(R Z7789 u55 55),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z511,Z4460,Z511,Z511⟩,⟨(R u91 Z1378 91),(R Z6165 u64 64),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2163,Z7043,Z2163,Z2163⟩,(R u121 Z3150 121)⟩,⟨⟨Z702,Z4704,Z702,Z702⟩,⟨Z1514,(R Z6558 u54 54),Z1514,Z1514⟩,⟨Z2361,(R Z7246 u55 55),Z2361,Z2361⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z930,Z5330,Z930,Z930⟩,⟨Z1786,Z6797,Z1786,Z1786⟩,⟨(R Z2641 u116 116),(R Z7697 u40 40),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R Z326 u5 5),Z4228,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5960,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u37 Z1973 37),(R Z6924 u40 40),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2943 121),(R (R Z7840 u54 54) u55 55),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z579,Z4520,Z579,Z579⟩,⟨(R u27 Z1398 27),(R Z6232 u64 64),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2251 108),Z7085,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3200⟩,⟨⟨Z722,Z5072,Z722,Z722⟩,⟨Z1535,(R Z6608 u40 40),Z1535,Z1535⟩,⟨Z2409,(R (R Z7270 u40 40) u55 55),Z2409,Z2409⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z989,Z5388,Z989,Z989⟩,⟨(R u52 Z1828 52),(R Z6846 u55 55),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2661 52),(R (R Z7731 u54 54) u64 64),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4284,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6028 u64 64),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2058 u120 120),Z6986,(R Z2058 u120 120),(R Z2058 u120 120)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u108 Z607 108),Z4580,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1430 91),(R Z6289 u64 64),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2269 108),(R Z7137 u40 40),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3251⟩,⟨⟨Z765,Z5091,Z765,Z765⟩,⟨(R u27 Z1554 27),(R Z6681 u55 55),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2464,Z7347,Z2464,Z2464⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4072,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1053 21),Z5464,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u37 Z1883 37),(R Z6875 u54 54),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2796,(R Z7758 u64 64),Z2796,Z2796⟩⟩,⟨⟨Z480,Z4358,Z480,Z480⟩,⟨Z1345,(R Z6093 u55 55),Z1345,Z1345⟩,⟨(R Z2138 u44 44),(R Z7008 u64 64),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u108 Z3090 108)⟩,⟨⟨Z670,Z4648,Z670,Z670⟩,⟨(R Z1498 u85 85),(R Z6504 u40 40),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2313 101),(R (R Z7171 u54 54) u64 64),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3306⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5136,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1598 91),(R Z6729 u55 55),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u80 Z2481 80),(R Z7372 u40 40),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z914,Z5215,Z914,Z914⟩,⟨(R Z1734 u38 38),(R Z6762 u55 55),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2589 u116 116),(R Z7541 u40 40),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4168,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1141,Z5758,Z1141,Z1141⟩,⟨(R u101 Z1934 101),Z6906,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u57 Z2929 57),(R Z7803 u40 40),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4472,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1382 91),Z6194,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2188,(R Z7050 u54 54),Z2188,Z2188⟩,(R Z3181 u64 64)⟩,⟨⟨Z706,Z4910,Z706,Z706⟩,⟨Z1518,(R Z6564 u55 55),Z1518,Z1518⟩,⟨Z2374,Z7251,Z2374,Z2374⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z934,Z5355,Z934,Z934⟩,⟨Z1791,Z6830,Z1791,Z1791⟩,⟨Z2646,(R Z7703 u55 55),Z2646,Z2646⟩⟩,⟨⟨(R u72 Z335 72),Z4252,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R Z1199 u88 88),Z5968,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z1988 101),(R Z6930 u55 55),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4532,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1402 27),Z6252,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2255 108),Z7118,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3204⟩,⟨⟨Z739,Z5076,Z739,Z739⟩,⟨Z1540,(R (R Z6619 u40 40) u54 54),Z1540,Z1540⟩,⟨Z2420,(R Z7284 u54 54),Z2420,Z2420⟩,Z3417⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,⟨(R u52 (R u24 Z1008 24) 52),Z5405,(R u52 (R u24 Z1008 24) 52),(R u52 (R u24 Z1008 24) 52)⟩,⟨Z1848,Z6851,Z1848,Z1848⟩,⟨(R u56 (R u52 Z2666 52) 56),Z7736,(R u56 (R u52 Z2666 52) 56),(R u56 (R u52 Z2666 52) 56)⟩⟩,⟨⟨(R u65 Z437 65),Z4296,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6036,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2100 121),(R Z6991 u64 64),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2982 121)⟩,⟨⟨Z621,Z4598,Z621,Z621⟩,⟨(R u21 Z1455 21),(R Z6371 u40 40),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u108 Z2273 108),(R Z7143 u55 55),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3259⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z5099,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u27 Z1566 27),(R (R Z6708 u54 54) u64 64),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z7353,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3495⟩⟩,⟨⟨⟨Z139,Z4098,Z139,Z139⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5481,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1890 101),(R (R Z6882 u54 54) u64 64),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2800 u120 120),(R (R Z7766 u54 54) u55 55),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z492,Z4368,Z492,Z492⟩,⟨Z1351,Z6105,Z1351,Z1351⟩,⟨(R u108 Z2147 108),(R (R Z7014 u40 40) u55 55),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u57 Z3106 57)⟩,⟨⟨Z678,Z4664,Z678,Z678⟩,⟨Z1502,(R Z6530 u64 64),Z1502,Z1502⟩,⟨(R u101 Z2322 101),Z7179,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3313⟩,⟨⟨(R u65 Z866 65),Z5145,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6734,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u121 Z2525 121),(R Z7385 u54 54),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z898,Z5155,Z898,Z898⟩,⟨(R u80 Z1651 80),Z6742,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u52 Z2544 52),Z7513,(R u52 Z2544 52),(R u52 Z2544 52)⟩⟩,⟨⟨(R Z164 u8 8),Z4128,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u24 (R u21 Z1098 21) 24),Z5596,(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨(R u101 Z1895 101),Z6890,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2805 u120 120),(R (R Z7773 u40 40) u54 54),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z503,Z4424,Z503,Z503⟩,⟨Z1356,Z6133,Z1356,Z1356⟩,⟨(R u108 Z2155 108),(R Z7026 u64 64),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z689,Z4676,Z689,Z689⟩,⟨Z1507,(R Z6538 u40 40),Z1507,Z1507⟩,⟨Z2345,(R Z7207 u40 40),Z2345,Z2345⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3670,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z922,Z5315,Z922,Z922⟩,⟨Z1755,Z6770,Z1755,Z1755⟩,⟨Z2594,(R Z7559 u55 55),Z2594,Z2594⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4192,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1147 u88 88),Z5854,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u101 Z1939 101),Z6912,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2935 121),(R (R Z7810 u40 40) u55 55),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4492,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1388 91),Z6209,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2201 108),Z7058,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3193⟩,⟨⟨(R u80 Z711 80),Z4981,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1525,(R Z6571 u40 40),Z1525,Z1525⟩,⟨Z2380,Z7259,Z2380,Z2380⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3841,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z971 91),Z5375,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1813,(R Z6837 u55 55),Z1813,Z1813⟩,⟨(R u56 (R u52 Z2652 52) 56),(R (R Z7710 u40 40) u55 55),(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4264,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z6000 u40 40),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u101 Z1999 101),(R Z6951 u40 40),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u80 Z596 80),Z4556,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1423 91),(R Z6262 u40 40),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2262 108),(R Z7127 u64 64),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 Z753 80),Z5081,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1547,(R (R Z6624 u40 40) u55 55),Z1547,Z1547⟩,⟨Z2432,Z7311,Z2432,Z2432⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1038 u88 88) u116 116),Z5433,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u108 Z1859 108),(R Z6858 u40 40),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u101 Z2729 101),(R Z7743 u40 40),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z455,Z4320,Z455,Z455⟩,⟨Z1318,Z6068,Z1318,Z1318⟩,⟨Z2117,(R Z6999 u55 55),Z2117,Z2117⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z644 u5 5),Z4622,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1476,(R Z6400 u64 64),Z1476,Z1476⟩,⟨(R u37 Z2284 37),(R (R Z7150 u40 40) u55 55),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3293⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5117,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u91 Z1584 91),Z6720,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2473 108),(R Z7361 u64 64),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3632,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z906,Z5177,Z906,Z906⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6747 u64 64),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2574,(R Z7523 u40 40),Z2574,Z2574⟩⟩,⟨⟨(R u72 Z174 72),Z4144,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u24 Z1106 24),Z5612,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u101 Z1899 101),Z6895,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2853 u120 120),(R Z7784 u54 54),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z508,Z4446,Z508,Z508⟩,⟨(R u27 Z1365 27),Z6145,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2159 108),(R (R Z7034 u54 54) u55 55),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u80 Z699 80),Z4688,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1511,Z6546,Z1511,Z1511⟩,⟨(R Z2353 u38 38),(R Z7240 u40 40),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3743,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z927,Z5322,Z927,Z927⟩,⟨Z1762,(R Z6777 u55 55),Z1762,Z1762⟩,⟨Z2633,(R Z7694 u54 54),Z2633,Z2633⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4222,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z5954,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨Z1958,Z6921,Z1958,Z1958⟩,⟨(R u121 Z2940 121),(R (R (R Z7817 u40 40) u55 55) u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4508,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1393 91),(R Z6226 u55 55),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2211,(R Z7065 u54 54),Z2211,Z2211⟩,Z3197⟩,⟨⟨Z715,Z5058,Z715,Z715⟩,⟨Z1531,(R Z6600 u64 64),Z1531,Z1531⟩,⟨Z2389,(R Z7266 u40 40),Z2389,Z2389⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z980 91),Z5380,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1818,Z6842,Z1818,Z1818⟩,⟨(R u56 (R u52 Z2658 52) 56),(R Z7724 u54 54),(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩⟩,⟨⟨(R u72 Z392 72),Z4272,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z6021 u55 55),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u72 Z2046 72),Z6982,(R u72 Z2046 72),(R u72 Z2046 72)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4568,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u91 Z1427 91),(R Z6282 u54 54),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2266 108),(R Z7134 u54 54),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3245⟩,⟨⟨(R u80 Z758 80),Z5086,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1551,(R Z6665 u55 55),Z1551,Z1551⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),Z7343,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1046 21),Z5452,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 Z1879 37),(R Z6871 u54 54),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2740 101),Z7754,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z472,Z4332,Z472,Z472⟩,⟨Z1331,(R Z6072 u40 40),Z1331,Z1331⟩,⟨Z2134,Z7004,Z2134,Z2134⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z666,Z4632,Z666,Z666⟩,⟨(R Z1494 u85 85),(R Z6501 u40 40),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2307 101),(R Z7162 u64 64),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3300⟩,⟨⟨(R u80 Z826 80),Z5127,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u91 Z1592 91),Z6725,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2478 108),(R Z7368 u55 55),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z910,Z5196,Z910,Z910⟩,⟨Z1712,Z6755,Z1712,Z1712⟩,⟨Z2586,Z7533,Z2586,Z2586⟩⟩,⟨⟨Z191,Z4156,Z191,Z191⟩,⟨Z1138,Z5670,Z1138,Z1138⟩,⟨(R u101 Z1904 101),(R Z6900 u64 64),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2857 u120 120),(R (R Z7794 u54 54) u55 55),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u27 Z518 27),Z4464,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1379 91),(R Z6168 u64 64),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2168,Z7044,Z2168,Z2168⟩,Z3155⟩,⟨⟨Z703,Z4708,Z703,Z703⟩,⟨Z1515,(R Z6560 u54 54),Z1515,Z1515⟩,⟨Z2362,(R Z7247 u64 64),Z2362,Z2362⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z931,Z5342,Z931,Z931⟩,⟨Z1787,(R Z6798 u40 40),Z1787,Z1787⟩,⟨(R Z2642 u116 116),Z7699,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u72 Z331 72),Z4230,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5962,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z1985 101),Z6926,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2944 121),(R (R Z7841 u54 54) u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4524,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u27 Z1399 27),Z6237,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2252 108),Z7086,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3201⟩,⟨⟨Z724,Z5073,Z724,Z724⟩,⟨Z1537,(R Z6610 u40 40),Z1537,Z1537⟩,⟨Z2411,(R (R Z7271 u40 40) u64 64),Z2411,Z2411⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1001 24),Z5398,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u52 Z1834 52),(R Z6847 u64 64),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2663 52),(R (R Z7732 u55 55) u64 64),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z406,Z4288,Z406,Z406⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6030,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u57 Z2067 57),Z6987,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u80 Z608 80),Z4584,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1446,(R Z6291 u64 64),Z1446,Z1446⟩,⟨(R u108 Z2270 108),Z7139,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3252⟩,⟨⟨Z776,Z5092,Z776,Z776⟩,⟨(R u27 Z1559 27),(R Z6684 u55 55),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u80 Z2465 80),(R Z7350 u54 54),(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4080,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1060 21),Z5468,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u37 Z1885 37),(R Z6876 u55 55),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2797,(R Z7760 u54 54),Z2797,Z2797⟩⟩,⟨⟨Z484,Z4360,Z484,Z484⟩,⟨Z1347,(R Z6094 u55 55),Z1347,Z1347⟩,⟨(R Z2141 u44 44),(R Z7010 u40 40),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u108 Z3097 108)⟩,⟨⟨Z671,Z4650,Z671,Z671⟩,⟨(R Z1499 u85 85),Z6509,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2316 101),(R (R Z7172 u55 55) u64 64),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3309⟩,⟨⟨(R u1 Z840 1),Z5138,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1606,(R Z6730 u64 64),Z1606,Z1606⟩,⟨(R u57 Z2490 57),(R (R Z7374 u40 40) u54 54),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z916,Z5221,Z916,Z916⟩,⟨(R Z1735 u38 38),(R Z6763 u64 64),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2590 u116 116),(R (R Z7543 u40 40) u54 54),(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨Z247,Z4172,Z247,Z247⟩,⟨(R (R Z1142 u85 85) u88 88),Z5769,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u101 Z1935 101),Z6907,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u121 Z2931 121),(R (R Z7805 u40 40) u54 54),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4476,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1383 91),(R Z6201 u40 40),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2193 u44 44),(R Z7051 u55 55),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3186⟩,⟨⟨Z707,Z4911,Z707,Z707⟩,⟨Z1519,(R Z6566 u64 64),Z1519,Z1519⟩,⟨Z2376,(R Z7254 u54 54),Z2376,Z2376⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z935,Z5356,Z935,Z935⟩,⟨Z1797,(R Z6831 u40 40),Z1797,Z1797⟩,⟨(R u56 (R u52 Z2648 52) 56),(R Z7704 u64 64),(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩⟩,⟨⟨Z352,Z4254,Z352,Z352⟩,⟨(R Z1200 u85 85),Z5974,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1995 101),(R Z6931 u64 64),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2949 57)⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4536,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u27 Z1403 27),Z6254,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2257 108),Z7119,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3206⟩,⟨⟨Z740,Z5077,Z740,Z740⟩,⟨Z1543,(R (R Z6620 u40 40) u54 54),Z1543,Z1543⟩,⟨Z2427,(R Z7285 u55 55),Z2427,Z2427⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1018,Z5409,Z1018,Z1018⟩,⟨(R u108 Z1849 108),(R Z6853 u54 54),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u52 Z2667 52),(R Z7738 u54 54),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u65 Z441 65),Z4304,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6046,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2102 121),Z6992,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2998⟩,⟨⟨(R Z639 u5 5),Z4600,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u21 Z1456 21),(R Z6372 u40 40),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u108 Z2274 108),(R Z7144 u64 64),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3260⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5100,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u27 Z1570 27),Z6713,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2469,(R Z7354 u40 40),Z2469,Z2469⟩,Z3517⟩⟩,⟨⟨⟨Z141,Z4104,Z141,Z141⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5487,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1891 101),(R (R Z6883 u55 55) u64 64),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2801 u120 120),(R (R Z7767 u54 54) u64 64),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z495,Z4384,Z495,Z495⟩,⟨Z1352,Z6106,Z1352,Z1352⟩,⟨Z2148,(R (R Z7015 u40 40) u64 64),Z2148,Z2148⟩,(R u57 Z3112 57)⟩,⟨⟨Z679,Z4668,Z679,Z679⟩,⟨Z1503,(R Z6532 u64 64),Z1503,Z1503⟩,⟨Z2325,(R Z7180 u40 40),Z2325,Z2325⟩,(R Z3314 u120 120)⟩,⟨⟨(R Z878 u85 85),Z5146,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u80 Z1635 80),Z6737,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u121 Z2529 121),(R Z7386 u55 55),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3602⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33810 ok33810)
