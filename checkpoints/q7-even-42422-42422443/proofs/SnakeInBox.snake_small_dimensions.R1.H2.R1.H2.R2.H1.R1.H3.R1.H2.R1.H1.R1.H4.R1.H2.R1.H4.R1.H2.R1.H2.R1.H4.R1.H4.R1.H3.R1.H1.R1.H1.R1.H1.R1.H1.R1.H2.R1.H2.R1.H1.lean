import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s19315 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150666030031676768320) (lf 57349) (lf 57349)) (node (lf 7046766601) (lf 122056126218266) (lf 7046766601) (lf 7046766601)) (lf 1098995421161226388) (lf 70927023808609)) (node (node (lf 1155085) (lf 7305550241306580729868) (lf 1155085) (lf 1155085)) (node (lf 132503030849705) (lf 1949806) (lf 132503030849705) (lf 132503030849705)) (lf 6778806341) (lf 3440943)) (node (node (lf 101715094446217) (lf 9445795892225754628108) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738221912093) (lf 129755660517446) (lf 35738221912093) (lf 35738221912093)) (lf 132507057823917) (lf 3211631)) (node (node (lf 122606352326799) (lf 7231817312605183361044) (lf 122606352326799) (lf 122606352326799)) (lf 13490495621) (lf 8121131109) (lf 15436677222))) (node (node (node (lf 872488965) (lf 9372081028500401651824) (lf 872488965) (lf 872488965)) (node (lf 4094042157) (lf 140748226822176) (lf 4094042157) (lf 4094042157)) (lf 8389402715) (lf 141304358904033)) (node (node (lf 1812111379) (lf 7305604284502109274124) (lf 1812111379) (lf 1812111379)) (node (lf 134153036562613) (lf 8191237171017337569328) (lf 134153036562613) (lf 134153036562613)) (lf 57731273252903) (lf 3350935)) (node (node (lf 2214830107) (lf 9445426598155821203470) (lf 2214830107) (lf 2214830107)) (node (lf 9298023808194401697948) (lf 130857453863016) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 140203907735727) (lf 3539321)) (node (node (lf 53330676293663) (lf 130851816718356) (lf 53330676293663) (lf 53330676293663)) (lf 114912455598217) (lf 1693423836756508728) (lf 7084324429206577840156))) (node (node (node (lf 1006706695) (lf 7231817306008113594376) (lf 1006706695) (lf 1006706695)) (node (lf 129754989961356) (lf 127555160834096) (lf 129754989961356) (lf 129754989961356)) (lf 69825364451359) (lf 3211529)) (node (node (lf 99516339626131) (lf 8707655913298387664908) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120705081) (lf 8707863098672456384560) (lf 8120705081) (lf 8120705081)) (lf 66528037642343) (lf 3178833)) (node (node (lf 88521223397525) (lf 7231916388498450808846) (lf 88521223397525) (lf 88521223397525)) (lf 17114325167) (lf 70926084186193) (lf 94568469331996)) (node (node (lf 8265006124671624773784) (lf 122055723565076) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 129756332327052) (lf 8658067517) (lf 8265096193911231774748))) (node (node (node (lf 9740061028098481635332) (lf 140746616209416) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1071953480082833550) (lf 140750642741316) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 53332689952801) (lf 3195157)) (node (node (lf 10671546503) (lf 8781541968785162420236) (lf 10671546503) (lf 10671546503)) (node (lf 104466222637210) (lf 8560181070686570725444) (lf 104466222637210) (lf 104466222637210)) (lf 9150634525732254580904) (lf 3277151)) (node (node (lf 18144022421519) (lf 8707800029585975410702) (lf 18144022421519) (lf 18144022421519)) (lf 106115557105825) (lf 141303419347121) (lf 105564659515436)) (node (node (lf 6912598055) (lf 122056126218266) (lf 6912598055) (lf 6912598055)) (lf 184725470445649) (lf 141304358887647) (lf 9372080991117006307372)))) (node (node (node (node (lf 155655) (lf 9372062987713613070400) (lf 155655) (lf 155655)) (node (lf 97318121824393) (lf 140747824168986) (lf 97318121824393) (lf 97318121824393)) (lf 122609976631495) (lf 70927023611969)) (node (node (lf 9887652997285959254020) (lf 8707502790911056789516) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 864788446912544936) (lf 130856782774366) (lf 864788446912544936) (lf 864788446912544936)) (lf 7315693637) (lf 3178801)) (node (node (lf 828750302635262088) (lf 7674512145478718750734) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 68723570810925) (lf 9445732873716808532038) (lf 68723570810925) (lf 68723570810925)) (lf 1957999) (lf 3441009)) (node (node (lf 105014032031887) (lf 87970862596116) (lf 105014032031887) (lf 105014032031887)) (lf 12027736550504854511682) (lf 112434676557187076642734132) (lf 131955623329876))) (node (node (node (lf 1409392645) (lf 8707493781512778776584) (lf 1409392645) (lf 1409392645)) (node (lf 59927477755949) (lf 108862389141536) (lf 59927477755949) (lf 59927477755949)) (lf 8389402709) (lf 9482770506747171700928)) (node (node (lf 10403094675) (lf 6493974566855176880140) (lf 10403094675) (lf 10403094675)) (node (lf 1396149973103722518) (lf 108863462883376) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 128108608643271) (lf 3178821)) (node (node (lf 33537051025421) (lf 8560009904213916385294) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362592303) (lf 140753461313646) (lf 4362592303) (lf 4362592303)) (lf 139654084812974) (lf 3359103)) (node (node (lf 10625756967207516225564) (lf 96766955749396) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 8560226109437932765320) (lf 140754200461496) (lf 900815593455075356))) (node (node (node (lf 4764852231) (lf 87970057289736) (lf 4764852231) (lf 4764852231)) (node (lf 61026184060943) (lf 108864268189756) (lf 61026184060943) (lf 61026184060943)) (lf 140202833862871) (lf 3195149)) (node (node (lf 7822230220957885309074) (lf 8560136003903971360780) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526453) (lf 8781713125362212110384) (lf 12953526453) (lf 12953526453)) (lf 13282196226605860028456) (lf 3342673)) (node (node (lf 103914386186389) (lf 8707655914397899292686) (lf 103914386186389) (lf 103914386186389)) (lf 35737953509409) (lf 70926084153393) (lf 13423050780)) (node (node (lf 15167963299) (lf 140747421515796) (lf 15167963299) (lf 15167963299)) (lf 5436465167) (lf 141304224768189) (lf 8855220876281263800364))) (node (node (node (lf 1188972293469052932) (lf 107761266884616) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 26941189365801) (lf 129755660517446) (lf 26941189365801) (lf 26941189365801)) (lf 141302345490593) (lf 3375385)) (node (node (lf 1253401) (lf 8781587004781436207116) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 130855037943876) (lf 1548349) (lf 1548349)) (lf 7315742819) (lf 3424615)) (node (node (lf 34636696870927) (lf 127552879132686) (lf 34636696870927) (lf 34636696870927)) (lf 141300197695665) (lf 9445818464106941382832) (lf 131953073193006)) (node (node (lf 15503515811) (lf 140747824168986) (lf 15503515811) (lf 15503515811)) (lf 14295916691) (lf 140203773386943) (lf 8855301945472603127860)))) (node (node (node (node (lf 548883) (lf 1080990367828803686) (lf 548883) (lf 548883)) (node (lf 128105521225897) (lf 103364830920736) (lf 128105521225897) (lf 128105521225897)) (lf 118211594469526) (lf 70926889525313)) (node (node (lf 9961593097067773902854) (lf 7231790286609372577804) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1080969475564880040) (lf 140753058660456) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 134705812644037) (lf 3375413)) (node (node (lf 85232590957988797898440714) (lf 8707529813608332689422) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 103916399665325) (lf 140751448047696) (lf 103916399665325) (lf 103916399665325)) (lf 69826572574823) (lf 3539315)) (node (node (lf 8191075032088930599054) (lf 103364025614356) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 127008023044231) (lf 16712114357) (lf 138553498501216))) (node (node (node (lf 4630683653) (lf 8190993954647226564616) (lf 4630683653) (lf 4630683653)) (node (lf 7315234829) (lf 127554087092256) (lf 7315234829) (lf 7315234829)) (lf 1567305452923551772) (lf 9482761497348356702400)) (node (node (lf 1220629) (lf 114358605185036) (lf 1220629) (lf 1220629)) (node (lf 1564839) (lf 8191291214212866113584) (lf 1564839) (lf 1564839)) (lf 131407143297191) (lf 3293509)) (node (node (lf 2214830101) (lf 108861181181966) (lf 2214830101) (lf 2214830101)) (node (lf 8523341871) (lf 9445795942803289505896) (lf 8523341871) (lf 8523341871)) (lf 62129856946281) (lf 16107044875)) (node (node (lf 106113677910169) (lf 7305757411287486660628) (lf 106113677910169) (lf 106113677910169)) (lf 876635) (lf 8523833435) (lf 8412526031313100505116))) (node (node (node (lf 11208302727) (lf 103363220307976) (lf 11208302727) (lf 11208302727)) (node (lf 97318524477583) (lf 130854501072956) (lf 97318524477583) (lf 97318524477583)) (lf 139653010940062) (lf 3326221)) (node (node (lf 1677910035) (lf 8191237151226128269324) (lf 1677910035) (lf 1677910035)) (node (lf 12953526441) (lf 114361826410556) (lf 12953526441) (lf 12953526441)) (lf 136904835915945) (lf 3473751)) (node (node (lf 103914654638221) (lf 8707709957593427836942) (lf 103914654638221) (lf 103914654638221)) (lf 96718788228421268019740704) (lf 132507192107241) (lf 136349911810076)) (node (node (lf 6778429485) (lf 87971265249306) (lf 6778429485) (lf 6778429485)) (lf 7449862223) (lf 1153060609606975724) (lf 7084387488397454164012))) (node (node (node (lf 900803497552822404) (lf 122054918258696) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 62125695672361) (lf 122059750096976) (lf 62125695672361) (lf 62125695672361)) (lf 1153045214564843680) (lf 3326235)) (node (node (lf 31338296188937) (lf 130851279847436) (lf 31338296188937) (lf 31338296188937)) (node (lf 68723839311931) (lf 8781695121958818873412) (lf 68723839311931) (lf 68723839311931)) (lf 62129722712165) (lf 3309929)) (node (node (lf 86441664369572614550798358) (lf 8560289127390813863950) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 565315) (lf 1666398940121808978) (lf 138550545711156)) (node (node (lf 8486285992611741450374) (lf 96767358402586) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5704933397) (lf 1153061708313116862) (lf 9298239976024551850036)))) (node (node (node (node (lf 1204359) (lf 9298276029010826690656) (lf 1204359) (lf 1204359)) (node (lf 1044931881915957384) (lf 122056528871456) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1007707) (lf 70926084087873)) (node (node (lf 10604372102) (lf 8781316788803793485836) (lf 10604372102) (lf 10604372102)) (node (lf 7852171285) (lf 103365904662576) (lf 7852171285) (lf 7852171285)) (lf 1099008066820260036) (lf 3424567)) (node (node (lf 102265051635858) (lf 7305604285601620901902) (lf 102265051635858) (lf 102265051635858)) (node (lf 139100905971885) (lf 129757271130206) (lf 139100905971885) (lf 139100905971885)) (lf 110621361578709332567834702) (lf 3408249)) (node (node (lf 1318945) (lf 1212436) (lf 1318945) (lf 1318945)) (lf 126458200121478) (lf 16443547829) (lf 6641584557038233780252))) (node (node (node (lf 13221568645) (lf 81372987424776) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577741) (lf 103365904662576) (lf 130304007577741) (lf 130304007577741)) (lf 53332690034775) (lf 3318163)) (node (node (lf 83418980732527781374738436) (lf 7674638245168773726220) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825639449) (lf 127555160834096) (lf 3825639449) (lf 3825639449)) (lf 1071983720075411622) (lf 3227975)) (node (node (lf 33537050976269) (lf 127552879132686) (lf 33537050976269) (lf 33537050976269)) (lf 12819325103) (lf 62129856913489) (lf 1035953265466703883)) (node (node (lf 123708011454621) (lf 8191237155624174780436) (lf 123708011454621) (lf 123708011454621)) (lf 1712269) (lf 17114816699) (lf 900825489059872796))) (node (node (node (lf 13355835527) (lf 122054918258696) (lf 13355835527) (lf 13355835527)) (node (lf 131403519221903) (lf 122058944790596) (lf 131403519221903) (lf 131403519221903)) (lf 6510338129) (lf 3260687)) (node (node (lf 10671562903) (lf 108861046964236) (lf 10671562903) (lf 10671562903)) (node (lf 16711622825) (lf 130854501072956) (lf 16711622825) (lf 16711622825)) (lf 132506789159081) (lf 3277149)) (node (node (lf 846763051944411276) (lf 7674737325460087685134) (lf 846763051944411276) (lf 846763051944411276)) (lf 141300197744817) (lf 132507192074417) (lf 131952670539816)) (node (node (lf 10773348927599370633220) (lf 107762474844186) (lf 10773348927599370633220) (lf 10773348927599370633220)) (lf 1513271053890756686) (lf 1153060609204256956) (lf 1026930677746794540))) (node (node (node (lf 900812294652502148) (lf 140746616209416) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 97318524526761) (lf 140751448047696) (lf 97318524526761) (lf 97318524526761)) (lf 15504023779) (lf 3326241)) (node (node (lf 84122774184073) (lf 8781650055176219508748) (lf 84122774184073) (lf 84122774184073)) (node (lf 33539064438813) (lf 8707800060372300988486) (lf 33539064438813) (lf 33539064438813)) (lf 13429734148749317144620) (lf 3244397)) (node (node (lf 122606352326811) (lf 9445777878926756741134) (lf 122606352326811) (lf 122606352326811)) (lf 1459212463387459588) (lf 2056419) (lf 123158187999296)) (node (node (lf 3288670217) (lf 103364428267546) (lf 3288670217) (lf 3288670217)) (lf 134704470204565) (lf 70927023841393) (lf 9150593972437638709312))))) (node (node (node (node (node (lf 155653) (lf 9298239982621621616704) (lf 155653) (lf 155653)) (node (lf 57727649128457) (lf 127553684439066) (lf 57727649128457) (lf 57727649128457)) (lf 134154714382484) (lf 70927023808577)) (node (node (lf 1206980094170578948) (lf 7674485122781442850828) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 106114751766697) (lf 2097280) (lf 106114751766697) (lf 106114751766697)) (lf 59930430971973) (lf 3457327)) (node (node (lf 101715631349897) (lf 5682263785514463297550) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723839311917) (lf 130855172161606) (lf 68723839311917) (lf 68723839311917)) (lf 139104396091565) (lf 3285391)) (node (node (lf 122608365609119) (lf 84672327663636) (lf 122608365609119) (lf 122608365609119)) (lf 15369674949) (lf 8121131093) (lf 16107765872))) (node (node (node (lf 1409359877) (lf 9372081032898448162936) (lf 1409359877) (lf 1409359877)) (node (lf 3288702989) (lf 96767761055776) (lf 3288702989) (lf 3288702989)) (lf 6510305309) (lf 141304358904001)) (node (node (lf 1812127763) (lf 8191048000041778364428) (lf 1812127763) (lf 1812127763)) (node (lf 134152768102548) (lf 8707746005082144538672) (lf 134152768102548) (lf 134152768102548)) (lf 61029808365639) (lf 3440961)) (node (node (lf 15944730714125) (lf 87970459942926) (lf 15944730714125) (lf 15944730714125)) (node (lf 9298023808193998979228) (lf 140753058660456) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 140203773452463) (lf 3187075)) (node (node (lf 53328528777241) (lf 140747421515796) (lf 53328528777241) (lf 53328528777241)) (lf 128106595131529) (lf 141303956283625) (lf 8264916049926136627228))) (node (node (node (lf 4764803079) (lf 8707556831907562078216) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877965025420) (lf 129754184122416) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 105785658228184424664186958) (lf 3227913)) (node (node (lf 117108257235077) (lf 8781442889593360089100) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825541145) (lf 8781650074967428808752) (lf 3825541145) (lf 3825541145)) (lf 62129454243881) (lf 3211601)) (node (node (lf 88521223397517) (lf 7305703364793423233038) (lf 88521223397517) (lf 88521223397517)) (lf 17114325151) (lf 70926084186161) (lf 98966515908636)) (node (node (lf 1008911880453079196) (lf 127553281785876) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 5436465223) (lf 8389566573) (lf 9298167905236374257692))) (node (node (node (lf 1188963496369373188) (lf 7231916385199915925512) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1071961176731410574) (lf 114362497499206) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 8657838161) (lf 3227925)) (node (node (lf 14429708439) (lf 9445624755439914237964) (lf 14429708439) (lf 14429708439)) (node (lf 137451705696443) (lf 122058944790596) (lf 137451705696443) (lf 137451705696443)) (lf 9150666052579047833768) (lf 3318163)) (node (node (lf 34636831121423) (lf 8781587005880947834894) (lf 34636831121423) (lf 34636831121423)) (lf 141300197728433) (lf 141303419314353) (lf 13423181868)) (node (node (lf 11745435815) (lf 127553684439066) (lf 11745435815) (lf 11745435815)) (lf 5839167571) (lf 141304358887615) (lf 7084387492795500675124)))) (node (node (node (node (lf 286727) (lf 1026937276695609428) (lf 286727) (lf 286727)) (node (lf 128104984289447) (lf 8781650062872800903194) (lf 128104984289447) (lf 128104984289447)) (lf 122609976533143) (lf 70926889590897)) (node (node (lf 94568470126724) (lf 8781289767206029213708) (lf 94568470126724) (lf 94568470126724)) (node (lf 8855301943827497320616) (lf 140752387571806) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 7852564549) (lf 3211569)) (node (node (lf 1269787) (lf 81373390077966) (lf 1269787) (lf 1269787)) (node (lf 68723570810909) (lf 8781695123058330501190) (lf 68723570810909) (lf 68723570810909)) (lf 62129856929895) (lf 3482023)) (node (node (lf 122606218076303) (lf 87970862596116) (lf 122606218076303) (lf 122606218076303)) (lf 12027664488512300269574) (lf 16980582645) (lf 126458870415456))) (node (node (node (lf 106501) (lf 78074452492296) (lf 106501) (lf 106501)) (node (lf 59926672416781) (lf 8560226086891635212320) (lf 59926672416781) (lf 59926672416781)) (lf 6510256157) (lf 9482770506747171569856)) (node (node (lf 14161191059) (lf 87970325725196) (lf 14161191059) (lf 14161191059)) (node (lf 1564857) (lf 8560181059691454447664) (lf 1564857) (lf 1564857)) (lf 131407277777095) (lf 3195205)) (node (node (lf 1946378253) (lf 96766553096206) (lf 1946378253) (lf 1946378253)) (node (lf 8523358271) (lf 8707908159957497610334) (lf 8523358271) (lf 8523358271)) (lf 1144046262788341934) (lf 3383707)) (node (node (lf 10625756967207516209176) (lf 8707655917696434176020) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 1044949476249731208) (lf 136905574121656) (lf 6862999529118679597084))) (node (node (node (lf 4764917767) (lf 8560009900915381501960) (lf 4764917767) (lf 4764917767)) (node (lf 61026049777679) (lf 1540156) (lf 61026049777679) (lf 61026049777679)) (lf 123710025162911) (lf 3244301)) (node (node (lf 7822230218758660702340) (lf 8707709956493916209164) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622761) (lf 7305793462074738245692) (lf 12416622761) (lf 12416622761)) (lf 132506789404901) (lf 3359063)) (node (node (lf 103914386186381) (lf 7231970431693979353102) (lf 103914386186381) (lf 103914386186381)) (lf 70922862469153) (lf 62129454063665) (lf 123155772080156)) (node (node (lf 3020234787) (lf 8707863083279293595668) (lf 3020234787) (lf 3020234787)) (lf 6375989319) (lf 141304224719085) (lf 6862999537914772619308))) (node (node (node (lf 110512261111941) (lf 8781532959386884407304) (lf 110512261111941) (lf 110512261111941)) (node (lf 62125695688749) (lf 130855172161606) (lf 62125695688749) (lf 62125695688749)) (lf 140752589668560) (lf 3424537)) (node (node (lf 18143619768329) (lf 122055186694156) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738222026805) (lf 140750642741316) (lf 35738222026805) (lf 35738222026805)) (lf 8255299691) (lf 3457383)) (node (node (lf 52228882915343) (lf 129751902421006) (lf 52228882915343) (lf 52228882915343)) (lf 141300197695649) (lf 9445818463007429755056) (lf 102266661453876)) (node (node (lf 11745419399) (lf 6936768489915630878746) (lf 11745419399) (lf 11745419399)) (lf 14430134419) (lf 1153061709118554334) (lf 9298023803242437673012)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150666047623862812768) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104984289417) (lf 107762877497376) (lf 128104984289417) (lf 128104984289417)) (lf 122060220711062) (lf 70926621089889)) (node (node (lf 9961593105863866925062) (lf 7305577262904345001996) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1080969475564863656) (lf 130857722298476) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 1099008067021611234) (lf 3391797)) (node (node (lf 837756402579759250) (lf 84671925010446) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 139100906021045) (lf 8781650092559614853200) (lf 139100906021045) (lf 139100906021045)) (lf 62129856897071) (lf 3342709)) (node (node (lf 8191210140627843104918) (lf 107762072190996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 126458200129735) (lf 16980549845) (lf 131956697071716))) (node (node (node (lf 565253) (lf 8707502788712033533960) (lf 565253) (lf 565253)) (node (lf 59927477723149) (lf 129753110380576) (lf 59927477723149) (lf 59927477723149)) (lf 1567320846489042972) (lf 3162371)) (node (node (lf 46730922074131) (lf 1146892) (lf 46730922074131) (lf 46730922074131)) (node (lf 1564823) (lf 8707800048277673082928) (lf 1564823) (lf 1564823)) (lf 1071984270166999238) (lf 3342661)) (node (node (lf 33537319477261) (lf 114358739402766) (lf 33537319477261) (lf 33537319477261)) (node (lf 8523341855) (lf 9445804950002544263272) (lf 8523341855) (lf 8523341855)) (lf 70926084202605) (lf 1080949679992627228)) (node (node (lf 123705863954585) (lf 8560136008302017871892) (lf 123705863954585) (lf 123705863954585)) (lf 12175328519692063621130) (lf 8523833403) (lf 9150395794262824747036))) (node (node (node (lf 13355786375) (lf 107761266884616) (lf 13355786375) (lf 13355786375)) (node (lf 131403519221927) (lf 108864805060676) (lf 131403519221927) (lf 131403519221927)) (lf 1144037465621446814) (lf 3162383)) (node (node (lf 2080579607) (lf 8560172032700990390284) (lf 2080579607) (lf 2080579607)) (node (lf 12953526425) (lf 122058407919676) (lf 12953526425) (lf 12953526425)) (lf 128108608430249) (lf 3490135)) (node (node (lf 103914386137229) (lf 107761669537806) (lf 103914386137229) (lf 103914386137229)) (lf 96718788228420168508112928) (lf 141303419363565) (lf 138548935098396)) (node (node (lf 10773348927599370633250) (lf 87971265249306) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 6375989263) (lf 1153060609606975676) (lf 9150449846254446313516))) (node (node (node (lf 900812293645844612) (lf 127552476479496) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11216124826914795126824) (lf 127557308317776) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 140752589553824) (lf 3440927)) (node (node (lf 10330428900450345598996) (lf 140746884644876) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064504365) (lf 9445804930211334963268) (lf 33539064504365) (lf 33539064504365)) (lf 68727060930667) (lf 3441003)) (node (node (lf 88521357615255) (lf 9445732842930482954254) (lf 88521357615255) (lf 88521357615255)) (lf 581699) (lf 2056437) (lf 139650057355316)) (node (node (lf 1384489) (lf 8191147086930162090010) (lf 1384489) (lf 1384489)) (lf 7852433477) (lf 1148555359906676926) (lf 8855301948771138011194)))) (node (node (node (node (lf 1335431) (lf 9372063005305799114848) (lf 1335431) (lf 1335431)) (node (lf 1044936279962468488) (lf 127554087092256) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 745499) (lf 141304359002361)) (node (node (lf 11678113926) (lf 6493947545257412608012) (lf 11678113926) (lf 11678113926)) (node (lf 11363716799950966136852) (lf 8707709976285125509168) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 1099008067021611204) (lf 3473719)) (node (node (lf 102265185853586) (lf 7674539167076483022862) (lf 102265185853586) (lf 102265185853586)) (node (lf 139100905906333) (lf 130856782774366) (lf 139100905906333) (lf 139100905906333)) (lf 110620845065368920025317422) (lf 3424633)) (node (node (lf 18144022470681) (lf 122055723565076) (lf 18144022470681) (lf 18144022470681)) (lf 128106595147973) (lf 16443416757) (lf 900812294920142876))) (node (node (node (lf 10000375941) (lf 7231790284410349322248) (lf 10000375941) (lf 10000375941)) (node (lf 129754989985965) (lf 107763951239216) (lf 129754989985965) (lf 129754989985965)) (lf 69825498701911) (lf 3547567)) (node (node (lf 83418980840614172431630340) (lf 96766418878476) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8120639541) (lf 129754184122416) (lf 8120639541) (lf 8120639541)) (lf 1908841) (lf 3162443)) (node (node (lf 1946329101) (lf 129751902421006) (lf 1946329101) (lf 1946329101)) (lf 12819325087) (lf 70926084202577) (lf 13423018008)) (node (node (lf 123708011454617) (lf 108861583835156) (lf 123708011454617) (lf 123708011454617)) (lf 1941701) (lf 2072701) (lf 8265006121918684200988))) (node (node (node (lf 13355901063) (lf 127552476479496) (lf 13355901063) (lf 13355901063)) (node (lf 131403384938639) (lf 127556503011396) (lf 131403384938639) (lf 131403384938639)) (lf 8657838175) (lf 3326223)) (node (node (lf 14429659287) (lf 8191246158425383026700) (lf 14429659287) (lf 14429659287)) (node (lf 16711622809) (lf 140750105870396) (lf 16711622809) (lf 16711622809)) (lf 136904835670185) (lf 3342685)) (node (node (lf 1302559) (lf 108861181181966) (lf 1302559) (lf 1302559)) (lf 141300197744801) (lf 141303419363505) (lf 138549740404776)) (node (node (lf 1368103) (lf 108861986488346) (lf 1368103) (lf 1368103)) (lf 184724396580942) (lf 2089087) (lf 9298185928430976794668))) (node (node (node (lf 106507) (lf 9445777875628221857800) (lf 106507) (lf 106507)) (node (lf 106114751783085) (lf 1818718) (lf 106114751783085) (lf 106114751783085)) (lf 15504007331) (lf 3195173)) (node (node (lf 88520954929289) (lf 9445732841830971326476) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738221977645) (lf 8781587036667273412678) (lf 35738221977645) (lf 35738221977645)) (lf 13429788193594314407980) (lf 3309933)) (node (node (lf 88521357582479) (lf 5903651739295679725588) (lf 88521357582479) (lf 88521357582479)) (lf 1459221259480481796) (lf 2056403) (lf 138551351017536)) (node (node (lf 7046832169) (lf 8781496940485470027802) (lf 7046832169) (lf 7046832169)) (lf 134154714497220) (lf 70927023841377) (lf 9298167925027583557696))))) (node (node (node (node (node (lf 286725) (lf 9372026958916594040896) (lf 286725) (lf 286725)) (node (lf 57728185999369) (lf 129752707727386) (lf 57728185999369) (lf 57728185999369)) (lf 1761367) (lf 70927023743073)) (node (node (lf 1206988890263601156) (lf 78074720927756) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 132503030833321) (lf 127558247841886) (lf 132503030833321) (lf 132503030833321)) (lf 7315726437) (lf 3506479)) (node (node (lf 720660063086346376) (lf 6493920524759159963662) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 68723839311901) (lf 140750776959046) (lf 68723839311901) (lf 68723839311901)) (lf 15906676909) (lf 3309935)) (node (node (lf 87421577519247) (lf 8559982885914686996500) (lf 87421577519247) (lf 87421577519247)) (lf 1026937276696404100) (lf 8121131061) (lf 16644636792))) (node (node (node (lf 73733) (lf 76974940848136) (lf 73733) (lf 73733)) (node (lf 7315267629) (lf 103364830920736) (lf 7315267629) (lf 7315267629)) (lf 8389353557) (lf 141304224751809)) (node (node (lf 10109185061857406386195) (lf 8559982881516640485388) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 134153036538004) (lf 8781532981377116962864) (lf 134153036538004) (lf 134153036538004)) (lf 13208364209916567371814) (lf 3522881)) (node (node (lf 33537051025429) (lf 6936696425724523053070) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564735) (lf 130857722298476) (lf 1564735) (lf 1564735)) (lf 139654084813030) (lf 3219847)) (node (node (lf 53330676293657) (lf 7231916391796985692180) (lf 53330676293657) (lf 53330676293657)) (lf 1044949476249747652) (lf 141303956185273) (lf 9297933718055750565916))) (node (node (node (lf 1543626759) (lf 8781343808202534502408) (lf 1543626759) (lf 1543626759)) (node (lf 1433647) (lf 130853695766576) (lf 1433647) (lf 1433647)) (lf 105784551419033653416149022) (lf 3326217)) (node (node (lf 6641530511650192507012) (lf 7305757406889440149516) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120639529) (lf 8707908134668730171440) (lf 8120639529) (lf 8120639529)) (lf 62129454227497) (lf 3244369)) (node (node (lf 103914654638235) (lf 96766553096206) (lf 103914654638235) (lf 103914654638235)) (lf 1581121) (lf 62129722499121) (lf 102265050841116)) (node (node (lf 1008911880453079192) (lf 129752305074196) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 6376005711) (lf 8389500989) (lf 9371954881531346681884))) (node (node (node (lf 1188972292462395396) (lf 96766150443016) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1071961176664227982) (lf 1622086) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 6510223393) (lf 3277077)) (node (node (lf 14429642887) (lf 8191291194421656813580) (lf 14429642887) (lf 14429642887)) (node (lf 1126004373065261210) (lf 127556503011396) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 9150666052578913616040) (lf 3514795)) (node (node (lf 52229017165839) (lf 9445669792535699652622) (lf 52229017165839) (lf 52229017165839)) (lf 141300197728417) (lf 8892402629997261095088) (lf 125355869110316)) (node (node (lf 15503532199) (lf 129752707727386) (lf 15503532199) (lf 15503532199)) (lf 6107619411) (lf 141304358756543) (lf 8855274923874838855732)))) (node (node (node (node (lf 548871) (lf 1035953272043389028) (lf 548871) (lf 548871)) (node (lf 128104447402121) (lf 8707908122574102265882) (lf 128104447402121) (lf 128104447402121)) (lf 122060220809414) (lf 70926889590849)) (node (node (lf 1171471) (lf 5682263784414951669772) (lf 1171471) (lf 1171471)) (node (lf 1080961229026328744) (lf 129757942218856) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 128108474425541) (lf 3309873)) (node (node (lf 85232590831888008332066826) (lf 8191020979543525720078) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723570745373) (lf 122059750096976) (lf 68723570745373) (lf 68723570745373)) (lf 69826572574827) (lf 3359091)) (node (node (lf 122606218043535) (lf 8560009907512451268628) (lf 122606218043535) (lf 122606218043535)) (lf 12027736546106338197510) (lf 16712114405) (lf 131956428636256))) (node (node (node (lf 4630618117) (lf 7231763262812585050120) (lf 4630618117) (lf 4630618117)) (node (lf 4094009357) (lf 8707800039481580060704) (lf 4094009357) (lf 4094009357)) (lf 8389402653) (lf 9482770506746634698944)) (node (node (lf 10403111059) (lf 96766418878476) (lf 10403111059) (lf 10403111059)) (node (lf 1515687) (lf 8707755012281399296048) (lf 1515687) (lf 1515687)) (lf 128108608413863) (lf 3227973)) (node (node (lf 4093878299) (lf 103363622961166) (lf 4093878299) (lf 4093878299)) (node (lf 4228341791) (lf 8781695136252470034526) (lf 4228341791) (lf 4228341791)) (lf 139654017630382) (lf 3441023)) (node (node (lf 88521357631641) (lf 8781442893991406600212) (lf 88521357631641) (lf 88521357631641)) (lf 745551) (lf 140754200363192) (lf 7084360458003596869660))) (node (node (node (lf 9597689991) (lf 8707583853505326350344) (lf 9597689991) (lf 9597689991)) (node (lf 61027123585039) (lf 127555966140476) (lf 61027123585039) (lf 61027123585039)) (lf 140202699579551) (lf 3260685)) (node (node (lf 7822230220957683957892) (lf 7305793435686459179020) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622745) (lf 9445615774628938547260) (lf 12416622745) (lf 12416622745)) (lf 128108608659625) (lf 3408215)) (node (node (lf 88521223348365) (lf 103363622961166) (lf 88521223348365) (lf 88521223348365)) (lf 96718788228421268288241712) (lf 70926083956785) (lf 125354795368476)) (node (node (lf 6778331171) (lf 8781713109969049321492) (lf 6778331171) (lf 6778331171)) (lf 7449731143) (lf 141304224719037) (lf 7084360466799689891884))) (node (node (node (lf 110512261243017) (lf 8560226073697495678984) (lf 110512261243017) (lf 110512261243017)) (node (lf 35737416622121) (lf 140750776959046) (lf 35737416622121) (lf 35737416622121)) (lf 123709957996704) (lf 3162395)) (node (node (lf 18143619751945) (lf 127552744914956) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738222026797) (lf 8560289157077627813956) (lf 35738222026797) (lf 35738222026797)) (lf 13355992209000642732130) (lf 3506535)) (node (node (lf 52228882882575) (lf 130851414065166) (lf 52228882882575) (lf 52228882882575)) (lf 141300197630113) (lf 1007699) (lf 105565196386356)) (node (node (lf 15503581351) (lf 7231916395095520575514) (lf 15503581351) (lf 15503581351)) (lf 1744981) (lf 1153061709118554302) (lf 1026930678283665460)))) (node (node (node (node (lf 1106053) (lf 9298240000213807661152) (lf 1106053) (lf 1106053)) (node (lf 128105521160329) (lf 114359947362336) (lf 128105521160329) (lf 128105521160329)) (lf 778331) (lf 70926621089857)) (node (node (lf 9961593105864873598986) (lf 81373255860236) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3825639445) (lf 140753327095916) (lf 3825639445) (lf 3825639445)) (lf 1062977070778040516) (lf 3359031)) (node (node (lf 86871888846994) (lf 6493947546356924235790) (lf 86871888846994) (lf 86871888846994)) (node (lf 106115557073053) (lf 8781713142954398154832) (lf 106115557073053) (lf 106115557073053)) (lf 69826438324327) (lf 3252619)) (node (node (lf 8191210140627843104910) (lf 108861583835156) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 117661167575174) (lf 16980549813) (lf 138554572243056))) (node (node (node (lf 9463472261) (lf 8781289765007005958152) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511117) (lf 130852622024736) (lf 103915728511117) (lf 103915728511117)) (lf 1567320846086340636) (lf 3195139)) (node (node (lf 46732801187861) (lf 129751768203276) (lf 46732801187861) (lf 46732801187861)) (node (lf 104465954029718) (lf 8781587024572645507120) (lf 104465954029718) (lf 104465954029718)) (lf 1071984270166999206) (lf 3162439)) (node (node (lf 2214830093) (lf 1163278) (lf 2214830093) (lf 2214830093)) (lf 12953575583) (lf 62129856946257) (lf 125357748158475)) (node (node (lf 106113677893785) (lf 7305793440084505690132) (lf 106113677893785) (lf 106113677893785)) (lf 1712325) (lf 17114833147) (lf 7084387479601361141788))) (node (node (node (lf 10134610055) (lf 114358336749576) (lf 10134610055) (lf 10134610055)) (node (lf 105015240155279) (lf 114362363281476) (lf 105015240155279) (lf 105015240155279)) (lf 139652943757470) (lf 3211535)) (node (node (lf 5838675991) (lf 9445615748240659480588) (lf 5838675991) (lf 5838675991)) (node (lf 16711688377) (lf 127555966140476) (lf 16711688377) (lf 16711688377)) (lf 132506789388457) (lf 3539287)) (node (node (lf 6936696433977169445004) (lf 8560172033800502018062) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115691421857) (lf 132507192107185) (lf 125354929586206)) (node (node (lf 10773348923201055637508) (lf 96767358402586) (lf 10773348923201055637508) (lf 10773348923201055637508)) (lf 7449731087) (lf 1153060609606910140) (lf 9298023798844391161900))) (node (node (node (lf 7379454317793297612932) (lf 129751499767816) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11216124835161333678124) (lf 129756331606096) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 6913040483) (lf 3490079)) (node (node (lf 10330428900450345598984) (lf 8560289126291302236172) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33539064504349) (lf 114362497499206) (lf 33539064504349) (lf 33539064504349)) (lf 62129722662957) (lf 3178861)) (node (node (lf 88521357615247) (lf 8707908115977032499214) (lf 88521357615247) (lf 88521357615247)) (lf 1613893) (lf 2007267) (lf 105565599039546)) (node (node (lf 2751782921) (lf 8781442897289941483546) (lf 2751782921) (lf 2751782921)) (lf 5704818709) (lf 2105473) (lf 9298239979323086733370)))) (node (node (node (node (lf 1335443) (lf 9298276037806919712880) (lf 1335443) (lf 1335443)) (node (lf 1044936280432255112) (lf 129753110380576) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 6376087579) (lf 141304359002337)) (node (node (lf 11678236815) (lf 6936669403027247153164) (lf 11678236815) (lf 11678236815)) (node (lf 103916265447573) (lf 7305793455477668479024) (lf 103916265447573) (lf 103916265447573)) (lf 1892455) (lf 3522871)) (node (node (lf 1286173) (lf 84671925010446) (lf 1286173) (lf 1286173)) (node (lf 7084401006900703232156) (lf 140752387571806) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 110621361578709332567638062) (lf 3449251)) (node (node (lf 53328528793629) (lf 127553281785876) (lf 53328528793629) (lf 53328528793629)) (lf 110514274869385) (lf 13872528070710125199416) (lf 6641602571436743295004))) (node (node (node (lf 13221666949) (lf 8707529810309797806088) (lf 13221666949) (lf 13221666949)) (node (lf 129754184654988) (lf 114361021104176) (lf 129754184654988) (lf 129754184654988)) (lf 53332690001951) (lf 3383707)) (node (node (lf 83418980840616371454885892) (lf 8191147079233580695564) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543145) (lf 130853695766576) (lf 4362543145) (lf 4362543145)) (lf 62129454243941) (lf 3195211)) (node (node (lf 4093878293) (lf 130851414065166) (lf 4093878293) (lf 4093878293)) (lf 17114325179) (lf 62129856716849) (lf 123155503644696)) (node (node (lf 864779649745649816) (lf 8781541973183208931348) (lf 864779649745649816) (lf 864779649745649816)) (lf 1613965) (lf 8389615725) (lf 1008916278163537948))) (node (node (node (lf 13356032135) (lf 129751499767816) (lf 13356032135) (lf 13356032135)) (node (lf 131404458745999) (lf 129755526299716) (lf 131404458745999) (lf 131404458745999)) (lf 6510338081) (lf 3391763)) (node (node (lf 10671546515) (lf 8560181039900245147660) (lf 10671546515) (lf 10671546515)) (node (lf 1414197357364871227) (lf 108864805060676) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 9150666052579048063144) (lf 3162463)) (node (node (lf 18144022454287) (lf 8191246159524894654478) (lf 18144022454287) (lf 18144022454287)) (lf 106115557171377) (lf 141303419347177) (lf 98967589650476)) (node (node (lf 3154452519) (lf 114359544709146) (lf 3154452519) (lf 3154452519)) (lf 184725470322766) (lf 70927023726687) (lf 9298276000423524368428))) (node (node (node (lf 122891) (lf 8781713103371979554824) (lf 122891) (lf 122891)) (node (lf 132503030849709) (lf 1900648) (lf 132503030849709) (lf 132503030849709)) (lf 126459139874978) (lf 3309861)) (node (node (lf 88520954912905) (lf 8707908114877520871436) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738221977629) (lf 122059079008326) (lf 35738221977629) (lf 35738221977629)) (lf 13429788191944845590572) (lf 3342701)) (node (node (lf 122606352326807) (lf 6493947549655459119124) (lf 122606352326807) (lf 122606352326807)) (lf 11953940565910645915652) (lf 1859795) (lf 14228717652)) (node (node (lf 3825541129) (lf 108861986488346) (lf 3825541129) (lf 3825541129)) (lf 117112082825364) (lf 70927023841345) (lf 9371954901322555981888))))) (node (node (node (node (node (lf 90119) (lf 9298276011418640646208) (lf 90119) (lf 90119)) (node (lf 89464347826477860678582280) (lf 130852219371546) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1540282755446358038) (lf 70927023743041)) (node (node (lf 1206988891270258698) (lf 8559928838321111941132) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 132504104607917) (lf 129757271130206) (lf 132504104607917) (lf 132504104607917)) (lf 7047258181) (lf 3522863)) (node (node (lf 828750302635278484) (lf 6936642382528994508814) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 33538661785629) (lf 8781650087062056714310) (lf 33538661785629) (lf 33538661785629)) (lf 1135039063399366828) (lf 3342703)) (node (node (lf 122606218076311) (lf 8781343814799604269076) (lf 122606218076311) (lf 122606218076311)) (lf 1630279) (lf 8389566517) (lf 123159530176596))) (node (node (node (lf 4630585349) (lf 76974940848136) (lf 4630585349) (lf 4630585349)) (node (lf 33538393350157) (lf 8560136014899087638560) (lf 33538393350157) (lf 33538393350157)) (lf 6107602973) (lf 141303419248833)) (node (node (lf 10134659219) (lf 87970325725196) (lf 10134659219) (lf 10134659219)) (node (lf 516153) (lf 7674737344151785357360) (lf 516153) (lf 516153)) (lf 13208337187768711561254) (lf 3547567)) (node (node (lf 1946378261) (lf 87970459942926) (lf 1946378261) (lf 1946378261)) (node (lf 4362592315) (lf 140753327095916) (lf 4362592315) (lf 4362592315)) (lf 131957436235950) (lf 3416479)) (node (node (lf 10625756950164884652056) (lf 7305703368091958116372) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 936859236700815496) (lf 1153058410180968632) (lf 9371720694350722990108))) (node (node (node (lf 2617368583) (lf 7674566185375712411656) (lf 2617368583) (lf 2617368583)) (node (lf 26941189316623) (lf 107764756545596) (lf 26941189316623) (lf 26941189316623)) (lf 105785658228184424664121374) (lf 3178765)) (node (node (lf 7822122132367603810436) (lf 103363488743436) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120639513) (lf 8781695110963702595632) (lf 8120639513) (lf 8120639513)) (lf 66527500738601) (lf 3293521)) (node (node (lf 86322065875085) (lf 8560081961807954444302) (lf 86322065875085) (lf 86322065875085)) (lf 35738221944865) (lf 70926084153425) (lf 105563585773596)) (node (node (lf 1008911880453062808) (lf 130851816718356) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 7449747535) (lf 141304224768237) (lf 9298185919634883772444))) (node (node (node (lf 1188972293469052934) (lf 103363220307976) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1450033) (lf 127556637229126) (lf 1450033) (lf 1450033)) (lf 70925010214945) (lf 3326229)) (node (node (lf 7895918115861830975622) (lf 8707800028486463782924) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 137451705688218) (lf 129755526299716) (lf 137451705688218) (lf 137451705688218)) (lf 7449976939) (lf 3359079)) (node (node (lf 17044242358287) (lf 122055320911886) (lf 17044242358287) (lf 17044242358287)) (lf 106115288670369) (lf 9445818464107209818288) (lf 131952938975276)) (node (node (lf 11745419427) (lf 130852219371546) (lf 11745419427) (lf 11745419427)) (lf 14430150867) (lf 140204578824415) (lf 8412580087702768582708)))) (node (node (node (node (lf 286739) (lf 1080989268317175908) (lf 286739) (lf 286739)) (node (lf 101716705222793) (lf 96767761055776) (lf 101716705222793) (lf 101716705222793)) (lf 122060220809366) (lf 70926889525345)) (node (node (lf 9961448981879698046982) (lf 6936642381429482881036) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1080969475564880044) (lf 130857453863016) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 130307766132933) (lf 3326257)) (node (node (lf 85232590957989897477251082) (lf 8559955861018387841038) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 139101174472891) (lf 130855843250256) (lf 139101174472891) (lf 139101174472891)) (lf 62129856929839) (lf 3391859)) (node (node (lf 122608365592719) (lf 96766955749396) (lf 122608365592719) (lf 122608365592719)) (lf 98531217821735768159698950) (lf 16712114389) (lf 136354475212896))) (node (node (node (lf 172037) (lf 78074452492296) (lf 172037) (lf 172037)) (node (lf 7315365933) (lf 122056528871456) (lf 7315365933) (lf 7315365933)) (lf 1567320846489043028) (lf 9482770504547611443392)) (node (node (lf 945840594210685075) (lf 107761535320076) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1515671) (lf 114361021104176) (lf 1515671) (lf 1515671)) (lf 131407143526599) (lf 3260741)) (node (node (lf 18143888187405) (lf 107761669537806) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228243487) (lf 8781713156148537688168) (lf 4228243487) (lf 4228243487)) (lf 1974385) (lf 15033171979)) (node (node (lf 123705863954589) (lf 7231970434992514236436) (lf 123705863954589) (lf 123705863954589)) (lf 876623) (lf 8389615675) (lf 900818891990007836))) (node (node (node (lf 10134560903) (lf 9445453616455050592264) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567662002214) (lf 129754989428796) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 123160269340830) (lf 3293453)) (node (node (lf 7822230220957885309060) (lf 107761535320076) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711622837) (lf 108864268189756) (lf 16711622837) (lf 16711622837)) (lf 132506789404841) (lf 3424599)) (node (node (lf 103914654638229) (lf 8560136005003482988558) (lf 103914654638229) (lf 103914654638229)) (lf 96718788228421268288176160) (lf 111225898279995991999184944) (lf 131951865233436)) (node (node (lf 6778363945) (lf 9445795896623801139220) (lf 6778363945) (lf 6778363945)) (lf 5302181903) (lf 141304224653501) (lf 9297969755648862617644))) (node (node (node (lf 756688309476966532) (lf 8707800026287440527368) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 62125695688745) (lf 1704016) (lf 62125695688745) (lf 62125695688745)) (lf 1153045214564843680) (lf 3195163)) (node (node (lf 31338296188949) (lf 129751768203276) (lf 31338296188949) (lf 31338296188949)) (node (lf 35738222026781) (lf 8781650085962545086532) (lf 35738222026781) (lf 35738222026781)) (lf 1941613) (lf 3539303)) (node (node (lf 52231030431759) (lf 140747018862606) (lf 52231030431759) (lf 52231030431759)) (lf 9445602264933595545760) (lf 811091) (lf 13423247412)) (node (node (lf 15503515783) (lf 7305703371390492999706) (lf 15503515783) (lf 15503515783)) (lf 5704933445) (lf 1153061709118423230) (lf 9298185932829023305780)))) (node (node (node (node (lf 1204357) (lf 9372026976508780085344) (lf 1204357) (lf 1204357)) (node (lf 1044936280432255142) (lf 1310752) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 745555) (lf 70926620958785)) (node (node (lf 95668115988614) (lf 8191020978444014092300) (lf 95668115988614) (lf 95668115988614)) (node (lf 4094074901) (lf 140753461313646) (lf 4094074901) (lf 4094074901)) (lf 1099005867797004484) (lf 3408183)) (node (node (lf 102265185861787) (lf 6936669404126758780942) (lf 102265185861787) (lf 102265185861787)) (node (lf 139101174472877) (lf 127558247841886) (lf 139101174472877) (lf 139101174472877)) (lf 61030076833839) (lf 3375481)) (node (node (lf 8191210140627843072142) (lf 114359142055956) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 126457260597382) (lf 16443547861) (lf 6346382606463792283672))) (node (node (node (lf 10000343173) (lf 9445372551661757775880) (lf 10000343173) (lf 10000343173)) (node (lf 130304812916909) (lf 140748226822176) (lf 130304812916909) (lf 130304812916909)) (lf 1826911) (lf 3252619)) (node (node (lf 83417800140907063963435012) (lf 7305703363693911605260) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362543157) (lf 122057602613296) (lf 4362543157) (lf 4362543157)) (lf 1071984270166769830) (lf 3211591)) (node (node (lf 4093911069) (lf 122055320911886) (lf 4093911069) (lf 4093911069)) (lf 17114341567) (lf 62129856946225) (lf 1080980466318344259)) (node (node (lf 123705863938201) (lf 107762072190996) (lf 123705863938201) (lf 123705863938201)) (lf 1941713) (lf 16980598971) (lf 8412553052910864777244))) (node (node (node (lf 11208351879) (lf 1114120) (lf 11208351879) (lf 11208351879)) (node (lf 131404458762415) (lf 1605700) (lf 131404458762415) (lf 131404458762415)) (lf 1843297) (lf 3244303)) (node (node (lf 5838725143) (lf 7674737324360576057356) (lf 5838725143) (lf 5838725143)) (node (lf 12416524441) (lf 129754989428796) (lf 12416524441) (lf 12416524441)) (lf 136904835899561) (lf 3195229)) (node (node (lf 720662262378037388) (lf 8707745986390446866446) (lf 720662262378037388) (lf 720662262378037388)) (lf 106115691323553) (lf 141303419363561) (lf 13423149096)) (node (node (lf 10773348927599102148612) (lf 103364428267546) (lf 10773348927599102148612) (lf 10773348927599102148612)) (lf 1712209) (lf 1139548161054703804) (lf 9371810775139363586092))) (node (node (node (lf 900812294652502150) (lf 130851011411976) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11216124835161333661736) (lf 130855843250256) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 7181492323) (lf 3277089)) (node (node (lf 88520954929301) (lf 8707863078881247084556) (lf 88520954929301) (lf 88520954929301)) (node (lf 68723570860085) (lf 8191291226307494019142) (lf 68723570860085) (lf 68723570860085)) (lf 13429788193594314408036) (lf 3195245)) (node (node (lf 105014166282395) (lf 8781695092272004923406) (lf 105014166282395) (lf 105014166282395)) (lf 1459221260487139394) (lf 2007251) (lf 138550948364346)) (node (node (lf 57727112241161) (lf 7231970438291049119770) (lf 57727112241161) (lf 57727112241161)) (lf 117112149942421) (lf 70927023841401) (lf 8855446067257749012544)))) (node (node (node (node (lf 89070240841860) (lf 9372063014101892137072) (lf 89070240841860) (lf 89070240841860)) (node (lf 1417261) (lf 130852622024736) (lf 1417261) (lf 1417261)) (lf 6510305365) (lf 141304359002305)) (node (node (lf 95668115988614) (lf 7231817308207136849932) (lf 95668115988614) (lf 95668115988614)) (node (lf 103366442524820) (lf 107763951239216) (lf 103366442524820) (lf 103366442524820)) (lf 61029942616135) (lf 3440955)) (node (node (lf 18143888236557) (lf 8559982882616152113166) (lf 18143888236557) (lf 18143888236557)) (node (lf 9298023808194401697964) (lf 129757942218856) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 140203907735783) (lf 3506553)) (node (node (lf 53328528793625) (lf 129752305074196) (lf 53328528793625) (lf 53328528793625)) (lf 128106595147913) (lf 1693423836756607032) (lf 6862963500321660567580))) (node (node (node (lf 1105927) (lf 84671522357256) (lf 1105927) (lf 1105927)) (node (lf 1062952877965025420) (lf 1441840) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 69825364451415) (lf 3178761)) (node (node (lf 117108257235091) (lf 8560081960708442816524) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362543129) (lf 140749300564016) (lf 4362543129) (lf 4362543129)) (lf 57731273498665) (lf 3342667)) (node (node (lf 4093878285) (lf 140747018862606) (lf 4093878285) (lf 4093878285)) (lf 12819226783) (lf 62129722695761) (lf 92369446043676)) (node (node (lf 1008894837821505688) (lf 9445624759837960749076) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1941645) (lf 8658067565) (lf 1026930676673052700))) (node (node (node (lf 1122313) (lf 130851011411976) (lf 1122313) (lf 1122313)) (node (lf 1071961176731410598) (lf 130855037943876) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 70925010329681) (lf 3522835)) (node (node (lf 14429642899) (lf 8707754992490189996044) (lf 14429642899) (lf 14429642899)) (node (lf 105016045559963) (lf 8191246189211708604484) (lf 105016045559963) (lf 105016045559963)) (lf 8855486620552901755048) (lf 3211615)) (node (node (lf 52229017165851) (lf 114358739402766) (lf 52229017165851) (lf 52229017165851)) (lf 106115557171361) (lf 132507057856689) (lf 102266124582956)) (node (node (lf 6912548903) (lf 1261594) (lf 6912548903) (lf 6912548903)) (lf 1513271053890756686) (lf 14093889002893577273406) (lf 9372062976718496792620))) (node (node (node (lf 221195) (lf 6493893502061884063756) (lf 221195) (lf 221195)) (node (lf 106114751783081) (lf 1933420) (lf 106114751783081) (lf 106114751783081)) (lf 1876069) (lf 3424553)) (node (node (lf 101715631349909) (lf 8781695091172493295628) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723839311925) (lf 127556637229126) (lf 68723839311925) (lf 68723839311925)) (lf 13429788193594314358828) (lf 3162479)) (node (node (lf 105014166282383) (lf 6936669407425293664276) (lf 105014166282383) (lf 105014166282383)) (lf 14295834821) (lf 137455329886418) (lf 15302459492)) (node (node (lf 7046897705) (lf 114359544709146) (lf 7046897705) (lf 7046897705)) (lf 134154714497172) (lf 70927023808625) (lf 9298185939426093072448))))))
set_option maxRecDepth 524288 in
private def p19315 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe3e03f8b9286f30dc41bc437d86e20df21bbc37106ed0dee1b8837a871b0dcc1c7411180fe0442087c07f021d0e261b9838887170dcc1c6410d80fe043204ac07d0129023e03e808e812301f4048432786e60e2a15bc327056d020e03d8082810f01ec043408980f60222369c14118211a9e57b86a187862ffa052c6a701491a1e35386868d331c7434c46718d4219c2333c6a10ccd196e350865a87671c941d940138e4a004a33dc7250cf51af637286d28d771c9c38746358e4e18d235cc7150d71197e391865e8c671c8c319469b8e461bfa34bc7230db9162638985888ae31c442b844ed8de613b21d9c6bd0765197e35d83b285531a6c154465d8d2e0aa2052c65f014918d632e80a4802718d400946338c66004a5a7c3cf00fa2d3a5c1c3eb1751169e16c85a68e07135c5c146e18e061b825c7c07b024602845c780888e0b1aac320427f81fa30341078209175e09fc0de46e384a20ad2248c6e30e09123624684910afd09fe5d7835704fe0ad402a8096984b03f46124c3386ce30a2618c02d0462122431b4c2f80fa190432a8063012203a40ad81be9853013c6144c2d86ae095c1484c2b893a137a610c07b184130a602882b4984b30940634c2789ce1472612c01900dd308e37c84f89843008461046458d421912610c3dd0d8619240414079842601de03b801500f1307e0218bd6983b015c12d809a98370b2c0624b13830a0ad257bcaf707960f345894c19842a0ad234ec2a90d4e1a72337c7250cdd305e1d384de9827062c6094c158c8219263928648959b16fc56646d98db21c0c3574c13980a0452451c13f025a228a608c17517c51a2e0108203010a1a2c13b4bd980422f62607c3f5138d30360268c0b806e01ba604c5e304ba14a2172c33b05c9301e2e284fa8dd31c74374468f8d421a3a387c70f0ae1301600c80988ceb1b9433a4c03805a120c31b46f781b22ec233bc6f70e4a1b0a330c17917c501a6392866080cf01a400080668357193433b81aa8cc71c54331466d8cda1c8c35446cf8e3a1b3a12fc1e304bd19e63508678980306045ea4af797fe2bec1e88af697ff0f1c1e28b0697fb17a422845d78aea15e42eb4bfb8bc214a25fcc5b705c52fde0a1811497eb03f40384bf381fe0ad25f8c04d01352fbe0c58be28ca31a8432846778e0619da5f6c66b0d011b5e39286d68d331a641544beb83e601ba5eac46917a92fa65b5843297cf04dc2194be5809a02625f1c0a902292f86010808497bf0ebc5e34bdd89562f6e2ac852697b3020c32386490e461c943368641021a00240324bd7804201922adc55b0a512f562f0845097a700e403a4bd18b9217342bf4bcf80a60e741cb4bcd83f62dd25e5c0591793060404c4bc7978202125e2c5c5046604fc27d8b45010d2f0e1ad836b05692f065a284fa977f11945174bbd878e2c6a5b9c02104062dca5ddc4ab07360e5a346c6e30d192ee636486db07b60eb42184b8b805a2e2a5dbcb41072d2ed610a810100e92ece03d8029025e020a5d8c07300e20b5c0834baf82f605fc15a4bad83be2cd25d5c02901122d1427c46fb8dc61bea5d4c0df081d0c4618882a0974f02a400f4ba5829e0ffa5d1c0630ca7194c391863e915304ac45446bf8d7e0eca5d0c6ab0d852e7e0168b9d810a2e6e1ed8b998ca21a843644b97810a192c03286438e2a190a2d4c5730b512e5639286f68e570b6c5af47298e561ca25c9c41d02d604325c8cb8901091aae39286aa971f04345c6cb470c8d2e2e04183791713194435086b2970f1ae438a865697031b7439186c0930304ac4c045a789ae169a4bfc3410a4d1c6e0b882a9170219ca38cc5b50bd51c3635186938e3a1c6a159c11f12fd065634987188323064415981948d4b04ac4bf463b8c761a92335c71d0cd51c2e36886eb8e161baa31ec63d0e1a15c2349c7270d2519fe351871d0cfd1b9e39586e68d2b03cc15486950cd125ee09a897a9473290c11888ac8b5f08cc51c42dd8b5e0b72365c72b0d95098e2da85ec84c3098415882628ccb02e435785d98e0619922eac5d90ae6175206dc0db170b0f9c2074b838b1a2df22bdc5790925126e0f4847b096912562b9857b07fd042624a85750935041608482af0209207616c858f0b551bc63fe88170c2a206a1b4c801103a17f440f435986d20d6415a46398c721bc237cc6f90d5b1c543564b818e3a1a62201c40f056617ba1fec3fd0aee100a341c70b0d052dfe06e8b40843b079425b421984320ab410e4b7d85b216aa5bdc2db0b592de623c84b496ef103c2bd85ee96eb00ac1118b73810a2dc6139868b8c921c943454b6f8132026c039807101c60cfc16b8b408c6f021432586370d5a0dea5b6c64d16d71c0c36c4b6986e21224019837a96cf009410080648cfb1b8c33e4b658492024a042c07b01092d8e0fc8b61808601925afc58b0b51024e03e809296bb084c0394b5b85ae085a5acc4070ae21b34393870e8d6b1c8c35a4b578a6e13e2348c2a90d221a56395869496ab0914297828c96a7006c5a8c4ab072d2d3e0248092969b191c5a5c7230ca52d2607d82b4968f1c8c3364b458df61b8c3274b43890a13e21f1c3e3080d2d060f282b4967f0cf42dc82e4967b0b4c0da81069677144c0f0824e9673079425a4b3781b6103a1a6c21104160ad215bc2b705d60d3259ac4750949) (ReplayFast.packedGroup 6 0x232e241837a8f8f00b465747b780923492194c223045a2a6a110c2250442232a06ec0dd003d09b624488fc811f01040474207865209b40ee8206887710ec1f147b18f8e1ec417b87b69adf0f241ee4d6d97420f726b5c02d17220de26b4c0251acf01040324d6580b60e5a6b1c0411a4935865a58b4e985330a403a4d5f8c8e02126aec4e7078e197a6adc54507bd156e2f0855a9ab3056c2274d578256106c0864b6d827634bc5b684309aab33e46a9c6c30d5632026a8c415078a0eca6a7c0490715038607080d900e135360168d0a9a9701c403981e316b51c1e328870697832f040444d4986c20a3a6a3c049064d35160bc844e9a8700e41ce871c9a832d242e54d3f822202f417b843498cf106c6334d3d8db210d2338c6710db534ee1bc86d9086134e607e803706ae0d841b38c9b1852029c2e54d3782ea2f9269ac251169134ce5cc83de9a63040414e80c49a5f00a409d80829a5b010c193467f97420de22f5c12b0b5300b40414207857a081a25ac5f10bd60aac2d4435183da12d20f3c01f03ce0ad2103c2070cfe0d4207ac0d3033e03d212ec25d02fe0272695c39f00a62d4240ec703103a0e12694c62f0c5a162c5be4cf380561214679463786e218da30ec5b50c3a17425c0c0590135100e2b985770892100a221cb810885349e1d786c507b934961e483dd19fe024a2f7c5b50bdd348e0158231010934862aa85269a3f0f1c29c83dc9a3b010c68dcc330a721ae437f4cf5826a33d467c4d1988c614ec1ec4d178a9e1c2468ac6e90d9e15be252856f080d3376021841519b90cee19d8be29a2706040e24c8b8ab2322a1acc05506b132b60118cac98870fe46214d11828e2f8a687cd0d173233e2686c0211a1704d40414d098cba0f6a631cc630c7d19860a086609a0f0db40bc81c29a0b0db41494d0398c61b02680c3c919f60f6a67fc65b0d9133f632f86c099f71b045a58bf299f311941ed4cf78a7e009465986ff0cbb19143644635802618d432e4ce999d20e2a261c3c309861c3a644c043004232225fccbf902351ae635c86c499eb2e6404144c38086020c323864b0d6a190c1c584c3183d33ce27c8cf1968a0212677cb99010933b620d83b299d706045d54ce9897e2d82344cb4b0d11339e25682b48cfb006403a41d58d560de2005c37b0d621acc33e864503aa002c0324ce583e60a32671c6e3031b063404c4ce1806612241be4cdf80920f3c0484cdd8832105c013832700c603541bc837b064e0e2c1f9847516b1336e5f2833f17e1336612480948e3b014c1cb871d07292d961ea8b6498f30fd464086d918f1335e35786b30bb2191466ac0b90012018a19dc33b023132060188c8099a7062c5f24cd187ce0ffa36fc66f0dbd1bde37b807088f707a423d81c89997013437187251995333e0ad8be2999b0ad4665c10118192d5e2738b569833083460c4cc987a2197a371c0990dc6026a64ecc9d01111b8e19f86e2998f0fac2084c7988ba31e2662c0a90231330e3208649184133060af841d021932260978c89195930ce1e68c32962706245894cbf8d3a1b5420383e3082e10c2078c0f1197b1a7436a4cbb81f20ad265cc05d056932de1e98165012132d60488b4d010532ce1008b60996301040314caf993a020a656c0ed00c532ae111808499530f4c0b580948b6f03142cd80c685cb16dc1724ca783022f92652cc1d175e2f92651c3cd093e0e22650c02d0446121c64fc085193b2e241bd4c9b818a031c2cd82a099330e2c122849d0a4d325e25a8c958afa103a649c1f300c932462a88c02990f088c0fc8c87183d033e1c58b87169d032606780170191323e11181f9191b2f8460a8bd68e0b00841008c750e0a2f5a645cbab04b230740bf817b175e0d341b3829098c3048c6304c89982a020a643cc1517c1321609d83f50e2931ce6398be08dbf1b7c2224c69807231a2641c04d035a05fc0bd85cb8e4a01ba2bfc5cb0afd32061fa837898ff18c431785b50be5174e30d85d285531bac1544c7d848a09ca63dc09900aa0ad2626c3d5189931e620a84309693040c5a44c778ca2020a63ac48706f531ce0168c1f18e3073c1bd4c6f8d6a0e2a636c6b70c92020a635c6b50c7d316662c8c6698d30e74029807098cf0284093810c98cb0374070801e98c72d2c0484c618142043262fc52f03e60a4262ecb9518b716fc2a184fe98b319b461d4c57803201c21c9c4ab07253156354841b0cbd314e2df854309f53146382837a989f30a40374c4d80822d92625c12b010d2eee5dd839b002a0e12624c14117c5311e1098290988b14b4229849d071b10141c6410f8836043a621c3f70afd310609d8029011130fe27d8c3d876210ca5c9c141172530ee1fa837c987317843164c3781f61c9261ac03900a60e740394111883602840884c33893e0e2a618c357186530860108082981703f46054c1184b2026a601c4ab0a4d2ffe20e871097e701040484bb584562f8207bc0f717e52eae12c809c975301040494b938152031a5c7c0850002024a5c5c4510b7316e419e82e296df09245a7438f82d60e3c57bc0090121147627382490a391c9e02c8bba8e4b082410782b48e47016404c471d809a2dba38ac07b17151c4e03d8baa8c6f00b431b471180522e3a387c3c318411bfe1e183dc8de70dc460146e586e230c236ec0371769)) (q (ReplayFast.packedGroup 6 0x2e0272ecd5d0d81396e37d84fc9cb302a40a380c69caf0d2c13b4c7984aa027419a828e92f704ec095897a856728545388c79132d04ce099812f0565063602a818c9cab0d841914e5380b21c8c0bd86e293f704fc09589fa9ca30f9c1fd4e4f84aa05fc04b466d990219b46334e4d969201da725c36106da2b6a528c22d14a139261b382110525391e07e8c0c97132e246404e45805a33be67783dc9c87118c427471d80d62e0406ec2551b36332a035cb8104aa1c8c026820f01ba01ac1cb839501c62d0206ec20f04262e0412a82510e462d7c026871d1c4e0e6424d80dc9c83013401b8e3f874a01ca71ec3c70a720f6271dc3cd1a5933a60218ce89c73385c6f64e37878a107432f4ce3809a338a5aec04d006e2d7266accd50865061604c81850dc538d629485db088d38ce0c580989c6301345fa4da388c2368a715c6491c5538be1bc8e2d97420f82715c6c31b4931ee6998082863f060404e42e7863e051417345798ae615e424b4baf975e31ea714c6c51bed389e07182b49c4b173c2f74e238a7636e2168c4871c29086e146828f05a2086a65dccbb189d0376026872500d603726cdc0f9181931661bd8ba11bed08ce1198d9a971f00c462c47cb87922e3a086c12b02190bd63e582f49c430f0c67c44c38042130a679c23119e534661e38d188a3b14dc28e4bc580f62f126e8c54b1ba137562348dd48b5f08ac2d74d31806e34c2690c2591a41387e0198c749b53009463a4c8586e2321261dc0311875160625e85809a9f00dc6d444bf879e353a23ac4bf08e9308e0bc8bd48223049c0884bad897e2eb22d3cc2306f516362c685a69c3b0dec5d08d6e9c37385c1ee4e1986c20a4a70bcba106f538561bd8ba11a3d384e0b981bc888b10542224e1180a62fd2707c3ed12fd2e4e01b807092ff00dc07e8b92899b25fc292447988f2133459c48cb8a7e232a706c46307bd382e1b887149c13010c6b94e0787863642702cba107b131e60988c788227051416f8177022530de7028071186e01ca702c051009e2d2439280769c0710545b64bf5806e2fd25c4cb89188138066e68b991ba537fe01c83a316b937f601b8c249bf72fc4070c0e117c937e61228ba8985f01046174df7878a11641ed4ded878a37b26fac041196d1bce11586f299ab0eb41ed466788ca009c1fa80ed02622ee4322866719a92fbe0a38bee9be71b5c5ca8431076213e26f8c3c70a6a0f72672c24519c90f2e1b984150796197a6f7c201004a36ea67dc3c919f633e26f6c46107b537ae1e48cf8999310546644de98a7e1bfa5afc04d18211a4e24b83bb0925160e21e8d848b0307842898b34858b160426382c50b390b1e34982c70b05161e2c3829a8c4b189416a8b5e9b0716146c14de786720b9a654c17d0306172a5c6ccff195104a609481391305043620d810d171a021a661c0210082330c0324599859616641514de5947e089c52545ab8b2216aa023c045008e1a626f1c54b07b916ae16785aa9bc30b3c2c882a099330f3c64c4ddf8d321a041274ddd826a376e09589d29bb3048c4ef4dd78c3e1142602c175180a2fda070c33f00e201cc07086f70202078c15a4dd58bca060c2284dd3826a021a6d6c0351b590af613982bd04e9136603884d900dd32ae0158caa9ba30f2402082031b6d373e0fc822304ed1a2634482729b9b11941ef4db9808636e437f4dcb859a0a7a6e4c05300e5371e12c8b8099fb33f41ec4dc5808a05840484c6398c6018a6e1c15b01d2070200dc01b09360e5a659c0251965370602983969b7f056c6dec0e908ae07126ddc3c900820f746dcc65d00c936de1ee865d17ad31ae37f865d183d2d860218b6118d630ca6dac04d041e08245d780969b672dc40434db182a208d40454daf815a05cc08a4dad82a2022a0a4c14917dd36ae0a78365064536a605380f901950436095810c9b4f34cc69741af835e1c8a6d2c4591b470f141ef4da186ca0d842b44d9f878e0f145774d9d80720e126cdc5c509ce2f02253c3c719022e8468c447583be11d42534317862e17525edc25917b533a601386c30d821b1435586b50c8633a41bd4d99878e14d41ef4d978a960f826a3c3cf1a8d1cb639685de919735b44654c9980922d2c35a8c9901250d1e1a382769b2b106c090810c9b27009c1bc4d59805a0de26a3c6b5169601246a38091080a35626c8c0430715363e115808498ef08ac5ef46db886631dc36d4d8d81d2071a6c5cb8d010536262e785069b0f152c5b94d8581ae0f8a6c1c2bb0b3d32e60108d7a80b7016c65c4d818a8e0f826bfc0410792191c3258b4b0c86024c04880651ae635f6069832f03ba0b0c34a4d7b80820f24684cd0900c535e622f8b1897372e6c041465380820f245f986531ae535de02c839486df0b4c1b74a9b878e14f41ee495585da1db2456c3cf1a8d1f8e1e483da8b07160c2cf45938b2617423e8c7d1090e12244ba47d192ae12144aa40c3872e104205fc0c3017e007a3e5c301060e0be43f1432986520bd43ce82eb0f410bd619482ef05ea1f323cfc04118c60192194c79f0f960bf43e8422186522a6c1104329865216bc456432986522302628c02718a235ca6bac36503851a1e34386ee9ae7009c0314d71805a0212657c3c901252e8e0208ba301252a6e1158328871f2d1c5a583d3071d23f632486c307b9) (q (ReplayFast.packedGroup 6 0x6760ce81a318c5061e3728135127e1f1a08cc6e5149d023e0478ad1125a21441e480b1005a010408c837b18a21aa43598b4b0c8a2ea40488d7d1acd046608c811d1dfd04661e4802d039e330c3cf812b02b62f8c4eb408f843e00b4047893902320dec3e386a90d661ab45a586450d8a061c51581d11095061e35986450d522d2c08e821f005a0d840c38ebd10d9046608c8a1a830f1ab436283611ade14bc0c3411994e6044c23f821f005a046404186490d861f8c6b7852f0a0e173c0e78cc308c621ea08cc14f10b60f2401681cf1d1a333c3cf41138dca2a32047c1130232023c105802d06f61ab436286b30c8a1aa45a5821f142a157c01683c90fc6115c1328e4306c6173c318829309ae141a132cd6719ca2ea2105c21f0abe0d841478245005a053c1bd86b30c8a1aa45a58ebd0d5a1b1442a83c90fc6025422b8ebe811f00b41bd86ad0d8a1acc32286a91696087c372808f109a28b40e8c0411ace0f246b7809303e62d52047c02d06f61acc32286a91696087c372814f06c23af4047886e823300b41bd86ad0d8a1f1c49181191265061e35686c50d661914354821f005a0dc403d83c90fc635bc0c38245051607cc6b3812b1bee118c211865f0a1e218441f88591846217a0c3c3c90d522d2c5d48856811f0d840a786ad0d8a1acc32286a916961b9401687e31ade115c297885d1962370c0474119825637dc4898661126d044e10f847f022604640c3855f0a0e173c0e7848b198600b404186490d8607444278efb108d0746133814f06c21d243a7873f0e8e136c3a882c10c2a16743868352830f1b9477c4119822611fc10f811d1c52157c28381d1039e3a340548be302320b7c187831305260a3c3b7820b042209942698eef0a4a061c7124e298dca2874372802d1c51044e372893f1dfa248c10f855f023a0d84149812b122602a46d7811306993bfe0e78cc29dfb1b9449d4efb88c61f8a49fc02d01061924361864d16d611fc10f893b0abe141c2dd85cf126624fc2318cd49df3073c661885c9d1b3a34016804100ca190432186ab0d8a0de4095842b0fc62772047c041011e019412281f3051538a60e78a7510ba04ac02089e500ca19843218e29150d3bde31f8c1e9d1b04ac41f4b3582ca337a385c49d1d19160e25f88ad19be2d3c0f08b350e16160a77ac71d14c528666718a189ddf094c7774ef38c921b0c6f54ef186c60a4a720c71d1c813bbe12b82b49ddb37ac6a6cb991a99144e5a78513097d3bae1a6828c9dd30d741484ee7810a1924361864716960f2460a8ee597e6067c3f1412f825e271a76fc5631dbd3b8e12c8a1e9dc338e45444edf86c60a2a76ec3c90d861b0436286491696190c6108bf3033632c25bec36d0ac6311a2f9cc7f1a522df42b985f28b4f139c24185310b4d3b6e3638df08df3122437c4ed9809a393c69a45e38bc613fa5bbc4ab0726359429284cd16ed14ce2df85329daf2c8c43c8d2b16093b565b5843498ab31546404ed380b6102c1cc4ed18a7e35ba75ec04119622f5c07481f3037a3af41444c638082318a72ece5d1be13b3e22b87e29cd739ac3764ecd879235bc67f80949d970ec42174ec98a823b1a743c0fd00f139fe2448e7f16d114ce2998e86982b2f8460a8cb0993f11fc64f4ec7879233ba678c0530749178e0168cf089c7158c25584e31aca178c1a64ec59b5e0d32761c4e70a6a13ea760c4e70a6a13e2271c56309c519fe33f83dc9d7f056c0e14dc9873e37225a8cb49189d08ce09f823283ab0fb40ea44e389562d442718d6500ba169415a85e384ae178c2954ebd82b609140474ebb8a4218ba6fdc11d038535b60268dfa9a9f05d40e1440d8a6a0f1c6b642a181ce10342bb83e71cda353c0a782a098fb07cc63e4eb99bee2c626c5c487163d2f0609d85bf178102ce05980629983047c6c5811f19812dc65b88d8e9d5f0f1c7574eb7805a232a75ac4bd0c7e1ad47034eb385920ad2758c4cf0ac92e3e20d8b8e815702ac1fd45218a42148c26e46719d4e19c46334eaf89ce146a733c5351ccd3ab60a6808a9d57320436c8ea69d3f2da4244822f1d3d3aa604c8019018a0b240de4ea788360fd409384309b07360c6d24ea5809a307412e8b4900e139d65a48e749d47329c5434ea182121e4a74fc5c51cfd05fe1cb8723095a05fc0bd8e4d9832393274ec46307c13a6e2e2812d08652eb6021802700ca34b41c58e0901aa2eb274cc67709fd1be61bd86f909f93a5e1f38b3701893a561b886b519ba197a749c4e7079a197a5acc4e7079a0eca1f9c3f307de2d62748c6bd080d335e01380ed19020fd40988cd69d1f0cdc2f84e8d848a14aa745c4b107312eb61f1870b17593a266938a7e9d0301fc7404e8789ce13ea61fc2290b8a04dc61f40b3816618ca38bc147198918f631e87169d0b29bc741ce7b14fd3a0620d8d5c9cff1ac437d84fe9cfb38145b44e7b9a4e28fa733c4891ccd349e2a28d269cf3360c1ee4e778d562da273acc1900dd39ce64089c49ce314f45924e6f82a6022a736c03701f2029c0634e6b8d7a0f8a734c0d90569039e07c80a701cd360e5d08b68832b06546c14d2796d200cc24482250d5a349c2d34e6789ce169a732c53f0a6a2b1a597c53d0a962cba731c66d13a12efe2308bbe9cc332044cc4ce7873e1b746738396980f08a46034e5f848a) (ReplayFast.packedGroup 6 0x332a097c2511ce9041e08c812f020e0dd40aa871d0982391a0aaca6f133204bc1ba810702aa0e945af87231ca60d9c03581ed043e0a4c2b0817502b6081c33689e6840f129c54141ed825e0dd40838155074a329c391817502b6266453d8bff13bd05560978b5f042616742af8155043e1c34528883f0526129c1168e4a82af3b64026809703620a420aacb89133104ce09f86a4825304a409189f8825f0464099821f17e209540838375009a055c04c818b025e1c741d282130abe3034149810103da11fc6ee87c6825f055c099836316be0554537821f16be081c0978a7c840f084c2af829306ba338a0aaca51107e055438641578266087c1b18bf104aa041c016837516be055c38e83a50d4e084c2af8c0d052604040f6847f06f61ab43628a6f177e0f6a0abc2b306c6041c5af8bbf02ae081c53e4157873e1a9c6a683da82ab0f1c6aa4133858a013404c818b056e0d8c5f8810706ea0e94035871d026608dc0ab4133810204cc0aa87c70e7e1d0413e874f098a29f2162c2b706c600b45af8a6f010a19243618ded177a33bc58b853916350ade5f88255005a0134109855f05c602640c582b7046e0a4c1ae8157193e07b20abc08112f6055c3a042b785c6013404c818b031a041c1cf821306c62fc412a825116be3334170855f0102099c537813302aa1d143e3874104f61d1c15a82b708e611943a542b788fe1cfc2fa85a509ba1d4425c82c50aea1c84152863b056e1d0a238cd9b19990b8e5af8363020e0e7c35382e286c7041c1ba879b0e0628543d7808106ea01343c287b91c8211c404c818b06c6376c0ab837508e60ff43c087c088e328541ba847106c61ea23dcc7030f5e087c2af829306ba1ee421b8a188f731c0c3d7821f0abe0a4c1ae8a150f0a2fc412a825108e20d8c3dc8d9b05691ee61ba87a987fa1e043c34703820e0dd4381879b80d61302053c0a719351e1611b87a88e072fc406e87028f030fd44c5470397122622282cd4d1c41130610983a485c729bc5df8b9e820f041c17184bd841e013404c817b0a090b8e08380771db22fc208dc11b022a051417140b58fda1efc05a880a820f041c5af8bf10f3601ac10e828114fa1e043c184bd09821dfc38187848f37041c1ba8b5f1c821e6c53e8a6f025f00b424382d1025e1f1a3cdc10717e228543cd8a1a8f531584778479b805a0b4477140f981f201c2103c02d05a2121c7704107809a084c03b81071c9e34d40838ca7042601dc026819916ba12ec372805f012e05d40d881b3035a311c2af89c514ea2814091879b0f7a1ee46bc82070f51041e3728a7f0426013403b8b5d020e0262389c23109ce14c438947bb846229a22cbc7bb0f8617f43e24505809a1b8a272c2ff0f490b6e699808485a708c4427410781b2157c08382d305b60a4c28284e4892f165c1fd857d092d213e1168a4e82bb057457b8d94909732144e1484799021abc5b585d907ea19b40508ea702b636f405c483f845a2b423d7c22d14211dbe64289988e570a5c3d741eb87860f6a0f3c1e703d60ad2386c22d13211a56116892c811f321404789988c4b0f0c1ed86c30d8a1924355864318e50c3e095838e811f29f408c83b7061e046449a808f0c4a1a54537802d010a1924361828d1bd628a234ac213006e3722312c55f042600dc07e806f007e372401680850c8e2d2c6188c47048a2d3c04983c915e90c4e3958625038d0c3e132831314dd07761618041175202440ee830e862724d404780b10626215a0f6c0370a0e189426e81ed19751676109855f046e38622c1c14f06c2071a26dc4630b82335226bc6ff0786381c5d6850b1d29134e11b8d88889711fc615428d805a021432586ad06f6192436186470d6a2d2c6b58ec7051a1f8a189cbe1005a3b9c6bf430f81a60cbc34a408f845a023a132c3b70231023e08c83b7011d061e05481410189023e0c38265011d04663728a7e82270e7c1ca408f830e023c08c811314990a3628985828227044c539419d81fa00dc03b8cf100dd044e0898a310792087c016814f01fa0d840ce81bd038e083c0ad84570fc61b0c36086ab16960de466f809501220fb4122803f1cda0a3c2b08a6708d6060c2258b410731046610f8213061e2b441e481190abe289401b802d01fa0a340378245007e024c32a86490d56020c1bc811d07da3092187c213043e1b9418783130abe386450a4313806e28b40a780fd06c20a2403781bd00320144027833f1a620ad2187c213043e00b4189855f1c320c3c3e3808308fe192428386c30b9e1f8c1b1c46314410c3e109821f0626157c70c83c9005a04740958363061e1b0c3f1846309a6091476f8a20861f0474109821f0abe3864355837b08fe141c2698245051627441878cc489a702540ad8be313a50d8e32a8b4b0d561b041bc842b0fc50c4e18982130dca087c01680830c921b0c6b7852f1c322872189c213043e1b9408e8a33033b03f41b08e19037a0a24297815b048a3b320c3c19d1272061c4a6419d811e067449c420b9c5a0dea0cec037043e1b94109819d124a254407e855f00de30c4149419d8dca087c109893b0abe3864491408f8626023c1b18a73033a00b4105419d833a216a1b1c9390627023c1898ad1005a24b41058851033b0f240168edd033a0f6a189c18704cb3bb4537420b9de6020a0d1c3c91a1d)))) (q (q (ReplayFast.packedGroup 6 0x2e5c0428cef0c8e192c32486b50c861b0c7038e3b00c60f6c28580d50586197c07983e5087219a43658406814b0044052885681f33a0436040a581f20ef405240f9879a29bc68788b2814b295c02180f9079a0e1c0088375004e029401d8107077e047c68e846519f21b0c36086c50dae1aac35a864306f6381c032847f093a07cc1ae8a4f151a04dc66e812f0866170454a411f814a0efc1ba811f14e9029605285051165041601d810681f3285c53781230022055407c815f00660b44008885a81f3041407c8157877a296a082c0f9133a0dd4076810482ab29bc091815702be05544cc41578362055c0c68122836329bc0ab8123004e335c0d886ff1b721b0c355837b039e267c11c855f0ecd06c65378cd7004e010c1ba83cd070e004429d8cf90d861b0436286ab0d6a190c1bd8e0700ca11fc24e81f3025e268a0abc12314de055c1ae83bd1325055e008835d0a6a055c02186ff0cba32b20c6c011077e21d20afc01102af0ef44294155879a010c65686430d8a33e2097c563182d048e09180ea8253346433b85328247285c4598c89133103ae0088856814b04a409188b1142a01ec02180b100660f341b98d0d026a1f1c38a86470c96122c24083ef0d6a1a5c32186ad1b2238ec03180651d2a337428a80eb039a13ac1f986330ae21174052815f088d04a60918a15116232244cb41238022215207cc02501f104161c38105074e1cea08fca6f14ae0ee4080c6e5116503e61008b6081c3171456d40dd802221a205bc7971b961e7205ac5950549025e1de88b280d70efc573404b883a1b7c6304011898200441de804b00220ee405a40118096037404b81550e3a2bf402580dd012e1c7446c804b01ba025c38e80b700d628a438e89fd08c200ac008406b8096037404b806b0096037404b83a11de901ae035804a802310740af811f00f60f4466080830022191c32486971c6e1b0c223850d1b4501ae38e806b14a503760aa80370e3a01347278e4704fe1c941078c830541025e0258155012e23ac0258155012e28bc0258155009a06346ff8097162e037468f86c30d82192435a8c330002342a06ec18d0742025c025815514e1025e50b818d016e03e41d0804d1bfe10dc025871d16be11b404b821d01c1025e025871d009a2d7c6cd8097086e11b40c980e1056212da04bc0dd012d03e60268dff14f902de026804b016e0402070c49f14de11843c540b7841e01340c240b5809a026c01b871d009a094412a847104261c941d280f8809701340708e4f009600d425e812e8097012c0358089876a295a025c5fb133202d401c863b1166013404c802f009a038472782071a6e127c1e68ca716be056c0bd8c830e4a172c0748b4902ae06c40d981db04a214bc144821f04fa0a040948a010142048c38884c501120ec432786470c96192424886b50cc61b0c28c8ca3186602e405b83d90662012c21d8295197904a610f8bff140a158411b85030be22824094845f0b2d0a0603d849f079a0dcc273848509f21c4c37a81230d6a1a6c7498ca30a3210fc500427d84fa29d42b082370a0614045bd82e11b962b4409c82970f621e6426387b284fb1214389812313fd02d610380e1070e0e9431d806b009a02d44678281012e09f44db4281893e0e1c0268e4f00d62d7c1288b49096e01dc14088110a72295213ec04d01c2393c035817b0e4a01dc5a481b1035a09445738289046e372c52381390e5502d624f83cd06e60e1c653806b009a2d7c27784e70a62169c242810909f2203c3ec880d0e6a1bd4142827d096e12cc35a869b1d2601dc04b82ad0afa15d46518519035a1004151843f016a26e2070c66d077206346a180e114c9103624d81c9192a0e62070c66d077a0e1c3368207006a01341d280e1081919b6336806b0742295a336c66d1165119e23383de8cdb19b42fdc06b0bf6295a336c63b14de14e450b86ff0d8619245d989988c77081c53e45fb9a862992262c71102460ec426243a180720e846b645a7846222ba262c0890e0e146a1dbc009052e02da1b1c6490d86368c5714207809a37fc0c6c06b14ad041e11a8e6e80d7169c0358107076e06341038b5f06c6083c6718a9316d21ab436284c5077229da1dbc0371c8e05345f8827901150d8e1db806a820330346cd81010dc5063608383630b4e081c1ba810906ba0ee45b486a90912139c035871d06ea0dc45af8e41041e08746718a71199229cc531849f0e7105560c681548b4f01ac10983b79b360552097c06f1a6a2fc2035c107077204bc02683b71c9e041c01a85a704a217ec0358b4900dd17ee1288035009a393c1ba8e3f041e2eba2d3c107076e013401a8375170236d471f412f820e0edc01a804d1c9e084c03780fb025e2fc2262ca1f151e2a2429f8da2876f0edc260cb5f15010ede08383b9020e00d401983b706c62da43548b4706ba2f940ad899714e6169c10f822f01162b440a58c6713b911ce01982d0881b01345c08097074a1bda1dbc36314de2da435686c50d62124437d84e70912041c1098035009a01bc1e3853505c60f6427b821f01162f945f880d9048a2cf461382930bf6158c2328a2086c7081c53f435d881a2da2171c0331ccd0b165d08e1e82ab05545f842b79c3e23b2159c3c7078a23e2083c1071165081e08381ed877e22ca083c6e514fe0edc083415584aa) (ReplayFast.packedGroup 6 0x316a3f2cb8d1b490b3e0f182ce85b70f2416d47e198ee1f72306c813102a18343fb47df9a6632aa315c51f0c551f766c78b991ab51f661b284c6801b2d2c273865f001a2d923ebc22319dd1f5612c828e8fa7173c2ae85068bfb0abc15581968bef17f43ea85f70fa517f630185fd0fb915c63f087d70c1a1f7a1b4c57106d21f5a27bc3b109ed002e013800a8f9f028420d83f519021aa43578b470bb22dac69f47cd899e2ce23e5c3c9012233fc6f541d18d5a1b1435986450d522d2c0e847c58002340a3e1c459082a33f237ec559042630b403846f584562d5c37a86fd169619445b280011b1d1f0622c8da68f7f014c1cf807483a736fc0e947bd8c921ee622b8c2e89af37dc35a84d68f6b337c67f8de88f371e6c453469b8d521ab46a386c508ae07aa32bc0410c32195c657468f88ba064a02ec05d09620e5a13ac2490a8a1bd437e86fb000e1a6c34786c70a3a09d43048d988f67171473f472984622f822efc4631b01164629f8a1a8657154c5fd42cf867e39a20d2c1a50656182407985df0e5219a2151c591059e0a8a061c3e701851cb62e28ec28d7f084c6e4407180e201440278e4c80e301c4039820d169116c61e483c71115110627383d50d7d025624e870c808f09241ea8518800f0f1c37a869b0dfa1a3c5a582490a3a2d9404a8275057a0cac0038441008e16c4396450d809214323d8ce5f16e51dde0108cee8cef1dc4175877689eb19dc6ad41cf804e13d40e78dba8f5f0104628437d805a2e441be47998f3222ca3d6c89f024e224219ac335066e11523d2c5bf0f491eae1128a388f5300d404546278c4e15aa3cdc231143919b61e4866c8f33088c51c467182d619c20f7c3f5130507a60f481ef003d1e2e54c813f025a226a238c8a315a5116e22d84708917017474541398272229409688c8827304fc5264133827204ec09941398272122a3c2c13b135d17062e08acd15ad1e0619b8eb2827304e409e812d111904e609c81328ef704dc11785c507211c460108c1480af015c04c45cb8dfe1ae445645a7882a11642e5407780ee169c60d87108edb008476e430d809230cc29c830c8e270f3c38947518a163642067c049079e033a0d5cd0d026a06aa37cc39b0839184e1e486a90d5a2d2c35a86c519be22b421e83da8b970fd45b6457b825624520ecc1270b95074e0128060800b076400281d28aeb0efc53f4573820a292a25bc48515c9104e2b9857a87f71b5c5ca84b687232da41c886af07622fa21c8c0330df10d4e2be857507f503965c1801f07220394209415d879205746f5434f99be33fc0f5432d804231b425f427f9aba09fa186c6b91add09f609d827c861714bc64c43078086184a103c489040d0c166b386410d5636a217ec2fd060a0c3418387ea860b0bf43ea830b0f990bf6180830505fa1f3a12dc25b16250b2e16582b485bb0cb416e42a786a60a9c1a7474b9bda33fc65b473f996e33fc6d1473b804a2d8a39cc039073a014c03a45718bb615c239ac545165d1cae2a28e648ac314fc6b1451d87aa147219dc0a90675134e2b084d281cf013c07340df81be331a390c05b176d1c7603f8bd88e2b05d4391471380921784067c5290a4a091424e80ce8e23169c64d470d8a6a3aba383c05319cd1c0e1b98e928def27ac008891682bb1b0c0ae86c08dc70b146f146df8066152c352c48704151a2633981708cdf07e46b4466d87ba197465844e38736138a31dcc1100aa09642ac8c791dd518ce36184211b31186601386430d5a31c46b34359982230741ac42a183f20a82309c3c31a11181e2be84928c0b09245e645498a92395a2ffc57d0aea0ffa2fdc3d519b117e66b28b848be316fc07045cb8062211a2d3c01718ad165e07e814f03791656016837a8a6712246c543698a660da429985948ae3165c1b485330ae1165e2ff86070bf2201a2cac611104514ce30a86030a6515c62ff85f7100514ce306882086132a7c1fa89a886070c0c3ff82fb0fdd0c0e18183090fcd09b6243826c8a63121457345198d12024a059c0230165145629685270bc215aa0aec66f16960572286cb4b16c911e6029839708f201ca281c6550d6e1b0c2898d6e8a03052c60944fd89ce14dc60344fb8a823832263c4691871131623285451b9a1b0c36b8b95187d13060958c20897b14f41e383de896f30f427e44b38022023a194c58f19a10bd619482f509661eac17687ac89670bec17987b4893f127c25987f90c0e206a259c6050c32202224fc6150c2617fc3fe448b911e049c44e445b88b611645884471963a118c586445d81360cfc04c443f8256020a21dc3c31a1d0fae1f580df015d10e60ad8bd4886714fc015823119e60ebc677441d80b20e5a200c3c917510f960fc8b7487b3004474243d1846e35221e6c4591c050e8636186c10c922d2c3e543319a4a000476342d18a962f32166c465006235541fa83ad1a750a961e18d54854315146dc42978eda1dd417b877a85030bfc17887e484ff1b046cc427d80522e6a10ec0c7059a0332103c2311a462d14760418d9166063453741db83b637c20c6c18d03b71b0c0d8c6491a45001e003800d1ab9063629a83c71b99057e02c8e3282ab18c431685a50bca0ad2097c4fb0b8a292a091cb9f1ad610ac3e3411f9d861bec36386fe814b029450b4107804201ec02183cd06e6)) (q (ReplayFast.packedGroup 6 0x27b2364c37301020e1c05280f91be21b045a582a1128a337c1ae815b189227b233ec2a1157919761df83d71d0a2b9a2c0c3bb11dd13de1dd8a8c89d7009c71c42a58b8a13dc15244e5877a01aa262c3bd14ad12061df8e8485430094150446d8786112e0198e1a87f70eec43443f387762ba212dc3bb12a5069e11785c5026e0fea0cdc15b1c6902960f688b3077a29fc50b80a5034e285c0cd8a56834f069c0dd825b037624ba12dc011147506ee24487ac834f089469381bb07e624bc23283c31ab61b2433c86c70d1a1b0426285450896096c09881a68897105421b846507ae1c0c236872e84b7297c4c98a4717ca2fc40a380a91a62096a1f9ca5919a624ba0ddcd27044a11941e18d5b0d9219e4363868d0a8a2764090892f034f00d40268bf117ca09140ad82730376069a0cdc3f30335052e11a814b0f510fce02484650f5a00cc710834f0b1a1d2c36186c102c21aac5a586b506f22d3c4568e6b0b01066e1e18dcd0d822d2c6e28b4f0d6a012439f807d08ca0dcc3d680330b1a38bc456848103c20f8c1f986d108321bac2758cfc82af0f0c73c40a5814a285c71086c30d562a345b4815681e30dd4244810907521dfa052ca17014a215c71086c116962d3c35a8e0703c20f0c69686c50c861b0c36b8cfb02c2058c024874b08ca00946b38cb103fa066c65f40a5942e03c40528856860f08bc39642a58b8a2f9a052ce210d821ad4703849d0cba0ef41eb8a3b054a029449742a594be2f6c49740f18786285c23282a51c421b0c36086ab16961ad4183808d00921d2c3e58b4f1b8a12fc456815b02c607840788b69107a34442724307942e388436186ab1d062da4183885d0ab2285c710837507860f5c1d3844a860f388436186ab16d20f5c49d80a5152503c601383071b2603c46c244eb89d6129200bc0170cf9112e36286430086009c649844a8f5b38840198e1688971b0c36086ab0d6a0dec225838a8f3b0eec52b476387762a7a32ece210cba1cea3a9c07f19d91d0e2a58e448e430f0c0428b9d0c8e115c6a345fd8a8217f205ac753016a1d0a2fec46318f50fa62738535009201f41e183731be203e469287c30d861b0412683e916961ad420b8cdf064e035c2fe81708e2f056c1228c448c67139c29a807b005608c46918bc70c8e192431987028e17151467746ef893a31ba35cc53f16851a4e29e869281f303e46f846998a7e37a42428e988d270924692443187ea10c2344c5530e251a161d28d4a84230844774462b846a292a059c0250d861b0436286ab0c860dec1bc8065039a02ca28bc07d004a0f0c1b986c30d822d2c35a823f169e337c7038d2d1b72092c28b824d01ae07f41d98cc90c5519d603e802500860f0c1b986c30d821b145a586b50c862d3c66f8e071a5a01940f0832f01ae07f434c869d0ce61bbc25284770766354420d81708c571a6420d86888c3b116413e461b80862d2c35a8caf0e16381a2fec6730d9e101a2fbc65d1bed166e2a08e9c87a7034c2cd43418b8e15fa19dc01112a50c460b583d3025632d20cbc3ed1b390366054803b0e2e045419d81970bfa03642db83110189079e1a081e684c7186c131458b8786162c37f45ed826a22a44e945d3879e371466f8b4f02c6377a2dac62b0c61025602c8b81048a02541cc459b865e377a13ac4e704ea13e2190c1350641164e22c834e8b1b0f0c0f5858b8d720e2a171c22f05c515c61ee87c50cfd144e1fa89c489cb210c426815d1065125612487e4887b10f455b44938b6a162c2e94449805a3272209c01110cd104601d8e5881ff03fc754440380522f021ffc2af1da50b3609882cc87d30dcc5ac43b58cea1a121b4c7fd0f590cf649785f714750ce609589f68643059465a430589e60f2a17ec41b0e050b4e29e8cee847f2d2c35a8512844300845d141bb83e603a403741b38a9614f45994125969a2f82089c12500621f3a081c2010609030e029804f082102de029811280e703f407d80e900720ed400c8103036e06cc0dd8469077a01cc20983bb04420e141f484950bfe164c1ff859b0b1e02bc08b833d05be0ce422a80c3047e2ce42948403050a02dc16988b2816f15c456d82fd0f42139405b423f8426133c121879906d22b6c17e8740844300e400c8073077616642c68221015e0fac2bb857d08aa187419e832102661a4c10982430f321d02110c117067a0b7c12085d511660b4c2b88adb027e1e7427287a08207006407e803907760ef4081818317fa11442278337067a0d0406f83eb100e0e5c0398479070a17fc59c87cd188e08fc110876282070eec00c80fd01f6040c01c807300e21c8406f8d45015e15dc2be83e909260e12209c01901f6040c01c80731682104c22a8dc101bd104e07d8103007200640398b4108d203f41da8449169230dc03881e3101620242f683850776104a405c3bb0a292026227845508d212542f64807828a05e408b40ab819202ac06247ff8a8e2afa3fec13b13011fbe69e8c3a808f14dc1158047049200045b84403880615ac294439387360e4a16bcb950dae118c2df8ecb18a50b3e16b82ce800f14dc0038ec285570aac15682af1a8101de01b80768d2323f404345878d22161a3f6c0330cfd1fae015822d01091f862a285bf08c61f822a8c5510a491f9e11188ae8bef092452f45718bee15c227ac46309ea) (q (ReplayFast.packedGroup 6 0x120b4c53f0a722b22070c465142d019603284c4819f2d2c35a8b4f097e091c23b84a50dd213b2032c081070e01940528a1707860b12032c0cf09de06641e183d706e60e1c070805f0086009c465806519020fd435486b30d5a19fc5a586b50c8a1b142a0853502d235cc0f58df701d2115c74181e1141203c41b6891d1916344c50540658786038401388cb0332013c03289851a4e0d745b4897d130e1aa43568c8b16961ad436289031bee0782032c3c3004e232c021819906e603e473b86410d6e1b0c6b980651a5a381c6fb82c303be035407986690dce1b2c2b740e189de06641e183d706e60e1c070803119020fd446586a90d5a19fc5a586b50d8a14d46fb81691d06078448e801101e2322c42241e199be2d3c25f88ad065e078406b81711a2a19ca0b4c3f500fe106c62a812709e613c43f740e1809e39ec4c180e1009e242c008883881c30dcc07c841b04ce01fc1e1837300662da40ab88cb0d522d2c35a865f19be2d3c25f84e902d2078459d86870949033e070802700860f0c067829b19020fd435986ad0cfe1914362852f00ca07ac0f9846305822824682823913c903860278387019e0dd41fe83d701c200d41df8db115ae281408989c481c30dd41d380e10ef90b060898e4b03b10a6e0278998850f3aac08981d908c62a641b28abe832b1a2455f40e78aa229842f08a5881c30fd441c404f809e0384143819501ce0a6c1de833a857708bc3b2429b877a0efc1eb838706ed0656073828701c2013c1df83bd05810016242854b03f60d1c00284c904ee161415d829b06960652160c2c107ae0e1c497804d00761a145f842c1869e0f5c1c383a9043207ec3ab42878826039c1df80e1009e12e41de8de90d862e5436b87b502b614fc160810502120a1c50b8465090a0a9452342878a7e053407e87a9090a06f4143879289730efc07083bd15cd0b061de82c08933056c24c814713c912665f189e48583012468d80b107ae297429f8de90f6a172c3db858b0d861b1c0ad80d7065e091424e84a10dae2e5433d868d0c72126450b84650e96121415282c1044a28ea160c48509fe0b04552851515410b060fd8277000a13241608586893304240a680fd037e06f431384850f25104e07383bf01c2013c1eb8387077a0dde1d481090a621dfa1a7c86319ee2a8a073c04f14f90386070804f077e039c1eb83d906ea0e1c08487d1066f0e943bf43278dc600cc465894881cf0efc19380e6858b0b1467c43278786387c01986130d36232c54340e781c20efc0278081070e029407e814d01ce0c9c22b8d39038d0c9e07e834f02b60c2e69c81bc81cf039c56286eb16d2055c563812d86161aa2073cd27163d0386067826701020e1c07080a5142e0efc1e1846519f21b0c3608ce90dae2e5435586b501ce14fc24188cb054a0ddc0008d1b0b1a0c9c250812d10560414209412d99f21b045a587cb1a4a1d2c6e2816307c6093c34186d081cf02041c380a5142e0f0c67c8ce910b903861df83d7009e0dd41c383a901c20424243877e81c305341df83d7009e0dd41c383a9019e0414078874915ae04b450680a9180a19845fb89751656056c2c940cf877e3a0a053c545163d013e1df804f14fd014622c8966809f03840408387097602940a6803b078613bc07383bd01fa013c2ac81050426302c6fe8d39003200fc1a981c70b6e031424c84571bc20f6c26e86ef0d81013e04083870976029407380fd029a038401d83c30972013c36083dd07b614bc2a2854108ae033c55f81c7066e0dac6278365014e3062027c0fd16961ad464c8cdf169e12fc26c815b048a127400c804f00a206f42968781018912e673d8081070e12ec05280e701c20ef425c892e8bd317a40c184548973329410a8e4681cf0384040838709760294073855909720ef464c86a90d8237dc2cd8b6914b21c4c53044b9991624d2073c3bd01ce13bc1eb8e851475039e1de84ef07ae0a84073412f906e308c41840e79d0a214a070c0e701c202041c384bb014a053401d83c3025e0efc08283bd10ba03f41098c0b1bfa006402883ed06a616dc06284b90932378426e852f0fda2b9a097c3bd0cba039e0738081070e12ec052814d025e13bc07083d70e06217c07e8d39038e06f422b815b069e0f6449e4703877a297a073c12f09de03840408387097602941eb83bd01ce3a1443586c99c8e336c10a820d175d039e097893d01ce291219ac6130d362b0a073c03b01020e1c25d80a5029a04bc07083c307ae15141ee86c70d821a345a586b519be22b40ad840510be03f43d480e7037a06fc10f834504ee07cc605801900a203145e18eb3066a11aa097c081070e12ec052814d00761b24082808b043e04bc37d8eda825f139c29a812e8d9303841de853509de02041c384bb014a053401d83d706e637c407c86c70d1a1bac3648c051d0a210404589ed1c8e2fc410f8c7c8dd706641f446c9877a047c1ae8940823f349c49740e181020e1c25d80a5029a00ec0218575077a1b24082808b043e038408f8a5f09122da462886ad01d21b140f58df708ae06fc0c08a88823f05340cc83c314be009c49e8b690cea1aac3dc81ea81c30e1c02f83d70a6a047c375812901c11bae2b183a70f051b261de8575077e12ec1eb86c91d0a297a364c081070e02941eb83730d92301474280f90542) (ReplayFast.packedGroup 6 0x2f5448040cf800a20a42fb873a80d70eec521406585422092007c06515720194017800f153e0eec55d80490786348c323864916961ad4361809319be09140ad8ab700d602062ab85e10a5612741c6845480d713ec55f400f80ca00bc0078a9f08b21054024807d07762aec0158d23046201ac18886470c9a0b6c4d489f116960f2c5b584f3166a10bc7078a1680d7116420a83c3005204ec6978da70db60c143234065805e01ac04083c3009232ac3238b4b0126091405d8065163e2c5c1958b2280cb0f0c6558647017600ac3ee845707862a1403285e115210206035802f001e295c1dd808114fd02ee111802b0a9a118c16d4081810209145a781b10ca902061e1822b0746013c541855717f629ea035c02f14ae0eec53f8459078601a601587dc80cb01245a586b501261c5c66f404f88c6356c36184f505ae11fc0cb402f800a22ca007c02f001e0fec42e402f809214241e1802f0042013c08e8c2119860cb43878cb50c8e192c0ef8b4b0d6a190c0498d2d00c60cbc13780d70586377a027c02f0a12008402483c30876285c02780651bee0f6c22b8463185e2afc324843f0106075c09f863f1532018c1b28d8c80cb10ec33a404f8876285c01080490786013c032806907b6115c6178649087e2f840eb82711ded01a636186c50c92190c5f0827117ad01966fb84590d822e745a5826b0125013e01083c318d61bfc67786c104d23582017c00f0a1200141e18387014a066401788c10cea0f6c6fb8463032a22f2017c00f0a120e1c052819900920f0c1b9866f004a07e433a86410c7e1e7c6fb8b4b0d6a075c0498d911a5a059c3a9824708ee033c252856d1d221bb2007c00f005e2194007802f009e047427783c30456151404386490d86356c2328da508c6285c42d800510c2155c3b38243062a0c6c2638870809f0014413402f823a01241e1802f00423084387801d196a191c324852f0a821ad430d86c3157e22b41ed85e10879003e42b83c3070e003c0cc8d0f0149003e1e18a17005e0084118800f1a4500be00282a111750076115870a801f1ef45ce4005801e01941e183bd000a00bc25d801d142e119467c86c30d8a1aac3218e1f1966037441683bf02961f444ab81a71295007601784bb000a0ef40078065009e30140a1801d077e017c0a581090fa203bc3a681e1122100be1de800f00ca02041c380a5180a0efc4a9896b16d20d740ab86ad127a15043628df7126e05e45ea896e803b01940a183bf180a013c00e89571066244464086b30d5a19143628e0903d637dc074845708c600ba00ec0650286301400e8b6906ba055c35986ad0a82191436281eb1bee115c01780e91c1204bc41a402f837e071c0bc836d12e500760328c05125d00161de800f00ca0f0c00e8069142e33e401783c319f21b0c3558e1f000a28ea034c3c3180a0efc1938941023e255a00ec3bd001e01940408387014a30141df896b00ca02041c380a5180a25140328081070e0294602811e800b12142328de90d8e18e434686c3172a14fc002822503f6316c09886990d7209dc2648df30b8616f4274834907e218f42cf400f81020e1c00e8a17014a003c1de83c319f200be36186ab1c3e01aa007c081070e00740528a17005e0ef4024853f0b1612846f486c30cf601a45ca86d70f6a05840b185cb1a4a1b0468d874b00ca013c23280bb04ce06ec242800f054a20ec0a589ae8177012429f858b093a34941228d1b0e9606ec52c8a5f09de12ec1eb8514805f02041c3801d19ee029200ec04900ca013c0a1801d077e0ef405d84bb1a360424085812d09ca00bc4e6848710fa07c43a6402f80ca050c00e83bf0176042c02783bd09ca12ec08483d7070e387c24386ad08da1dfc3a686c50a8e0ea401781f18296078609e8ad6825b12ec08483d7070e017c1d4877f009237bc75a8b66821733dc077c06502860ef41df84bb021237a436186ab00ca387c1de804f090a1d344c98853027a078205dc0bb00ca0ef41df81990216013c1e18a5d0066271464083f50d52184c33f823f03ad02ee0778065003a0664085812d017601941de87031be21b0c5ca830710a607860a58a46825b01940cc810b025a02ee1ae80ba825b01940a183bd03320fa40cc83c30cea166c1ed8df715e6115c6838aee81df14240cc80650216131405dcb690d52184c0eb401d81de02ec00e80491a360ef40968d2714bd04b600e8049017614fc2c5849d1a4a09143da815b1bd21b0425d84ef00ca050c1eb8c990a5a15ac31186210385007600e80bb025a066433e85171be104b6096801d0176142403281990cea166c6fb8abf18462ada096c01d054202ea00ec01d01df0ef405d80ef009e263c096835d147504b65528335190103be05d804f131e28ec0ab812d190100761de80bb078615141ee86c10d6a12fc24e8b4b19be056c0248d25048a019427781431a4e214c52d803501162fdc11d8daf022e006400e82df183207c473a40bb817603bc51f41d796961ad40f040ef80921a4c54040bb877a013c1df80bb13562a8c64086130d362b0205dc065077e013c57383c301760f7436186ab1ce502ee297854d19321aa43608c81005f273c6fb8c231395003e5a5802f090a093c2e9868101de0a540ff86cf03ae003c1f180ba8207009c0814005878615141ee86c70c721a34361867b044a))))) (q (q (q (ReplayFast.packedGroup 6 0x31240c3897f015216dc0bb8173053a394424582b480d734ac2aa823707a238640d3825316921c940b38555046e3864107836104ce0ba40cc806b08b611ac2d685830f1e1cf43bc878d07fa18541538787058e1a8a056c8b303b60eec05680d10246065469589690d2a05c2091c3bb03b622cc4a980d19a56295c06883c914fa3794243812281a300b4525813f0106192c3568e1f096502b61dd81db11661e740568d2b028225a40cd80b112fe0fb46ac86ad0d8a382c6fb80d0833737940cd41419a5625a402981410d2a066e5c4819b120d02b669580ad005a292c09f80830c96193432486ad16d61b0c70f84db164502b661180ad079234ac0f08b171bca11645cf41e1990a07744bf83ed1bca35aa0eec3c90dc626a2056cc231a56014c0a080ad043e35c432586ad1c3e270c2d38b16832f152c3ff416787fe05f4205852308a9046e1e48884815b15540d38d2b1a0a1c940b980ad02ce15e408d406b8aaa08dc0d38e1900d6065c24b8599029e39b20a0c03701fa0aac0a041db825e29920ebc3c90dc5072e39c8217055e103a0ddc1bb010906fe1ce8c69186a01745ad41bb8c921b0c6fb8afc83630f141e4895c834f095c1ab828e833704fc0b8419786c208dc26985cf0af20b9c72a4195827e04ac48b4171890e11220b4c5530b9e1f620b3cbf90a0d050605481411935058e0c18bfc82c310fc68589d282af154c3ac412f800a29ba075c169158903761b68d050386071c167828e81af1514115869081ab152c59040d1827e027e095812e81030e94718404388363a6a017c7e704e609140cd809e800b00bc00283c30056018c04084c31966080431f864318d62d2c35a86c51b2234b421d812b1bee0344021879f169e035c19780dd1675010e1e18cb30c7e1ad46c8849d086629fc0218d211269010e02187051a3a0fca040c00501a203ac1e1802b19ea285c0408157043e08b452580d50aaa058421f8c990c8d05862aa836110ae277c70c8145051e083c1048257056a2d24709415780560f0c5ce84590e4229ea075c0eb01a104be56989070cc2245a083c24f01bb0ed40b840d5861a2a02068c0050786018c51f4081886629fa035c5531b11018e015854b0fad004e6558a3a801f11ac3c64005805e003c282800f142e004c03187eb001e16a408e8005011e292c1b086250bd6115c6a789de80c701ec323864b0c92190c35686c31ab2135c2ca4013800a003c2598856801f29f40078a570092004c01583c3026a32d40ad81651a16191c5a58b4f048a04b40158d0b0c921b0c1e1863301de00ac68586470d6a2a04541808114f5004e024802b00f6001413383c306e6285c06e821f046208b4083806307ba37dc1ed852f1496118c03583610a9e035438481f303fa072c335828b048a2d3c11086550c92004c69780d101e5041e10f8231045a215c1dd821307463a1c56b8361051209145a786550c9234bc4e240dd942e099c06e802b010a191c5a58b4f048a19243618107077621d41d180a516fa2c9468c8b26820f00ac042864716962d3c12286331d92215c1d180a516fa2ca206accc3183e04ac0eb863e80d701ec1e183730a06192404184230766143c2858b4f170e3642031c5170ce9003e015800514ae03ac49a843b142e01ac007821f045a292c03183610ab21f52031ca4b06c229fc540855f091e1f4c149812f1505003e21d8043005601ec0028267078602146468cef173a191c325865103e607f40fa852f08c6116435a86431b2234b4031849d01aa345c2848107001e128c28880b10832105c210841f080e1b3436a86bd0d761a7438f8299064a16842c4847f09ba0a8c3b882630ee501ae21d8a17191601aa075c0eb126904be0f98e22825b0eec53f410b9696077206ec04900560f0c0428cef0e223234323823f03fa07d45a58b4f07a6337a052c0390df901ae0ed8a80801f0dcc06e4005947e00bc00280a5000a0f0c0168223051a01ac6558cef0a9a19243618c87001e37dc43b882f10f23004438406b801e01ac00240a58a0a285a035c3c3005a32ac11186470c962e7c6778b470d6a1ab4297854d00d603846b583ed051a0f0c5cf837507ae0e1c08580a5009a307412e8b49074a2e4c42540a588ae0f0c4bc8c8108b2243c4b8897f0bc2247c0528524821725dc6538459165901ae01683c3044632ac5cf8cef0a9a3a0c31b852f0c8e1ad45a380e108fe0a341e18b9f07ae01ac085845b194e25ba085c3c3173e115c085804d1812307404d8baf042a16941b58eba82170f0c5cf8457078601442f08c230aa22474052c49d07160e2400484051aae056c229406b92da329c22c8b1a801f0f0c002802d04460b4a002c005014a22ec052800f157a0294319806b014a2a7a06ec65f0d6a1d42052c0a514ad033e2e38628814b00bc0678cab0c921b0c11183c30a7a191c5a58b6f014a18cc1dd8e011b4a285c751896a803b013400e40cf801e2a02032c465026a31ea00ec45d00e1003e51f8065001e007452b40a5990e215a00ecc870786215c05284f700560072052c11f0776285c53f82230a8a3802007c00f126901960078005119e001445d800511da0e1c052810b023e033c1dd800500ca037208fc03907463a92067c11f0776033a08fc00500c9042e002888481df150423340dd800a20a444488f703f200940c08db90a9a) (ReplayFast.packedGroup 6 0x9ae2a28225091209d20efc2490e190116115853709ce09241ea86f5008e2d9428e8b6f0bf60af428d81df08ea011419982a884d3006c072426384c21f2212ec65b0401096e214837c80af015c5d74257804e386a127c00b14bd078653d81e114dd08e60028a5283c308fc29d845f0bba17d4005846b0472205c1a28719096a0782123c2610ed108fe0058a808473205c74787f6832b127c0ca82390c2e182440f4239832a127c4028601100108de0028a48845b09243b44221859a26ea075c72b01d508661e382d280ff01fc10c40a5874602920d8c3c30361003603e800c834b0afc0d2421b89de1eaa10cc37118a908562fa85c0840301f422041ff891212da0ddc02d03762bd2060c0c102b107f64628acb190a26c2093c1fd1126049c45041fd9bb2265203ac05300ba2d2403a414982921e420fdc9e11336044c52c41dd83ba07ec18082f90ee907ee3af82ef0ec107763a2874105da1d1a017c1dd005d07360e687f30fd20bdc40141f583362dfa02dc05d00b507c61f5801e83d7282457581131391078630681e1103218543fd41e18c22183c30587f8819f033c2bf862883bb0774179895483bb1dac17d8774839b0a043f882eb0fe906a614b867705e20bfc3b5419b86860cfc29441978bc211a43174195893e1bc440986030fed055e0d486791771016e713805b072904c624380ac80170efc0054125826202b2085c0330d4903ce2318abe805f1d743af82eb0ec1002e0058a6e80271b040858dba8017002c01788568017002c459802f0a12004c25d820101e6086409283c9008237bc6618d0f013a32340cb81951bca10b42e7875a824b080401784bb04320494231894512de152c0ab4125839a2512079c5550026080425d88b30056076c01780f30082359c646863f043e2d2c20082450a4e12c410d40f3801624d2009c8b30016076c00983c508b203cc6488245024a066c5d48b4b0d820f6a0cdc02b03e22e72092c459082a324412284ab0aa2176c01581e107760f140478a13125e01045d483110caa19644ec86490dc234bc223899302b63122079c01308b20f14459800b03d6077401583db173a1b141118619128d039e0798bed049d004e459800b03b6039c0fa8c91077612ac12285510026066c2008657024907d64b48041191e2ae2009c95308021954324801283e3088c495419b92ce17844a2896f03f215345ba4195879200ac0cd82231739039e00588b303b60654231808f03d60eec25580e683d7023c0eec3bb15c9065600588b30a1206540cc83bb04ce023c497819b80560f240208d7b0fc61b0c36086c50c922d2c321843f0122024c6b380d3065e07d40834195801622cc04783bb125e284c3b687e282931e34305878e801722cc0ed802f0016066c0a48dc7032a21920a4c41508b2052401788728337002c20a8459078a076c459802b029229f4031819b0c3a0f6c68786c30c9210fc507898f0da627520a4c3c500b212ac2a883990bb6101422183da801722cc0ed802f001605246e3887103ba11942318849180221e20eec87110e612ac2a885e110ca32ac32486c307c21534430414983b622cc0058dc714f60164391814909561544226839882931c8c0ad80591c6629044f181f90291002e45981db005e002c6e38b81048a0b44432400b83b622cc6e38b81048a0b4455b800b0ec50526095841b0e3905062438ca10f8e04ac4f9400b8402121c64287c70016263c0958de502922752059c1410165073665581bf9732365a0cdc09d007e30420b5c041064105060b584591a0102ce1b88025008201f422c8df71a021b0c36280b302da05bc35586431b260dec6b383ef03fa07d40e68634813b17dc5b3402f805e29ba035c12b13b900be1df806b005e076c459819b013a34ac00881bf0056050465541bf837e121c55c41bf833217b43e3419b916600ac0ed8d2b00d6004404e819b194e288c655864b0d5a31d4518419b813a22cc01581db033632ac32586490d5a1b0c63a81be81331a3c04c41bf9a5637dc58b419b80d604be0088a3e813b22cc0ed806b013a04bc6958d4315c904be72f82d0813b00446a18a3a805f01ac008812f033600bc5328d2b013a00cc68581418c961ab463a8a7c813b119445d86df11d900be0358011025e00bc0c583bb013a09140df8d2b14b62a7c16888ae805f066c035804d0022077469583bb005e234c0a0802b03c30f1467a402f9476152c0178363195500be51d81fb0a96234423283c5082a369436386c10d1a1a5c017855311aa1f9c2a441dd825e06fe1dd8adc833701ac69b8a16832b152c0b8ce2b195501ae0358a6e82d334ac0df412386a60722035c3bf00d500260048cb480d7076c695812302d201ac0b8802d1a16192c4b486ad18e905c6091888480d7048c035892682d3096c091c1db1a56048c3ce8eed1bd61b0c35582b682cf11ec1cc414187762bb2091c06b142d0346642899480d70efc03540ad98761b64218406b94de076c1dd88b3015a048c0358d2b12d2254c642814101a2121c650857b0f8d0506650890480d7076c1dd806a824702b445981db077604bc3ce806b1a56017c09181671572280c65580bb0256191c76b838f0281059e1e484870dc61f1c09589f0824734ac02f80d102462ae44e180bb07ea3b5c1e6814182d22c5a091cc8503b903460a2803701fa)) (q (ReplayFast.packedGroup 6 0x37ea023c0d5079200b47638e1b043e089c23f85070b9e2b62004c1db00a603345378003001600dc07e8009073e02dc3df86dd1b82102c204820d019e2d02004c0fd0162329c004896d078e14f454d86c30c9224bc21b802d1c3635c42d4847f043e089c6c4809e8013198423480090a7a092454d86931d9a0e84361800102b6087c3248083023a07041b2813905ae385423f8dd70a0d00261e486610012018c578400981aa00b41e48d6f1d8e386c361821f08fe192428380830b9e27ea001ca3f14de03341e0800311de0a64593839d00a60e542058bcf194e078c6ea80ab12761cd45928605163d000e53783c100060334004829511e6329c44281e3073a3754029839508162f3c24e803911e202ac0ef870100362e540a284fd118d00260668a6f00060f040048ca7126900265418297179e12740238009057d02ae2568c1916921ce2023c1e3134208ac2a2824906610026327849103c6077c5404007883602846338111086a02e405e82dd05721a7c33580f4800729bc066800700062afc00480fd08d20d940a781c1030605f40d782c28013000c55d8003019a29bc0038abf0cc21e2c07e88bb000a2a642e285af010e193c37d8ec31552070c55e4007819a000c55f8a6f000e2aec07e8469029e0d940e0818302fa00dc65382c303fa1c1c31881970b76173439580ab06321e641678262800f000c55d8003019a29bc330878b194e0b0c45d8a990b8a16bc043864f0df63b0c54f82c705022512001ca6f019a001c0238009164e03f415b8053073a2f3c39c839503ca102c0e688f3194e25bc115814f0cc203f41e480030382115c6ad86c30c92312c4f441cd86be0d5415a40038792056c0018a08801303f4234814f06ca07040c1817d001206bc14c400981fa11a40a783650382060c0be815b0cc2329c00481af80a60e7439c8707072a11346944009800a2364002822b12b600141e489db000704ac08680030011011e53780cd000e06bc5938ca7008e06be23481ae808f011c1e4896e808f2bac02f8206800f29bc0038adb164e0b14479400794de08ec066800715ae11a433080fd0532014c1ce8bcf0e720e540f2840b03c62f0c6ea8c190e6a2ce42eb81cc800f29bc11d80cd008e231c11485c5052a329c44281e3000e23c2023ca6f019a08ec07e82c5046e1ce40f98ca7129a011c0f18ad88477292c0668a6f054e23bc653822715ce001411d82a516010a9e5378545054d0b161148545027e2f141d78690854723bc11dcb1f12d60f243a141f188d203f40a681c706ca08ea00dc395003607c2038c39f1b9201c46e085e506b61344317428b88d2050c0bc8b8b022d06ce0a181790366045211dc035029a08ec0454155873e02dc0aa8dc0819f12a426880ce839b18b43188b3f0b5607320fec03701fa07040be87070b5603242c780aa82ab102c20484a9095a2f0c1a08154819f2f0c2f280ce828b0d94234814483c711a41ce81c300ba058c5a441c39a5617840298469073a1ce41ca805d1a52102c5e141af86ca06ba0a2c179028a070a0ddc28b103906ce06f844e808b191c5a5864f09221a340228afa835f03f416240cd851e0efc14783bb0199061e0028a6682e723c444a8459190214f470240cd916629bc0b980cd030e2a7c55b85a70d9226a20c3ca6f02e603340bf800515ba29bc1478173019a00140d7800502fe061c582417f809a05fa0d7c04d15fa05fe1cf817e830f0f1401680050016061c0f1853d04321e0c70d821f044e0e7c23f87d303f9061e718839f044606ea066c17314de0a3c0058187157e033454f8ab7005a0c241bc86ad0d8a2ae455e84591c79061e00581af019a0ff40c38d9f02ee1e2469b802b06d21d3c63d81590b9e10a43ca418785d2061a0d7c45b08d606cc3c64173947e05cc53d4187990a27020b9ca6f051e002c0b983c515d2116429e87de82ef14f42a58af082e729bc147800b035e0ba415180fd006e00144b68b030f7e32ac1068647061e281c624818702ee05cc16541af94de0a3c00581ae85d3078c29e83c508b2369c4cc41e38b4e271a0d7c2a302f725b40eb8b20819b013401b80fd1c6230341d28b810e4611740f1817b05962f0c2f981af019203341a98b3907310b9e29e8887092a229216fc13f0f090b5e09f833885a7001456f8ae1136a152c3e042cf957214fc73f4077829a03f403b428f851e28fa10bc005116d05d61b2859702ea391c026814f183a08f410b809b053a36ac18e85c91bcd09ce6348053073a00e4695827307290b1e55c8d2b15790b160a781c68587001455442c19a5622fa15fc22b1881098e19e8262857b075c59842b7800a29b2154c15b0ae1081e00286e31dae23cc1038b28854f090c1128766854b014c695839f17ea0ff42898e710f110a8e29e8170851f3a141478a5684ff0dc4398878904fe303a150c54504e90a6e00288cc84bb09745b74299800a2c02147c28f14fd05ae010816a852f0014532428f877a29ec1478a6e852b001446c427388f209ca147c069116507a622c87de80d311641e2806883970e740298039039503365c18e970199072e1ca8bcf170607a40e583e7051e36720e5cb3703950a3e2bb8606851b257c0228b0e8517014c1d184d1072d0a061e48eb684eb122475041bf837e2ed2139c0db1b3909c60168ec684df0e6c25585f90725) (q (ReplayFast.packedGroup 6 0x34dc0ba823d01362f940938741048a06b45f58db280eb29bc002800b0446013c000806306ca003c1de852f00ea10dc2348c230bc201fc09380870c8e2d1c4dd89fd0872319a03fc005044602c407e814f0382056c6558647168e08f44ed812b021a043c3cb87a70f461e8405185b3034901d60d881e914f5016e5e784af0a3e0e74029839506ca00e40e58469081211445e8816300b616d416c807480d3003c1dd8d2b00d1013e00781db009e0eec034c00f073a00e400085650ace01a439c80fb179e132c0558385016e375406d404f801e076c000800b1a56018c5e7851f1496013c5e78053073a0e5402e8d2b077a00e40e5824308d2308c205845102b237545e180750596029c17a82e50b6901a62678bce809f0e747084047800a238c05e88de801f003c51f4037844a088c473400f94ae1204023800f14de00dc5c0817f048a233c1688ae4806f011c0078ca714de0004297804f006e233c0028adf136a0f143e0404f808e29bc14d8a6f001e011c0278ca71b3e0204169404f994e002c57388af00d2001456f4047801e3a140058ca714de011c159807f009e013422e8b8104be391a03fc00f194e3a140058a6f008e0acc000852f00fe00dc2ae80bb02e623ec2538896817723e444c8d531b4901fe0078ca71d0a002c537804705660e94718804f82e623aa023c00f194e29bc000852f008e05fc69b817102822c5a023ca6f000214bc002800f1d0a002c65386a1008e00dc2ae89bb000a0fd46d383cd08c62c22023c00f14de020400280d0801b0f246d28415001a1b02007ca5711661dbc5378001001e0a5406b8a6f001e00040278047001616c4442814f0a5e018c6d083dd19fe16c407e80f500fe056c0e084690dc6035203fc5fb02f5011e0078a6f000214bc066804700fe02ea066c26d08960f2469388888177001446f888104d62382023c0051a56155c46f888111c60f24244822509e9003e53780050002003c023855d01ae256c05d8b04808f002c11180ea801f29bc00780010aca011c03fc071073e3ac46e040478dca0a62007c00114de011c00789690de625aa007c52f001d011e002805f097634ac2ab8ed7008e0a62007c3c9005a01fc115800e809f29bc00080f3009e035c14a404f80020334079855d001629bc297811112da013c4b741118002157405d8a8281e703cc45940f592fe31241f682a881e700042978a6f019a002c6f28d710c921b0c13889691a3e25b2075c02d043205ea06ac8f505ce23fa066c0d50002033406bc39f00e2133c6e040cd94de0014000852f159e0a6414a813f0b8a033206ac79914de349c15140cf8b8a12243ed40cd805a31dc06b400f801e1f7201bc04d006e03f426c4071806e03f43df40638ad6002c2b4400f8912096c2f14001947e003c005800103c2329c5378261126a15341168a80809f118c038400f94fe018c1de8001019a013c03185f5001e03cc0678d4310fe0f242a083df0d862e5410d85bf0a8204a427f88c3090a0b02067c0cd009e00042fa80f30a8216fc01582311a462f7c699400f819a013c10b80cd009e00042fa80f30a8208c401582db000217d407980051286329c00740cd955e013e0668a6f0002018c0678d43044a0e7408d804e819f08940668a6f0002018c06783a3044a001446e859b090a317436140cf819a29bc0008063017b00e40028129017a3a9447040cd800229bc01587e0817b001402783c9110102e62a1800318820fb43278d9d0df611fc62d40a7807206ea031ca3f00c629741ec806314de25ac14c82a500fd018e537800100c6029c05c80a70a9a17d44a9804d194e116c23580bd02a236b422e80cd0b7e2052066c5f506260c5c2f78194817b17d410a85d5102902e62a6808d047202e4695810903fe1e4a05cc33d048d029e2a68275052e0e7c3c1406380c628fa04fc4830415020e1e18e7c80c7018c53f407f83ae2c7a038c3c70fbd018e52b88b314de0004023c02d0fc1000e09d85bf1882100c32683b11da9000600083bd019a329c001896f00062bac53780010006018c55f83bf07fa0adc0238151164e151413a874f0f1234ac213842b04fd018e15b805317ea0efc1cf8aeb157e349c15e40478baa2c9c2a285f10f29000e00083bf00050026002895a8007000c00080cd03e2329c0048953123a242c08981d906ca2532004c469028605e46ba828a800703342348001006a000c03880090006000406681f106120ff4537878901d61424163853f1575002652b8a6f019a00040f880090a96029a004c3fd0f120a84289400394de000406681f108d206cc0238003153e0f243898009157627c44d484e700fd011e1e4800515ba011c2a28298808f00141ee86c30d5632044dd4009935a0a1c4fa4003953a27bc4d3811303b20d9454c40019506000c1dd800114de000c00580cd194e0b0c02388bb157a2ae429c8d1f0d861924355894500120c246ac8d2f134900263308d6f0d86192454f85eb13e1000600183bb116603340018a6f03b6011c00580090001011e23481548003329c023892f02ee11a46b786c30c922ba412486930742000410f8083023a0b7c2e78365064616ac3184047994e00b4023896d078e14f410c8e1b043e089c23f8d891299011e01684690792011c29e82491536086470d8ecd0d86087c23f815b0c92141c2d484510c3e) (ReplayFast.packedGroup 6 0x285c5858135090e1f1a034c15f004e058432586ad1b522a3a031c3c71a1e285c01ec00514ca00f4017ca81078e343c50b800514ca157c1e383d71796394c0f08e49043e2e7c22b8459005e2a2a01ec37507ae00f2030cb25078e343c519800516022f2c38a8eb90d8619242608a0480b72a0400988b3009b11cc047404b8202004a01ecbcb0079011e01d8eac808b0f144b3403d8756394c20e8d77055e0ab464b402f86da158c02c8bcb1ca6393c2d28c7e80530d8456b401d8c921b0c6f84013802628fa00bc3d7051d004e42b8a57077a295c009801d052e00a41eb8297003a005c096818d142d005e5e58e53055e142438a8b8100b2393c01780450e46056c01e801714f5011602c8d7707320e6c1a8849b0afa02bc1c0801e807b2f2c729871500b2393c017872302b60f1c202858107762c6450289c508b2012a017c2ad055e01640a7829d01ee00bc064837f1aed00be01e8b83081e007c2be81c8805301141eb818d0e46056c01480590a122f2c72987151c9e0d9c170801715a611c40178159008d005e29a8da50d8e1b042488697012a101400b402f979600bc5694029949600a44554045808a0eec50e83c71a1e22d2022c71500b2393c1708e5306ce011409981591496011e3a3874505d60bc405a40458a12394c525802f8e2a016472782e106ce0ab41578bcb007a0164023802f003e11ec37c840c805f0304022802e808f0774022c3bb048100761de8045025a00744594045808a04b445983c70a6a00840328a16808b04b402288b30a6a139c0238cf31271011e010853503320f1c020804714fa3b442b08db70cda1b0c360824b049a08143248b4b09820244069871a808f008429a845904620b6a022c12d116624d402080210a6a139c1b083c704621ca476482db178e194422b8459085a10a421085bb196a08040ad8a7b1506158c31887330e6e168c5d283e7089d008e29c8a7c80272a040098dc7052d005e1e284590889004e52b89351502005c1eb800b012e011414c8023008e004c0268041013a2c62009c1990025011e1eb800b163d011604b8005002e011c5328a7d004701140114047804201041e48199008d013e1eb800b14fd01361eb800b184628141e484c10c8e2d2c6fc855a8027004c59340479da214fc2b080470d8236ec5a581f7040a02440b7816d1bbd004e01083c908c6151c2ef8cb904fa004a023c02100820f24768853f0ac21b0c360866d1b7619245a581f70982024419780d3020d01162ac839b072612ac20584090a4a13342f3834d091a137a011c5590736138c5bb4017877a005c022804700460eec59240238792343c1eb800b11dd005e1de8935002e28d41e48d0f11e1005e49a83c9077a001400b8a1701c20a54010816b1a1a04d432385fd18f62d2c2978ba9048a2bf45fd8b04802f0ef449a8017116600840d18023009e13bc3cd8ec88047008402083c91da214fc2b08db70d8219b410281f71696024419780d301cd005e0028023142e005c46c402380460f24026813b1a5e005c2fe86490d863b44027ca3109c628da026c8ab004611940768d7a8093002c5024047946a0f5c0058a32808b25b41eb800b12d500de0a1855902f2045408b80370b72115429284ab01bd00de0a1855906c208d414981a71d8900a627385351789007601085350466292a00bc46501da06ac1a28d2f0c921b0c32586430c8e2d2c0148041079210040308dcd048a317a006c0a10062106c09080ad18762e3c0cf8664800717142448ce100061ac41d88e5a800734f4670400180b6000c0008a3c800700040268069058500060268069052e0004026806915e90006007804d077601ec0068ca70746013c1de8001006e005c00e8cab0c8e2d2c5b78a77001e0eec00b8cab0c9e1bec1de8037000201342ab800f077629d4026800f074600e4000852f008a11fc1c283ed14f2000c4cb404598b629e200bc00d194e257c0068045009e053c07e800f009a0e8c1dd80390002159c1b28469038205f40c18c191852005c6984045801e0eec53a8001009a013c0a780fd001e0e8c01c804509aa005c1c180c6808b003c02683a300720e141fc83f70002155c00683cf00921984027814f07760ef401b852f008a07cc2678519048a14b42f385d1047a01ac3d28a78808b053c07e803917a6005c0618d310bd230a200ec96100c624242ab81451882258c48d82fd0c8d0036007804d00d20ef40228075042e01d4007804d07760ef40228069008e000400e852f000a003203ac04d00d2000429780470d4e011416180050fbe116457e4045809a01a4023800f003a0eec1de80451172239c46b88e5110623a41b9841504b90116007804d0776011c00e806900f601145538ab3156a2ac4273802b04620f2c6af401d874600e400e4045801e01341dd804700d201144af8cab0c8e14343238b4b0c9e1244346828d1629011657c8959008a32aa023c00f077a01d445d807514de00040268557001e01a41d183bb077a011a03ac00f009a047c0348a6f036200042ab845b058614bc3ef400d91b6220446f800d11c1011e00288df044a011a031c90912c202e44b2404d809a016e04b800e809b000402685650776003a026c00f009e0004031800b00b601345378005155610cc556404d94de001400582230002018c007804f077a00e42978075009a)))) (q (q (ReplayFast.packedGroup 6 0x87c01285911cfd009623281370721006e00f8013116600d46d88a4b0012009400980351b62042424480390116050c01d8053055600bc14f801b08d206e42ea8303019d00ee244800907ae0cda01cc21f0071009600980351b6200241eb8077004a0e9201cc7b30a7e29f200dc20900a600e40368b4902c6006a01cc05319520714227835708161c92017c2ab00de03ec0db81b5035a0a24228844f07d6079a012c053006a03f40a68ca906150086232803a803f002452b401d8066387200cc00914bd00561098c2d06da2df40cb82530b4a2d42004c009052d00060008a168013006400981690032013c00e80150026004400c80091a5624e2004c0130022002400ec0150026006400e8d2b14f9007600e8a17012e0f5c00c800b000a1eec7798dd2803b004c00c80a5000a2bfc00ac013002224d41e4801300320a5c1ce805d00a60e545e784af003a14fc04b80150462025a00ec053073a00e463481c9003e01cc0724019800a299400c8013073a014c01c83d7000237fc61b8bf5186a0ac45e78b79167217fc6ce4019803200740098053073a00e45e782690729007613980128033004c1ce8053072a102c5e7803908f631a423c8bb1017e367200ace01142d004e42b8015002600140108019003a00946e889308033008400a8013007a0064101801d0456361c6468245007e026a00ec021003a0a52010c041005e00540098025007a1514010822b0eee37440224041802a004c0178025040600f42a2802104562ed434587771ba206fc3258345075a115c321806701d201040e281c702b605e408e871d123901062328926805f009400a8013007a1514010822b0f61006600c8186804b006453e4021803a22ca00cc01d003222ca00ec3bd005d006614b803d002a004c017801d003201045da864b0c86191c5a5864f0d1a1bec11580210a8a0f5c012826f177611fc27c83af07ca1f74122845b0aae300a012cb1b12da37d40128a348083006400e8015002600f45da86490d8612f43238b4b189a014200cc0150026007401e802f00820e6c5da864b0c86191c5a5864f0d1a08ac0108545008612ac1c98b5308120f94122804900960f2416d8bf3003214b42f3848d177611f4621832909c207cc13b81a11d9228da025cbb50c96190c3238b4b0c9e1a3411580210a8a0124012c1f91b9e0d14012404989561f8400c896e808700844b683c905b62fcc0fc8dcf03420d140128a3480830054009803d176a191c5a58c4d126900760178727007a00540098a81003a2ed2012c025079201045f981d305b500f653f83bb005f295c00ac0151d1200ba00ac85703da0054013c3d7047d005600a80270446086201dc53f021500de1178e7e805f005442b40298076051c06c808a803317842ab8524802b28fc0178575005e00a4009803d1b8e0f5c0258a17059a038401b8c1100aa005400c8bab02b6307412c84ef000a010c2ac863b046a015c0c48b13069a0a441a2835905920dbc18b82d508de01240a489be80af15640cd81928097371c6458042806f304402a801500322eac0ad8dc7000a33ac0c78a1701c20b3401b8a67183a09642ac82b5069a0a441ac82c904220d140708a17000a0dbc4ca8049818a032c08e83ed02ad010e27780f0807b004c0178029007a010c1ba835d0092012c02c8b81030a094402b89a10cce287a02bc0590076051c054821d02462e9a025c005142e2c1c24484ea80930014024803b14d60164391809901c6059c6324043807a00bc014801300860414280804986ba0124391815b1342199c7314049800a285c16689bc8087010c0028bef03161c8c1108a1680870d744f3835d14962da43578b6b0086119450f403d802600bc014803d180a009c024848918b10126024835d141501261b880f9163500f6602800506ea0dc41eb8bcb074e00f458183fd01f207bc3be403d9792005418f82550302053407f8056805300a449a4037804e00f2014c3d70096002c017801300d2018c02d83d7001600a40818b1e805300a41eb800b00c100a601b83d7001601244e281d9022600a2031c06300ea0f5c005804902ba28ca031c03b004e0f5c0058047029a36c40318ad706f611fc14c807b0a6501a6009804b005e01a4035801307ae002c017807d06ea0f5c244810907561dfa03ec07d004e0dd42448b6918b207440318235028607ec569407d806e009c02083c906ea12245b48e1b0d5207442a08b4b046a32bc122855b03d62b6a034c07d00ea01a2035c06b142d01f60a6806316d101ee2ac84ab17ba149413c827b0b7214842498de1035101d61e480271a22056c3298bf301d219540ea841080d70f242448b690f5e1aa43568b4b0d8a3b92031c3c9004e1ab435586c51d9e30ba025c02f0026012c4b683bf06ba25aa02dca33059a2712025c013005e016c0258e610d5a1b146f58a168097004c017805b00960efc031406993be057450b40639466057424c8cfa8097012c540406181662a1a02dc57500960f24013848916d21ebc70d86a90d5a03a42a08b4b0d8a2fcc1ed815b08ae07141b68a9680970f2403e802706e214d46f88e5d0cfe095c3618425172a073c761402f87ae004c01788b30016046201ec53f013d00be02d804b002622cc030802f00c600f4035806900ea04d450f40758b521f1c32486c31bee121c596406b800a) (ReplayFast.packedGroup 4 0x1b9400f40038006003400b4003802622cc00180350d7e0a5a001c00d003e22cc00b80070006004c1eb83d900120424244801b003a00840128015020a00a44a7819102ca1d5200ac013004a243c00a89b2804b289c082898c804300842308415024900560b280148043004c513892908b219c40a589d280372c5c003c02f090614fc0018013006a0f5c1ec801d15a608d40a581050116006c64083f5023a00c435486af168e17645b580070a7e04c41d68e7c800f004c02f8465000e274a00ec0090212000c012401b803a2432001c021002600d46d88a4d002600d46d8800301fa0534023801b05c6083c1418279050a2a3c64d81bd03ea149a001c9c3045e0fd409e800280430084017c53f1b050086542853f002600d46d88e9f15a5006e004801307ae067200ac75502960642006c00d1d06007a006c8b3001a007c00a8a1701c21dec2b9877b16d21ab43628deb0d5e2dac00980110042006c0a58a4a80433a9c485401b96d21ab43628013006a1afc109801104ce1bdc48c82350786020c077852f1de2248200ac013116600d4006801f1b62292c00980350b8a0b8c01b852f0a822a0400a8a82801b0024084801f0912004c459803500360094315808b142e0084017801315aa270c0a583f5001a280a017c1531495009624482bb0b8a)) (q (ReplayFast.packedGroup 3 0xcc0328006800b285c003808d07ae0024009800f002a005c25d808f07ae001c00a80170006002c00c852f001214ec530802b00120f5c009800f0426000c2ce800507922df46828245043e02145298a470c8e192c1cf8071027e2d2c33180791326024c07483b6802f005c011802d0a5e00241eb8013001e0f2404680030016023c70f8547090e1acc35687c70ca21b1408e808507b6087c22b80dd1651005e00483d70006002c57480090a72296a00ac00907ae004c0078007011a00546b786c30d56005c00483d7049e000a00bc02d18ea023a00ac00907ae004c007800d800e0234026801e800f07b4001ca7f0006) (q (ReplayFast.packedGroup 1 0x1c00f802d00020f1c002853d00c90016002812f002500061eb8013000a00440004005926a0024002853d001a28fa004c0270005001600f80050792) (ReplayFast.packedGroup 0 0x31166000404482650001000e1dc800194de0f5c001800b1502))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19315 : (runProg 6 (evenMask 217) (s19315,get4 s19315 0) p19315).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h46 h72 h82 h85 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u18 := (R (R (R (R (R Z7494 u21 21) u44 44) u82 82) u85 85) u108 108)
  have good : Claims4 f s19315 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5747,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u18 Z1005 18),(R (R Z7378 u44 44) u108 108),(R u18 Z1005 18),(R u18 Z1005 18)⟩,(R Z2167 u108 108),Z3270⟩,⟨⟨Z247,Z6892,Z247,Z247⟩,⟨Z1234,(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),Z1234,Z1234⟩,(R u18 Z2551 18),Z3539⟩,⟨⟨Z605,Z7035,Z605,Z605⟩,⟨Z1514,(R (R Z7779 u44 44) u108 108),Z1514,Z1514⟩,Z2792,Z3820⟩,⟨⟨Z759,Z7178,Z759,Z759⟩,(R u102 Z1751 102),(R u57 Z2948 57),(R (R (R Z4863 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5871,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u18 Z1106 18),(R (R Z7422 u21 21) u85 85),(R u18 Z1106 18),(R u18 Z1106 18)⟩,(R u46 Z2332 46),Z3298⟩,⟨⟨(R u1 Z411 1),Z6923,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1355 u82 82) u89 89),Z7647,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,Z2604,Z3613⟩,⟨⟨(R u46 Z675 46),Z7067,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨Z1549,(R (R Z7828 u44 44) u108 108),Z1549,Z1549⟩,Z2841,Z3864⟩,⟨⟨Z787,(R (R Z7225 u21 21) u85 85),Z787,Z787⟩,Z1857,(R (R Z3077 u44 44) u59 59),Z5091⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6769,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1146 u82 82) u85 85),(R (R Z7574 u21 21) u85 85),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,Z2398,Z3352⟩,⟨⟨Z491,Z6979,Z491,Z491⟩,⟨(R u27 Z1401 27),Z7679,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2652,Z3689⟩,⟨⟨Z698,Z7108,Z698,Z698⟩,(R u91 Z1597 91),Z2873,(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z826,(R (R Z7273 u44 44) u108 108),Z826,Z826⟩,(R (R u102 Z1957 102) u110 110),(R u46 Z3174 46),Z5158⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z6817 u21 21) u85 85),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1197 u85 85),(R (R Z7596 u21 21) u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2444,Z3413⟩,⟨⟨(R u91 Z555 91),Z7007,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1494 u85 85) u89 89),Z7737,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2697,Z3754⟩,⟨⟨Z729,Z7149,Z729,Z729⟩,Z1646,Z2900,(R (R Z4802 u8 8) u72 72)⟩,⟨⟨(R u27 Z954 27),(R (R Z7327 u21 21) u85 85),(R u27 Z954 27),(R u27 Z954 27)⟩,(R (R (R Z2037 u8 8) u36 36) u38 38),Z3245,Z5508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5751,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1021,(R (R Z7382 u44 44) u108 108),Z1021,Z1021⟩,Z2207,Z3274⟩,⟨⟨(R Z272 u38 38),Z6898,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1248 u72 72),(R (R Z7625 u21 21) u85 85),(R Z1248 u72 72),(R Z1248 u72 72)⟩,(R u18 Z2560 18),Z3545⟩,⟨⟨(R Z617 u108 108),Z7045,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1518,Z7790,Z1518,Z1518⟩,Z2806,Z3828⟩,⟨⟨Z764,(R (R Z7189 u21 21) u85 85),Z764,Z764⟩,(R Z1786 u36 36),Z2972,(R (R Z4872 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6728,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1110,(R (R Z7454 u44 44) u108 108),Z1110,Z1110⟩,(R u46 Z2341 46),Z3312⟩,⟨⟨(R u65 Z437 65),Z6934,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7653 u44 44) u108 108),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2623,Z3632⟩,⟨⟨Z679,Z7078,Z679,Z679⟩,⟨(R u27 Z1558 27),(R (R Z7832 u44 44) u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R (R Z2856 u103 103) u117 117),Z3880⟩,⟨⟨(R Z801 u8 8),(R (R Z7231 u44 44) u108 108),(R Z801 u8 8),(R Z801 u8 8)⟩,Z1867,(R (R Z3101 u108 108) u123 123),(R Z5105 u36 36)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6786 u44 44) u108 108),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1158,(R (R Z7579 u21 21) u85 85),Z1158,Z1158⟩,Z2414,Z3373⟩,⟨⟨Z508,Z6988,Z508,Z508⟩,⟨(R u91 Z1421 91),Z7685,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2673 u36 36),Z3696⟩,⟨⟨Z703,Z7115,Z703,Z703⟩,Z1623,Z2877,(R (R (R Z4758 u8 8) u36 36) u72 72)⟩,⟨⟨(R (R (R Z878 u82 82) u85 85) u89 89),(R (R Z7277 u44 44) u108 108),(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,(R u37 Z1962 37),Z3188,Z5427⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z6841 u44 44) u108 108),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1202,(R (R Z7602 u21 21) u85 85),Z1202,Z1202⟩,Z2471,Z3432⟩,⟨⟨Z565,Z7014,Z565,Z565⟩,⟨Z1500,(R (R Z7752 u44 44) u108 108),Z1500,Z1500⟩,(R u37 Z2706 37),Z3787⟩,⟨⟨Z738,(R (R Z7154 u44 44) u108 108),Z738,Z738⟩,Z1650,Z2910,(R (R Z4822 u8 8) u72 72)⟩,⟨⟨(R u91 Z977 91),(R (R Z7331 u21 21) u85 85),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u121 Z2100 121),Z3257,Z5604⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5779 u36 36),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1033,(R (R Z7412 u21 21) u85 85),Z1033,Z1033⟩,(R (R Z2220 u108 108) u123 123),Z3279⟩,⟨⟨(R Z322 u8 8),Z6907,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1252 u72 72),(R (R Z7629 u21 21) u85 85),(R Z1252 u72 72),(R Z1252 u72 72)⟩,Z2581,Z3563⟩,⟨⟨Z643,Z7050,Z643,Z643⟩,⟨Z1531,(R (R Z7802 u44 44) u108 108),Z1531,Z1531⟩,Z2811,Z3841⟩,⟨⟨Z772,(R (R Z7216 u21 21) u85 85),Z772,Z772⟩,Z1811,(R u121 Z2976 121),(R (R Z4887 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6743,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u18 Z1114 18),(R (R Z7470 u44 44) u108 108),(R u18 Z1114 18),(R u18 Z1114 18)⟩,(R u46 (R Z2351 u38 38) 46),Z3316⟩,⟨⟨Z459,(R (R Z6963 u21 21) u85 85),Z459,Z459⟩,⟨(R u91 Z1387 91),Z7662,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2639,Z3639⟩,⟨⟨(R u46 Z684 46),(R (R Z7098 u21 21) u85 85),(R u46 Z684 46),(R u46 Z684 46)⟩,⟨(R u27 Z1571 27),Z7850,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2860,(R (R Z4033 u8 8) u72 72)⟩,⟨⟨Z809,Z7239,Z809,Z809⟩,(R u37 Z1885 37),(R u57 Z3117 57),Z5121⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6807 u21 21) u85 85),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1180,(R (R Z7586 u21 21) u85 85),Z1180,Z1180⟩,(R (R Z2432 u103 103) u109 109),Z3380⟩,⟨⟨(R u27 Z515 27),Z6996,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1425 91),(R (R Z7705 u44 44) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2682,Z3721⟩,⟨⟨Z711,Z7125,Z711,Z711⟩,Z1631,Z2886,(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R u18 Z901 18),(R (R Z7294 u21 21) u85 85),(R u18 Z901 18),(R u18 Z901 18)⟩,(R u37 Z1972 37),(R Z3205 u110 110),Z5443⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z6864 u44 44) u108 108),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1214,(R (R Z7607 u21 21) u85 85),Z1214,Z1214⟩,(R Z2486 u108 108),Z3449⟩,⟨⟨Z582,(R (R Z7020 u44 44) u108 108),Z582,Z582⟩,⟨Z1504,Z7764,Z1504,Z1504⟩,Z2754,Z3799⟩,⟨⟨Z747,Z7163,Z747,Z747⟩,(R u37 (R u1 Z1666 1) 37),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z4836 u8 8) u72 72)⟩,⟨⟨Z985,(R (R Z7336 u44 44) u108 108),Z985,Z985⟩,(R u46 Z2124 46),(R Z3262 u123 123),Z5648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5850,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1038 u82 82),(R (R Z7418 u21 21) u85 85),(R Z1038 u82 82),(R Z1038 u82 82)⟩,(R u46 (R u37 Z2284 37) 46),Z3284⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z6915,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u18 Z1327 18),(R (R Z7636 u44 44) u108 108),(R u18 Z1327 18),(R u18 Z1327 18)⟩,(R Z2592 u82 82),Z3575⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z7059,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1544,(R (R Z7824 u44 44) u108 108),Z1544,Z1544⟩,Z2827,Z3859⟩,⟨⟨Z777,(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),Z777,Z777⟩,(R (R Z1817 u97 97) u103 103),(R u121 Z2981 121),Z5075⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6751 u21 21) u85 85),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1137,(R (R Z7567 u21 21) u85 85),Z1137,Z1137⟩,Z2383,Z3326⟩,⟨⟨Z481,Z6974,Z481,Z481⟩,⟨(R u27 Z1397 27),(R (R Z7669 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2646 u123 123),Z3645⟩,⟨⟨Z688,(R (R Z7103 u21 21) u85 85),Z688,Z688⟩,(R u91 Z1590 91),Z2865,Z4673⟩,⟨⟨Z819,Z7252,Z819,Z819⟩,(R u102 (R u101 Z1935 101) 102),(R u121 Z3144 121),(R Z5138 u36 36)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6813 u21 21) u85 85),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1184,(R (R Z7592 u21 21) u85 85),Z1184,Z1184⟩,(R u46 Z2437 46),Z3386⟩,⟨⟨(R u91 Z544 91),(R (R Z7002 u44 44) u108 108),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1429 91),(R (R Z7716 u44 44) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2692,Z3746⟩,⟨⟨(R Z722 u110 110),Z7137,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1641,Z2892,(R (R Z4795 u8 8) u72 72)⟩,⟨⟨(R u18 Z909 18),(R (R Z7322 u21 21) u85 85),(R u18 Z909 18),(R u18 Z909 18)⟩,(R (R Z2032 u36 36) u38 38),(R Z3210 u110 110),(R Z5467 u36 36)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z6868 u44 44) u108 108),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1228,(R (R Z7611 u21 21) u85 85),Z1228,Z1228⟩,(R u121 Z2516 121),Z3475⟩,⟨⟨Z593,Z7029,Z593,Z593⟩,⟨Z1508,Z7773,Z1508,Z1508⟩,(R Z2776 u38 38),Z3813⟩,⟨⟨Z754,Z7169,Z754,Z754⟩,(R (R Z1734 u36 36) u38 38),(R u121 Z2939 121),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨(R u18 Z1001 18),(R (R Z7346 u44 44) u108 108),(R u18 Z1001 18),(R u18 Z1001 18)⟩,Z2163,Z3266,Z5735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5748,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1008,(R (R Z7379 u44 44) u108 108),Z1008,Z1008⟩,(R (R Z2169 u108 108) u110 110),Z3271⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z6893,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1238,(R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108),Z1238,Z1238⟩,Z2553,Z3540⟩,⟨⟨Z608,Z7037,Z608,Z608⟩,⟨Z1515,(R (R Z7780 u44 44) u108 108),Z1515,Z1515⟩,Z2794,Z3823⟩,⟨⟨Z760,(R (R Z7181 u44 44) u108 108),Z760,Z760⟩,(R u102 Z1755 102),(R u57 Z2949 57),(R (R (R Z4864 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5872,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u18 Z1107 18),(R (R Z7427 u44 44) u108 108),(R u18 Z1107 18),(R u18 Z1107 18)⟩,(R u46 Z2333 46),Z3299⟩,⟨⟨(R u1 Z417 1),Z6927,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R Z1357 u82 82) u89 89),Z7649,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,Z2606,Z3616⟩,⟨⟨Z676,(R (R Z7069 u21 21) u85 85),Z676,Z676⟩,⟨Z1552,(R (R Z7829 u44 44) u108 108),Z1552,Z1552⟩,Z2850,Z3866⟩,⟨⟨Z790,(R (R Z7226 u21 21) u85 85),Z790,Z790⟩,Z1860,Z3089,Z5095⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6776,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1147 u82 82),(R (R Z7575 u21 21) u85 85),(R Z1147 u82 82),(R Z1147 u82 82)⟩,Z2403,Z3353⟩,⟨⟨Z500,Z6980,Z500,Z500⟩,⟨(R u27 Z1402 27),Z7680,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2654,Z3690⟩,⟨⟨Z699,Z7109,Z699,Z699⟩,(R u91 Z1598 91),Z2874,(R (R Z4755 u8 8) u72 72)⟩,⟨⟨(R Z827 u72 72),(R (R Z7274 u44 44) u108 108),(R Z827 u72 72),(R Z827 u72 72)⟩,(R u37 Z1959 37),(R u46 Z3175 46),Z5176⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z6819,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1198 u85 85),(R (R Z7597 u21 21) u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u46 Z2449 46),Z3415⟩,⟨⟨(R u91 Z557 91),Z7008,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7749 u44 44) u108 108),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,Z2698,Z3756⟩,⟨⟨Z732,Z7150,Z732,Z732⟩,Z1647,Z2903,(R (R (R Z4803 u8 8) u36 36) u72 72)⟩,⟨⟨(R u91 Z967 91),(R (R Z7328 u21 21) u85 85),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u57 Z2067 57),Z3246,Z5587⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5755 u36 36),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1022,Z7390,Z1022,Z1022⟩,Z2214,Z3275⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z6899,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1249,(R (R Z7626 u21 21) u85 85),Z1249,Z1249⟩,(R u18 Z2561 18),Z3546⟩,⟨⟨Z618,(R (R Z7046 u44 44) u108 108),Z618,Z618⟩,⟨Z1519,Z7792,Z1519,Z1519⟩,Z2807,Z3830⟩,⟨⟨Z765,(R (R Z7195 u44 44) u108 108),Z765,Z765⟩,(R Z1787 u36 36),(R u121 Z2973 121),(R (R Z4884 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z6735 u21 21) u85 85),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1111,Z7464,Z1111,Z1111⟩,(R u46 Z2342 46),Z3313⟩,⟨⟨(R u65 Z441 65),(R (R Z6939 u44 44) u108 108),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1379 91),Z7656,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2626,Z3633⟩,⟨⟨(R u46 Z680 46),(R (R Z7095 u21 21) u85 85),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u27 Z1560 27),Z7843,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2857 u103 103),Z3881⟩,⟨⟨(R Z803 u8 8),Z7235,(R Z803 u8 8),(R Z803 u8 8)⟩,(R Z1870 u108 108),(R (R Z3102 u108 108) u123 123),Z5115⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6789,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1167,(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),Z1167,Z1167⟩,Z2415,Z3375⟩,⟨⟨Z509,Z6989,Z509,Z509⟩,⟨(R u91 Z1422 91),Z7688,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2674,Z3716⟩,⟨⟨Z705,Z7118,Z705,Z705⟩,Z1626,Z2878,(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R u18 Z884 18),Z7284,(R u18 Z884 18),(R u18 Z884 18)⟩,(R u37 Z1969 37),Z3195,Z5431⟩⟩,⟨⟨⟨Z183,Z6846,Z183,Z183⟩,⟨Z1205,(R (R Z7603 u21 21) u85 85),Z1205,Z1205⟩,(R (R Z2482 u108 108) u110 110),Z3434⟩,⟨⟨Z570,(R (R Z7017 u44 44) u108 108),Z570,Z570⟩,⟨Z1501,(R (R Z7753 u44 44) u108 108),Z1501,Z1501⟩,(R u37 Z2714 37),Z3789⟩,⟨⟨Z739,(R (R Z7155 u44 44) u108 108),Z739,Z739⟩,Z1651,Z2911,(R (R Z4826 u8 8) u72 72)⟩,⟨⟨(R u91 Z979 91),Z7332,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u121 Z2106 121),(R Z3258 u123 123),Z5606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5847,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1034,(R (R Z7413 u21 21) u85 85),Z1034,Z1034⟩,(R (R Z2221 u108 108) u123 123),Z3281⟩,⟨⟨(R Z323 u8 8),Z6908,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1253 u72 72),(R (R Z7630 u21 21) u85 85),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R Z2589 u82 82),Z3564⟩,⟨⟨(R Z665 u69 69),(R (R Z7055 u21 21) u85 85),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1533,Z7810,Z1533,Z1533⟩,Z2813,Z3849⟩,⟨⟨Z773,(R (R Z7217 u21 21) u85 85),Z773,Z773⟩,(R (R Z1812 u97 97) u103 103),(R u121 Z2978 121),(R (R Z4890 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z6745,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1115,(R (R Z7471 u44 44) u108 108),Z1115,Z1115⟩,(R u46 (R Z2353 u38 38) 46),Z3317⟩,⟨⟨Z463,(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),Z463,Z463⟩,⟨(R u91 Z1388 91),Z7664,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2641 u123 123),Z3641⟩,⟨⟨Z685,(R (R Z7099 u21 21) u85 85),Z685,Z685⟩,⟨(R u27 Z1572 27),Z7851,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2861,Z4175⟩,⟨⟨Z810,Z7244,Z810,Z810⟩,(R (R u37 Z1888 37) u38 38),(R u57 Z3118 57),Z5124⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6808 u21 21) u85 85),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1181,(R (R Z7588 u21 21) u85 85),Z1181,Z1181⟩,(R Z2433 u103 103),Z3382⟩,⟨⟨(R u27 Z518 27),Z6997,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1426 91),(R (R Z7713 u44 44) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2683,Z3722⟩,⟨⟨Z714,(R (R Z7130 u44 44) u108 108),Z714,Z714⟩,Z1632,Z2887,(R (R Z4766 u8 8) u72 72)⟩,⟨⟨(R u18 Z905 18),(R (R Z7300 u44 44) u108 108),(R u18 Z905 18),(R u18 Z905 18)⟩,(R u37 Z1973 37),(R Z3207 u110 110),Z5461⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z6865 u44 44) u108 108),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1224 u8 8),(R (R Z7608 u21 21) u85 85),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R (R Z2487 u108 108) u110 110),Z3463⟩,⟨⟨(R Z588 u44 44),(R (R Z7021 u44 44) u108 108),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1505,Z7768,Z1505,Z1505⟩,Z2755,Z3805⟩,⟨⟨Z751,Z7166,Z751,Z751⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2931 121),(R (R Z4837 u8 8) u72 72)⟩,⟨⟨Z989,Z7338,Z989,Z989⟩,(R u46 Z2134 46),(R Z3263 u123 123),Z5659⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5851,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1039 u82 82),(R (R Z7419 u21 21) u85 85),(R Z1039 u82 82),(R Z1039 u82 82)⟩,(R u46 (R u37 Z2285 37) 46),Z3291⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z6920,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R Z1330 u25 25),Z7640,(R Z1330 u25 25),(R Z1330 u25 25)⟩,(R Z2593 u82 82),Z3577⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z7060,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1546,(R (R Z7825 u44 44) u108 108),Z1546,Z1546⟩,Z2829,Z3860⟩,⟨⟨Z778,(R (R Z7222 u21 21) u85 85),Z778,Z778⟩,Z1847,(R u121 Z2982 121),(R Z5078 u36 36)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6754,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1143 u82 82) u85 85),(R (R Z7568 u21 21) u85 85),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,Z2388,Z3339⟩,⟨⟨Z483,(R (R Z6975 u44 44) u108 108),Z483,Z483⟩,⟨(R u27 Z1398 27),(R (R Z7670 u44 44) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2647,Z3661⟩,⟨⟨(R u46 Z689 46),(R (R Z7104 u21 21) u85 85),(R u46 Z689 46),(R u46 Z689 46)⟩,(R u91 Z1591 91),Z2867,(R (R (R Z4741 u8 8) u36 36) u72 72)⟩,⟨⟨Z822,(R (R Z7258 u44 44) u108 108),Z822,Z822⟩,(R u102 (R u101 Z1937 101) 102),Z3158,Z5141⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6814 u21 21) u85 85),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1193,(R (R Z7593 u21 21) u85 85),Z1193,Z1193⟩,(R u46 Z2438 46),Z3390⟩,⟨⟨(R u91 Z548 91),Z7004,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1430 91),(R (R Z7717 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2693,Z3749⟩,⟨⟨Z724,(R (R Z7138 u44 44) u108 108),Z724,Z724⟩,Z1642,Z2894,(R (R Z4797 u8 8) u72 72)⟩,⟨⟨Z936,(R (R Z7323 u21 21) u85 85),Z936,Z936⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3211,Z5497⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z6880,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1229,(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),Z1229,Z1229⟩,(R u121 Z2529 121),Z3489⟩,⟨⟨Z596,Z7030,Z596,Z596⟩,⟨Z1511,Z7774,Z1511,Z1511⟩,(R Z2777 u38 38),Z3816⟩,⟨⟨Z755,Z7173,Z755,Z755⟩,(R (R Z1735 u36 36) u38 38),(R u121 Z2940 121),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨(R u18 Z1002 18),Z7351,(R u18 Z1002 18),(R u18 Z1002 18)⟩,(R (R Z2164 u108 108) u110 110),Z3267,Z5736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5749,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1009,(R (R Z7380 u44 44) u108 108),Z1009,Z1009⟩,Z2170,Z3272⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z6894 u44 44) u108 108),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1240,(R (R Z7623 u21 21) u85 85),Z1240,Z1240⟩,(R u18 Z2554 18),Z3542⟩,⟨⟨(R Z613 u108 108),Z7041,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1516,(R (R Z7781 u44 44) u108 108),Z1516,Z1516⟩,(R u102 Z2798 102),Z3824⟩,⟨⟨Z761,Z7184,Z761,Z761⟩,(R Z1762 u97 97),(R u57 Z2950 57),(R (R (R Z4865 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z6718 u21 21) u85 85),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z1108 18),(R (R Z7437 u44 44) u108 108),(R u18 Z1108 18),(R u18 Z1108 18)⟩,(R u46 Z2335 46),Z3303⟩,⟨⟨(R Z429 u25 25),Z6928,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨(R (R Z1358 u82 82) u89 89),Z7650,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,(R Z2616 u59 59),Z3619⟩,⟨⟨Z677,Z7071,Z677,Z677⟩,⟨Z1553,(R (R Z7830 u44 44) u108 108),Z1553,Z1553⟩,(R (R Z2853 u103 103) u117 117),Z3868⟩,⟨⟨Z796,Z7228,Z796,Z796⟩,(R Z1865 u108 108),Z3096,Z5100⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6777,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1148,(R (R Z7576 u21 21) u85 85),Z1148,Z1148⟩,Z2404,Z3359⟩,⟨⟨Z506,Z6983,Z506,Z506⟩,⟨(R u27 Z1403 27),Z7682,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2660,Z3691⟩,⟨⟨Z700,(R (R Z7111 u44 44) u108 108),Z700,Z700⟩,Z1606,Z2875,(R (R Z4756 u8 8) u72 72)⟩,⟨⟨(R Z828 u72 72),(R (R Z7275 u44 44) u108 108),(R Z828 u72 72),(R Z828 u72 72)⟩,(R u37 Z1960 37),(R u46 Z3178 46),Z5177⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z6822 u44 44) u108 108),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1200 u85 85),(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u46 Z2450 46),Z3417⟩,⟨⟨(R u91 Z558 91),Z7011,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1496 u89 89),(R (R Z7750 u44 44) u108 108),(R Z1496 u89 89),(R Z1496 u89 89)⟩,Z2699,Z3763⟩,⟨⟨Z733,Z7151,Z733,Z733⟩,Z1648,Z2908,(R (R Z4807 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),(R (R Z7329 u21 21) u85 85),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u57 Z2076 57),Z3247,Z5594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5774 u36 36),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1025,Z7392,Z1025,Z1025⟩,(R (R Z2217 u108 108) u123 123),Z3277⟩,⟨⟨Z300,Z6901,Z300,Z300⟩,⟨(R Z1250 u72 72),(R (R Z7627 u21 21) u85 85),(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2570,Z3550⟩,⟨⟨Z640,Z7048,Z640,Z640⟩,⟨Z1520,(R (R Z7798 u44 44) u108 108),Z1520,Z1520⟩,Z2808,Z3833⟩,⟨⟨Z768,Z7198,Z768,Z768⟩,(R Z1788 u36 36),(R u121 Z2974 121),(R (R Z4885 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6738,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u18 Z1112 18),Z7465,(R u18 Z1112 18),(R u18 Z1112 18)⟩,(R u46 Z2345 46),Z3314⟩,⟨⟨(R u65 Z443 65),(R (R Z6959 u21 21) u85 85),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1380 91),Z7657,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2630,Z3635⟩,⟨⟨(R u46 Z681 46),(R (R Z7096 u21 21) u85 85),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u27 Z1565 27),Z7844,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R (R Z2858 u103 103) u117 117),Z3883⟩,⟨⟨Z804,Z7236,Z804,Z804⟩,(R u37 Z1879 37),(R (R Z3103 u108 108) u123 123),Z5116⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6790,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1168,(R (R Z7584 u21 21) u85 85),Z1168,Z1168⟩,Z2427,Z3376⟩,⟨⟨Z510,Z6992,Z510,Z510⟩,⟨(R u91 Z1423 91),Z7696,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2677,Z3718⟩,⟨⟨Z708,(R (R Z7121 u44 44) u108 108),Z708,Z708⟩,Z1628,Z2879,(R (R Z4762 u8 8) u72 72)⟩,⟨⟨(R u18 Z887 18),Z7290,(R u18 Z887 18),(R u18 Z887 18)⟩,(R u37 Z1970 37),Z3197,Z5432⟩⟩,⟨⟨⟨Z187,Z6859,Z187,Z187⟩,⟨Z1206,(R (R Z7604 u21 21) u85 85),Z1206,Z1206⟩,(R (R Z2483 u108 108) u110 110),Z3441⟩,⟨⟨Z576,(R (R Z7018 u44 44) u108 108),Z576,Z576⟩,⟨Z1502,Z7759,Z1502,Z1502⟩,(R Z2722 u21 21),Z3791⟩,⟨⟨Z742,(R (R Z7156 u44 44) u108 108),Z742,Z742⟩,Z1652,(R u57 Z2924 57),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),Z7333,(R u91 Z980 91),(R u91 Z980 91)⟩,Z2117,(R Z3259 u123 123),(R Z5611 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5848,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1035,(R (R Z7415 u21 21) u85 85),Z1035,Z1035⟩,(R u46 (R u37 Z2278 37) 46),Z3282⟩,⟨⟨(R Z324 u8 8),(R (R Z6910 u44 44) u108 108),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u18 Z1321 18),(R (R Z7631 u21 21) u85 85),(R u18 Z1321 18),(R u18 Z1321 18)⟩,(R Z2590 u82 82),Z3572⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z7056,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1540,Z7815,Z1540,Z1540⟩,Z2817,Z3854⟩,⟨⟨Z774,(R (R Z7218 u21 21) u85 85),Z774,Z774⟩,(R (R Z1813 u97 97) u103 103),(R u121 Z2979 121),(R (R Z4899 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6746,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1135,(R (R Z7472 u44 44) u108 108),Z1135,Z1135⟩,(R u46 (R Z2354 u38 38) 46),Z3319⟩,⟨⟨Z478,(R (R Z6968 u21 21) u85 85),Z478,Z478⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z7665,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R Z2642 u123 123),Z3642⟩,⟨⟨(R u46 Z686 46),(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),(R u46 Z686 46),(R u46 Z686 46)⟩,(R u91 Z1585 91),Z2862,(R Z4565 u36 36)⟩,⟨⟨Z815,Z7248,Z815,Z815⟩,(R u102 (R u101 Z1932 101) 102),(R u121 Z3132 121),Z5127⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6810 u21 21) u85 85),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1182,(R (R Z7589 u21 21) u85 85),Z1182,Z1182⟩,(R (R Z2434 u103 103) u109 109),Z3384⟩,⟨⟨(R u27 Z522 27),Z7000,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1427 91),(R (R Z7714 u44 44) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2686,Z3724⟩,⟨⟨Z718,Z7133,Z718,Z718⟩,Z1635,Z2889,(R (R Z4778 u8 8) u72 72)⟩,⟨⟨(R u18 Z906 18),(R (R Z7320 u21 21) u85 85),(R u18 Z906 18),(R u18 Z906 18)⟩,(R u37 Z1974 37),(R Z3208 u110 110),Z5462⟩⟩,⟨⟨⟨Z191,(R (R Z6866 u44 44) u108 108),Z191,Z191⟩,⟨(R Z1225 u8 8),(R (R Z7609 u21 21) u85 85),(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u57 Z2490 57),Z3465⟩,⟨⟨(R Z590 u44 44),Z7027,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1506,(R (R Z7769 u44 44) u108 108),Z1506,Z1506⟩,Z2766,Z3810⟩,⟨⟨Z752,Z7167,Z752,Z752⟩,Z1712,(R u121 Z2932 121),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R u18 Z992 18),Z7341,(R u18 Z992 18),(R u18 Z992 18)⟩,(R u46 Z2135 46),Z3264,Z5703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5869,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1041 u82 82),(R (R Z7420 u21 21) u85 85),(R Z1041 u82 82),(R Z1041 u82 82)⟩,(R u37 Z2291 37),Z3293⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z6921,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1345,Z7643,Z1345,Z1345⟩,Z2594,Z3579⟩,⟨⟨Z671,(R (R Z7061 u44 44) u108 108),Z671,Z671⟩,⟨Z1547,(R (R Z7826 u44 44) u108 108),Z1547,Z1547⟩,Z2830,Z3861⟩,⟨⟨Z781,(R (R Z7223 u21 21) u85 85),Z781,Z781⟩,Z1848,(R Z3074 u59 59),Z5089⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6761,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R Z7570 u21 21) u85 85),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,Z2389,Z3341⟩,⟨⟨Z484,Z6977,Z484,Z484⟩,⟨(R u27 Z1399 27),(R (R Z7671 u44 44) u108 108),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2648,Z3663⟩,⟨⟨(R u46 Z690 46),(R (R Z7105 u21 21) u85 85),(R u46 Z690 46),(R u46 Z690 46)⟩,(R u91 Z1592 91),Z2869,(R (R Z4744 u8 8) u72 72)⟩,⟨⟨(R Z824 u72 72),Z7263,(R Z824 u72 72),(R Z824 u72 72)⟩,(R u102 (R u101 Z1938 101) 102),(R u46 Z3166 46),(R Z5150 u36 36)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6815 u21 21) u85 85),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1194,(R (R Z7594 u21 21) u85 85),Z1194,Z1194⟩,(R u46 Z2439 46),Z3403⟩,⟨⟨(R u91 Z550 91),Z7005,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z7734 u44 44) u108 108),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,Z2695,Z3750⟩,⟨⟨Z726,Z7140,Z726,Z726⟩,Z1643,Z2896,(R (R Z4800 u8 8) u72 72)⟩,⟨⟨(R u27 Z941 27),(R (R Z7324 u21 21) u85 85),(R u27 Z941 27),(R u27 Z941 27)⟩,(R (R (R Z2034 u8 8) u36 36) u38 38),Z3219,Z5506⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z6881,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1231,(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),Z1231,Z1231⟩,(R (R Z2537 u97 97) u117 117),Z3495⟩,⟨⟨Z602,Z7031,Z602,Z602⟩,⟨Z1512,(R (R Z7777 u44 44) u108 108),Z1512,Z1512⟩,(R Z2778 u38 38),Z3817⟩,⟨⟨Z757,Z7176,Z757,Z757⟩,(R Z1737 u38 38),(R u121 Z2942 121),(R (R (R Z4859 u8 8) u36 36) u72 72)⟩,⟨⟨(R u18 Z1003 18),(R (R Z7363 u44 44) u108 108),(R u18 Z1003 18),(R u18 Z1003 18)⟩,(R (R Z2165 u108 108) u110 110),Z3268,Z5737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5750,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1014,(R (R Z7381 u44 44) u108 108),Z1014,Z1014⟩,(R (R Z2193 u44 44) u59 59),Z3273⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z6897,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1242,(R (R Z7624 u21 21) u85 85),Z1242,Z1242⟩,(R u18 Z2557 18),Z3543⟩,⟨⟨(R Z614 u108 108),Z7042,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1517,Z7789,Z1517,Z1517⟩,(R Z2801 u117 117),Z3825⟩,⟨⟨Z763,Z7186,Z763,Z763⟩,Z1765,(R u57 Z2953 57),(R (R Z4869 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6724 u44 44) u108 108),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1109,Z7440,Z1109,Z1109⟩,(R u46 Z2336 46),Z3310⟩,⟨⟨(R u65 Z434 65),(R (R Z6933 u21 21) u85 85),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1363 27),Z7652,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R Z2618 u59 59),Z3620⟩,⟨⟨(R u46 Z678 46),(R (R Z7075 u44 44) u108 108),(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u27 Z1554 27),(R (R Z7831 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R (R Z2855 u103 103) u117 117),Z3875⟩,⟨⟨(R Z799 u8 8),Z7229,(R Z799 u8 8),(R Z799 u8 8)⟩,(R Z1866 u108 108),(R Z3100 u123 123),Z5101⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6785,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1154,(R (R Z7578 u21 21) u85 85),Z1154,Z1154⟩,Z2406,Z3372⟩,⟨⟨Z507,(R (R Z6985 u44 44) u108 108),Z507,Z507⟩,⟨(R u27 Z1404 27),Z7683,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2662,Z3694⟩,⟨⟨Z702,Z7114,Z702,Z702⟩,Z1620,Z2876,(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R Z829 u72 72),(R (R Z7276 u44 44) u108 108),(R Z829 u72 72),(R Z829 u72 72)⟩,(R u37 Z1961 37),Z3186,Z5181⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z6832 u44 44) u108 108),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1201,(R (R Z7601 u21 21) u85 85),Z1201,Z1201⟩,Z2455,Z3420⟩,⟨⟨Z560,Z7013,Z560,Z560⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z7751 u44 44) u108 108),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R u37 Z2703 37),Z3784⟩,⟨⟨Z735,(R (R Z7153 u44 44) u108 108),Z735,Z735⟩,Z1649,Z2909,(R (R Z4809 u8 8) u72 72)⟩,⟨⟨(R u91 Z973 91),(R (R Z7330 u21 21) u85 85),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u121 Z2093 121),Z3251,Z5602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5775 u36 36),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1032,(R (R Z7411 u21 21) u85 85),Z1032,Z1032⟩,(R (R Z2219 u108 108) u123 123),Z3278⟩,⟨⟨(R Z321 u8 8),Z6906,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1251 u72 72),(R (R Z7628 u21 21) u85 85),(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2579,Z3551⟩,⟨⟨Z642,Z7049,Z642,Z642⟩,⟨Z1530,(R (R Z7801 u44 44) u108 108),Z1530,Z1530⟩,Z2810,Z3835⟩,⟨⟨Z770,(R (R Z7215 u21 21) u85 85),Z770,Z770⟩,Z1791,(R u121 Z2975 121),(R (R Z4886 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z6741 u44 44) u108 108),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z1113 18),(R (R Z7469 u44 44) u108 108),(R u18 Z1113 18),(R u18 Z1113 18)⟩,(R u46 (R Z2350 u38 38) 46),Z3315⟩,⟨⟨(R Z455 u89 89),(R (R Z6961 u21 21) u85 85),(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u91 Z1381 91),(R (R Z7660 u44 44) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2632,Z3637⟩,⟨⟨Z682,(R (R Z7097 u21 21) u85 85),Z682,Z682⟩,⟨(R u27 Z1570 27),Z7849,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2859,(R (R Z4021 u8 8) u72 72)⟩,⟨⟨Z807,Z7238,Z807,Z807⟩,(R u37 Z1880 37),(R u57 Z3112 57),(R Z5117 u36 36)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6792,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1170 u21 21),(R (R Z7585 u21 21) u85 85),(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R (R Z2430 u103 103) u109 109),Z3378⟩,⟨⟨Z511,(R (R Z6994 u44 44) u108 108),Z511,Z511⟩,⟨(R u91 Z1424 91),(R (R Z7698 u44 44) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2680,Z3719⟩,⟨⟨Z709,Z7124,Z709,Z709⟩,Z1630,Z2881,(R (R Z4764 u8 8) u72 72)⟩,⟨⟨(R u18 Z896 18),Z7291,(R u18 Z896 18),(R u18 Z896 18)⟩,(R u37 Z1971 37),Z3199,Z5441⟩⟩,⟨⟨⟨(R Z188 u72 72),Z6860,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1208,(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),Z1208,Z1208⟩,(R Z2485 u110 110),Z3443⟩,⟨⟨Z577,(R (R Z7019 u44 44) u108 108),Z577,Z577⟩,⟨Z1503,Z7761,Z1503,Z1503⟩,Z2753,Z3792⟩,⟨⟨Z744,(R (R Z7157 u44 44) u108 108),Z744,Z744⟩,Z1655,(R u57 Z2926 57),(R (R (R Z4828 u8 8) u36 36) u72 72)⟩,⟨⟨(R u91 Z982 91),Z7334,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u46 Z2122 46),(R Z3260 u123 123),Z5641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5849,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1037 u82 82),(R (R (R (R Z7416 u21 21) u44 44) u85 85) u108 108),(R Z1037 u82 82),(R Z1037 u82 82)⟩,(R u46 (R u37 Z2281 37) 46),Z3283⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z6912,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u18 Z1324 18),(R (R Z7632 u21 21) u85 85),(R u18 Z1324 18),(R u18 Z1324 18)⟩,(R Z2591 u82 82),Z3574⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z7057,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1541,(R (R Z7823 u44 44) u108 108),Z1541,Z1541⟩,Z2819,Z3858⟩,⟨⟨Z775,(R (R Z7219 u21 21) u85 85),Z775,Z775⟩,(R (R Z1814 u97 97) u103 103),(R u121 Z2980 121),Z4906⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6747,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1136,(R (R Z7473 u44 44) u108 108),Z1136,Z1136⟩,Z2382,Z3322⟩,⟨⟨Z480,Z6973,Z480,Z480⟩,⟨(R u27 Z1395 27),(R (R Z7668 u44 44) u108 108),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R Z2645 u123 123),Z3644⟩,⟨⟨(R u46 Z687 46),(R (R Z7102 u21 21) u85 85),(R u46 Z687 46),(R u46 Z687 46)⟩,(R u91 Z1586 91),Z2863,Z4607⟩,⟨⟨Z816,(R (R Z7250 u44 44) u108 108),Z816,Z816⟩,(R u102 (R u101 Z1934 101) 102),(R u121 Z3138 121),Z5132⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1183,(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),Z1183,Z1183⟩,Z2435,Z3385⟩,⟨⟨(R u27 Z531 27),Z7001,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1428 91),(R (R Z7715 u44 44) u108 108),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2688,Z3743⟩,⟨⟨(R Z719 u110 110),Z7134,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1640,Z2890,(R (R (R Z4789 u8 8) u36 36) u72 72)⟩,⟨⟨(R u18 Z907 18),(R (R Z7321 u21 21) u85 85),(R u18 Z907 18),(R u18 Z907 18)⟩,Z2011,(R Z3209 u110 110),Z5463⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z6867 u44 44) u108 108),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1227 u8 8),(R (R Z7610 u21 21) u85 85),(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u57 Z2499 57),Z3472⟩,⟨⟨Z592,Z7028,Z592,Z592⟩,⟨Z1507,Z7771,Z1507,Z1507⟩,(R Z2774 u38 38),Z3811⟩,⟨⟨Z753,Z7168,Z753,Z753⟩,(R (R Z1733 u36 36) u38 38),(R u121 Z2933 121),(R (R Z4847 u8 8) u72 72)⟩,⟨⟨Z999,Z7343,Z999,Z999⟩,Z2152,Z3265,Z5734⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5870,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1095,(R (R Z7421 u21 21) u85 85),Z1095,Z1095⟩,(R u46 Z2330 46),Z3294⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z6922,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R (R Z1354 u82 82) u89 89),(R (R Z7645 u44 44) u108 108),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,Z2600,Z3593⟩,⟨⟨Z673,Z7064,Z673,Z673⟩,⟨Z1548,(R (R Z7827 u44 44) u108 108),Z1548,Z1548⟩,Z2837,Z3863⟩,⟨⟨Z784,(R (R Z7224 u21 21) u85 85),Z784,Z784⟩,Z1854,(R (R Z3075 u44 44) u59 59),Z5090⟩⟩,⟨⟨⟨Z88,(R (R Z6766 u21 21) u85 85),Z88,Z88⟩,⟨(R Z1145 u85 85),(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),(R Z1145 u85 85),(R Z1145 u85 85)⟩,Z2394,Z3351⟩,⟨⟨Z489,Z6978,Z489,Z489⟩,⟨(R u27 Z1400 27),(R (R Z7672 u44 44) u108 108),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2651,Z3670⟩,⟨⟨(R u46 Z691 46),(R (R Z7106 u21 21) u85 85),(R u46 Z691 46),(R u46 Z691 46)⟩,(R u91 Z1596 91),Z2871,(R (R Z4752 u8 8) u72 72)⟩,⟨⟨(R Z825 u72 72),Z7264,(R Z825 u72 72),(R Z825 u72 72)⟩,(R u102 (R u101 Z1941 101) 102),(R u46 Z3172 46),(R Z5151 u36 36)⟩⟩,⟨⟨⟨Z141,(R (R Z6816 u21 21) u85 85),Z141,Z141⟩,⟨(R Z1196 u85 85),(R (R Z7595 u21 21) u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2443,Z3410⟩,⟨⟨(R u91 Z554 91),Z7006,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1476,Z7736,Z1476,Z1476⟩,Z2696,Z3752⟩,⟨⟨Z728,(R (R Z7145 u44 44) u108 108),Z728,Z728⟩,Z1644,Z2898,(R (R Z4801 u8 8) u72 72)⟩,⟨⟨(R u27 Z945 27),(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),(R u27 Z945 27),(R u27 Z945 27)⟩,(R (R Z2035 u8 8) u38 38),(R Z3234 u59 59),Z5507⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z6889,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1232,(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),Z1232,Z1232⟩,Z2541,Z3510⟩,⟨⟨Z603,Z7032,Z603,Z603⟩,⟨Z1513,(R (R Z7778 u44 44) u108 108),Z1513,Z1513⟩,(R Z2779 u38 38),Z3818⟩,⟨⟨Z758,Z7177,Z758,Z758⟩,(R u102 Z1749 102),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R (R Z4862 u8 8) u36 36) u72 72)⟩,⟨⟨(R u18 Z1004 18),(R (R Z7370 u44 44) u108 108),(R u18 Z1004 18),(R u18 Z1004 18)⟩,(R (R Z2166 u108 108) u110 110),Z3269,Z5741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19315 ok19315)
