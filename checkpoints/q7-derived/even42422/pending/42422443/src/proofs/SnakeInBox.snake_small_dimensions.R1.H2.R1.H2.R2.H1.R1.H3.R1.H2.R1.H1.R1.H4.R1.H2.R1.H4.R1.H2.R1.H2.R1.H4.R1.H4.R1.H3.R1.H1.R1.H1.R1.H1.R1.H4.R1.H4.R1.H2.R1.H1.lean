import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s21569 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 95119098552453) (lf 9150666042126304673878) (lf 95119098552453) (lf 95119098552453)) (lf 9445602264933595480224) (lf 62129856716849)) (node (node (lf 81605370723245044522893318) (lf 1080959577745129518) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 26941189349391) (lf 103363220307976) (lf 26941189349391) (lf 26941189349391)) (lf 1108007568553853078) (lf 1153058410315284712)) (node (node (lf 7895918115861830975622) (lf 1008900885000749084) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857884217955877012) (lf 122056528871456) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 53332689952801) (lf 70926620958785)) (node (node (lf 88521357615247) (lf 1116991675178090548) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100906021037) (lf 693635711844433940) (lf 139100906021037) (lf 139100906021037)) (lf 7047258153) (lf 3326251))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 11745419427) (lf 9372063014101892137072) (lf 11745419427) (lf 11745419427)) (lf 5436399625) (lf 132507124957360)) (node (node (lf 96767761850504) (lf 837764098891923480) (lf 96767761850504) (lf 96767761850504)) (node (lf 8781505959783715618958) (lf 8191093033839028895752) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 696345) (lf 70926889492541)) (node (node (lf 720660063086346376) (lf 9298023790048298139676) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9076653869361316282518) (lf 14898937898) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 17181712544) (lf 9482770504547611443392)) (node (node (lf 8191210140627843104910) (lf 1008923975818674262) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564735) (lf 96762392346666) (lf 1564735) (lf 1564735)) (lf 9150666052579048063144) (lf 3522875))) (node (node (node (lf 4764852231) (lf 1008923970718318603) (lf 4764852231) (lf 4764852231)) (node (lf 128104447402149) (lf 16577429564) (lf 128104447402149) (lf 128104447402149)) (lf 5436465223) (lf 1859795)) (node (node (lf 83418980732527781374738436) (lf 9371810764144247308312) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751766673) (lf 103363622961166) (lf 106114751766673) (lf 106114751766673)) (lf 8389304349) (lf 141304358985967)) (node (node (lf 102265185861787) (lf 9372080982320913285148) (lf 102265185861787) (lf 102265185861787)) (node (lf 12416524441) (lf 12617351228) (lf 12416524441) (lf 12416524441)) (lf 15638241445) (lf 3178773)) (node (node (lf 88521223381137) (lf 9298167915131978907694) (lf 88521223381137) (lf 88521223381137)) (node (lf 17114325167) (lf 1044943972181082182) (lf 17114325167) (lf 17114325167)) (lf 1639378441600868458) (lf 3178833))) (node (node (node (lf 92919001325701) (lf 1008892088102420508) (lf 92919001325701) (lf 92919001325701)) (node (lf 8560081976655523119240) (lf 15972810803) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 117661972979858) (lf 16443547861)) (node (node (lf 6641530511650192507012) (lf 9372080980121890029592) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466515) (lf 140747421515796) (lf 1466515) (lf 1466515)) (lf 140202833862871) (lf 70927023841377)) (node (node (lf 87971467575444) (lf 8265006128515753967656) (lf 87971467575444) (lf 87971467575444)) (node (lf 35738222026805) (lf 130856782774366) (lf 35738222026805) (lf 35738222026805)) (lf 9076870068535266394278) (lf 3178785)) (node (node (lf 6644129827) (lf 9298239982621621616704) (lf 6644129827) (lf 6644129827)) (lf 106115691323553) (lf 140203907735727) (lf 3277151)))) (node (node (node (node (lf 155655) (lf 3539313) (lf 155655) (lf 155655)) (node (lf 99517413499013) (lf 9150666047623862812768) (lf 99517413499013) (lf 99517413499013)) (lf 1876181) (lf 70926084186193)) (node (node (lf 86871083442310) (lf 1135030261064368224) (lf 86871083442310) (lf 86871083442310)) (node (lf 91277957943850287122137102) (lf 127552476479496) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 8120885333) (lf 1153058410315186360)) (node (node (lf 2214797333) (lf 1135001674567352348) (lf 2214797333) (lf 2214797333)) (node (lf 1564857) (lf 96768029491236) (lf 1564857) (lf 1564857)) (lf 794657) (lf 141304358969585)) (node (node (lf 122606352326807) (lf 1135009372222488634) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557073053) (lf 84667764391962) (lf 106115557073053) (lf 106115557073053)) (lf 8121032745) (lf 3211569))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (node (lf 15503515783) (lf 16577003528) (lf 15503515783) (lf 15503515783)) (lf 860241) (lf 2023669)) (node (node (lf 1812127763) (lf 1008900884732313624) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446959) (lf 792708306576998408) (lf 62126769446959) (lf 62126769446959)) (lf 8120967193) (lf 141304224768189)) (node (node (lf 828750302635262088) (lf 9371909845535072895004) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3825639449) (lf 17180917802) (lf 3825639449) (lf 3825639449)) (lf 15504007331) (lf 3326211)) (node (node (lf 35736342749213) (lf 1026943871886327904) (lf 35736342749213) (lf 35736342749213)) (node (lf 4228341807) (lf 8781541988576371720240) (lf 4228341807) (lf 4228341807)) (lf 1117024664621449384) (lf 3375425))) (node (node (node (lf 13355786375) (lf 702645114417414168) (lf 13355786375) (lf 13355786375)) (node (lf 101716705222821) (lf 16577511494) (lf 101716705222821) (lf 101716705222821)) (lf 6375989319) (lf 2007157)) (node (node (lf 86321931657363) (lf 9150539907251877609496) (lf 86321931657363) (lf 86321931657363)) (node (lf 132504104607889) (lf 127552879132686) (lf 132504104607889) (lf 132504104607889)) (lf 1567320846086340636) (lf 141304358756543)) (node (node (lf 18143888236565) (lf 1144008873956327454) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 122059079008326) (lf 1531963) (lf 1531963)) (lf 61029942616163) (lf 3326229)) (node (node (lf 123708011454621) (lf 8855401024664405458996) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356162593) (lf 127550597431376) (lf 35738356162593) (lf 35738356162593)) (lf 69826572574827) (lf 3293521))) (node (node (node (lf 756683911430455428) (lf 1008893187614048286) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10994736874783047434250) (lf 891811142040076302) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 696341) (lf 1040503)) (node (node (lf 7822230220957683957892) (lf 9371657643955939688476) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93091568025198314593337380) (lf 96767358402586) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 123160269340830) (lf 70927023808577)) (node (node (lf 1302559) (lf 9298167911833444024360) (lf 1302559) (lf 1302559)) (node (lf 68723570860085) (lf 15972810860) (lf 68723570860085) (lf 68723570860085)) (lf 1908841) (lf 3326241)) (node (node (lf 1351717) (lf 9372081002112122585152) (lf 1351717) (lf 1351717)) (lf 106115557171361) (lf 139654084812974) (lf 3514795)))) (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (node (lf 8412526037914533249156) (lf 9372063005305799114848) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1630279) (lf 62129454063665)) (node (node (lf 88520417992841) (lf 774704908015468568) (lf 88520417992841) (lf 88520417992841)) (node (lf 105015240155279) (lf 666607517010395144) (lf 105015240155279) (lf 105015240155279)) (lf 6510272537) (lf 8523833403)) (node (node (lf 84626873552489231146975240) (lf 7084360458003596869660) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564851) (lf 127554355527716) (lf 1564851) (lf 1564851)) (lf 8657838161) (lf 141304224751809)) (node (node (lf 87421577519247) (lf 1116998272247857216) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100905971869) (lf 8191147090228696973344) (lf 139100905971869) (lf 139100905971869)) (lf 136905372803303) (lf 3375413))) (node (node (node (lf 11074183301) (lf 131951059927107) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128485) (lf 16577101844) (lf 57727649128485) (lf 57727649128485)) (lf 1477237857751449608) (lf 2007219)) (node (node (lf 10403111059) (lf 1135001674298916888) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526737) (lf 8560181037701221892104) (lf 97318524526737) (lf 97318524526737)) (lf 745555) (lf 139105000128700)) (node (node (lf 85232590831888008332066826) (lf 9371954881531346681884) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120705081) (lf 122057602613296) (lf 8120705081) (lf 8120705081)) (lf 64328745951333) (lf 3178761)) (node (node (lf 10625756950164884652056) (lf 1144037462198173792) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953575611) (lf 1044931877821808688) (lf 12953575611) (lf 12953575611)) (lf 7449960491) (lf 3547567))) (node (node (node (lf 13355901063) (lf 1080947483117223960) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160357) (lf 2023504) (lf 128105521160357) (lf 128105521160357)) (lf 6375989263) (lf 7852433461)) (node (node (lf 117110136283283) (lf 8855446045267516456984) (lf 117110136283283) (lf 117110136283283)) (node (lf 8855301943827497320592) (lf 84672327663636) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 53332690001951) (lf 9445881521099734106334)) (node (node (lf 4093878299) (lf 9298239963929923944478) (lf 4093878299) (lf 4093878299)) (node (lf 105016045559963) (lf 140750776959046) (lf 105016045559963) (lf 105016045559963)) (lf 128108608643271) (lf 3195163)) (node (node (lf 123708011454609) (lf 8265006138411358617658) (lf 123708011454609) (lf 123708011454609)) (node (lf 70922862567457) (lf 140746079174736) (lf 70922862567457) (lf 70922862567457)) (lf 69826438291503) (lf 3178845))) (node (node (node (lf 122891) (lf 1080956279210246184) (lf 122891) (lf 122891)) (node (lf 103915728511141) (lf 891811144321777712) (lf 103915728511141) (lf 103915728511141)) (lf 1761367) (lf 2023655)) (node (node (lf 10268893331) (lf 8486258964412544385052) (lf 10268893331) (lf 10268893331)) (node (lf 134702859493557) (lf 127553684439066) (lf 134702859493557) (lf 134702859493557)) (lf 1843297) (lf 70926889590897)) (node (node (lf 18144022421519) (lf 8855473075661373751336) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570810909) (lf 7305757407988951777294) (lf 68723570810909) (lf 68723570810909)) (lf 7584161895) (lf 3326245)) (node (node (lf 10773348927599102173188) (lf 8855446078252865290324) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 141300197728417) (lf 62129856946281) (lf 3195245)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 6912548903) (lf 9150666049822886068324) (lf 6912548903) (lf 6912548903)) (lf 14362927238) (lf 132507192074417)) (node (node (lf 87970662170760) (lf 8264852997332330070040) (lf 87970662170760) (lf 87970662170760)) (node (lf 131404458745999) (lf 8191047997842755108872) (lf 131404458745999) (lf 131404458745999)) (lf 794709) (lf 139654890217658)) (node (node (lf 88520954912905) (lf 9297996768450533867548) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564823) (lf 11811553322) (lf 1564823) (lf 1564823)) (lf 17181712606) (lf 9482770506747171700960)) (node (node (lf 122608365592719) (lf 1008922876307046484) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808194401697948) (lf 87968178634784) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 132506789388457) (lf 3359031))) (node (node (node (lf 1006706695) (lf 102266124656698) (lf 1006706695) (lf 1006706695)) (node (lf 89464347826474012186542088) (lf 1466410) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 745539) (lf 2023603)) (node (node (lf 29139004497941) (lf 8855247886883911794712) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030849705) (lf 1071931485487726600) (lf 132503030849705) (lf 132503030849705)) (lf 8389402715) (lf 115457138711704186634747998)) (node (node (lf 102815008792731) (lf 9298239962830412316700) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622837) (lf 140749300564016) (lf 16711622837) (lf 16711622837)) (lf 128108474425509) (lf 3211535)) (node (node (lf 88521357598865) (lf 1135043457082949752) (lf 88521357598865) (lf 88521357598865)) (node (lf 12819325103) (lf 891816087560699964) (lf 12819325103) (lf 12819325103)) (lf 68726792478821) (lf 3195211))) (node (node (node (lf 2751668233) (lf 94568470151196) (lf 2751668233) (lf 2751668233)) (node (lf 128104984289417) (lf 15570231400) (lf 128104984289417) (lf 128104984289417)) (lf 1513271053890756686) (lf 16712114357)) (node (node (lf 99516071190661) (lf 8855464059666025971736) (lf 99516071190661) (lf 99516071190661)) (node (lf 483379) (lf 108861583835156) (lf 483379) (lf 483379)) (lf 105785658228184424664186958) (lf 9408965512754617893054)) (node (node (lf 88521223397525) (lf 1026915284315570216) (lf 88521223397525) (lf 88521223397525)) (node (lf 1126004373065261234) (lf 15972810832) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 131407143526599) (lf 3326235)) (node (node (lf 8265006124671490523280) (lf 9150593972437638709312) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 96718788228421268288241696) (lf 110621361578709332567638062) (lf 3293533))) (node (node (node (lf 9961448981879698046982) (lf 126455381098598) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12617883812) (lf 87970057289736) (lf 12617883812) (lf 12617883812)) (lf 122609976533143) (lf 113643749955258445950943288)) (node (node (lf 14429642899) (lf 810742501396086812) (lf 14429642899) (lf 14429642899)) (node (lf 6936804533563976614036) (lf 96767761055776) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6510338081) (lf 70926889525313)) (node (node (lf 86441664369572614550798350) (lf 1008901985586118702) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 106115557187741) (lf 891790798793261070) (lf 106115557187741) (lf 106115557187741)) (lf 7047274537) (lf 3195179)) (node (node (lf 99517413499043) (lf 8412724221582542372950) (lf 99517413499043) (lf 99517413499043)) (lf 141300197630113) (lf 62129856913489) (lf 3342701))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 155653) (lf 155653)) (node (lf 125905692598437) (lf 9298239994716249522262) (lf 125905692598437) (lf 125905692598437)) (lf 9445602264933327044768) (lf 70926084186217)) (node (node (lf 87420906365063) (lf 1116994971833925690) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026184060971) (lf 108860778528776) (lf 61026184060971) (lf 61026184060971)) (lf 9076798001593970114710) (lf 9445854497302812360888)) (node (node (lf 1253401) (lf 1026915283510263836) (lf 1253401) (lf 1253401)) (node (lf 466983) (lf 127554087092256) (lf 466983) (lf 466983)) (lf 70925010329633) (lf 70926084087873)) (node (node (lf 105014166282395) (lf 1135006073687605300) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100906021021) (lf 81369229508628) (lf 139100906021021) (lf 139100906021021)) (lf 8121098345) (lf 3359023))) (node (node (node (lf 89070240841860) (lf 3359103) (lf 89070240841860) (lf 89070240841860)) (node (lf 15503515811) (lf 9372081028500401651824) (lf 15503515811) (lf 15503515811)) (lf 860231) (lf 140753663541424)) (node (node (lf 1204243) (lf 864785696656195608) (lf 1204243) (lf 1204243)) (node (lf 1071961176664227982) (lf 74772159741960) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 8120868889) (lf 8658067517)) (node (node (lf 828750302635278484) (lf 8855392004271011168284) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1515577) (lf 15570108458) (lf 1515577) (lf 1515577)) (lf 6913040483) (lf 9482761497348356702400)) (node (node (lf 8191210140627843072142) (lf 1080981569856733270) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592303) (lf 108857020432426) (lf 4362592303) (lf 4362592303)) (lf 1080992019110461608) (lf 3178813))) (node (node (node (lf 9597689991) (lf 1080987063388209163) (lf 9597689991) (lf 9597689991)) (node (lf 97318121824393) (lf 13288128563) (lf 97318121824393) (lf 97318121824393)) (lf 6376005711) (lf 1859763)) (node (node (lf 83418980840616371656237074) (lf 7896161310237346398232) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 132503030833297) (lf 108861181181966) (lf 132503030833297) (lf 132503030833297)) (lf 1567320846489043028) (lf 141304358985951)) (node (node (lf 102265051635858) (lf 864785697058848798) (lf 102265051635858) (lf 102265051635858)) (node (lf 16711622825) (lf 130854501072956) (lf 16711622825) (lf 16711622825)) (lf 16443547813) (lf 3195157)) (node (node (lf 123705863938201) (lf 9150666020136072118318) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114325151) (lf 999907976175927366) (lf 17114325151) (lf 17114325151)) (lf 1639378441399517284) (lf 3211601))) (node (node (node (lf 92919001391241) (lf 1116978479159509020) (lf 92919001391241) (lf 92919001391241)) (node (lf 8560118009301034123400) (lf 15973376110) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1744981) (lf 16443547829)) (node (node (lf 7822122132367603810436) (lf 774706007795548188) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1482805) (lf 87971265249306) (lf 1482805) (lf 1482805)) (lf 123710025162911) (lf 70927023841345)) (node (node (lf 103364831715482) (lf 9298023796645367906344) (lf 103364831715482) (lf 103364831715482)) (node (lf 35738222026781) (lf 15570141288) (lf 35738222026781) (lf 35738222026781)) (lf 9076843046387410583718) (lf 3211553)) (node (node (lf 11208532131) (lf 9372026958916594040896) (lf 11208532131) (lf 11208532131)) (lf 141300197744817) (lf 140203773452463) (lf 3293535)))) (node (node (node (node (lf 286727) (lf 3359091) (lf 286727) (lf 286727)) (node (lf 6641602578041397330052) (lf 9298240000213807661152) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1745029) (lf 70926084186161)) (node (node (lf 95667176464518) (lf 1117024658647875696) (lf 95667176464518) (lf 95667176464518)) (node (lf 91277957943849737030778894) (lf 9127690248) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 5839167513) (lf 2056315)) (node (node (lf 1677893641) (lf 1144008873822109724) (lf 1677893641) (lf 1677893641)) (node (lf 1515687) (lf 103365099356196) (lf 1515687) (lf 1515687)) (lf 8657838161) (lf 141304358969537)) (node (node (lf 105014166282383) (lf 954868685662224448) (lf 105014166282383) (lf 105014166282383)) (node (lf 139101174472877) (lf 7305757414586021543962) (lf 139101174472877) (lf 139101174472877)) (lf 132506789404901) (lf 3260721))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 806222407751811080) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 663561) (lf 2056437)) (node (node (lf 10134659219) (lf 1026915283241828376) (lf 10134659219) (lf 10134659219)) (node (lf 1369155862660497448) (lf 846751502105542664) (lf 1369155862660497448) (lf 1369155862660497448)) (lf 991257) (lf 141304224719037)) (node (node (lf 1269787) (lf 8855446047466539712540) (lf 1269787) (lf 1269787)) (node (lf 8120639541) (lf 103365904662576) (lf 8120639541) (lf 8120639541)) (lf 126459139874978) (lf 3514795)) (node (node (lf 35736342749209) (lf 1080987067414872160) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341883) (lf 1044931877553176624) (lf 8523341883) (lf 8523341883)) (lf 7449976939) (lf 3440961))) (node (node (node (lf 10134610055) (lf 94568201715736) (lf 10134610055) (lf 10134610055)) (node (lf 97318121808009) (lf 655411) (lf 97318121808009) (lf 97318121808009)) (lf 7449731143) (lf 8121131061)) (node (node (lf 99516071190675) (lf 8265105198911463276568) (lf 99516071190675) (lf 99516071190675)) (node (lf 7084346957107568115856) (lf 9530343438) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1567320846488993820) (lf 140204578824415)) (node (node (lf 33537319477275) (lf 8855401012569777553438) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064422427) (lf 127556637229126) (lf 33539064422427) (lf 33539064422427)) (lf 61029808136231) (lf 3408153)) (node (node (lf 106113677861009) (lf 9298167918430513791028) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738222010401) (lf 1071984262045827152) (lf 35738222010401) (lf 35738222010401)) (lf 62129856929839) (lf 3342673))) (node (node (node (lf 756688309476966532) (lf 1116979578671136798) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 10994736881380318601226) (lf 1112497969141694478) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 14295916693) (lf 974951)) (node (node (lf 7822230220957885309060) (lf 774711505353768988) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93091568025198314593337364) (lf 103364428267546) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 139653010940062) (lf 70927023743073)) (node (node (lf 18144022454295) (lf 9371954888128416448552) (lf 18144022454295) (lf 18144022454295)) (node (lf 35738221977629) (lf 17180917868) (lf 35738221977629) (lf 35738221977629)) (lf 7047274597) (lf 3195173)) (node (node (lf 55528894308389) (lf 8265105231896812109908) (lf 55528894308389) (lf 55528894308389)) (lf 141300197728441) (lf 1144046262788341934) (lf 3391845)))) (node (node (node (node (lf 548899) (lf 3375481) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 9372081019704308629600) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 98531217821735768159698950) (lf 70926083956785)) (node (node (lf 97316511015049) (lf 7084252369413516525592) (lf 97316511015049) (lf 97316511015049)) (node (lf 131404458762415) (lf 666607518889443336) (lf 131404458762415) (lf 131404458762415)) (lf 991319) (lf 17114833147)) (node (node (lf 88520954929301) (lf 9297969746852769595420) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466535) (lf 11006738468) (lf 1466535) (lf 1466535)) (lf 6510223393) (lf 141304224686305)) (node (node (lf 105014032031887) (lf 1135012670757371968) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905906333) (lf 7305757417884556427296) (lf 139100905906333) (lf 139100905906333)) (lf 132506789404841) (lf 3391797))) (node (node (node (lf 1220741) (lf 1008889885857349643) (lf 1220741) (lf 1220741)) (node (lf 57727112224777) (lf 12013748250) (lf 57727112224777) (lf 57727112224777)) (lf 745551) (lf 2056439)) (node (node (lf 14161240211) (lf 1144008873553674264) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849709) (lf 1044909887320621064) (lf 132503030849709) (lf 132503030849709)) (lf 1007707) (lf 140754468896956)) (node (node (lf 85232590957989897477251082) (lf 8855473069064303984668) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526453) (lf 127555160834096) (lf 12953526453) (lf 12953526453)) (lf 59930430971941) (lf 3211529)) (node (node (lf 10625756967207516225564) (lf 1117024660526923888) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575599) (lf 8781695110963702595632) (lf 12953575599) (lf 12953575599)) (lf 8255266859) (lf 3211591))) (node (node (node (lf 13356032135) (lf 1134990678645768216) (lf 13356032135) (lf 13356032135)) (node (lf 128104447385737) (lf 14898937907) (lf 128104447385737) (lf 128104447385737)) (lf 7449731087) (lf 16980582645)) (node (node (lf 86321931657349) (lf 9150593950447406153752) (lf 86321931657349) (lf 86321931657349)) (node (lf 8855301943827497287824) (lf 87970862596116) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 69825498701855) (lf 9445881521099734106302)) (node (node (lf 2214830101) (lf 810742502201393192) (lf 2214830101) (lf 2214830101)) (node (lf 138001394393243) (lf 14898937936) (lf 138001394393243) (lf 138001394393243)) (lf 131407277777095) (lf 3244315)) (node (node (lf 7084274890716363292816) (lf 9298167921729048674362) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 70922862534705) (lf 1153052355081388112) (lf 70922862534705) (lf 70922862534705)) (lf 110621361578709332567834702) (lf 3195229))) (node (node (node (lf 221195) (lf 95669055520814) (lf 221195) (lf 221195)) (node (lf 103365905588388) (lf 78074452492296) (lf 103365905588388) (lf 103365905588388)) (lf 6376054855) (lf 2023639)) (node (node (lf 10671562903) (lf 8855193845887406506012) (lf 10671562903) (lf 10671562903)) (node (lf 101716973625493) (lf 130852219371546) (lf 101716973625493) (lf 101716973625493)) (lf 794719) (lf 70926889590881)) (node (node (lf 34636831121423) (lf 9150620980841263448104) (lf 34636831121423) (lf 34636831121423)) (node (lf 11658900736126696767516) (lf 846754800640425998) (lf 11658900736126696767516) (lf 11658900736126696767516)) (lf 62129454243881) (lf 3375401)) (node (node (lf 95119098552483) (lf 9150593983432754987092) (lf 95119098552483) (lf 95119098552483)) (lf 106115288670369) (lf 70926084202605) (lf 3244397)))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 1335429) (lf 1335429)) (node (lf 6912598055) (lf 9298240002412830916708) (lf 6912598055) (lf 6912598055)) (lf 15436669062) (lf 141303419363505)) (node (node (lf 96766755192968) (lf 8855148807692109463576) (lf 96766755192968) (lf 96766755192968)) (node (lf 1071961176731410598) (lf 693629116653715464) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 8120967253) (lf 2072701)) (node (node (lf 101715631349909) (lf 8265006121918684200988) (lf 101715631349909) (lf 101715631349909)) (node (lf 2023615) (lf 12616957994) (lf 2023615) (lf 2023615)) (lf 15101313184) (lf 9482770506747171700928)) (node (node (lf 7010483411371519295630) (lf 1117009267364134996) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9298023808194401632412) (lf 1153009474127659040) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 136904835899561) (lf 3424567))) (node (node (node (lf 4764803079) (lf 123156845822019) (lf 4764803079) (lf 4764803079)) (node (lf 89464347826477860678582280) (lf 2023466) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 876611) (lf 2056419)) (node (node (lf 46732801155093) (lf 8265006119719660945432) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783057) (lf 84671925010446) (lf 106114751783057) (lf 106114751783057)) (lf 8389402709) (lf 115457138711704186634747966)) (node (node (lf 102814874558611) (lf 9372026939125384740892) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526441) (lf 108864268189756) (lf 12953526441) (lf 12953526441)) (lf 15369789605) (lf 3260687)) (node (node (lf 123705863954585) (lf 1144050656337707128) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819325087) (lf 8781541995173441486908) (lf 12819325087) (lf 12819325087)) (lf 68727060930661) (lf 3260747))) (node (node (node (lf 9740061028098481635332) (lf 810733704497758236) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128105521160329) (lf 16577790056) (lf 128105521160329) (lf 128105521160329)) (lf 14430150867) (lf 16980549861)) (node (node (lf 117108257235077) (lf 9150666008041444212760) (lf 117108257235077) (lf 117108257235077)) (node (lf 1482931) (lf 9932767252) (lf 1482931) (lf 1482931)) (lf 105784551419033653416149022) (lf 2105473)) (node (node (lf 103914654638235) (lf 1080958479844114472) (lf 103914654638235) (lf 103914654638235)) (node (lf 9224227824150620029082) (lf 17180917840) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 127008828350631) (lf 3440927)) (node (node (lf 1335331) (lf 9298167925027583557696) (lf 1335331) (lf 1335331)) (lf 96718788228421268019740704) (lf 110621361578709332299202606) (lf 3342685))) (node (node (node (lf 9961593097067773902854) (lf 131952939237488) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 103365905588388) (lf 90169080578056) (lf 103365905588388) (lf 103365905588388)) (lf 1108007568553951430) (lf 141303956283625)) (node (node (lf 10671546503) (lf 837764099160358940) (lf 10671546503) (lf 10671546503)) (node (lf 9002857885867424759972) (lf 103364830920736) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6510338129) (lf 70926889394241)) (node (node (lf 86441664369572614550765582) (lf 837768498280611892) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 103916399665325) (lf 8781541969884674048014) (lf 103916399665325) (lf 103916399665325)) (lf 66528037642341) (lf 3244331)) (node (node (lf 125905692565667) (lf 8855446079352376918102) (lf 125905692565667) (lf 125905692565667)) (lf 7121298999747529801888) (lf 62129856913457) (lf 3162479))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 286725) (lf 286725)) (node (lf 125906229469349) (lf 9150612004428334268512) (lf 125906229469349) (lf 125906229469349)) (lf 9445602263833815416992) (lf 62129722695761)) (node (node (lf 96217938927759) (lf 1135012668878323776) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026184060943) (lf 9127460872) (lf 61026184060943) (lf 61026184060943)) (lf 6510272597) (lf 1153058410315284664)) (node (node (lf 1677910025) (lf 1080958479038808092) (lf 1677910025) (lf 1677910025)) (node (lf 93696104730989123072213014) (lf 10738303008) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 794705) (lf 141304359002337)) (node (node (lf 122606352326811) (lf 864793394579767354) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557138605) (lf 7305757411287486660628) (lf 106115557138605) (lf 106115557138605)) (lf 66528037642281) (lf 3440943))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 11745419399) (lf 9372081032898448162936) (lf 11745419399) (lf 11745419399)) (lf 581641) (lf 140753663492272)) (node (node (lf 1543675923) (lf 954857689203769368) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 999873890375516168) (lf 1450033) (lf 1450033)) (lf 991329) (lf 8389566573)) (node (node (lf 828746454143238280) (lf 8265105201110486532124) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543157) (lf 884778) (lf 4362543157) (lf 4362543157)) (lf 15504023779) (lf 3293443)) (node (node (lf 1318945) (lf 1117010366875762774) (lf 1318945) (lf 1318945)) (node (lf 4362592287) (lf 1044943972181000234) (lf 4362592287) (lf 4362592287)) (lf 1117020816129425576) (lf 3277117))) (node (node (node (lf 10134560903) (lf 1080987063388209219) (lf 10134560903) (lf 10134560903)) (node (lf 128104984289447) (lf 13289021510) (lf 128104984289447) (lf 128104984289447)) (lf 7449747535) (lf 1728691)) (node (node (lf 83418980840614172431630340) (lf 8265096191712208519192) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106114751733905) (lf 9530114062) (lf 106114751733905) (lf 106114751733905)) (lf 1567305452923551772) (lf 141304358887647)) (node (node (lf 102265185853586) (lf 963864888861179934) (lf 102265185853586) (lf 102265185853586)) (node (lf 16711622809) (lf 140750105870396) (lf 16711622809) (lf 16711622809)) (lf 1099005867797004452) (lf 3227925)) (node (node (lf 106113677893777) (lf 8264979113515059462196) (lf 106113677893777) (lf 106113677893777)) (node (lf 9371810785588751483038) (lf 1071965570348187718) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1639378441600868452) (lf 3244369))) (node (node (node (lf 6198790635083801870468) (lf 1134992877669023772) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034107016) (lf 15972884590) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 696403) (lf 16443416757)) (node (node (lf 7822230220957885309074) (lf 7895918118056491204636) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 33538661720085) (lf 90170288537626) (lf 33538661720085) (lf 33538661720085)) (lf 140202699579551) (lf 70927023808625)) (node (node (lf 103364630364308) (lf 9371810772940340330536) (lf 103364630364308) (lf 103364630364308)) (node (lf 68723839311931) (lf 130857453863016) (lf 68723839311931) (lf 68723839311931)) (lf 9076870068535266164902) (lf 3277089)) (node (node (lf 15235063971) (lf 9298276011418640646208) (lf 15235063971) (lf 15235063971)) (lf 141300197744801) (lf 139654084813030) (lf 3318163)))) (node (node (node (node (lf 548871) (lf 3424627) (lf 548871) (lf 548871)) (node (lf 8412526040113757855906) (lf 9372026976508780085344) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1876101) (lf 62129722499121)) (node (node (lf 95668115996815) (lf 1135039057157390448) (lf 95668115996815) (lf 95668115996815)) (node (lf 97318524477583) (lf 130851011411976) (lf 97318524477583) (lf 97318524477583)) (lf 794711) (lf 8523849851)) (node (node (lf 2214797321) (lf 9297942725255005323292) (lf 2214797321) (lf 2214797321)) (node (lf 1515671) (lf 108862657576996) (lf 1515671) (lf 1515671)) (lf 6510223393) (lf 141304224751857)) (node (node (lf 122606352326799) (lf 1008911881190768704) (lf 122606352326799) (lf 122606352326799)) (node (lf 103915996946589) (lf 999883785980477466) (lf 103915996946589) (lf 103915996946589)) (lf 136904835916005) (lf 3309873))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (node (lf 1384489) (lf 806241099449761800) (lf 1384489) (lf 1384489)) (lf 7047094281) (lf 2007267)) (node (node (lf 10403094675) (lf 1080958478770372632) (lf 10403094675) (lf 10403094675)) (node (lf 1369155863667154990) (lf 8781496930589865377800) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 12691900407449786155032) (lf 140754468946164)) (node (node (lf 32437673631771) (lf 9150593952646429409308) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543145) (lf 108863462883376) (lf 4362543145) (lf 4362543145)) (lf 1876069) (lf 3547567)) (node (node (lf 53330676293657) (lf 1117015864433901664) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523341871) (lf 96764271657008) (lf 8523341871) (lf 8523341871)) (lf 8255283307) (lf 3506497))) (node (node (node (lf 11208351879) (lf 837753103238774808) (lf 11208351879) (lf 11208351879)) (node (lf 128104984289445) (lf 1466448) (lf 128104984289445) (lf 128104984289445)) (lf 5302181903) (lf 8389566565)) (node (node (lf 117108257235091) (lf 8855401009271242670104) (lf 117108257235091) (lf 117108257235091)) (node (lf 8855301943827497320616) (lf 130851414065166) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 1826911) (lf 140204578824383)) (node (node (lf 2214830107) (lf 9150593953745941037086) (lf 2214830107) (lf 2214830107)) (node (lf 94905178124558541550665770) (lf 13288439878) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 108203214755541699262988326) (lf 3490073)) (node (node (lf 123705863905425) (lf 9150666023434607001652) (lf 123705863905425) (lf 123705863905425)) (node (lf 35738221944865) (lf 1153049056546455632) (lf 35738221944865) (lf 35738221944865)) (lf 69826572574767) (lf 3211609))) (node (node (node (lf 756688309946753158) (lf 94569275457576) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 10994736881380117200906) (lf 87966299349024) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 16443416725) (lf 2040055)) (node (node (lf 1237015) (lf 7084306414808068325404) (lf 1237015) (lf 1237015)) (node (lf 103916265447589) (lf 108861986488346) (lf 103916265447589) (lf 103916265447589)) (lf 1144037465621446814) (lf 70927023743041)) (node (node (lf 18144022454287) (lf 8855464068462118993960) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723839311925) (lf 140753461313646) (lf 68723839311925) (lf 68723839311925)) (lf 57731273498665) (lf 3227941)) (node (node (lf 10773348927599102173218) (lf 8855401042256591503444) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 106115557105825) (lf 139654017630382) (lf 3408231)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113757855876) (lf 8855473108646722584676) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 127008023044231) (lf 111225898279995991730552880)) (node (node (lf 97317584773263) (lf 8264843990133075312664) (lf 97317584773263) (lf 97317584773263)) (node (lf 131403519221903) (lf 8781316786604770230280) (lf 131403519221903) (lf 131403519221903)) (lf 712729) (lf 16980598971)) (node (node (lf 84122774184073) (lf 7084387479601361141788) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466519) (lf 130852890460196) (lf 1466519) (lf 1466519)) (lf 8657838113) (lf 141304224555201)) (node (node (lf 122606218076303) (lf 1144019870012129344) (lf 122606218076303) (lf 122606218076303)) (node (lf 7084401006900703232156) (lf 8191246169420499304480) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 136904835915945) (lf 3424565))) (node (node (node (lf 1351813) (lf 1008889885857701912) (lf 1351813) (lf 1351813)) (node (lf 57727649128457) (lf 12013797408) (lf 57727649128457) (lf 57727649128457)) (lf 876623) (lf 2023651)) (node (node (lf 7748434236364146507923) (lf 8264925054926368129048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783081) (lf 999873891315466248) (lf 106114751783081) (lf 106114751783081)) (lf 745499) (lf 2089087)) (node (node (lf 85232590957988797898440714) (lf 9150620974244193681436) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12416622761) (lf 11812044848) (lf 12416622761) (lf 12416622761)) (lf 13134604255219359170596) (lf 3227913)) (node (node (lf 10625756967207516209176) (lf 1135039059036438640) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575583) (lf 1071953475720282160) (lf 12953575583) (lf 12953575583)) (lf 62129722712165) (lf 3490121))) (node (node (node (lf 7305658333200028598407) (lf 1143997877900525592) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716705222793) (lf 15570108467) (lf 101716705222793) (lf 101716705222793)) (lf 6510223439) (lf 16712114405)) (node (node (lf 99516339658901) (lf 9298167903037351002136) (lf 99516339658901) (lf 99516339658901)) (node (lf 8855301943827363070096) (lf 96766955749396) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 69825364451359) (lf 9445881521099733975230)) (node (node (lf 4093911069) (lf 954857690277511208) (lf 4093911069) (lf 4093911069)) (node (lf 138001528610971) (lf 15570108496) (lf 138001528610971) (lf 138001528610971)) (lf 131407277777063) (lf 3277083)) (node (node (lf 8265006124671624773784) (lf 8855401031261475225664) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 70922862469153) (lf 1071984262045859944) (lf 70922862469153) (lf 70922862469153)) (lf 110621361578709332567834670) (lf 3244381))) (node (node (node (lf 352267) (lf 105564660170816) (lf 352267) (lf 352267)) (node (lf 11812577444) (lf 81372987424776) (lf 11812577444) (lf 11812577444)) (lf 6376054807) (lf 2039929)) (node (node (lf 10268893319) (lf 9150341751067296202780) (lf 10268893319) (lf 10268893319)) (node (lf 103915996881045) (lf 140747824168986) (lf 103915996881045) (lf 103915996881045)) (lf 6510338129) (lf 70926889590849)) (node (node (lf 52229017165839) (lf 9150666016837537234984) (lf 52229017165839) (lf 52229017165839)) (node (lf 11658900736126696718364) (lf 8191246159524894654478) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 8121032807) (lf 3424553)) (node (node (lf 99517145063587) (lf 9150666041026793046100) (lf 99517145063587) (lf 99517145063587)) (lf 141300197695665) (lf 62129856946257) (lf 3260781)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 11745435815) (lf 9150666050922397696102) (lf 11745435815) (lf 11745435815)) (lf 126458200121478) (lf 141303419314353)) (node (node (lf 96767761850510) (lf 774711505085333528) (lf 96767761850510) (lf 96767761850510)) (node (lf 1071953480082833550) (lf 8781343808202534502408) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 6510256153) (lf 8389615725)) (node (node (lf 101715094446217) (lf 8855301932278463594524) (lf 101715094446217) (lf 101715094446217)) (node (lf 1368215) (lf 13288128554) (lf 1368215) (lf 1368215)) (lf 140752589668512) (lf 9482770506747171569856)) (node (node (lf 8191075032088930599054) (lf 1135023665873649748) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9298010295745849426076) (lf 9445732852826087604256) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 136905372803241) (lf 3359035))) (node (node (node (lf 1543626759) (lf 1080959575597277230) (lf 1543626759) (lf 1543626759)) (node (lf 97318121824421) (lf 16577331248) (lf 97318121824421) (lf 97318121824421)) (lf 876635) (lf 2056403)) (node (node (lf 46732801187861) (lf 8855301930079440338968) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849681) (lf 87970459942926) (lf 132503030849681) (lf 132503030849681)) (lf 6510256157) (lf 115457138711704186634616894)) (node (node (lf 837756402579759250) (lf 9298275991627431346204) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953526425) (lf 12617121852) (lf 12953526425) (lf 12953526425)) (lf 16443580645) (lf 3293455)) (node (node (lf 106113677910161) (lf 1144052855360962684) (lf 106113677910161) (lf 106113677910161)) (node (lf 17114325179) (lf 9445624781828193304636) (lf 17114325179) (lf 17114325179)) (lf 13429788193594314408036) (lf 3293515))) (node (node (node (lf 84122371432583) (lf 864776900026302492) (lf 84122371432583) (lf 84122371432583)) (node (lf 6789194545579406164104) (lf 1466476) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14295916691) (lf 16980549845)) (node (node (lf 117110136316053) (lf 9298239960631389061144) (lf 117110136316053) (lf 117110136316053)) (node (lf 1532083) (lf 127553281785876) (lf 1532083) (lf 1532083)) (lf 105785658228184424664121374) (lf 70927023841401)) (node (node (lf 103914386186389) (lf 1116987276863143976) (lf 103914386186389) (lf 103914386186389)) (node (lf 1126004372998078618) (lf 127558247841886) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 131407143297191) (lf 3490079)) (node (node (lf 2885984291) (lf 9371954901322555981888) (lf 2885984291) (lf 2885984291)) (lf 106115691421873) (lf 140203907735783) (lf 3162463))) (node (node (node (lf 9961593105863866925062) (lf 138550009004156) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1433647) (lf 9127149576) (lf 1433647) (lf 1433647)) (lf 1108007568553951382) (lf 136905641238713)) (node (node (lf 14429708439) (lf 864785696924631068) (lf 14429708439) (lf 14429708439)) (node (lf 9002857885867424759956) (lf 108862389141536) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6510338081) (lf 70926621089889)) (node (node (lf 86441664369572064459407374) (lf 864790096044884020) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 103916399665309) (lf 9445624756539425865742) (lf 103916399665309) (lf 103916399665309)) (lf 7584161893) (lf 3260715)) (node (node (lf 125906229436579) (lf 9150593984532266614870) (lf 125906229436579) (lf 125906229436579)) (lf 9445602264933595545776) (lf 70926084202577) (lf 3211631))))) (node (node (node (node (node (lf 90119) (lf 3375473) (lf 90119) (lf 90119)) (node (lf 125905424130181) (lf 9298194964217533874272) (lf 125905424130181) (lf 125905424130181)) (lf 581699) (lf 62129722695729)) (node (node (lf 783713206245908614) (lf 1080987065535823968) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 61026049810447) (lf 122054918258696) (lf 61026049810447) (lf 61026049810447)) (lf 712789) (lf 1121531563521933496)) (node (node (lf 18143619751945) (lf 1116987276057837596) (lf 18143619751945) (lf 18143619751945)) (node (lf 1515699) (lf 130852622024736) (lf 1515699) (lf 1515699)) (lf 1056865) (lf 141304359002305)) (node (node (lf 88521357582479) (lf 1008908582655885370) (lf 88521357582479) (lf 88521357582479)) (node (lf 139101174472885) (lf 1044916484390387732) (lf 139101174472885) (lf 139101174472885)) (lf 7584161833) (lf 3178801))) (node (node (node (lf 2483101701) (lf 3408255) (lf 2483101701) (lf 2483101701)) (node (lf 15503581351) (lf 12013600776) (lf 15503581351) (lf 15503581351)) (lf 7047012361) (lf 111830139851395718072385586)) (node (node (lf 1812111379) (lf 963864888458526744) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622121) (lf 1071931485487185928) (lf 35737416622121) (lf 35737416622121)) (lf 794649) (lf 8389500989)) (node (node (lf 828750302635278472) (lf 8855401011470265925660) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3825639465) (lf 15972810794) (lf 3825639465) (lf 3825639465)) (lf 15369789603) (lf 3318163)) (node (node (lf 18144022470681) (lf 1144031964640034902) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523358271) (lf 1071965570347876394) (lf 8523358271) (lf 8523358271)) (lf 1117024664621465768) (lf 3350935))) (node (node (node (lf 11208302727) (lf 1117024657037197379) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402121) (lf 13288529990) (lf 128104447402121) (lf 128104447402121)) (lf 5436465167) (lf 9224480056518695862450)) (node (node (lf 83418980840616371656237060) (lf 8855392002071987912728) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 132503030800529) (lf 122055320911886) (lf 132503030800529) (lf 132503030800529)) (lf 1567320846489042972) (lf 141304358887615)) (node (node (lf 1286173) (lf 1008900885134966814) (lf 1286173) (lf 1286173)) (node (lf 9150449853405299277976) (lf 13288210502) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1892455) (lf 3293461)) (node (node (lf 123705863938193) (lf 8265006135112823734324) (lf 123705863938193) (lf 123705863938193)) (node (lf 1581121) (lf 1153043558988234832) (lf 1581121) (lf 1581121)) (lf 1957999) (lf 3260753))) (node (node (node (lf 684626317392527492) (lf 1144000076923781148) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10994520702000933650442) (lf 17181892736) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 958549) (lf 991351)) (node (node (lf 7822230218758660702340) (lf 8264852999531353325596) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93089501971846011145191444) (lf 10335109146) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 139653010940118) (lf 70927023808609)) (node (node (lf 103364831715476) (lf 8855446054063609479208) (lf 103364831715476) (lf 103364831715476)) (node (lf 33539064504349) (lf 140753058660456) (lf 33539064504349) (lf 33539064504349)) (lf 9076870067985174806694) (lf 3293473)) (node (node (lf 1017911383462019235) (lf 9372062987713613070400) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 106115557171377) (lf 131957436235950) (lf 3342687)))) (node (node (node (node (lf 286739) (lf 3539315) (lf 286739) (lf 286739)) (node (lf 8412490009117514285188) (lf 9298276029010826690656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 15302557828) (lf 70926084153393)) (node (node (lf 95668115988614) (lf 1144046256412147824) (lf 95668115988614) (lf 95668115988614)) (node (lf 131403519221927) (lf 140746616209416) (lf 131403519221927) (lf 131403519221927)) (lf 8120967255) (lf 8523833435)) (node (node (lf 3825410057) (lf 6862999529118679597084) (lf 3825410057) (lf 3825410057)) (node (lf 2023609) (lf 11006509092) (lf 2023609) (lf 2023609)) (lf 8657838113) (lf 141304224751841)) (node (node (lf 122608365609119) (lf 1080969475228827712) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100905971885) (lf 792721500716531744) (lf 139100905971885) (lf 139100905971885)) (lf 128108608659625) (lf 3326257))) (node (node (node (lf 1122437) (lf 131951059927051) (lf 1122437) (lf 1122437)) (node (lf 26940786647049) (lf 12013649934) (lf 26940786647049) (lf 26940786647049)) (lf 860169) (lf 2007251)) (node (node (lf 14161191059) (lf 1116987275789402136) (lf 14161191059) (lf 14161191059)) (node (lf 1369155863667154984) (lf 891787498379329544) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 778331) (lf 140754468946108)) (node (node (lf 85231410240267290920763402) (lf 9298167905236374257692) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362543129) (lf 11811815472) (lf 4362543129) (lf 4362543129)) (lf 59930162520101) (lf 3383707)) (node (node (lf 10625612834976808796184) (lf 1135030262943416416) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523341855) (lf 8781650074967428808752) (lf 8523341855) (lf 8523341855)) (lf 7315742763) (lf 3522881))) (node (node (node (lf 13355835527) (lf 1008889889079164952) (lf 13355835527) (lf 13355835527)) (node (lf 101716168319113) (lf 974928) (lf 101716168319113) (lf 101716168319113)) (lf 7449862223) (lf 8389566517)) (node (node (lf 117108525670547) (lf 9150548914451132366872) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855234388183685070992) (lf 140747018862606) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 69825498701911) (lf 140203773386943)) (node (node (lf 1946378261) (lf 9150666011339979096094) (lf 1946378261) (lf 1946378261)) (node (lf 94905178124558541550665754) (lf 130855172161606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 131407277777123) (lf 3162395)) (node (node (lf 123708011454617) (lf 9298239976024551850036) (lf 123708011454617) (lf 123708011454617)) (node (lf 70922862567473) (lf 130849266565200) (lf 70922862567473) (lf 70922862567473)) (lf 69826438324271) (lf 3227993))) (node (node (node (lf 756688309946753156) (lf 1008898685172187176) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 90068884532267569981440010) (lf 87968916832288) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 134154714497172) (lf 2089207)) (node (node (lf 2080579607) (lf 8264898035527627112476) (lf 2080579607) (lf 2080579607)) (node (lf 103916265447573) (lf 10335420442) (lf 103916265447573) (lf 103916265447573)) (lf 139652943757470) (lf 70927023611969)) (node (node (lf 52229017165851) (lf 9150611973642008690728) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723839311901) (lf 7305631307199385174030) (lf 68723839311901) (lf 68723839311901)) (lf 66528037642343) (lf 3309861)) (node (node (lf 10773348921001831055364) (lf 9150548947436481200212) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 141300197728433) (lf 1974385) (lf 3178861)))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (node (lf 3154452519) (lf 9150621013826612281444) (lf 3154452519) (lf 3154452519)) (lf 15436792007) (lf 141303419363561)) (node (node (lf 97317584773257) (lf 9297861658262689251352) (lf 97317584773257) (lf 97317584773257)) (node (lf 131403384938639) (lf 693629112224530440) (lf 131403384938639) (lf 131403384938639)) (lf 8120885273) (lf 17114816699)) (node (node (lf 88520954929289) (lf 7822257242551085383708) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564839) (lf 140748495257636) (lf 1564839) (lf 1564839)) (lf 141302345490593) (lf 141303419248833)) (node (node (lf 122606218043535) (lf 963886880033259604) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808194401697964) (lf 999887084515360800) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 136905372803301) (lf 3506485))) (node (node (node (lf 1105927) (lf 1080947480969371672) (lf 1105927) (lf 1105927)) (node (lf 89464347826477860678582308) (lf 12013830180) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 647179) (lf 2023635)) (node (node (lf 1220629) (lf 8264952076524132401176) (lf 1220629) (lf 1220629)) (node (lf 97318524493969) (lf 8781650052977196253192) (lf 97318524493969) (lf 97318524493969)) (lf 6376087579) (lf 70927023726687)) (node (node (lf 85232590957989897410068490) (lf 9150666010240467468316) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416622745) (lf 130853695766576) (lf 12416622745) (lf 12416622745)) (lf 15638241507) (lf 3162383)) (node (node (lf 88521357631633) (lf 1144046258291196016) (lf 88521357631633) (lf 88521357631633)) (node (lf 17114341567) (lf 8191246184813662093372) (lf 17114341567) (lf 17114341567)) (lf 68727060930667) (lf 3162443))) (node (node (node (lf 1122313) (lf 711654512695427100) (lf 1122313) (lf 1122313)) (node (lf 128105521225897) (lf 15570722920) (lf 128105521225897) (lf 128105521225897)) (lf 7584096337) (lf 16712114389)) (node (node (lf 117108525703317) (lf 9371954879332323426328) (lf 117108525703317) (lf 117108525703317)) (node (lf 434227) (lf 103364025614356) (lf 434227) (lf 434227)) (lf 69825364418591) (lf 9445881518900173848766)) (node (node (lf 4093878293) (lf 1008900885806055464) (lf 4093878293) (lf 4093878293)) (node (lf 855787295844221082) (lf 884816) (lf 855787295844221082) (lf 855787295844221082)) (lf 128108608413863) (lf 3293467)) (node (node (lf 8265006124671624773776) (lf 8855446067257749012544) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 96718788228421268288241712) (lf 110620845065368920025317422) (lf 3277149))) (node (node (node (lf 1171471) (lf 123156846215264) (lf 1171471) (lf 1171471)) (node (lf 12617908397) (lf 84671522357256) (lf 12617908397) (lf 12617908397)) (lf 122609976631495) (lf 8658034793)) (node (node (lf 14429659287) (lf 9297915703657241051164) (lf 14429659287) (lf 14429659287)) (node (lf 134702859460773) (lf 10737762336) (lf 134702859460773) (lf 134702859460773)) (lf 8657838175) (lf 70926889525345)) (node (node (lf 52228882915343) (lf 9372080988917983051816) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557187757) (lf 8560181040999756775438) (lf 106115557187757) (lf 106115557187757)) (lf 66527500754985) (lf 3162411)) (node (node (lf 125905424130211) (lf 9298276022413756923988) (lf 125905424130211) (lf 125905424130211)) (lf 141300197695649) (lf 62129856946225) (lf 3309933)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 15503532199) (lf 9298276037806919712880) (lf 15503532199) (lf 15503532199)) (lf 663623) (lf 140753663541480)) (node (node (lf 792721505079378056) (lf 8264898033328603856920) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1071961176731410574) (lf 738665111048454152) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 991317) (lf 8658067565)) (node (node (lf 101715631349897) (lf 9150449837458353291292) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023575) (lf 655402) (lf 2023575) (lf 2023575)) (lf 140752589668512) (lf 9482770506746634698944)) (node (node (lf 8191210140627843104918) (lf 1144030865128407124) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298023808193998979228) (lf 792723699739787300) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1117024664621465828) (lf 3391803))) (node (node (node (lf 2617368583) (lf 1080969471201927232) (lf 2617368583) (lf 2617368583)) (node (lf 92919941079177) (lf 12617932860) (lf 92919941079177) (lf 92919941079177)) (lf 12175328519692063621130) (lf 2056371)) (node (node (lf 83417800140907063963435012) (lf 9298023787849274884120) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030833321) (lf 96766553096206) (lf 132503030833321) (lf 132503030833321)) (lf 8389402653) (lf 115457101795695841518534718)) (node (node (lf 86871888846994) (lf 9372062967922403770396) (lf 86871888846994) (lf 86871888846994)) (node (lf 16711688377) (lf 127555966140476) (lf 16711688377) (lf 16711688377)) (lf 134705812644005) (lf 3326223)) (node (node (lf 123705863954577) (lf 8855446057362144362542) (lf 123705863954577) (lf 123705863954577)) (node (lf 12819226783) (lf 999902477678149692) (lf 12819226783) (lf 12819226783)) (lf 1639371844329750628) (lf 3342667))) (node (node (node (lf 92919001325703) (lf 954848892573876252) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118009301034123428) (lf 2023532) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14430134419) (lf 16980549813)) (node (node (lf 117110136348821) (lf 9372026936926361485336) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466531) (lf 130851816718356) (lf 1466531) (lf 1466531)) (lf 105785658228184424395685918) (lf 70927023841393)) (node (node (lf 103914654638229) (lf 1135001675372658728) (lf 103914654638229) (lf 103914654638229)) (node (lf 1548349) (lf 14899052638) (lf 1548349) (lf 1548349)) (lf 9076870068535266394310) (lf 3522847)) (node (node (lf 2886000675) (lf 9150666030031676768320) (lf 2886000675) (lf 2886000675)) (lf 106115691421857) (lf 132507192058031) (lf 3211615))) (node (node (node (lf 9961593105864873598986) (lf 1008901983707070510) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 26941189349415) (lf 96766150443016) (lf 26941189349415) (lf 26941189349415)) (lf 1108003719927611542) (lf 141303956185273)) (node (node (lf 14429642887) (lf 954857689472204828) (lf 14429642887) (lf 14429642887)) (node (lf 9002839869819446395028) (lf 10738073632) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 70925010329681) (lf 70926621089857)) (node (node (lf 88521357615255) (lf 1008905284121002036) (lf 88521357615255) (lf 88521357615255)) (node (lf 103916399599773) (lf 8781650056275731136526) (lf 103916399599773) (lf 103916399599773)) (lf 8121032805) (lf 3309867)) (node (node (lf 99517413531813) (lf 8855464093750886432854) (lf 99517413531813) (lf 99517413531813)) (lf 9445602264933595545760) (lf 70926084202545) (lf 3260783))))))
set_option maxRecDepth 524288 in
private def p21569 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d72054c44108962bfc5ac8c8101510a2e13e8169193902a61e68441086a1e140b4819516b61a842e087ef0fe21fd440e881f10021d3c3c487a5055e0ab45278aef0296085c225844d086e10cc1b9837505b20c9c1d48131069602a41454785879a0a942258441086a3274275827d0f0a1a842e087f1103e2de23c2c40119362f4a145c3050f0a0a2a0d7c43708662bbc0a58b9302620dd40d78adb01460b8c08180e49973131465bcb750f8532d60ca8c2a99671fc440f87c2826704cc59d4743903e1d0a658c31907f532be08480c08e8b20443a24cad85ba0d62654c74f103a1d823b4c7a70ed1312e3398c4a826732a40994cab831a328a654c6a71699329e1f283210cfe1c8a650c21105e60c8264dc5e104ee263a05fc107004a029c05f4c998a0e130a099c133168d324e36784ea99231b142f44c4d8d2a0d625e1c34b06e52ef619e83fa977713dc2634bb986760ff25dbcc170fdd2e5608e8320972710dc2198c4c9717118c2644b8590021e92099c13316df111c561413396de110c099818d169104ce59d813308862e545e187f510021f5c5c94b7d8c2e1b042f4476590021d92099cb6f032a04cc57e4b798f120ab23bbc777103a1e1a099cb6f02d204cc0a58aec82672bb421a8c99086e10cc3f7881d0e9e04cc1a58b1c96eb207c3e94b71802e007c6484b6f888e1114221843519262e145bd8b7916ea2df45b886c50b821fd440087d717262e2c5b74b93886632825c2c4451926110c21a8c9b176e2ef45dc8bbb0b821fd440087d7170a2e4c5c5c51709d52e16219850d098e051c0a68153171630ac5c24ca38a2e320264dc4431946326c5a44ca399262d4264dcc9b0a2e328a652c67308fd328e2228c81169d32862868c96993f1fd43bf84c699370a9457e83cd1936207c3c482ad04fa3276046808f0086028264dc4350fe232662e08b4c992f05542634c93888e2b0c21a8b4d0b821fc440f87890856324c5418c95808602440444c93992a010c649808e992b0a94050808d192709f415683cf07aa2e4a648c37505c609dc1054bbb977a1b145dd4bc3886a17045e14c8f8f1a1f22646c6730cde13ba645c6730cde139a644c5530c32179a643c24f00d519f633e8646990b0b8c108475590021d52641c61b0bd1320636284ea98ff00bc0354c7d8d521aac3234c5b82be316a63dc52d08c6103a165c271059531e62e08c778fee1f621f2c3e507ee0c8263ac2e105be008a639c11f00cd31c639185e10e391e363f2878c98df141428384f3178d31b65f1841a98d7096c08e806a98d301a403383410245319e0c3818b06411fde3f287f698cb00d42074c638682049a630c0f908f91e6633783bd0f311b5633786d498bf02b4011435785ba0d5a62ec46b0c8d1cde39b881d0e611efe3df843e98b70bd41cc435787760d5a342c66d0d091cd6408873490470cec0354815902a208a62cc73918af207c3f84c0d8cda303262ac5590835314e1a28c0c869f0b641a7419b861a0c240cd4c51904a208a341c66d06861a0a627c4b702ee04c2626c0a70261312e22d847e8f2b1f7440e87c085d720643ca40bb81760baa3cec8250f3931260d082ea979f19b42cd86828bff184c30585ff179d311e1da8402902f0f042f342eb85ae0baa40ac82510251eae16e869706b91e4e3d58819102d0c0616d830083431e4c40a419d833a0c640d04c45829e2b8a3d7c81f0ec51cb639687ae901719b432c83390d051cbe397880b0c4d1d2e3c9874a988714942b1479390421e4a3ccc6970da91dd6397879906091d363d588190ee91cae395874c98830b7433786970c8d0bee16d82fa85ff0b6c17f434d85b20d3261fc5af0b810a7e34986d2853b0a7418b829e987b0d0461e449b915e126c4524c3d81ee0492115c1e304551ace0c1817f02860b741ac863306410be616d82f88d5f1acc31586ae987719cc07b845b08f930e63368655118530de32d86b1186b18ec2a24c3385ba0d5a618c66d18612ff632e86b08f530e8c1ed830517fa1ea260fc66d183d101633882230a521582094c62b0c7a11ba090c129061a0482200c40506121002618c3430cae1a1a617c9dd141a1bfc5084c2d93be287c3718a20985702b409f4c29931a1ba44d84c2787ea0f8c1904c25862e0ff2344c33f0d11308e14483050f0b1e1440c879a919319b41a186888acb03dc0934265843e1592130c26106160992461c3430d0d121646188c9119e12144694c21868a1a2260fc3450d0d230e24788cb09122312247c48f0936230a60ec2270a4a158260dc6550d013066044808b00d2019c07e83bf06822f8a134c07504d1305e40e87768eff20043eb47278e4e1dfa60ac11901c11dbe3f2876e8ef3207c3bc4c13850a01f2608c07d17cb2f943bc4c0f8b620a0c1344c0d8ca61a1203ec07100f9302e12c8068981301a40338c078682097a602c33d0805300e2fb85be980316bc2df4bff860a1e445fec8250f312fee125806897f3007c5fbc55308352fd608381b097e7010403e4bf184a601a25f7c07500fa10d41344bed903a1cda5f5c11706412fa640e874e97cf1d445f2c81f0e711db6408876c81a70324069802297c719c410f832097c30e0c0b3420783ee081c0114bdf8092106a5eec66f0bc6089c2b34bdb843e15825ecc0f708f92f5e12b8245064108060f982010045) (ReplayFast.packedGroup 6 0x1dd600f821084771dd43b9823a9a9717a42c585ec9a9313bc2748d478d8a1482657c469195d35160ba84fd1a761cee0d887650e75350e016806700d6092c04e4d41822a0c8269fc053064134ee2288d3a9a7b029c0604d3b82ea01ea5f7c28103ba2fba392c7270e491d4e3a287529a4b1964692406f812e01ba69cc33b04bd34de228817700fd34d605680e103ea008a699c0e10cca038a1adc69506b534c60c68c949a5f02444a18c67192934b619a82fa9a57151c20e4cdf8b62077466f4d298f6e1f7a39bcce70e6e016a693c1e50aa214aa692c3390d09348e057846081d7008410740e581d600640724d218302023a1f9c09518320a544a1818b030e319c5eb83f305a533960c08ce49a3f0ee43d84d0d805e343268ec24300c9346e5f5806c8db31c8c39086930db1346604581b7011d345e29285609a2b0a045f94d138112012c1904d1188b611f2673c45319cd343e25b87bf0eb204c25f5c11f17d533f62578cfc9a1b01240334d0b8fee1c92684c0a7029e04c2683c7550e7601ea682c22d0555340e34f860b0b8934060ee826899ff154c20b4cfd89e6131267dc049004533e634f860b0b8133de61d841899eb0a046788cf38e7201f2678c77900e216bc14087b7002609a200ac5af03ba00543df4cef850230444124ce999d209a2676c7d1098933ae57d806499d31e043df4ce78072304a627c1e5189d33960ac8c2a99c7025c12c811900d919d633a81030959338604b825905a5337e1438268993f010c64f4cdd809e09f40474cdb83c6008a66cc3f90c360b4a66bc7a1105933562e08cd3887a131a668c53b0a86191a667c6550b1a14942a24ccd8d8a1c7a665c1170485332623484c4998f151c2cf4cc5848601b25c5c0311715330e017804900d132f65f484b5197a04c2660c305105132fe5f484b5026a32f60088728997711a42654c9f81222de264dc09519030a540454c6b8aa6179a630c03900f5314e089811b0641313e29c8c4d8a9e14aa60cc095052a0232607c04f011d20962d78821850209aa40fc4eb103b1a5c1de8cac90330a145f9481182ee1ee4407c00900f520362d582850bb11fee0278bf684ab151c20d42438486095419047eb809e02223f4c04318311ee60398c4e891f12a4247426780ea099a136c07504d91536335854c84df01d4137426b80ea09aa33cc075181d199e33386788d7b19a435e46b98cd21ae235fc6690d7d1aee33486ba8827101c209413780e604da097c073025d04d60398134826301cc098407f80e201fa173c2d705cd0ba616b82e880f301c403c408180e2020203dc07100f51ec616e8c4c8f431ec43d0475f8f621d7a3d3c8190f710c1640c8304802b1e9c00a47818f4e1e023b8c7a70ee11d663d387588e931e9c3a4473f8f4e1cfa3dbc81f0f6d1dae40f876a8f6b1fa43da47dd90421faa3cfc8210f3d1e0e41287828f9f20443e74729903a1ca23dec81d0ff51eee40e87dc8c4f203c31347b9901a189a21fc7bb087d1ede3dc843e8f371ef421f47298f6e10fa182c79b0609005639480148e4b1c9400a4bf3889a01c45f94c438cda314a61cc45f18c10a7e337829e979f0d0c5e74c218ce2310a60ec66d1841306e3368c1a8d1319b434448c38cda230a5fdc6711839099633882648da319bc368435d85ba0d7236cc66f0db11b4e33786d28d0f19b434346818cda1a0236bc66f0dad02d617080b485fb0b6c17e45638ce2158a2b3c6710acd157e338855e97b719c45ed45618ce215820f3c2df03cd2f663398bd888f719cc23d44838ce6120a23ec67308f9120633984809003166c61c47e190021f825e9c097177f01245c9c02d17f52e2e190811b05e603825bcc1190056019a146c28d0455200e14683208fcb1f9440145378a6e14f43234b738d6e17625b8c2950bcd2bee0228afa87c30f8414982d295f7011c1904ae38b561762037c25900db01b400b806e95571a9c2634251805631aa10ac2510641083610a801b0419250e026829701151fc60c883208faf096c19047d38a4213aa3a8c81f0ea11ebe3d787d28f4b00b412982148f0b06543c2478f95f605345754785827e1d7600e80888e9f1a9c2e044418d5e09dc4da435b85ba0eec1ad437582aa054457142af886a10cc3538374835f143c2634133879a0ab2054c133055e02a4220844d16e611245df818d192a06ba157c133089a110456280a90266112422082af031a2d4a157c13308820abc0a3815102ae2bbc6158ada88ff1e9c3c742af815232540998441150a04cc2208b57026611fc22082a5086a1a9c2e087f10fea207c40087890f4a0ab4157827d045a08bc0478b71161d11fe099844108922d4c099847f079e02a4099844119562d6a23fc44b08822d6221bc45b0c8d0d6630b8358875319fc1904375993e17021acc67f0e3506be2128aaa815304cc22080a9167905f600f820e815304cc224844116a604cc2268441158a04cc2208b570266110457f8155079a10d421980a902d206540b186a70b821fbc3f887f5103a207c400874f0ec61e943eb8b8b035d02a609984410896113457f8b5902aa0f3422482a5193a0a6413b80a902fa100435786a7132505f636d86c502fa23f438b890482fb058c0b3812b015a3234277814505ba0d6431e868b08fe03b418683fb128626541d786690d7205f441582d98fd2)) (q (ReplayFast.packedGroup 6 0x347a1a6c3ab0d220d3466b86ba834339ac0d0893299b7014c66d478f81ee048a1bac3750f1d357633280dd1ab939b62ce88c89cd7192c1744c0d8cbe0bea388c711067e3032685c5af03ba342c2df4e698ca61a02733c6e30d7b1a3435e4e658732398e1dc835c9cc304a447d4e5f85020ab268ec189031e347200ac0290029397660b8be904d6099c21e800f026938ae2298e2a9cb31a4435e4205866a198c10282fe87b7196472c403d807a00fc1824237865a0f6c11b433986720bf272dc12917f9396619c86869caf0ce432c82fa9cab32cc2e0477398a21dca729c00d00f9394632b8c1e8543089c1504e4f8d92063c2754e4d983a232403647578eae136a725c73f0fcd39261a083209c8f0aac19682ac9c8b077433c4e43809e008a720cce7050a36866d082aa9c7f143422c4e3d878e0e5a5fac15317e9372e2d88dca9c770d0412e4e39866e0be271bc04f01fa106271ac1090361321e0168c869c67079c0114e318b6207742eb8c2304d1176e02787c90bb61f9421e85d29c5738ac03e4cbf80e60d2c2d88cbe9c5f32dc2634e2d852a37120b8c03d02e201ea0bec01702f938ae39e87e50bb138a600f84050835308e3c088048abf14942af47578fce1cfc03d443b8746308a21cc439002210ec713834b0eae1c9c1364e278696054409a417f816205fc09f4e2585ea082a711c15d19693886055811501cd387e140807c8bb71f243e087e50f76137426c816908e2023c20e827d0a8e176a70ec08f037e022a70dc4f51c33110c22c4e17805e103a70ac03105ea084401082df03c62e2a2a6c5230a99384e1c586ae98ab013c62a4e11888a17d422c4e0f90521af2706c20f041a079417b8646887f01cc2d7834b087e1e6c3aa8727026a003c6ed4131896a05340984aab82aa13e42578aaa9c1718342d78459196616fa700c3d51c012fee2c58bfa9c1307746c1446181661182703c65d08dd34fe0c687ea8d731a3435c405180a234fa5dcc19502890b161628bb89c0b008400d80e69c0726b425189989c0314540da4dff809e10626fec3190612049a6fdc0170ee92616010821092f71dd403248fb8cba1ab222bc41b1949036e06d80cd00450d9e22b887686c723ec1b188f906c223f21b1c8fb06c60d9c4be48fb91f625ec1b58984931337ec4c9898306c226226fdcdfb130a0da44be4dfb86ca0db44bd48d381ba234a078c0f501e2008a6fcc44700f920465f48bed08a220426bec0f90045234e33282fe80f300e403c48cf91a635f446584a5119d35f625584a713f9234e2468493092a234a3d4c2a7042e1ea2455c44700fd16ee45888ad0b7622aa499c64b1af915de2bb893292e715c42c1858712e53656338866f0bc92f9e028841a955f00c4070496f81560382248c423085210bc557448f9a6e2f9c3dc4485890a123c4b78491091627ca4b7c9ef093a27f2247c4a3091e125c4f5496d8062039407182db1b2916064b685810b0e15f44b7458192da25d42c08a1892db160c2c4857f12d937de57d806a9be3118c6f84df58b5611143944df38c1a11626f8c5bf1bdf14b42074c838d8a320a26fc16908e2137a6f6c16909d137ae40781309bd3012420c4de7895e110c3db4d8580ea36126f2c3bf053503ee07d80f300cd378e0c284e88fd300bc3f44de197d63472684c4b51a1133f62348cfc8b6b16ec2da8dbc9bbf0d2c3df878104d5377608e82ef01c1347604b8d1c9bb716bc1364dd9996e116211cc2190ada08e26ebc5df1bab089c2b0474d8b36097a110c02318ea088419043db8e9a0f6a6e9c345024d37461d686ba9b9f005c00f82129b9b0a640c5808c9b970a0c1354dc980922fda6e3c8011862103a461c7210e3e194c46147058d261c143564dc5809e022a6e1c62b0c5e138423e83190da90f661d283d89b831a4c36a4bbb895e2eea6dfc7290fde17026bacd7518550fce30c83f298bb11b462e4dbd887e36ee3bf84c29b7305640c28c2a9b6f19b42d04c85831a0222062cc85018936d608580c09b670fe416a4db18e7e1f2a00ac0a7096a00526d7c16d00f536b63028dab8b5e14cc2df8da90ee31dc43fc4da983ba07ba6d3ccb70995369625a87b69a1f029c6874c19831a30626d1c18d09d536865f68786990f04746434d9f85022fb460b8c131b3b002c6c14d9b8aae0c826ccc01d00d533be2268cee9b2f1cfc3df4d9581560c823d0c27d0f41364e08180e69b1b01cc2d787bf0eb21e046c64d91832e02226c7cd8f0ec606c26c7c7510ef236366c081309b1708840f34d898b5e1ca26c3c041089a01ea4a6c4ab129936162d787b69b0716bc13447e98092106c3f484189b03003c1344c1388a6304a6bfc69f0a1e132a6bec32b0ccd35ee1438bf29af30c7414d4d778d2e0ef43694d758776050a6b9c169036135c622d846e9adf1dfc21f4d6d99be2f945f94d6b82da31826b4c0ad1acf008c6b2c2230a52079a6b1c47b08e62682601c5ab18051f5e12387d699db2fa46764d618cb615126afc44f0e51200e04488030115357619b82fc9ab71d243ed4d59852e0a641904d57811e35560cb81990641200e1df88029aa7117c6524d51854e255a3d0c169011d02be057847708c1189e1a787a10c4d1fc6025804d0641064e0c987f0995312d40b68131195206c26a7c5211111341e25a816d1a0e04c26a6c11d15f5) (q (ReplayFast.packedGroup 6 0x3de61b689089eef0cf4091424982be0bd41ca423d81d6092411e8320901f05b440781309eeb0de40a24f73863a0c2c0914225844208941904f6f86163dba7b8c34b1a993dbe18482a28d671acc09f4d4d886610d409ac135001e09b2535c15f07da0762534ca6914d6191a5bfc44516fd01b601580691a9a01b27b6cbe504d53d961478f649ed705746154f698ce219b42d342d587de0b527b3c19501113d561f78f549ecb0a4c1904db780960ed46db4f6397ae0b3a790c2331b5136de6db8f20994300c4776801f00963282790c21105b63c82146c04f047a15741464f6183ba376a7afc61d1eb508ae026822a9ebb0d2c6ed800f025d3d6e1f782cc9eb30fe430e8ce09eaf06040a24f55849a187416a4b8b82b22e2a7a9c80b131e3d464db86e913653a7e1388e9e85970fb41654f4f8aa633fc5f385e5102e11f431e86d49e9b1a7c79e4f4b812e2e4a7a4c63d0d593d1e02884790839221648e86f5126d072644481c911093d1633785ea9e870bbc1904f0185ea3c027a0c43d09852e2e0568b8a9e033c047124f3f8ef209a279ec5f31df139ae1388e6a9e7719b433787209d5f09c47574f338c3a154c7998be71e622f5a79cc5ab0bea170279bc5ab0bea16fa799c61d1e653cd63d8881d0e3d33ae5f58cea9e67154c5fb85a717ce014c33f83211e630a4c36385ea835f1a7c0d7466b8cd219ac2e94ebf85ea3afa78bcf1708f938560af8e1485f711ec317845b1dd238840af82fa9e5f113c76140c5801e076c0624e7189f239c2796c04301222fc2032c043012201946974f2b84fa3822794c3f102b60752793c38b03a93c960c98c0e979717dc3038bca9e4707940114e8b8c163a2a78cc4451e313c8619983209e3f164c3104bf1805a2fc26f2c04f083637141138de48cfb042c0a780c08a7f191c29f867c9e3b0d2c6e54f1b831a023a78cc5ab0bad3c5e22d80e29e2b11c40b48e849e270bcc0724f11994a13ba276c6730cde13b2787c6a70b89346e3eb8d1a9b1301d46c44f0d8b5e2c9a33ec321042a19f42d04f0b8d4e05442634065805a047c0324f0987660ff2783c3b305353c1635387ae9e07116c5ec80e09e0300845574eff8b56112c394478b8eca1e2a36bc3b70dad159661c80e901c60cdc2b24efd83ca14aa6afc0751abd3bee11682109de301cc7784ef98b56170277bc6a719ab055466a4b7d96fa191a77ac6cb0d313bce271851e9b27028c6c94d2980e634a2770c11d1dc134a625b8d291d853bc625a8df49af30c646bc4d0f80e6343a777c0b100453bb616d82df04210be60ff8335071a0be2647cc8f05553bae3a881309dd300ac08a80ab01c53b9e127823f06413b960ae81429dc703cc1904ee185e62aba76fc1150156040276ec2f51c413b663e487e51db110fe25a8151087d2ece30285f517652f56300861117a9366e1288d9b08353b6e1dc829a9db32c9475ec5b11d793b5e0b48cdc9dab0664769c299181d1d760ca875d02891dce61c802284731dcc11c4ecd896a3b32768c5af1b521dc42e147af836a1ebc2654ecf850617626dfc5ab0bee36fa766c14d09893b2e14c8199011d3b2603984b51c7e37d43e0421584820852763ce3f197a1f02762c0b1028908ae2aa822a9d8705bc25b84da98f32aac3538c789d83315c3c44ebf815a05745574de58fd637946e24ebd8506175a75dc3b507f53ae6021802d18e90b46148808d076a0b42075c01901d53ade12482f304193ad60b38d1302c536460258d909d67023c00e81449d6319bc339818d09dd3abe17a815f07da0e7a401c095009e1fac0c388029d5b19c4339804f08393aae0c08140810f0254148818b010d2a6625a84af15312e7627a850b17390b1e338841c857308346e782c70572022a6afc4af0b62357a74fc2491d3d3aa617082dd02853a9e044819110053a960ca80890562023a032c24f00c93a8e056815d00620bd40744e198a023862750c7c31c353a7e176820c9a2702b40a24c6798ce344a74ec04f08353a6e33980fd064104e61cb8139073d36de3388db69d33057c62981d29d2f309c1664b73889e2dca74ac0f3024539ae17a820c8b9f10d42e74cc5812e331265fc151197d1ea619687a89a0f05346834ca9829a32a265ec073197933be0208cee901b17dc40641a186560682713c4b51c4d393e28b8e4e8873004c21c4ddd80563772710c02b1c41399e1958e6a9cb30e9c73343ab87563962749c1851945310e3878c4291a70cdc4694e9181ee312a61cc67318712f3e32a8bce9d1f191c17b82129d1b03cc0d14e8b87aa0ab2744c5f70bad3a1e129806c9d0b12bc26d479582d205122e6c5cd09b9173e25784f50b96173c70d879509b934d601580ad16f204640ac809700d6038419a8d3504bd205e40b85e49d0714942c78bda9c4b00c47124e818a16116273fc54118c939f630385be9997056c1a88183027933166628067199601a2662c047008a2fac6624e7b830a056c09f4e7980121d8c3a180c09cef0d143424e758126010c605c02f181539ce2898e349c3f03dc20c4d9d8f822fb43e187790502367470f476d8eda1dea065c0cb004539c625784c69a7b052469e4e6f96ea315c262843d0b7d2fbe20384af08921ca23abc0951a7d1cce0ba845109f212bc3ab47318e622fb4399877917dd335e22d847a8d7712bc6af46918702) (ReplayFast.packedGroup 6 0x36866d0807c9ae313f471a4d6f82a635122afc55f0fa134a603e8e4b09b1334e2f685e70d8a1892666ceb502812f965f2826e98f71d445f6880e982b012420d8e8300d12b5e7b381950eba013476d808c94e316ac2fb874e94d306542754a638a2e333251cc50d0c1a38fc3e18b7518ae3bda51bc28119f23b047454a358c02111422c4a278086023a2b1c2230a52158a419ccd30b851e9e0158cc485f70bec24047818cae35c23bbc33d0f1d1dd63ba877713b21bb450847778dd61c0c4f347758dfe1bf437289dc81eb03cc07a80888eb32b5c0a78aea8117022c1df80888c872c0c0a98adc8c7300b43ba806a8843117c07c80b48627195c34241358eb21e0409a43118056305216fc2df05c2390a110c2dd05c206040ad813c826719e414180838eee0aaa030c833054a190c0308c9d010637140458a450086108451340838142020c7c4406194ba0c441838315062628e42d788330c1a0a9451a82dd05b609f40308a3704ea340460b87ef0f0e30fc09982ad0d3638f451f40618c860c441838639062a0b8475c8035144e0884210804f1489017e030805f0045119623287a6945b2f947044a2b887a1322392c7251bb520ce4198643946a28b432186450c6218fc5158a33083e29a2515ca2d145528ce0248f88945b28b45198a5d14e22fb449084470f8238fc3028a570a1a38445318dc9197d29c62238a70945b111c0b6814d096a31ec5164cfb96ea111c038850d029a12d471f87b70b6e131a660c7c11c2132fe20f8a44945710ac5154c7b97da2fa44074a3382d20b741708145146529c6630807b144e00dc7c448339066024c49045eb8c32154c20c84e50bd528b628687610fa206c425084c492cf00cc01149218856289a48ac2df05c233ea45ec2df05c200ac67d483f80863e2241ac92106d22452419c833085628b2419cf890092107c5384773824e03822afcbe91c4d05be0278dff083630e42ab8e3281d703ac0b78fa101260af62158a8281d705bc04980eb057a3e8a0a4c04f1bfe38a43b940eb809e05bc0a480930836151c2af80eb0a2610ac53b814d0bea11142d585651d9220d40b481ab0fd6303c12a82bb107d15960a68ec68abf05240b780930a1a157c7c78a868abf013c20d85471bfe00cc2fa80931c221f243f28f1904fa303c07e851b08fa11ac20785650b16163c0a3896700b220d215ec42b02dd001e003800d1be905be7d08b4701262a140b788c485231d840d8416f82de0524019804f147637fc20d85510aae14242af8e2315de0a4425a814d0b5617cc587804f163e079c15e80a3004517ce3f787d10b7e31ec26242bd97d2305c0988ed71a010a4623b8479149a3ab42f785f316b60fbc15e8c7d0521157e027841b0aae15440a4816f1bfe00cc61c855f004505be59e88c5029214240aa86a702de03ac57784b5098e1f643e88727163e0ea65f48f71197d05be0a4804f0836151c6ff84710b56171c5a9851b1872113c75b816f16b62bbc30e83a882df13e40b78d291d86004477587de8db302b41a98ee48d93055466042138062084a15ec3ef056f31f415e40eb809e106c2a885571bfe11e40198c751d5a02b40ca8ea500460adc0f3854101d5084e13882f51c4a3a0c109455f9476079a1d4c04f0066008c20d85510aae37fc63a8ead0abe0c3418c80fd1d4e303c15d81e714763cd40a2429189c61384607871b05220ea215ec7230e3e19fc364832084ab0af43f541499f42024c0a48d6f1505052636c85f5012635bc419812114ea04240a4851304a905260498149117a065453b48339ade1b642d58093024229d42898a870212146c0a988329f4710a45444f8f895e3844027841b0a8e37fc23885f5088a1f243e087e50f763c6476b84da857b0af460748bd8fd6303c15e82bb113606a445e4255809e095441a4d6f88561b6241ac5f51c221f243e587690fca06c476b8f188db3024c54286d9118920ce67e883510663e3a462c42f16a91b660498a8515b6054c08380931f422d1c0278dff0a12106c2a88557149a29446b7847908ee048423488c50c3a309c7d18c0f056e0a4419086d90cfe0d1c36185a90cc6191a7d1cc270c3a06642728bd70db123165ad85210d3e231470388d49adf024c28485ab16a6113c2578b1f00ea048428d88351ade33f275bc4af089e16ac2f986b7035e174c3de87d09cd714240d84d5789f22f1a36cc3210cfe16a438d83470a8214f463e83008abf013c7568c270abe19fc36c872105220f0c607455f83260c84148808e84cb09942af8405041d28ee12685411cd503ae0188eb7041e05f407581e31476355a7d0c41f01263e7e2128a849f3b06540474f9b832a13a23e3c7c71c7d3d561388f54856f023c15b80889d6707747048ddb04fa0d247594f99832a04fa7cbc1951a253e560568ee49f2712d40a681ae9f23003c1374f8f8d761f427c6c8911c7223e200ac07500293e2e0ab8cc18d4e132a1e5c3cb1981024e02180931f1300bc63a4dad805236b27c2c41f1ce91f9e3ac87e69ceb108c5aa40939f0a39d421480930fd23e1e20f8b4a9f0b024c73a8b550fd23e0e2118b46935315f42c38da892af25fc4ab81eb13513e0607b84809e6f32cc79b4a3b8522088251cca3b14720c82580c50d09ea2c027bfc44508862d827bec0f3033d3dee0a2813f02b632b21b3c36710f5)))) (q (q (ReplayFast.packedGroup 6 0x31b22e4c4af088e01c428685cd1bce172c2e4807f1c961372196c44718f6116211dc3a3042e0cb411d4b91896e36324c8c9911721162628585891a052ffe1558be783b63bea5dcc18d03a9284e5048a0b0dea275a508c5dd0e39105e3398671082d26e65088a130dea27724c9c1c30a4126464dc89930dba26424dcc6e90dc626e25c8c9bd132a1bd44dd4ad39c6638d44ca464b8656192a17ec65f05f92b462c98bda94af0a1c6b643e18c32096404b83e1008d285e1178a1687ff02443f4438987120ffa51bc03519a23a3a2aeccb91be5014e029855d0835020e0418e44946736ec3fa4a178bee390250ac0f1024526762d7874e92eb0fbc38d423d816208f24b9c295045618641268c81011a0b4c00b801f1b6d0cc616b83a517fe0ba20d4c33103520f62327c3bf1dc50ba6327836d05d1196632b8e768673196419c40ff81fe35f209dc45b08ad033e22e80cf027602d24b8c6a71e71250622285fd1d01011e4a08047008a346a4a0c06700d2091c5f5493f888e1114566493587f2298a3dfc0750b62112c3df4931814e32a2494c5ab08a61efa492c24d04190b7616e82e1177124860e289e08cfb029c33e487385ba0b847ab480d9c6638d44f447ed97ce3a723eeca4d124228cc65f468f89f23a12335c27510e5135614284531b410e9e1c981d8807b11142d587ef0f7a19ac3fc847f17da0a144068c1300fe0ab472383a7000e135401e868f1c1d14d622285ab0cd62fb4142880d182601fc1568e470d1a0e9c00384d5007a383a291c5230fda1f7429a431185b60b8418848f58a0a3842479c42914ad23961408c011d820aaa00ac407089a00522c4ccb31be5161e2888b388b070a045168d148aef15dc47a8587126d15de2c4858311e515c64728b908807100c49685711255100e201893d0dee24da201c6fd0aed0aee1d982bb080523c61db86d48e170edc385840291d318dc2374575805a15d2441c5af146d1c5e2608c4515a513060a9814d15a112fe0a78ae8897b1c5c31240d981b212fc25e89ae897f130425f8998897b12f44ce4575847e15d2435ca7f166608cc584471590c6220c096886a88031c5420044bb899a3e0425d48e78de61b8449f456b88a636fa269c56b09a5239627c84f5171d1d66595815115d116161da819e8afb1b9c4a04579925a24bc36e89308aef1bcc49c45718de215c22bac1e3041d134626887588ae719b433787188ae324f437e892e89af135c4b985750b1225c22b7c5710ae623c42b788f28ae716142bb457191ea24dc2b989348ad715d42c488f089af25cc50e857912e9134e47a85791269035606a816689a3055c0a88ad0899f133c2688a150b06285a268c5750ae22862267c56b0afa15fc50e43b1876232b225dc4bb099e249426b8930899f134c26889288977239c47284cf11d103664808909097623fa065c0d9019519f601284690cf91ee625a87b909ea33b23a6c3430e990a460b68811052135c668680690682387c09145cd82ea12bc223850d0e721f0c3ef807f0b9a38fa2dbc5b71ce1351634f8bba9a0f05d46a28e791ae101ee5f68ded00f533ee2238d9d1be50046223816d1a0e01ec008873917da1f0467d4f718ef236141418f678026360a724c0431286019c034808b01ea39220f8c02700b507b60f8800503d930d63158c348a4f149c0f349cb93960d844ed483396ea315c4194f21804e3c827b1c5af03ba170c5db826c9e6f230c16944159872008c20a80ff090104d609a87f89e6b1dc46004f19826a1f6a40fcd131ed6207a784c189031e3b9a77fc181192937d66fe8f7c998337d46604eeb84fa3a923f3cd090fce3a12713c6af11110dc679b8e10802b010400a436f8532023a1b5c36b13260dc44be436b86de0dac4c145918b22375a624c2db066a0c824d3c6ed1425192e3258c49126525261eb87931265251e2668c6e928b25144d0894709ae26c24a2c9a7128a133c4a449a789a2134c4d34c2d9c6630b471389e29dcb0c2c18e81269b6334ec6d88e189dbf013c6e28f1b01413b260178ec7809201aa761c22f046a2c42719c6b51c6538963748e24845709041154bcb8c1a2f2a5eac60d17a92ece3068bb2973b14345ce48039d5a200a406c453101935d60568d748fd320fc3f44eb7808a3b7a4fac0fd13e9354e07c8d529a1701d46854c6d80a231b2674c07519d1176e22785da9c1b3bb4706448f814e053c2474cc98a0a332275ac02f0a82094c207820d1aba31fa753c181012a1faa605c09718153636140845102ee33c46c68739001a0202394c45100e22fb4394800d1a75319e4a18dcd18cd3a962fa8f189b3701246cd4e898b56113c7444d2f880e3bfa639c0431a5e02446394e8b8092094c2a08c7f1c8733dc70b4c7b8f8631ec3e042d19902012c14a861905a23d8a688c6410a8904ce2fd813298b3316440c4bfb8c8218b42374be78bbe2fea4fecbe71a2127d62718d10918f231c25589f493df04640af81d2893311cc30389fa891b123424c8487093e27f24f5c5e107821b4a246c9eb091a12944f74e3d80320074034401b803e006c03449eb93d6124c4f94e359c4e30b4512ce27144938ce71a8c2d1c4e38ca71ac6e50dda1b7c4f24a258df22892713c6ff0dd2389a719c6e50dba2782713c6f51445389636e86e713b5191618a864508f90ad615a833b1e11) (ReplayFast.packedGroup 6 0x2e7a435cec310d538d605687dd006a09c417a8ded1e4614ec6e74e0f8496383a717c2f502be2aba70fc74505c6000a5bec54116f9383e04b82ca9bdb1b6462e8ea29bcf046475f45318d4a14c42de4de1896a3c2a6edcc0b003e083c0374dc382b60d4c0a04985803226126dfc5b11d9d16ce25985b29b772a340498acc9b67230c6d94db787860dba663c5f50bfa2daa64ac519110d2bee6ee8afa84af06d40818df6848b091412b8b9287e718641f943e18c321f7412c802f1ed20f821f9c29517660fca53fc52d198d28ae2158a7e9287379c75046378086024404580468c6b1994237458998ae2dd4353874f02ae28aa05ac02f00863bfc64a8091107e31cc64f81871286019c03486350c6e02d40f3805e8a170d246ed44619c2e118429b44a98a1637cc063c7c30b1212a429680c69b5b1b3c2f44da5895e13d47178e1a9b43143457e496d9e2625b26cec6cf031e13ba5c5c17f1715366613b8eb4818b00140624d8d84ea26aa6bec595102e1f5a6bdcc2316e520ce353815510652fce304869f1caa38fa41ac60d106928b65168bf29a6f34dc56f4d479a8e05126b6ca350f861de47228b249abb040c63f4d479aa613ba66ac6a70a1a38fc3e18b7518ae33525f1cbe31c7d34de05180290c3d204e23586d90a6d1cbe3978812992f1a9c64b46278962189a693c2831b0516ce2d987b69a2b0dfc1664ce1803236625e1c2e50005052e0a58bc2996701cc6d24cb18a9e0ac45bec17d1d69153e70b85a308d611b42a78b7c95fb107c57e42d584e20b521eec2711eb50b3e14982cf05a60f7413c4caf8f66104a107c259005e15041078e17042209c46ae4ca18ce219b42d24c818bd202142754c4d8a4e03fa620c02f0a82094c5f88e871c2e006c6fd80dd066e2852612c6c50a3525067a68cb312812f8e659899c976f3dd409f426799be2edc79c417784fa320a09bc281069612dc0bb8d370e721d443bc8267026d10fe2828cfa84cf003c1334439887210fa5eac7fd1d7925ce2a0897297971f543a28002976b14dc6264bb38ce23d125d8cd4709dd1c1e1db87071b812e4e6aa87f081070a0c117808295c3083c10681e50cca191a4b3c0ad12cd2b4e2128b4685ff199419a82fe853f0f042f1829e8b1f087c2c78c2095a30a1c4554a258cc210da0b7ce9d0aa205ba114c51b110d031e2318e16818706e474a4003818e000c0614223844608a401144d78b02308426b4a1194221c8a4a4c473129117260ba85c8929301043994935861a32c2325c4b519e90f5e05e864a8337066c74a42a985520f5a48cc91917562f2c5e4491997aa2ecc5d844b989721eda41ac5f5166d2056186831d04c519ee33d86468da7205433343a982a20ea2309c3150da5081630982048f7f186c49a40bb865202ea376c4070f7d1ac61e386b08d2f1bb434b45398a72349a385c33f0e1508ae14b822a8753305c1d44705809a3282369c30d1e8d1ac67198e348d2f17bc512461f82a632ba075c1a501d5139e1bf881c877b0c2c61242e9864a0ba21b3cbed1af50c06332830086ab0c944a4432d8a1a0cb2104c2431d2d07e60fc8209004503be07781ab02210c6e5168df8857f2bbc0a78ada840b18242fe8bb4839f1f74121413b906a0d841b6891881f7046408b8103005e007407d81c3039a06ec0e7851700d22f8c102840f08ba04a45fd88fb08de199432b80b502820ef41a883b909de04ec18d8bdb0bd232045c982bf13222d141b588fd1ef23e3218dc25904a6164c13d8ad3168a0dac42c4205805e0074034822d040a2f3c18d80b5084218bc32084ef0e0a1b3c1de839909a20d5412c825304f621621aac0690a8a187c5c9820306c62d045958b3f0c0e241218dc52d06360b840a080b306aa0ef41a88cd10a6e1abc27383668ab723e47bc88fc89cf139c5708b1716d62ca46d68b5a89cf09e44c8436796222b7459f8b6316462d9c01486a11da103ee00e8119005e03ec0c78e4f192613ac27483b7077a0f046a9842108be33b420d81410d5e07040348c15081e2fec237866517b62b44670827713120d9c59e40fb99160b8400e8119023e00bc5f58cc501f6139c0e081b9039613a46a9842108be106c02985570282156c310869718821b4c358840f1ca2197439146b18d62196c39144e799160b8400e8119022e047c0178069008e31b47738d531bc602d4317864108ba151420740fb99160b8408f84eb09ce06e407d8d5297c70b8400e8117023e00bc0e6806917c634542778bdf1aa5346e22e846e9a2b045c170811f005e00740e6806917c6145c08c866f09c22fac66280471dce08746698d150da630d42074d1589d213bc28b81290da5340e25a814f199133b60ad8cbf830a05024dbc81d14d1172e2e58c210bc91b964db8cbf13621b944d64cbf8dd61bf44dd49b7936626dc37389aa98630f6c61880e699730a4c6414ca988a212bc67a4c819b8618942f446b18caa14dc34344a998ae2dd4285869f1e8233e201ec5f7007a3ce224ec6950d61126e24d849d0952266a5c7c505171d0c3e184830b060e0c3c1868de098f70114777464f81ee03cc27743b3867a0ecc327832101ee13ba092c34101e2017c09243d787460f5a3f8c7f1011d1a1619f86849027204c4994c0583963012622c671044e0c822e6c19b1d75172e2f282270bd103ee024806901f6)) (q (ReplayFast.packedGroup 6 0x17dc05a8dc916b102d600d85f7161e2d1c5ac8101016a104a247cac503de2c3a080cb47054e2c3c239801b0bee2d645268aff09fa104c28d81011f0209d44d04413958a07be2c18b1e8353010c0488066820300bc021806700d6146c0d48cd7119e19b42ca86571afa179c04281011d6e346a0d4c02f008601ac123840f0b36149c01184830909006e153801b035215047458f2d04a6168c70b85a90a8e335c5a38ac516b6101c2248473008201c425784f313fe104c4fd87b30e1e1edc2dc8a028353006c1538a15035237243c98b0f158a2d6422885ab050a07bc6f48119005e30e461d840f182a06e40e0813f091d07be142802f1d8e08b415584d50f121e1c00580010ed61ef40f78a7f0bad1e4e17d8ec90f2630ec6f44793805e103c6678bde85f701242ca841a837720dc255884683530a9c0d48a4d168e2d6c239867f139219b40178f8119ae120420783190b3637da0d4c01b0ad20a9c5a38b5b08e60bec7c089a31402129413d849f13f60d7c1f889ed038606ec4ea88d3124e252c499879303510bee4668cd70902231c18682fb16fb11a456d48cd919a12ac5004a15803600bc15383ff0122010c0338f8107fe2d1c23989c984ea268a00dc02f054e2e542a082531c2e16a44e4809d17e23a1c00d8dfb068a037450a49c99d16010c28d8b7d168d24ce500893313910bfe46982ff00d52e5615384f30a3636325bec02f09e611cc4fd8f8119ae01ac468840f0b361dd2585c27512b52b1e6b28414854f2d4c1538a52829300bc0a44a5388522d724fecc3b1c2d0a9e1538b308ee330e478b41ed9e1e1dc40f646458aa627f467f42a796a60a9c58545358c8a1504632845b08fa0c3418c81871af21fc2153cb5f16a614d415383ff1b922b1c5b08505088e183422c8a53007b1f2401e87c0854f0a9c5a94b73850a3a92557c51b0a0a221a29acb31155e2d7a01ec03d0f1a1f9429a4b0b88562a1a557cb530c1a17f45a98aaf083e02845858de516912c2e3fd82a6955f2d4c3068aaf0bfb146c28285fc955f2d4c01782a71d1605ba153c41f1691062e6078e1d030e062c15349a79e5a02443fcc27510f51b7e714841483af1cfc0eb447f933a1fe423f8e5e8d6f046471745db8d2e074444744ff8dbe269c4ed44df95822c2c66f8b1a887b013c35b844309fe1f0421e85db0f7609f42a38c0f09be10722fec09d110d136658e8e45161910f602785fd09fe113c35b87c90f82176c3f287bb0a8e2dcc20e843d09b122062108d668f730a7444044bf95aa12fc3dc49d798de14644c3449b8936275a3bac4a1118d1b9e3ba880d0dce1c043778a208dcf20343ba89e30dce277a0a0c15b0281289663785191019284e0558e2e941b057c08c8f0093d3094c31c4929853236b2405cead1e4916ce03a85b289af15a426b44838032120a37bcc1b10151bae37b86ea8dbf1be436f465184a62df205acf2d01690cbe3398a2481df0cbc07740659d7201922b9c61b1e6102ee32880ba8a6b17dc29a42a78ae6329a11dc2a704750cc6192833083af01c449441d383a6310c0eb49e582c60d8a31ac98501a218d24eec18d1e2127664c28aae829f2b640a78aec8907117c07f848293af380c45447038e062e7427b850f172d274e02482c700a62fac03549d1849e0bb41f4811f068d272e0ca8bb6927b282449e8a0a925b03fc242480b9016232410646fd8dee1bf2381cb9d1aae2e6a170c2e11259123e5778adb091e2b12170c2e1126e1c0448e42e18e060b82496c92d12561bfc48d49c7830204fa2b8c50d0ae1223e445888f0dba22324c3ca0d14161b8c4eb46c793ce1c8432286c717d525fe1b18b3c8e471c8c612871a927b1b7450649138d663a5409f491195ea2cf2028c05300a1243e210802291cf060c02846fd8dfa1c0c4f243bf877e3b4a378ca130de2283c37f89da8de31be437b86f113b11bae38186eb13d11b7e36f86f713b904ee09d890f12260d94488457d935e26b437a898c86d326bc4bf8369130d15e62bc88e70afa24f24dcc9b91c4a283c37189d8858f19cc16349c582323b1a183c3071396274a183c30706da0da44e84307938a0d944e341e3860e2cf2018c0311dda084401081e301c23b846a043bf87860efc2f4415182a22d1257ac15715b5279e36285170e4120363ba8c2f14121ba44eb415182a22bd234bce33101a30b434b86f113cd25ae7028e211729014674d8051083125864b589609da30d2467648f78db61462477c8f70df623ba4b5c9690dc625aa690c04f1b8a34840504ecf885e2a1264dc8c515092ac60278c9a892312445584ec184fa00dc6fc44d988e21362408c15110213aee22187e789ea1f9a75acb550cee2d6a48fcdc9123d37ae3b187610ea22fb46f54ea19b923a5e2148ac89d1f00ac62f4d69805635a2740cdc91cf310a45814c07987625be764825f061a11f23dccabf16622ba456a80a70f71247e6868cc300a6301a2afc0a70abd21ae2148b4a8ee70a4c36383e31e6d044e01882f502be044c4b7446790d62a22232c46708c9157e2af8d02860f054457742e18dfa247a16dc2e105b60c5418387729cab107c72a4e7781fe1202738c18f192539562128aa29ca3107c7cf47a187aa0ab43d081b29c970e4c793486b90d608c453d47538ea63422119c233156608cc5548231153d08ce7618bab0466) (q (ReplayFast.packedGroup 6 0x2b142fe801b057e33b41a48cef163d006e2038d31158a36e400d8aee8bfb078c6dc89108bf712e42fd8e9314a2293440c82be8bf712e45ab8e930bfa0afa25ccb570bf620dc6988ac516b2114c14285ab0bee145c0388bdf0a8e393c2eb82a10ffa20f44df8c570972170241bc5fb14a229346e4883707e2279c53186ab183e1e4a41bc83716ae17ec6e48b550c0e3a4c59e8b5716fa059435389231cb624e241bc5fb149a294440cc1190f27372436280490a2e3b2420c8053118611e41f245fb96ae34c45628b470082145c2fd8b590bee16ac14288191c561ce439e86b518ae1e342fb87928bf734c45628b47089a010474985fb15dd1e4e15683c70e3e1a6c77c45fd9b722bbc6988ac5168e113402085fb896a33d458f45ad85422f7a280c02b13890bee17d8dc689bb17ec48c401b896a006a1e5cc5914e10a9e2148b668367111c5bf4171883e2d42009c013054e2cd201fc45109f212bc555803f0fa216ac394403f82ea12bc55581550fa21f6c5f687bb0e521da469d817100fe13742d681b3007e37441d683ca854f004c15388510f2628ac57c8501083e2cb441a802f0bfa146c2578dff1d3a210c41b8429082a2cdc5fc8b3290df17d441b479390a2004c51582a710a2004c437883507fe2afc25784f500e2221c74586451b921e4c59b8cc1106e07340dd488788522cca438c84519822cda41ac605106921be009885110d7107c59646459a1a01240178dc90c8a1062248c049005e1244111485180262cba423cdc9166520d65998dc9106921063538da4906f2114660482f9dce274a40ac41f16391fe620f8ac28f6f35d47468ebe8b6b094c76341a3985635d477481a2891f123c5a344fb91ca2c7a0ebc4fb19f5006e0eb88188027006c00985b50f0f107c5a645b580260a9c00d85b50f0e3a2c6e484f50f672c4c6b68b688f0f004c00d85b988522d8a2dac01b0026166e2158a8a892710a4032416f8c5223a2032cb7719f62e92009c01b054e01940098afd0c1a38643e1841f0a02110c2578b1d1b0a146c422401380ca006c30685fd0026124c017816f0445124e00d8065002618340248493013a350c67b85b48927004c745801b00ca00bc30682a71bfe3a7427d85b880cb004c00d82a7092601943c3841f09f6166a3c3c0910c1a1fe2032c2a70036004c24980648ed7107c43540658c1a107c27d8e1b0f8201942cdc75315850196524809100ca20bc2cd8b4e8ea733ec58e4645982a27f2249c64504461e4c27d860d09251b1e46884ab1411124e13a89ab10f626cc0e684928d7733ec594464587fe3a2c27d842909b72b2467d8b2289230bd40748418857b29e40908a7502122142009c01b002602843068aae8027006c15380130c1a0af421584fb1c361f243e087e50f762fb420f8a830c1a124404d8a73105e166c5468bf71d8231aa248c4430ff63a742338a8d0a8e3baa233cdff1e2a303a15ec60d04c2119c58540138026006c153841f057a150430684db18ca026c322882f1c3610ac3e0859b151910b66ba8b8a8027006c009841f08561242009c01b054e10b4221860d09e237cc3e184af002610ac53e40138ef2361400988311b06026c0df8cdc885b006c153860d088613d42578e1b108a1f0c6c28b23085a29f2233cec308cd179e22d8de88037006c5ab45b98a3610544d585e703f6385a0a4c34907e2316a00dc149150a006c46244738ea619f21a8c44f1ee22f52074cc391e0603a20a4c01b0292181c5aa41498292006c15383510446012401784731c2e106461c8c3b1d92371c10089b3092712ac4564473809210642a1853b009200bc3398c39040e330c7648c3b039a307c0e58bdf19b6008c2b085b90d8e251a111c049005e10645ef8c39044611cc22d84131c2d11ce5ec896e882718bc6884351803612620c1c18306a2050205ac041016a2b121edc49311b5052600d814901422d545428607046a21c440a8aff150a318c0868850829311cc00d82a7005e2d5457f860709f2146c443809d1bfe3a740a484150bce014c5aa860714a2293420989f1093e0efc50483db12d5179e0248887135602746ff81491876116c61c80531d92080460345b993e226ac0fd8ccf093e28222dac02f081e330c43d8c150406247a29acb55150a109c5a344999f062d52239c01b054e11cc28d8cd709e62d5424c8b4688e7146c00d82a709e62d545a3860708e627c44fd8f8108f61204468862f061a128c3438a0888272d5456d860708d227c21cac39512fd08a625784f30d4e130a0c5c67d1ab633f200dc01b054e104c0c5854118ca19145428b590bee113c2d584af09e608a426d809b158a20bc4188d9719cd08a6050822889b7105c2a08c650c8a14d46ff418b8b6a104c00d82a7161e2d6c542822f095e13cc0c58b5919fe1fec5fb855308e22b1401b8c6b0bca114413e86b51a51062e52685f70b5639045628dff1d3a013c23885470aae136c3f787870b820aac34d827d0315136e22787bb0f7a136c76b8e888b6b006c15380a1161e2a1457f822f09fa043428d884f10de3b9471d459b8bee16ac41886ba89ab0d241cc441380362b4c54241018e06221a05acca9163d006e153801b016a150474582530b46385c2a38463168e101c22484af19ae13cc23981010a363cb45628b1f008233c4657410193f221042da40b58036) (ReplayFast.packedGroup 6 0x1f742f78aef0d4e08fc150852d09f50a8625a8049058e00bc207846309921f4440881ef16a508fe6e48b550092046463f82fb00a634d40f18b7900362f7c2ee8625044609ec5878d390a2e14cc275871d036e30dc48141bb803606ec311823f0ff21b6c3c3841f169e290c01e88f4847f2b145a381bb167a2d641e58b56837708fc101801b0c2e06ea11fcac504062cf400d861716b60f3c5ab85ef08fe2c7a101c76b093106ee20f8b5103762d320f7cf09194504de5918b3f16ba04dc57841b3888606ca0f6c049058e00b4417414f8c82079a088c6a714661d3a077c2e5046214cc0f640b7846236aa032c7c30ef2136200dc065166a006c05b80ef00ca1b6c08883870b71044628885b91b921eca077c0b700ca1e1a05bcb5700cb03bc032801b0db602dc1c3888681df2cbc032c01b0d3e019205ccc1d05f63b22032c01b0db602dc10180b900ca01246618b7905ce07ba032c01b0db600bc05b83870172053c088860b0a220a84305841f111619dc03240b984060d7c00d86db016e0e1c088860b03d2015c07780b91cd2144411f8119039a072c730880d1c2e1a4c2a186ac847f0124764822d047e0b9c17a8a1302be124407283110cba0b1c3568ee707d23c2434a8693078a09f415587890f1a315c3e485c1086a37ca173c0491cc2385c2a1820708321ab461c84210d2a33b205cc60b0a2202e2077c111083e024400d86db016e0e1c288849281731b6c50581510a3206fc0e881cd12a2278446e83d3071e34944e780b905ce1d2c077438f943e176c27084971405080e00d860b0db61102088c01b0db602dc08883871c9a182c1ed888a83df182c446414f983a34944648c1b12f5044600d86db016e053c0f7860b070e39a41ed89b31c26277c1e98111091e00bc48a8049072624dc1c789cd06be07a402b8ec911b6080c10080b9081e11741738e070f2e0b1c248872b1e1203bc4a7411180361b6c05b814f03de0e1c1ed860b1cd226cc70989df07a60e4c49b838f139a0d7c0f481a500ae0444247c1cd0a0e2822088c8db01720b9c3cb872b02221dd40d480ed189507be00d80b70d3e182c36d838703dd0f6e36d8eb4870f094c2a08e7f0b52349432c863883df00bc75a8a1f183a34946e38c1b0c71053e30586db0d5e2cf435083cf13c2053c0e885fd18de282a05acac5168e02d45a940b7803607bc05b86db070e161c1ff8abf088e2c2430484590f86315c34f86091282171459b8533108d0e1e0f780b710d50a866988c9483df2cbc05bc0b7003607bc1ff84a9127e111c75041ef816e006c0ddc02f083e29145248941037631cc5a741bb883e2dbc25441a9919a12541ed40b7816e2c3c00d85070d3e182c36d81a907fe2b140dd8dc916b23cf43f78d9f163d06ee60e8eb51412073444541a98036182c5a381ef08462b144d38b54816f06ec05b801b0c161a7c01786db03522c3c5be8ac50a0e07bc05b802f0092343476482fb0d8e231c0e3812905fe0a8447d89cf01722372150c9231cc224e20ddc1bb02322b6a0ddcadb005e06a400d860b09721a7c36d815f070e123c0248ec9158a2bbc0388507096a0bec0dd86c70a32106427085db054237242b58b5885432c3c36d8b551d6a0a842998a190812039217dc02f05f5123e01781a9091d07be0f78b4689731b6c59e86a104f61abc4da438782be36e405686d918de146469986ad14150a9e6c487ef187d0a8636d838f070e3d4a0a8c939038e282a0a7c9211271006e0a7801b00262ce43ee841f147a2cb40248bdf0832393c23c82b7110d053e00d8013029e297420f8b4d14be2dac0248bdf083211e472782b70b71053e00d8151002634c40a78bdf0a8e0a8456782a716da2dcc3fe88050ef21cfc609800b1a4e2ca2153c04917ee0a9a150cbdf1a62393c25c82a11c9e012420c8479058e2f7c698855d145e0adc74b455d8c1a12e472785170092106423c82c717be14144df84291f120a1415b8b64897301241638bf711e612e20a7c41f1a622b645618b51088e053c5a78517083e34c456180710c1a14142348e1110de1f0c25a858915da16b459d414f883e2b647498aed083e1414234814f096a157215bc5570fae2fac76441899e760ada0a8c151166a0544009801b167236e428b87dd023234c420f8a3d157e2ba4596879300e212d4282883510e1054600d801302a206245b58d31159e141435d43e987d20f7c19041898232145c0af83f103aa063c0c48f3b0622184440c87868c23046428b815f07e207540c781891e760c446988611103301247648d9b083213944614611883e2b0c282875282a3004c6dc8119003618445a2841f0d5e054440c8d0d16a120665b5860d0d4e24e40e385051415184600d841f0026145c08c802b10322d347648611106d206600d841f0026145c6dc8d3110322cec51f8ac115d6290425c8071096a2d0c282886e9033183428b8db9023200ac40c8ec9106f141417d86c69033183420f8aed015214146ec8de08c2318043088b691b922d8a33dc4191c52243a2fdc5510cf5006e00d8b2e8b5b145c40c44b98a2e1e4c0298e7117d5006e0098d3116ae2b145ad84b90bf62d642fb828500362d642d581470a2e17f41f885ad057e206673d818501f63ca22d6cd31158a2d6422981191b7207545778169031e01fc39c8cb30b5a20f200dcb471a62))))) (q (q (q (ReplayFast.packedGroup 6 0x21e0438a2a871f118c73f42f39cf60f4a08bc14d096a045a0c3c04f1b8a303c68c818703720bca19acb37087a2cc2112cd79009e3ab414d830b044e0892179c0330ee1089620e8c3904490af62f78609002508f62868b8e840b17bc1028012810f10ac043811a807f05541c7803e82872fb411e411b883e2a0a043c42b010e050c3fd8fa2810f1f742158143151a021c54580eb14f1021e04a87571d4e1fac0b480871bfe11c408d8a95156e3aec54e42b78fca1f24708411b8eae3a9c04a87eb02d2200c08d80871b8a0c346ff8471088a0adc2fa827d061611f43208e9d0a8e158475283270ffe1f8419a8aa51c622a8215bcab515361f9c5494087809e021c401875707c9046e753875702362adc5538a9d155a110c21c8ab882373a9c04a87eb02d21d5c54c84450236134454585ab0bea141454086a7098e1f643e887f7197a267454b411b86160c343ab804f02360bcc6ff41378b6e04da0a1c7dd02862a341508fa284cf37ac0d8423d82ea0ffc09b414394e601c4545814314ee12d42828e1119821f040068bed1bf20a1c53e41438fba10b45398a8b0bea11140a18fa3047a026453c8e3f0f862dd453a8a7902a60af4234861d1afe2a3a11eca8b0bea10c45438a29047a0adc53e8a7b151e1a7c1334143945205740568e3514f629f40ee81428863111470d87c114fa2fb41438e531abd10b62168a8114ea055c54586a70a0a11a46d38e10885b10b45408a79151606ec53e442d951610b45408a770a0a384465b8de0885b2a2c6dc85f515022a1c70d87c318ae25c220bccdb08590ffe2e788aa87cb0c2c186804f1d5a37fc62982f3806630e423e80230c8211ac0f382f31c090f6e5ba86c8815f11ac05742b7830a0ada1e9c18d011200746c8875d1ef6207431e89dc8797362459343c5967e38d456e438f8d3e18246d2435b82360bbc0af8a6b01ca27d46ff4335888613d474243278a7215041268ca11cfe09c451d892502fa04a420c8665086d0ade28b861d1bc6393c275847908ee2f5c36185370b5217ec2d142a1856e105c150431189ea21144a142b78c3233fc2a9841708f211dc2f288170d962f5c29b85a2847f2c8c11f8b1c847b061473d8c8d1b8602cc6688271030608f473d42a18c323ccc7a7423f8c3208fa127c6190c362d9a11fc5530a8209342d14117822e325a111cecd03db356c69e41d782a62f2c3644143850e16c409f814302d20d245f28ad0837711142fa8be2826f12bc394411786963c62080c7cb0ed21f0c3a88b75029a3b3409881b108c6364a077c7b71ed502d6312851d020101465ef80491ad1006e0288117037602d46988051022e006c40a841f158610fc5a6401b80a203bc05a8d31022e006c2f78b57168e2b1458f8407089a16bc09b8b5b0d3e33e415387ef096a305c5778ed1104104de0778051022e2d1c05a8d31158a11340208b1f16ae16b43258aee816b014408b801b026e02d44358815083e2d2456181d7169902d6028801b026e045c59780b516ad04de01787dd0122010c09b4051803603bc15082230c4a1dac3ee862103da0142111c2b7054203bc00d87dd049e0ffc1118621047e0c4456a8469097d0c4652984f50852136c5b142b781de057c08c801b0c4a0fc43ee82b70a2e075412780491d920b1c78480510c410ade077815f0922093e3b582a0847f012420c8c390d6e00bc127823e80a3012416380508543006c31080ef1cea2d1c1ff8ac5003618940248a51165e1f7420c8b5700a207b458f8b5318720a8435b8aef057e2e42028cbdf0ab21774024841907e200bc3ee82230a2e11dc2758c7d1ce20144508834313a50a860178de7168e012420c824f187208fe66589d283df08c429980291a021db46d44137993e01a42cc840f02de18da077c0ef04ee024477f813709a2059442c4137993e03be09b80ef022f372408b40ef8036188400d8625026e03bc59587dd17be177411f81ef062207b41508ae915aa157c58c42a18092106461c8053049e3b24661811f03821aca0f7cbdf0bba014c0248b2b0fba17bc69a82a103de2cd45988759108108fe0778b2e837721ac597413781de2cbc43580ef8376045c0dd81371d4203ba09bc1bb026e045e017801b0fba1884311823f1d92045c5ef86710b160adc2078de91c9e30ea09bc0ef0376006c3ee8dc90c4a2f7c2ee85df026e0b9e2148b3e826f0b9c18881ed04ee37241938137049f093c024841918720b1c029802f11ce081c20785e7025211f418c8f7a864f012420c802f1d92330c4e981cd039607040dc8c3b17b20f1406c862f09390c465ef8049058e10640298dc9005e088c13d85171d2611e427581651c9e0f944e98c4905f60d8c1ad8a1085cf01240298dc91a6a0a840f78137885204da0f7c049023231fc16381ee8543012408c8c7f05f6014c6e48d3516f22f7c111827b1a72097c28b84eb14220cd40db835b06c503be5628b3d03760124208801b00ae03bc31086230ad2366436d827b047e3b2466185011c72072c0e08af511f223ac1ca88fd06da0c9c21889090f6a1c3424e881b120e1924333423f8b262f7a077cb3d0376006c3ee85ef1b92189411f8b571b922d545be8adb01de2c3c0f68b53095e13cc58f85af022107b6024841908f2393c0f6423f83762d5c024811918fe08b40298dc91a6a078c00d8625167a) (ReplayFast.packedGroup 6 0xa1c56885d70bb22cec0b485470d6a28ec25f84ee81b7111428684590f861de420f8ac3019b2c3458e82871c122d32065c231026502d606680870a0a2f7c2a380cb016a2da459a84450c023b6451a40cb819a02d45b480cd016a2c1406580cd016a021c0498b5f1596050c3e08e1b0b92003439984711bd1032e06680b516d2021c04980cd016a036c5df80cb0586021c02480931a8610642388505159604dc59285f90b620a1c5b1811b041e1f340ed8f3e81b703340438505012602d409b85f916c6021c0248bdf019a02d406d8e8318fe17bc20c847708f2024c03082c70a7a155c29b858d198e309c36182090e36048c354849d00a22d0413c8c0d13c9036e2fc85ef010e2f7c6b280490832024c0308e17198e2d8c12c820918fe036c3c74137888a021c5ef854708b21f243f28b25159616c414385d6819b021c02482c7005e006c60587dd012e33145bc8cc3062e2f7c68b8bdb17f6385a05ac205019a04dc15e809d016a021a09bc205019a08f404381b300ae2c045b08dbb160e12bc09b8b650c0a11646d887c1001a0f2a09bc50d14c206cc030808700920b1c02b825918fe2d846dd8a650206033c0ba803f1686068c0d887630ec21d945ba81370f8d068e0a38153029a2b7c5798813034508f6066823d010e012412c8c7f1602033c2968370847b021c105c049005e2f7c36f8418819f012472140cd819e08140668b370a0a082c04380cf160e14140668b37040a24fc024841908e22efc06582c304e22d0c66a860516ca39fc08d846307b61f32105cb270b5e021c5838acd127e012420c847917be01840178b151aca2fcc5b6820b0bde18145b2825918fe040c104812318be2bcc0b684b5029a099a104c25917be15442ab8049083211dc23c82c706123dbc33f82090b5209e429b8c7d0d8625d2105c08708b20cb43e18af30e863a3c69b80228197021c024841908f22f7c030802f0496350c11385250a8238a42b0820b0616032c09142278092106423b82c7005e385c570820d01ba04a2067c4450b5617d40438bdf0a8e141470887c90fca175c10280cf08622af2067c4450b5617d40438bdf0a8e01842828e110f921f942e985d7075a13344a087c318ae3ce435e88270f3e0dc42968e1708c61a9c34e869b0d6a1de45ba82270092106423c8205005e3b341a7823d09be3594011826d1d1e31a43c082ff05360fbc4ba82c3072e033c1cf429b959e2c5c66f8b2884db2aec5728cdf15cd08f670b8049083211dc5ef802f049618d401181db080a09b41938b1a844f17d40438049083211e45ef8061040a0334163802f013a08f46868cc3182a31a4708811d1e3e31b470b87c11062035c7788d7515d10816066808701260a6c102843d044e15c422c833500250a6e06682f7088a0a6a17bc0cd05ee17d42d580871d3a151c0498049047a38443e487e50bae09f45138f9d02d22be42b28ae885ef033414dc08701262cda08dc02f04a6150473f85b50b52118c33a40cd810e0a9430680cd0236027405ac6450c4202d436d8012844f021c74e8dff0092188478f858b13fa31fa08dc0cd1efe033474e85470c1a2c046f987c90f821f943dd811b0b563af42eb848f1641046e6f987c10f761f0c3bc860d164e2d8403a85af1286046c23340cd819a111459380cd088e111456680cd08aa033422280870092106423c8bdf0c1a0a940178b07055e2d0c26c82f71c463e7456f827d044e0a6c0a98309071e048c3c68d0518fd0bde222808700c2183458382af168610d42198049083211dc0178af3029a17cc5f48c171a9a0d241c787f70f1a300461f852d0d36385c26d846f0cf6058417b85b50eee0e6226dc049058e321c17a84db181e09f45ff8d82871f111421987d9085213141c78b6489b705a46aa81310146336a26cc2af168610d42198d65162a008c05182b715e6388c0ca8adf1d66054c215cc170be50ade21a8433029a17cc5f48c1702623b5c70440cd810e012420c847917be1834152802f0a0a033415b860d1be61f0c3e48b750fca021c5ef854700922bdc59385ab06e2175c296827d1c2e3e742318ecd15cd0ade0438049083211e45ef860d054a00bc15b80cd813a34346618c1518d23c7c70b80cd10f6080413a42b78a0a021c5ef85470c1a01240178df31c161f0c3e4852d16ea1d0c3bc87e51c2e3af423182b7162a118c0438b0714723b345a18af31c463e7456f8bfb04fa04246ea8d8304a6031215bce09160e09f47668f9d15e5046e13e8f66810f021c215811a810f0adc2158a73010e166c2828cfb14f90ade214842b056e1fec54442b788560adc5468a871efe3a742a3859b010e183470d84f50f921f043f287bb091e3a9215bce9d0a8e10ac04382a50b362a3476f827d1d4a141415b43319dae0aaa0b5c16b066112e62688b50895312a44bc42af82aa0aba0efcc01187e19346938ebd03be12e2268c617002512fe3c085a48973148c2a644b78aa6185c21f80128267077409944a99aa2263224cc0130db614645128dc10de1124e38b8161109112463008c8f1469123e13e846688ff06543f5412f8e721d443bc8f91025d10fe36286170bc910f62228443175d10de03a84b71bbd10c61438af6822f16bc08b442d828e053465a8aec883b0a5402785eb181d0ffe01485331a150f960b6873b1ad50f4e5f48c171eb9)) (q (ReplayFast.packedGroup 6 0x21c006801b15fa02d420f851300ba2b0c58e85af0c1a00bc0a9802901522bb40ca8eb30e4e305c3e485f3086637ca054c469021207b46814065801a107c0548064816b0034435405d810e02d40038dc900ba16e205ac78700bb001c06d808717be156403b805d00920b1c20c80b5001a006c030802f0a26046404e8d4301ee31a46f6811b0c1a33ec1968ae68237021c41a832d15d1046605a851301b6111c08c8a3919f62c6a08cc007010e03ce0068dc9110d036e05a8513083e00343a98b2c816b021c003800d00363a0457e405d800e021c006801b013a247a01fc09707da27bc0af8119031e00fc68e40118c360fb43df89e700221aac60f40459bee149c078401f8092014c20c8bdf0ab2007a01bc227019d007e024802f012e3d2c68681e7028500363ee8007001a007c1508786803f00342dc401182660fb43df8517074d0036043800d0fba024c00380b507c20a8412c861915fa3da40088271189e28ec2a08387007a3d7c2d18e9f02fa0fbc5ee8f651a86107c32780f315b2146c5a481530e3e0e4425d4011810e02d400387dd0542024c3fc8087000e02d41f0800d0fba0a8457e85050c3209642b4802f00ae111c20f8a43148e2c3458e85af17e62d441f7801115da011406d801f006e0c6c13e82d300ba320c28d8b491cee22ec44f88cb08ea08ea06dc2a1008a0fbc58e85af04b218647b48c7f02362d247c08175095e1ca43b081b102a62b6412886d9022a3d9406d84608237096463f82a1163a2c3430c8f690d8a193c641827d1eca382412883590efa2b6434d877f02a632ea022c2590c323da4150802f0206042463f8ce115b201140ae8ddd01c63d9406dc8130a9d00462238087096a0534008816d1bd6036a05ac087001a1f7400380b50a0a05bc125842914b63e1c02484191d922f7c07b855902e217bc08d83dd07de0a4c2f18c45068a25d43908c7d08ee146a0b8c0870496024c0068f871d92040c024841908e22b242238b0314b60d7c152832d08b22bc43e187c50f9638d41e28b750e861f3c3b4864308d239cc0da84ad1afe000c0b9835482df021c00680b50fba024c003802f0ed601240298419058e2f7c2ac8d6501fe008c20a845f08522c0c5648b23088e16bc5f98b67049e0fbc65c8c7d04860c8439180cd868a3b2205ac087001a1f74003802f012e02d412582711c1e033437b8a0d05260a3c4e88ceb0c5218cc0b78a3114b6299c35684690d3e19dc4fb40b5810e025c00687dd000e00bc3b5804900a6106468682c716f22f7c5f58183110100fe00e8afa801b021c0038171010e003405a87dd0126001c0d182a10ca2186457e838718820ac420f8c831486291c5618b3b007e2d220d1c2e7010e024c74b8087012602d4003800d049639e43b5804908323b2407b82c700a6104428287dd088e10a411f81a30b5e11dc5f98b67049e309c0d98c871eca320a0d9c1550d4e040c0b38add024611a40eb8309068a1ebc1b087231c0e1ec448b41a394aa29640ec400d800e021c00681718f0e037e6e485b8801b02d4282800704f2021c3ee802f03660a8412c861915fa068c7b486a702e2107c5868b1d01be003429685a91cae1c3c4ab400d8b5e1a9c0aa88330b861d8c3f7800d182e3cac16640df8d4e0554043890912be059c0dd852d03d6385c06f898283771a9c0aa80870fba001c01788331ec61d8c1a4800d1312395c39141b385ce021c05a8505000e06cc0248419005e2f7c6b2841501fe09e43ee86a71cf205540dd86af0a4226ba0ddc049058e186c6418cb91eca090c764811d068a059c2bb81ba82e336843578521141618240b841d9959200fc5ae41bb96222c0c56e846905ca04240eb41b3810e024c57e81a3083e2b0c5a584470c0a33520d1c41f167502d6043802f012e02d40248bbf1a1a10645ef8d650287008c07d8414816b001c05a8086826f025c12583e10c363a4c1fc851719b2322c3b9828f0f4e2fac0b281d88267186c1fc86c50a2e36ca08dc6050c122d9a066c61b05a902d61f0876a800f107c00380b5169d0196043801b15fa2cb459d8a391699001e20f8006807b15043d24007800e02d401e8445010e024c00d8da1165a2d343008a350f861f2462b87790fca01945a58b1d146a1f243f28601088a0a0c75e8e0b0ada1242032c56903be2c7201ec0b5000e07a40438093010e006c6d08b2d00ca28d2003c0b5083e2d3c20f80b5169a107c05a8ac30a0a02d40038afd010e006c017803d1c221f0c62b841f15fa021c4a083711e721a9c0668b3b0a5a092c0f48097054a0fb41388e0f04ca15d443a886d054621e42b68219074208da066c779083e033201ece110f822fb42228087181600dc03e827d1eb225040b84007800e143405a841f007a2ea45bd8bc519f62e9a01ec41f016a2d3420f80b51586001c05a850d1c22107c5968a43128200f2003c007016a107c5a74007816a001c20f8b4d0ff2143470887c1083e050c5a44007800e17d405a878681b706c401b8d5c801b0f1c1f183f504ad001e05a80db083e2b0c19684450a1a11643e08bed0f921f943e1877918ae107c5238a43169a2c745a585ab03760a1c56885311d4a37e40b9854900160034003826f0b66189a06dc41f01b62b0c04385411cfe118c12c84450a1a11643e08bed0f921f943e18b75083e2d3458e85ab0d92) (q (ReplayFast.packedGroup 6 0x14242d8828704a239fc08b8463025e08ec36487d90fa21c9c5f68d8304d6002c1a487950101014600a8037047e02a422985c7047a08dc2d88287040601245ef840512ce084c03f4015806e08fc2298015022208dc66f877d0e4e1d5439e8a570236203c028823a807b32cc39c8dae806f03ec11f824b005a02a403b85c7047a037c0d9850908d204240a980370a8239fc11b812f02520a1c15e82711c1a00f422d82e31bd2000c08d83670e810af6094823704a208f40d9815304da059c5fe86a7022e243444b823b1ede3dcc489403784a203cc054823d0a1206cc12587dd0b8e17c411b8423023601247648f73045609b413880371a2e106a115c05d18ee267207dc01504a204440d9823700520a1c704877b0e8a187c00480fa83af11a433e8d5b099505ae095867d03ad055e0ab822a8233046407d816a81530694054400d8ce200320efc5f703bd03be0ae80ee856f11fc17942af8bee0d42089c1131c2908ae0128db484170dac2ad417180ea1c920acc5ab1e1904be22e863480ab03c402a40cb8a0e26e2062c4690a0e1a7c06540a9802a02a42b480c504a2040400d823f0bee339c39e87e50e721de462b81e908a610940ef8236818b094411b8ddb047e1f7406f803508a6031451d826d087208ec0ac80ad084a105c08d40c59bb608fc0d9810b08d209342a08035047e06cc01c82370b620a1c22980c519e502a600a80a901e63e1408d8bd3053503ee22982ae819712d433e8d5b0985005611e8111002a006c080823f142e0942023c42f01e5005600a8111019608fc01c80468197338c07d4015847a032c08881b3002a006c08082b7047d005600a823f00df00e4088804788a60abc11b4015822209440d9806f012e09643ee80df005e330c71e8047023608dc6658015047501be0d9846900de040c15e812f0e8d032e105801b01962c441158173056e05c2054c0a901e5082e079842f04150af61478bc304d9082e11f80fb812e171c7c2811b19863434714820b01f6017a15bc10b004d050e72a8142804f009c01c822f0e6d06ee086810903750ac645888a306ca22820bec17502f90abe1438c1119bd0a8e309832084d3109408d40c58e861de40628268825f1c9c66f823680ff09b40d2823b06ea05b41a5812f00fd0a6e217823e8527108c08d41d783423c740eb4007800e0e520f1c00703c50a3e00389108467001c119427f800e3ad2137c007057d09b60038b3c84cf001c5254265800e2d6212bc007149d09460038b56849f001c5364247800e29ba11fc007150908f60038afe8477001c5774237800e2c7a118c00716b508ae0038b86844f001c30a4219800e2f22107c00717a108260038b98840b001c5d641ed800e2d4a0ecc007178d075e0038b828377001c54841b3800e2b6a0d1c007173506860038b80831f001c5c4417d800e2e320b9c007175505c60038ab282df001c5e6416b800e2e820a1c007174504c60038bc08237001c5a34119800e2e7a088c007161d04060038b2e81e7001c5aa40df800e2942066c007158901f67b6807c819710bc0038aa9153e032c55140c7800e14d2054c00700363b3a043c007193501762348f8a807f1f74015803e801b11dc63e83eb0e3a1c6c271805c800f107c003800d010e037c5a6406597be00bc0248ac7083101860178dc7019901766eb8c0e801b031c3068087000e003400d806500ba2f7c2ac8dc90a0a0404030851b08522d7459184431c3201d42d787c106221eec07940618202021c006801b00ca017400380610a0a02a40f480c70c1a012420c8471058e014c6e48ecb08f23b9c1908ec9190e040c2148add0c8611a40888e3f14721f0c3e28b750e861f3c6bf8003034212b2088c4690c1a10cc21a8cc902221f543ed87450f9e1da400184ad022b38040d04101810e003400d80651d02001a054c08700ca2f7c0248419005e2b1c043800d0036001c0328dc900ba031c03085051cf21834024841908e20b1c029802f1d9611e419080a90f861f243e287cb16ea315c3c687cf0ed23bdc2148b11167e0454711811d05de2bc47648101045a0cc208aca5914aa1d0c5ba85050c1a2b74321810908d2332426587a11cde000c25684b109661a94297872e8153021c006801b00ca0124003805300ba37245ef80c70a0a39e42ac860d005e10a471f8b11086610d41578b3f0152388c57881e71646008c05182b68153031c043800d0036019402e80070a0a18346e4802f15ba190c01485f30152305c57881951d662c8a079cdd708cd031e043800701e6019202ec05d010e001c7508064816b11944144065810e003400d8afd083e001c58e85af0ed601945a484b908862fca032c087001a006c57e80b5083e0194586876b1cfe0174561804304a631fc748810308c6001c1158b1d148e29240308ecb01b62bb40638ad904a204546ac8b9281b706545d88f9a818f054c2d7860d0a26021c01784b5014e340c05485f30fb21f543ed800517d2305c3fb87450ed2360c0988c3f000606d413f816a80cb021c006801b016a2bf420f80070c1a1dac0328b490972110c0638e1880cb021c3b580b50c1a003400d8065000e017457e841f1586010c524851300c200bc7658b1d0b5e036c56c8e2304a210b457684b50be6305c704827d011e2e4c0b4824718fe040c0d8876316ea315c6f88ecc81b7) (ReplayFast.packedGroup 6 0x5662b8c3f046d004600a80110002010400d8077013608fc0808cff17ee154c029801d087e08c434f850700de08ec01c807104da078c35783cf03922192038c60b08f21f7406f83e900e208dc61f87ef182e2fb41408825025a01e2038c15f10ba218443284e109c617b44338e9903a61ba41dc871480df08c42838db9030a39ec09f81b30d5e042c44481c310a50106008804100fe09a2020c00107c208fa01fc62f1e9100460238010807308ec0d9826f03ad00460008011003f006c11f4011803e00540008071047e03cc08d8407089a010401c823b002208c434f8507046e12d406f85af087236f41368469007e06ca008c0970fba04cc008813704f100e608d8407046e3a4c11885070c0636e40d98097005e037c3ee822b04da39ec0c1801d014602c418783ff039e3d941658110803f000411f801f003500561288015000207b4080801b047e00e46548236802b00043ee801505420f84024ce5102350056043800107c2025c00a8202807b1a7c64c40278d3e180c2de4001800208f200ac049177e343420c80cf08262f62000c00b04ca09440008027054a01dc01e809f04da0f3428486a704ee03ba000c251000201f4284803d004e08ec25a816d047e08dc08685af0502363a000c001007a01dc00a8027007a08fc0888039021a08bc0f88731046d00560ae8ea90db200cc7518ebf08d63b9406f8cd11bda07942958559002900f6056803d06ea009c1528077013a058c054885702da08ea01ec251004e02b41528077013a000405c82a500ee0274284806f00fa002c057811b080e1134020823b046e16bc01e40af97be01246618d0d015e19c42ac82fb083203ec06480d7040e319207dc2f503d213341af885b10c2218c45e852109c2399c36d8c7d10ce1e444328c510d7102b601380ad0a12094413683cd054a01dc04e86a701de0a9413b40ef90ea21dc200887c815b09440138001054a01dc04e815d1d5202b405cc91f046e04442c1811a815b037c02fc0ad006637b417a8ebf0a76079402f821081530a9413683750b9a0f3442e409986ee0ec2000c1b300020942040c45709dd000601382a500ee020404f8121000204240a9884902c202a404c81428153009c084808102420a9403b809f0a12213c29086db054a08fc25b8046810300040138109054a002c03b809d01f614240a98469010209b4054884f109214840b086db0d8a026442a834d109a0dfc42540a98a1211a40a982a500ee027405481610336217c4308e91176102a611b809982a614240848883023608c467781190d8a0d240b48d46806f146c01b4001800207b2040c3cd1e0901ee1ea869f0f5d01b62998f2080c316bc11b402782020944040850900ee0184013851b03da05d4228806d01e6108c08d8049083211c434787df16ea01ec555846b04da385c20980ef1a8608ec03e8103052101ee61c802f08fa2f6407e8ec91862253444c406d8016099403f89490235009e03080df0016099428487dd00da009c03d861b04fe14847c2811b177e02e416189ac80f7002c13280df004e142404c807b04050266079823104fe148434f8603141239a4505402784961864013406d8016099403080df0a121f74088806d01e614cc1018bdf0ab201ec118827f0a4202e434f8a0f1ac2281203dc049083211e45ef8c8319723114121811d1d9101b603080df001609943ee82590c3201fc036811b00160994088807b013208da03dc0df04b200bc28482310a421a7c08b807b0152361c08184a10e7233845ba8f93099608ec0a38d751bba37da08bc26d0d5e0f444d782c113b502a603d81191b0e01f439c8f950ef20d247b0823680f705a40b68f6b0475018606f800b04ca14243ee81b30212054c23480a903da01ec125811701e6108c08d8049177e3b2420c80f7024611dc4988061066e08ec0bb861b058609fc290820d081227ca0bbc0f301be15dc2c081670a86334423786cb06a61a64354899304fe27ca08cc73b1b0d045e125802f0c3239fc2a083870b521b143c0867f197213bc74a8df6815300040d9407b836601ec05440fb805e01246b840a981e6044411b82030a6600a4017804917be359401180a30c3e1d1c3fb876f1352300203dc1b30016099403f811b0222002c13282370b5e01ec04cc177145901ee020844d08d2054c08485090462148434f8d7f0f5e1f643e887d50fee01ec3e785c108e21bfc2564081810208fc134807f010d0206005826480db0b3c036407f8fba0a8202ac60302e5014609f8145176e3452013ca3b188215046588386800311a40a981091ade00040848d068017002c02885c700ee02a404e828500fe002c0138051047e0a1403b80a9013a171c620805480ff18843dc85c709b901f60a6823a80df01dc28d819d10d205b40be4055853a19aa028c00b0201009e054823d001610bc013810119ce1cf43f287390ef2315c0f4842508a609440ef8236804f04340288027022101460058039023100de284884e8017002c128401580aa317a005c453001601dc037810d0a1200dc2d580150072015c054809901be08ec03f8e3504da055402881691a260d2411b828700f901fe284810d00ae04840d9884f02a6148442481671eaa011a037c0a90479014639d8c60806f05341f2401580de002e00a8051049a00dc05484530a8228ec11e823704da)))) (q (q (ReplayFast.packedGroup 6 0xbc049801b00ca146c05284850136020c0518044815303d40318044814b0c7407f814f08f5011618f831d06320c3441f802f008a103a051c001003e020c049801b0146065c6a48083107e010c07b80f9063e0c64186802f081e081c6fb40a3814639fc186802f0d0e150c20740a3810600bc049801b0a36029407f80a2814b00bc20780830126006c41f851b014a39fc18f831d061a00bc02181fd03ee3924710806b01e6030c07b808f1bfe178426b40a58106024c00d8e7f005e02940c88c7b01623b1409f80a91c42059c5f083790e3a1c0c31286f1002502a618c837d03ea32b40b380d51d9218f423d8eb6814b020c049801b1cfe0c6418680a907f609dc1ba8c3302c6001c0528ee90c4a0bf438e40a98106024c00d8e7f063e0c7441f802f00863b7438b81611c2e3924054806b01ee37a40798c2109a502a603181f7125902961708012814703c4242409f813a08643058172813b183c30182048137200420740978c0e02da045c509021200a4234822281070004066407f899601f663b8c3e80f30584732826d06ea04ea038c1a900f2312c07e808319ae022c36384e100e201fc03e408b894a129c46d4083929e12ac44d407f800201e40d48cd709c201c433486650cba19843168649099a312c18e8319061a03b41d7807f1c66020c25589cd143e0b5c194868d01161afc2e385670b3e133c50e85d11386025c0bd875b060a152c0984097834a0aec447408b800220ac16c817b136606940d38389126d020e46e86dd11b501fe1d7807f1172237446d88d90d7a0cac2bf86d280ff00041d784ab143e1af441582d902f626cc0d281a7035624dc1c489de80fb00041d78cd709c21334625831501da116c339846f0a42007c01981a50b8e03fc0bd85e50a521d7c323882d0d161afa03cc8c7093e128446d4071944212ac46f405d81c603940558f4280b7188400940498a12068a00fc0cd0013002400f803d847a09440758264806f043401b401f8126007c01e8ea7009100f6049805b0eae06cc132823f0476046c11b84b5007a19f202dc093036608fc11d826f031607b202acea70126012201ec7490dd9007e00f87dd0126012404a880306b61faa00fcce504da007c3ab825104ca08ec08d8237089610e200fc26d04a2099411d81ed089e01e2004c10104ca002402e801f007a08f402a82510bee16ac017812b0a12015c1af81b308d2054c0848077046e0a0c02d811100fa132c67e84c50d3a10cc03f80030e8e1fdc3c687e50b7e0aac7238ebd047201c203fc2830bee16ac17180970ece06d41e482e90f221e74628834f0d7a09ac6118dbe80fb1f643ea8e1f012d016e14185f70b5600a4722808b0ef6305c3c487450fde0aac00181eb0b7d0156132805d007a08f412884c1036608ec0848469005e142476687d51c3e01fa01ec05d003e048411e81bb0142016c02a8785007a212a02ec26500ba007c11e8509107e010c03e8e231d1e146c0ed82510b56037c11b81ed00be0a0c22784af04ea20ec674407d8a1200ac03e825101060bd403fc50900fa020c11d84b5046e0a0c13382570bee16ac03f80971bfe3a743ec87e30be611c42a381af098e3b3460b87bd1cba3cbc2ea869d1a4e0eac0f080b4810708ec25a82370bee16ac088842b1c8901c62fb82ad1cb22b8a02ec033003e08f428480a100ba388c0ae851b05b6099411f8237021a0a0c212805510fe046c6fe822480bb0284019801f047a142403e805d05ea0944132823f046e01fc08680970fd61d9c6b9405d84ca01f4050850904a208fc08885f7021a08bc13487eb1b8a05a413e81b10f160aaa02dc0a1092501560508036807b0dfc3ae8160803f0404136801f047a14241288265036629c463b805c803f09b411e850902aa09441328a710b5617dc3fa8c79170a1dfc0f680551bc20d247cb823a80130024128805b003e0404132803d04d2060400d8d21085e03cc74e85571db6050201ec1b308d21f742fb85ab04de08ec03984b50cfa1d1c3a087450fca2fa469787d51a12046c67e803d099213140b48c0f03da08c434d84f104fa0fc421780f31d3a37fc2a385570aa211e423b85d503121ad42c8871c80b7007c080826519ca00cc128805b00e20bd403fc5ab0476046c11b8073096a101c22580970f35016e12885f70066057c00d804f1d5a01fc038823b05ea12d411b828301063b7c02d8789055608b411a80f30a82044c4ec83c1039a368a02dc5f70b56315c3bc8f4d0b82372c118869b00b5025e14185f70fee1e343938c03055619e42968be6810707b40748d2b055d01fe01982df009e34fc03f407184a217dc0888083046d016e1f884d4801f1464495400984ca006c04b810104a208fc1368a710fea1dfc5c287f30e8a1cd43f787bd182e17dc35381a5001e060412b8267051e06cc0858469004a01740388157099213c428381ed01460024052843314d2051435a834915c6016c1b9400f82d606842348157031e003c33c409784a2025c672823a812f04041368a710fde0ea411b408b8e861de46c080c080ff3714045822480f714cc088400b8016004a03cc439046d016e3d4805a80ef143c03d4055879a1a9c1b9400b80de0152000c00b00020992038c469045101be2f7860b0025010636d84d08003000412840118d4609b2000c0010082006c11f801104d1) (q (ReplayFast.packedGroup 6 0x30640c6801b181e3a7462a87fb1bae08cc130827512b6027c035c42f02dd01a62d781ee800b001437d86ef12ed01963ae8d7714d100a64e58934803700a400d405f869601e2018c057024100ae731835d0776023a014c093010500164b286e112c5000e00f802b047e003423180830126069441f8003036604041288111021200146e48bfb025201a40458077047608c4020861701b609d422d832f1d22381c2dd4005822203cc1288083012604040d98029012e08da001c23f0056094411b800303da13f40418093020201bc2d780750366042402181a50a3601a467e87d90fa21fdc5f78c01023614b46ff80cf187222a41008ec88007094411f808300d608dc2d7802b03660424049810101be07a40d2802f107e003423180431d962fec09480690a12001411d80db032a3e74238845b065e09f4237866500621dec3be8c170e8a1f3c3b287ef000612b408a857f1cf900c62d7826b1b060d240ed8ec51dce0842002c00d08c6020c04981a51d9a088c3ec87d1000a1c9c5f48d8305163422015c23f001a118c0418043012601ac13681a5005631d400f846b08da037c08082510a12019417a805f046e08ec2d78ecd0fb21fdc3938cf9046201fc765808501e6094c2a0803113d102162d7802b18ea181c73e8c3f0a5a021203fc0830126146c020807f0405019611f8083034a007c006850908d6024c088823704ea022428d81ed00ca358c08d408983ba08fc041806b04da09442d7800d012604042318e2304763b343ec87f70e4e33e46c1823104fa32442f78617180214cc079403181ae00c2042c69b010a02ac773812e80ff0034236846b010600ac021809317be37fc3fd8065082a11f45ec8c8701fa3b24343808f03e6177c2f186e5002501ae11f806b0222020c021835f01263664006846302aa02a411b80f304a21a9c303850900fd01ae11f808301260d7c0f4827301120694035851b02aa059c2848900811301ac0f4808301260d7c13d8155001a019466b81a50a36142448089a101ae1254454406b803e069404d85210d8a020c0178043012600340f4835f04f6028c035865d0e262ff424e81291f2e17940b18d6506c60344011406b83d2020c049835f04f6010c76581a5005e0034044846d015a058c10580dd1a5a01aa056c04318be3e5c7ce8cad0c76362a051c0431d9600bc049835f0145026e00f808300863b2c0d2802f01260d7c04d80a387f62ef4411409b834a020c00f8093001a07a41af80a30d5e19745fe86c1093a04a4534837504f6058c48088fd01360d8a051c1a50106024c006835f011202b41af81a506ea07a413d8163014502b64db8f968147082c47e8901013703740d688908113020c049800d03d20d7c180816704f6082a042cf230046191c0ed850b1de901e62d7899d096a04d2000c0010875018e000817880a70004144400d80c639fc079802f1bde0032022c35d00f100361498083003e018c73f8045107e00bc049801b00861fa46ff8bdf1d5a014c2ac840f015a02141df8ee7064201ac6438f77066e028c23b8cd10d9632042908723001a1a5413b8167000d02162ac80530106024c00d80430bde18946eb85dd011e0214271851a810b05a40418ead0126006c02180851dce0c840358c8702063ddc38e869b04a217143fa8765047a01a473540858106024c00d804303320ed461c8415040e07ec05484a9047a13e40f6401f8002007a040c6c5008101a60a981b280c700040408063010620fc0178043003e103c0448d4b010a392404d80688113000401780830126007c13a840f0102018c41f8043015a02bc04485ed0bd201946ff8c551daa014c31284e31d36358424d833d142102260008083005e018c00f80af0086103c0568413186a024c13a8081008a006c2e58ca5091a029428d8195097a3b2c1ae8088815f010c0498085052e3022056c02f1b8e195460f806a814b029445389a50946265a052c0a5114a125c4cd40a58916122445740818106011404982750102019424080830126006c28d80a50db6004c384848c8153020c0498100814b31bc4d0848713310206000808300c600bc00f866f107e3924042809304ea103c1e180450036010c0ca84e50d961b143d58dff010201ac60280890a6e348c0918161066e001a044c0830126006c0218cd30a4a30842b185451ee6198c06980068103020c04987d70b1e334a031c001003e00bc2078083012609d4021808f052e149c0418043005e008c031808f06de011441f8093003601ac04087fb01123da46ac833d068a354c6a480a28113020c0218089011e0dbc049801b0c2e165c2f08521180a13ac2418703128a26c44d6898d0dd20762040c0830086023c049801b082602942ef85e101022f640f6851b128902960418043011e02241b78093003636546ac833d068a028c0548d488147020c049801b0026126436d870280c7020c021808f052e02241b78045107e00bc049801b00c6103c3a680a304b60cec20980a5015a004c36d809f0a3a1c0c4d540ad8106010c044808f0126006c6a4802f081e0114054c4130106024c00d804308ae178c2928c811ac21c8c29040a58106010c04780450126006c2ef80a508ae3522052c51b0935028e190825f013716646ca40458002020c017809300360c74051801f008a065c2078c4d1a91011604180a30152) (ReplayFast.packedGroup 6 0xa5430c8bb300ba01dc69280810002374c0294001810601b400f82950c3201dc04080930a3a1c0c15287dd17660174692807f0b8e08fc0868105049e091c0d182090d3e27044ed8001042e086c4b48595140d014e46888b5117622dc02988d48103008434985e880a70e8c1b686f900a501fe11f8323021e049c45d8325116d01de04187dd003e186414a8bb300ba01b4381851d012601dc37886e7007e3704349847d1bfa1ab432e848480ef01b411840718126031a029c227100e20243c1872d00a60c0c154406d81061f7400f861b052a2ecc049823f00da1094799811a80db020c049808680cb0154041405d81060c3418c81910fe1014604181930fe1012e0ca808d052a0192024cdff010500d60418093053500ce46b88d50dc622ea017c00702c200ac0068ad701050036003800d005308f4079842f00050036041802b000e065464e80db191a0b743fd8d531f320514014802f0a4229a440f84e70f02003405088770a0e0122017c0830532001c04086170cfe35646c8864f014200bc2f285951bed00a604180070056065464e80db0ff6354c7cc814500960a5c14c8c8d05ba00d453485210c2e1c6c1d98bb707f60ccc0148167189600cc073404b8706347a01ac083000e036c01587fb1aa63e640ca8145193a0a5c27084e70bc2178c40f859f0b4e102420685410a4e049424d402b810600ac0278093018e020c015804b009e001c00480db194a18f414a801d0c3224a40418195028a323416e824500a232b2015c0831f3a0a5400f40258a663cd403640238ca61a1a00bc19514d2207466640078106007c003801d1a62005c655823f004600644e381c71b9a0ada011c18d195634c411f8017000e007427586cb0d9e3dec00cc251036608ec0628230802f3ac4003804b0032005c01185410e0a1f7410a4017800e012c0278017003a06346e68c931b3a07340e38c4b01c5008e698823f195601da00ccd31000e013c0634007804a30646428f1b052e3b2c0038db9006600ac63a8cab0032008c0e681d1038e0394692803504ea01c402e826d03c61abc1588907094623fa038c673014900d6072896d05ea19cc13b80a4804700646558007006631d40c680251b7200ac60c8c851e360a5c76584ed18a6008c4b681c502be09b413b86af093634944c4402380660a5c20784eb0a4e13a42f1802301fe117c22b40199956001c0198c75031a34c411f80251e3611ac2048eb118ba315403b8f231dfa02ac2f18f10800f32140c68d31047e00947658c19003200ac0038ca31a4a008401a827504ee01c40e881c7073101c61188d2500e20e640e0807f021606ca03fc50711aa01e634f825080e30cfc344806b862639fa01ac035038a0cfc1ce83fc806b26241cb826c8043194c3564007990a0084655803f1c0e001c0e881cb1c26126a003cc19190a00641378cab00420094356865f0c5a18c4314803f1c0e1abc34d802b1a6208fc78d82971d96001c2788038800f34c40c6800704ea0e4c72584eb09d20a7c4f580f7187a0b8429f856f02dd001e00381c1093500860c68f1b052e3b2c69880210a2e1b1463884ed0e320fdc3ee85df0c2e0a8c06340218462321400c826f1e3600840e881c5080617842bc4021990a00640c680250056306478d80210bc2264413a8277006a0e640e380ca806b07e421084ee804300641378c19004209dc0b28907120a1bfc47e4021804a00640158c8500420e6c0e3857d0dfa263c38089b280433c6c34b85e3031a3234642801904de00940158c19052e3b2c13a803518ea00842a085a103fe0e640e3803b8a0e1bc2010cc85031a018c04f81c703820e340108347054601c2010c201084213a200cc025190a3c6c14b818d1d96306416e8e931ef602c47588019004202cc6ac806b0076051c1478cbf00f209d41bd869119a208441a08343042a2ee43128231013e1a5c27081a880f33214765818d1e360a5c01282dd1ef602c4758806b00760a3c1af81471ab202cc0108e931a62306403f839f0d5a381c316865b0ca628dc042862504c208cc4ad895312ba01e44aa89590af60f5a042cc85031a3b2c0128f7b0ff6354c27481cd014901fe692833705e20bb4624864708de2ed4119889d12ba128c4aa406b838a0fa46568cbe80773ac416e8f1b031a3b2c0128f7b016235647498c851a6208fc60c803b038e368c27485e31d3a354a01dc3231ef602cc0108019016204ac2668cbf195a00ec13a837b0d2233441088343042a01ac031c625013e221449c403b86be069447e88e3074a018c3ad82d905d61eb41ec803b0d5a197c703865311f223fc48380bb0e0222440e68900807723f41cf89091a4a1bd44834025831a306464286cb1956368c0e881c700fe009465f8dc30d2a09b413b828f1212242c47e86a70dc6083a012c07f190a1b2c6d181d109e20634698823f09de32ac60c8421004a008c01a8076804b076c012869b0071009631586cb1dea0d2404287fb04a2046c0d9823b046e101c01d8025014e05c2042c6250d021a5c035407f80fe32143658da3038e0734655863f0c663c6c14b8ecb19ca00cc02e86af18663bd203fcc850d96368c0e381cd031a34c431e862b047e13bc655863b1e361024205846f008e0a5c3fd8c4b1aa60c3407f80e10626079c0fa85a50bbe16a203cc6db013e18944ad407784d2))) (q (ReplayFast.packedGroup 6 0x1636d8005004601141e086d50c561a140248005003e01142f080230db60054013803d00f2027c0098147001d0126011804904a1011636d8015004e008c01e800500be00743cc801b028a0062013c01500ae009a011c005000e022400d86db003e349400686cf0d96011404040058db6001400387d2800b007c36d8005004614640294023802a009c02b866d067e0714011806f00ce0f7c0428064804700540138057038a01f40028023001601da011c015004e015c0e581c5067e1b6c0114005802a009c02b86db0fba017400281c503960cfc03f8023804601ac00b407f867e19b4037806707be0196045817f00fd009e00a803d00c9001636d85190db6017400a8057000a075432c8e7f002e0362002c0150382071c0028059004d01f600a86db03a21472031c6db00c6015403bc92b12721b8449d4075867e026a029c09d0bde1bac029401584a2009403a823d0d3e00ac30581530a1e000c1ea8107036a00543b140758d3e00ac305800700ee08dc00980750b5e30fc03387ef00662fbc036811a80ef001c0f64013805609440f682370c1601f45dd400f810e001c009809300ee019c49c86fb001d01de003801300ee1e644eb4093810e001c0098093120a019c03b80290f3200847a840938702020c00d8018810f007c003898f002e004c6ca80a5028e019c043809300ee00a4059879907020dec66885e50d2e028c4c240a5800e263c009891d072601e44f0409d813a014c37d86ef1445027602989e30dc22782021c21d009500b6016809d0085028e2ca821f0686012a050c05700cb000c11e405780ae0192025c0570095011e02b80468087010c11f409d823e08fa016c02d047d00f601e823e810700cc0a0406f80360a3a033c01b04dd018e2ff802a8087010c033404980de00aa014c0331b8500960d9801b80c6046c00d8071003d002e2f7800b043217bc04e8012803700a400380630236006c0418048803700ac0798029003608fc11a82510c0e09f411b82ab0b5e00943c4811118ae1de44ce8c3f19f209ac136869b029208c2031c063047a1094001406380363942002c00512c100060008062813f0004220409d8002027202dc00100b5002e000800a80830004020406f800201ba04dc001188d025e0008f068107061c04140138002004a04ac001013d024e4e38082812336dc041408f98ce020a046c0010779022e3f8808281130004385408790e6020a042c221010502060418001193901fe6ac808280ef3aac04140739b8a020a038c7fb010501b63f5808280cb0004050405f811e020a026c04d01050176000862480ab0004311404f800209da025c00104c5011e000825c8087010c041403d8122020a01ac08d010500ce0c080828057000408040278066009c47086fb1181009e37086ef117d008e47580591121005e0008274801326ec4de86f3136100060418093047e09a40418017006a03cc30e8231001200f400381ed012a094413285ab000204442f78dc504fa08dc6bd8e088013020c0008093047e005c30c80f30bde0172000c083002e000411d82510012009c30d8231046e00ac08d8255156205a4011823c8057005c12882370bde00241368001047600ac1ba805e805709b400381ed089210e2013c083012608fc1348083002e00241368001047600f411b825104ca001c0f6844f069602540ac82551b8a0d5c13e82b3107210da004c083002e1f7401380950012046c6e288030fda3a7a004c0830012005c1288027046e16bc000823b000e07b40398093047e2fbc13784270fa203cc6a2861d04610026041802707da025413880011d5e092434a835d1b9a0022013c083002e094401e82370b5e1864079861b046208f413880010476024c11f814d1f261f643ea87f70e8a009c29682b905c60bd405f81b2802f020c049823f002e09a2011c37504da0f44350814b07a61e8a00bc083002e025401e8295181e08f41288001012608fc0868023046214540158df50a3e23443018c8901e500ae0418017012a08f401182310a2a024c11f810d007a0a54607804f04a21074079827f0c0600ac77984188057282460e88d08047020c00b8095012608fc01e802303da107402340238106005c04a84cd0a36020c00b8095007a0a5460784cd0056020c14a8c0f0002067c2c28309078615cc38f87210aa6008a015ce370105005e0418e2d003d00060418055010600ac036800109e2005c381400180da08c40368001005609b40258251047a1a9c35783d101e6180c29089db0592282a025c02b00da1abc136804b00ca083c3518d4e8097020c03684f100961c0a032c06d0a4201b4015826d0d4e389a015c08300560004038402b810600040368093047e08c407982510c060174138802a80bb08dc1288025022100ae041802b046e09442d7806d04620004079860300ca0a540278f9d181e05a43ee8ead012608fc71a828d0366202c1f382ed1d3e04e4296869b00ba1d8c62b85bc80bb08f411881ed0a062fd2015c08300ca00f2000c0830fba00041f9801e800300ac04180090106000403687030a3a0a5430c85e901061f7414a8619176601b447887990e0e01741f3833304da01dc160836880ef020c14a861917660b444b9827880bb020c3ee8b710d9a1554028405389fe261a000c08300da1c0c28e8569054a1f74049801f0b8e) (q (ReplayFast.packedGroup 5 0x15c00080030036069400f810d00620014017800d00ce2122002c001034a006c0018031006d000611e80050002001c02d80f3001210bc01e400984a2037c01287dd0056023c004827d046e01a4088802d04d201b40b4803308e608ea004c00704a207b40128073006a046c0b48033080e1124033823b00c2343a002c001000e007c02082308003001400086db0d5d0016000869b0db6002401380070026019c014800b00421ab432e865f000a0e040414009804e006c000838b0db600fc00a81d103961c44703849a800b005400289951376267c38084a318520734459400580121ba44cd8005130100264be898b000b02f40124001802a0004002833b004e00f40de8009008e013410e805e8013009c00a8005037a00f4000833b0012012c021804d00bd00260078009004e005400281c503a200442bc80670052005c372809901050046013800500120f7c00a81c503a206f4003800106761b6c33786d711e2002c31f806701161784201400f8db6009c0038001048200242ce8595001e002c03380790025003e3368027000a00241ef8015038a0744000833b0bca018c0338097010a0142004c6db004e005400d8005038a07440de803d00020cec04682b5058a01bc023804b076e15e42a0805f0672013c6e7400580021b6c004805d012a00145e786830cae01e412880f318ca01ec50d4005812a1b6c02e80110d6200ec2788005002a1b6c03c80a102a2002c03340098056005436d807904a202843058009002e003c5054017802a028400381ed095e00ac128860b00f21b6c02a80710236101c22482a7046d004600a801100f2028400489da80231b6c007c521000e1462002c00f11ee0012007c007004d001601380010db6001c0028799019639b40294005800a002600384f703d90016015826d079e01bc00d800112360c1c17c83390af9000600a86db000a009c003803d0056007c28c8c6f0002032c01d85e109520024027800b8066001c0ad800e8013006c03c80388003005401380070db631bc28c8005037a0714004800b00ba000449e806f00ce003e014800e8013005401381c5037a1b6c01e801b001200441c28377002e006409e85411309004601380070db631bc28c806f002224ba004c015004e071400386db18de1464004806f1201002600a8027038a06f400386db18de146400d803d000a00644d689af00521b74004800f8f321b4436a813d003a0242000c015004e1b6c02e8005001e071c0e88000801f009c0028015007607142014005802a1b6c002800f037a01d2007c015000a009c01e81b9037e06dc0198067001e016447788ec801f225c44986fb1129) (ReplayFast.packedGroup 0 0x81a50006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21569 : (runProg 6 (evenMask 217) (s21569,get4 s21569 0) p21569).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h22 h36 h38 h44 h46 h85 h98 h102 h108
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u104 := (R u102 (R u101 (R u98 Z1932 98) 101) 102)
  have u110 := (R u102 (R u101 (R u98 Z1936 98) 101) 102)
  have u118 := (R u102 (R u101 (R u98 Z1937 98) 101) 102)
  have u70 := (R u102 (R u101 (R u98 Z1938 98) 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s21569 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z921,Z5832,Z921,Z921⟩,Z1656,Z2869⟩,⟨⟨Z326,(R Z4822 u8 8),Z326,Z326⟩,⟨Z1151,(R (R Z6720 u6 6) u70 70),Z1151,Z1151⟩,(R Z2221 u108 108),(R Z3099 u108 108)⟩,⟨⟨Z560,(R Z5095 u22 22),Z560,Z560⟩,⟨Z1358,(R (R Z6941 u6 6) u70 70),Z1358,Z1358⟩,Z2444,Z3283⟩,⟨⟨Z752,(R Z5440 u22 22),Z752,Z752⟩,⟨Z1535,(R Z7180 u104 104),Z1535,Z1535⟩,(R u36 Z2663 36),Z3525⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z973 91),Z5870,(R u91 Z973 91),(R u91 Z973 91)⟩,(R u36 Z1825 36),(R (R Z2908 u104 104) u118 118)⟩,⟨⟨(R (R Z405 u70 70) u104 104),(R Z4954 u22 22),(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨Z1199,Z6801,Z1199,Z1199⟩,(R u44 (R u36 Z2238 36) 44),Z3173⟩,⟨⟨(R Z613 u108 108),Z5146,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1393 91),(R (R (R Z6966 u6 6) u70 70) u85 85),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R (R (R Z2487 u104 104) u108 108) u110 110),Z3315⟩,⟨⟨Z774,(R Z5481 u22 22),Z774,Z774⟩,⟨Z1553,(R (R Z7570 u85 85) u104 104),Z1553,Z1553⟩,Z2695,Z3596⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4621,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1019,(R (R Z6060 u6 6) u70 70),Z1019,Z1019⟩,(R u37 Z1959 37),(R u121 Z2942 121)⟩,⟨⟨Z481,Z5011,Z481,Z481⟩,⟨Z1241,(R (R Z6890 u6 6) u70 70),Z1241,Z1241⟩,(R u46 Z2348 46),Z3239⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5192,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1428 91),(R (R (R Z6989 u6 6) u70 70) u118 118),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u98 Z2583 98),Z3412⟩,⟨⟨Z814,Z5570,Z814,Z814⟩,⟨(R u91 Z1597 91),(R Z7772 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R (R Z2777 u22 22) u38 38),Z3689⟩⟩,⟨⟨⟨Z181,(R Z4761 u8 8),Z181,Z181⟩,⟨Z1038,(R (R Z6093 u6 6) u70 70),Z1038,Z1038⟩,(R (R Z2112 u97 97) u109 109),(R u121 Z2980 121)⟩,⟨⟨Z506,Z5056,Z506,Z506⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6916 u6 6) u70 70),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2414,Z3267⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z5366,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1501,(R (R Z7029 u6 6) u70 70),Z1501,Z1501⟩,Z2642,Z3469⟩,⟨⟨(R u1 Z849 1),Z5748,(R u1 Z849 1),(R u1 Z849 1)⟩,Z1640,Z2841,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3832,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z926,Z5847,Z926,Z926⟩,(R u102 (R u98 Z1755 98) 102),Z2873⟩,⟨⟨(R (R Z348 u69 69) u103 103),(R Z4887 u8 8),(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨Z1173,(R (R Z6727 u6 6) u70 70),Z1173,Z1173⟩,(R u44 Z2226 44),(R Z3103 u108 108)⟩,⟨⟨(R u44 Z578 44),(R Z5100 u22 22),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1379 91),(R (R Z6947 u6 6) u70 70),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u46 (R u44 Z2448 44) 46),Z3295⟩,⟨⟨Z757,(R Z5452 u22 22),Z757,Z757⟩,⟨Z1540,(R (R Z7324 u85 85) u104 104),Z1540,Z1540⟩,(R u36 Z2667 36),Z3546⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z982 91),(R (R Z5956 u6 6) u70 70),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u44 (R u36 Z1835 36) 44),(R u121 Z2930 121)⟩,⟨⟨(R u1 Z417 1),(R Z4959 u22 22),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1210,(R Z6821 u104 104),Z1210,Z1210⟩,(R u44 Z2242 44),Z3188⟩,⟨⟨(R Z617 u108 108),Z5171,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1397 27),(R (R (R Z6970 u6 6) u70 70) u85 85),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u121 Z2529 121),Z3327⟩,⟨⟨Z780,(R Z5488 u22 22),Z780,Z780⟩,⟨(R u27 Z1564 27),Z7658,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R Z2699 u100 100),Z3614⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4733 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1026,(R (R Z6068 u6 6) u70 70),Z1026,Z1026⟩,(R u37 Z1969 37),Z2946⟩,⟨⟨Z486,Z5026,Z486,Z486⟩,⟨Z1247,(R (R Z6897 u6 6) u70 70),Z1247,Z1247⟩,(R u46 (R Z2354 u38 38) 46),Z3247⟩,⟨⟨Z672,(R Z5221 u22 22),Z672,Z672⟩,⟨Z1447,(R (R Z7004 u6 6) u70 70),Z1447,Z1447⟩,Z2595,Z3420⟩,⟨⟨Z819,Z5628,Z819,Z819⟩,⟨Z1614,(R (R Z7812 u104 104) u118 118),Z1614,Z1614⟩,Z2808,Z3694⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4777 u8 8),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1065 u22 22),Z6134,(R Z1065 u22 22),(R Z1065 u22 22)⟩,(R u46 (R u44 Z2130 44) 46),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z510,Z5072,Z510,Z510⟩,⟨Z1329,(R (R Z6920 u6 6) u70 70),Z1329,Z1329⟩,(R (R Z2430 u103 103) u109 109),Z3271⟩,⟨⟨Z724,Z5401,Z724,Z724⟩,⟨Z1507,(R (R (R Z7034 u6 6) u70 70) u118 118),Z1507,Z1507⟩,Z2647,Z3475⟩,⟨⟨Z883,Z5752,Z883,Z883⟩,Z1644,(R (R Z2856 u103 103) u117 117),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z933,Z5851,Z933,Z933⟩,Z1765,Z2878⟩,⟨⟨Z384,(R Z4906 u22 22),Z384,Z384⟩,⟨Z1182,(R Z6756 u104 104),Z1182,Z1182⟩,(R u44 Z2230 44),(R u57 Z3118 57)⟩,⟨⟨Z586,Z5116,Z586,Z586⟩,⟨(R u91 Z1383 91),(R (R Z6955 u6 6) u70 70),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u44 Z2452 44),Z3303⟩,⟨⟨Z761,(R Z5461 u22 22),Z761,Z761⟩,⟨Z1545,Z7429,Z1545,Z1545⟩,Z2678,Z3563⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4035 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1002,(R (R Z6036 u6 6) u70 70),Z1002,Z1002⟩,(R u36 (R Z1841 u34 34) 36),(R u121 Z2934 121)⟩,⟨⟨(R u65 Z443 65),(R Z4964 u22 22),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1230,Z6852,Z1230,Z1230⟩,(R u46 (R u37 Z2281 37) 46),(R (R Z3209 u110 110) u118 118)⟩,⟨⟨Z640,Z5177,Z640,Z640⟩,⟨(R u27 Z1401 27),(R (R Z6977 u6 6) u70 70),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2552,Z3351⟩,⟨⟨(R Z799 u8 8),(R Z5493 u22 22),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1580 91),(R Z7682 u118 118),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u37 Z2716 37),Z3620⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4747 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1030,(R (R (R Z6072 u6 6) u70 70) u104 104),Z1030,Z1030⟩,(R u37 Z1973 37),(R u57 Z2956 57)⟩,⟨⟨Z495,Z5038,Z495,Z495⟩,⟨Z1251,(R (R Z6901 u6 6) u70 70),Z1251,Z1251⟩,Z2389,Z3258⟩,⟨⟨(R u46 Z681 46),Z5308,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1476,(R (R Z7008 u6 6) u70 70),Z1476,Z1476⟩,Z2623,Z3443⟩,⟨⟨Z823,Z5656,Z823,Z823⟩,⟨Z1622,(R (R Z7816 u104 104) u118 118),Z1622,Z1622⟩,Z2824,Z3742⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4795 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1132,Z6458,Z1132,Z1132⟩,Z2170,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z541 91),Z5083,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1346,(R (R Z6928 u6 6) u70 70),Z1346,Z1346⟩,Z2435,Z3275⟩,⟨⟨Z729,Z5408,Z729,Z729⟩,⟨Z1519,Z7119,Z1519,Z1519⟩,(R u36 Z2653 36),Z3496⟩,⟨⟨(R Z909 u22 22),Z5798,(R Z909 u22 22),(R Z909 u22 22)⟩,Z1648,Z2860,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z945 27),Z5857,(R u27 Z945 27),(R u27 Z945 27)⟩,(R (R (R Z1813 u97 97) u100 100) u103 103),Z2892⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4930,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1194,Z6774,Z1194,Z1194⟩,(R u44 (R u36 Z2234 36) 44),(R (R Z3155 u109 109) u117 117)⟩,⟨⟨Z602,Z5136,Z602,Z602⟩,⟨(R u91 Z1388 91),(R (R (R Z6959 u6 6) u70 70) u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R (R Z2482 u104 104) u108 108) u110 110),Z3311⟩,⟨⟨Z770,(R Z5474 u22 22),Z770,Z770⟩,⟨Z1549,(R (R Z7465 u104 104) u118 118),Z1549,Z1549⟩,Z2686,Z3572⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4323 u22 22),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1013,(R (R (R Z6050 u6 6) u70 70) u85 85),Z1013,Z1013⟩,(R u37 Z1882 37),(R u121 Z2938 121)⟩,⟨⟨Z471,Z4987,Z471,Z471⟩,⟨Z1234,(R Z6881 u118 118),Z1234,Z1234⟩,(R u46 Z2332 46),Z3232⟩,⟨⟨Z647,Z5188,Z647,Z647⟩,⟨(R u91 Z1424 91),(R (R Z6981 u6 6) u70 70),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2571,Z3384⟩,⟨⟨Z808,(R Z5506 u22 22),Z808,Z808⟩,⟨(R u91 Z1590 91),(R Z7702 u118 118),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2758,Z3663⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4753 u8 8) u22 22),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1034,(R (R Z6087 u6 6) u70 70),Z1034,Z1034⟩,(R (R Z2035 u8 8) u38 38),(R u121 Z2976 121)⟩,⟨⟨Z499,Z5043,Z499,Z499⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6908 u6 6) u70 70),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2403,Z3263⟩,⟨⟨Z698,(R Z5321 u22 22),Z698,Z698⟩,⟨(R Z1495 u85 85),(R (R (R Z7014 u6 6) u70 70) u104 104),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2632,Z3449⟩,⟨⟨Z829,Z5735,Z829,Z829⟩,Z1629,Z2830,Z3747⟩⟩,⟨⟨⟨(R Z321 u8 8),(R (R Z4808 u8 8) u22 22),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R Z6716 u6 6) u70 70),(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,Z2214,Z3074⟩,⟨⟨(R u91 Z554 91),(R Z5089 u22 22),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1354,(R (R Z6934 u6 6) u70 70),Z1354,Z1354⟩,(R u46 Z2439 46),Z3279⟩,⟨⟨Z748,(R Z5424 u22 22),Z748,Z748⟩,⟨Z1529,(R Z7142 u118 118),Z1529,Z1529⟩,(R u36 Z2657 36),Z3519⟩,⟨⟨Z914,Z5817,Z914,Z914⟩,Z1652,Z2865,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,Z5833,Z922,Z922⟩,Z1657,Z2870⟩,⟨⟨Z331,(R Z4846 u8 8),Z331,Z331⟩,⟨Z1152,(R (R Z6722 u6 6) u70 70),Z1152,Z1152⟩,Z2222,Z3100⟩,⟨⟨Z565,(R Z5096 u22 22),Z565,Z565⟩,⟨(R u27 Z1364 27),(R (R Z6942 u6 6) u70 70),(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2445,Z3284⟩,⟨⟨Z753,(R Z5441 u22 22),Z753,Z753⟩,⟨Z1536,(R (R Z7219 u85 85) u104 104),Z1536,Z1536⟩,(R u36 Z2664 36),Z3536⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3880,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u91 Z977 91),Z5871,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u44 (R u36 Z1826 36) 44),(R (R Z2909 u104 104) u118 118)⟩,⟨⟨Z406,(R Z4955 u22 22),Z406,Z406⟩,⟨(R Z1200 u85 85),(R (R Z6810 u85 85) u104 104),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u44 Z2239 44),(R u46 Z3174 46)⟩,⟨⟨(R Z614 u108 108),Z5161,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1394,(R (R (R Z6967 u6 6) u70 70) u85 85),Z1394,Z1394⟩,(R u57 Z2490 57),Z3316⟩,⟨⟨Z775,(R Z5484 u22 22),Z775,Z775⟩,⟨(R u27 Z1558 27),(R (R Z7597 u85 85) u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2696 u100 100),Z3598⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4657,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1021,(R (R Z6065 u6 6) u70 70),Z1021,Z1021⟩,(R u37 Z1960 37),(R u121 Z2943 121)⟩,⟨⟨Z482,Z5021,Z482,Z482⟩,⟨Z1243,(R (R Z6892 u6 6) u70 70),Z1243,Z1243⟩,(R u46 (R Z2350 u38 38) 46),Z3240⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z5211 u22 22),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1429 91),(R (R Z6990 u6 6) u70 70),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u98 Z2587 98),Z3413⟩,⟨⟨Z816,Z5581,Z816,Z816⟩,⟨(R u91 Z1598 91),(R Z7788 u118 118),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R Z2778 u22 22) u38 38),Z3690⟩⟩,⟨⟨⟨Z184,(R Z4765 u8 8),Z184,Z184⟩,⟨Z1040,(R (R Z6094 u6 6) u70 70),Z1040,Z1040⟩,Z2117,(R u121 Z2981 121)⟩,⟨⟨Z507,(R Z5058 u22 22),Z507,Z507⟩,⟨Z1307,(R (R Z6917 u6 6) u70 70),Z1307,Z1307⟩,Z2415,Z3268⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z5371,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1503,(R (R (R Z7031 u6 6) u70 70) u118 118),Z1503,Z1503⟩,Z2644,Z3470⟩,⟨⟨(R u65 Z859 65),Z5749,(R u65 Z859 65),(R u65 Z859 65)⟩,Z1641,Z2850,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3833,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z930,Z5848,Z930,Z930⟩,(R u102 (R u98 Z1756 98) 102),Z2874⟩,⟨⟨(R (R Z349 u69 69) u103 103),(R Z4898 u8 8),(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨Z1174,(R (R (R Z6728 u6 6) u70 70) u118 118),Z1174,Z1174⟩,(R u44 Z2227 44),Z3105⟩,⟨⟨(R u44 Z580 44),(R Z5101 u22 22),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u91 Z1380 91),(R (R Z6948 u6 6) u70 70),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u46 Z2449 46),Z3297⟩,⟨⟨Z758,(R Z5455 u22 22),Z758,Z758⟩,⟨Z1541,Z7344,Z1541,Z1541⟩,Z2674,Z3548⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z985,Z5958,Z985,Z985⟩,(R u44 (R u36 Z1836 36) 44),(R u121 Z2931 121)⟩,⟨⟨(R u65 Z434 65),(R Z4960 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z6831 u104 104),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,(R u44 (R u36 Z2243 36) 44),Z3197⟩,⟨⟨Z618,Z5174,Z618,Z618⟩,⟨(R u27 Z1398 27),(R (R Z6971 u6 6) u70 70),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R (R Z2537 u97 97) u117 117),Z3337⟩,⟨⟨Z783,(R Z5490 u22 22),Z783,Z783⟩,⟨(R u27 Z1566 27),(R Z7663 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u37 Z2703 37),Z3616⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4736 u8 8) u22 22),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1027,(R (R (R Z6069 u6 6) u70 70) u104 104),Z1027,Z1027⟩,(R u37 Z1970 37),(R u57 Z2950 57)⟩,⟨⟨Z488,Z5029,Z488,Z488⟩,⟨Z1248,(R (R (R Z6898 u6 6) u70 70) u118 118),Z1248,Z1248⟩,(R u46 (R Z2355 u38 38) 46),Z3251⟩,⟨⟨Z674,Z5288,Z674,Z674⟩,⟨Z1455,(R (R Z7005 u6 6) u70 70),Z1455,Z1455⟩,Z2613,Z3433⟩,⟨⟨Z820,Z5636,Z820,Z820⟩,⟨Z1618,(R Z7813 u104 104),Z1618,Z1618⟩,Z2810,Z3696⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4781 u8 8),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1066 u22 22),Z6136,(R Z1066 u22 22),(R Z1066 u22 22)⟩,(R u98 Z2152 98),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z511,(R Z5073 u22 22),Z511,Z511⟩,⟨Z1330,(R (R Z6921 u6 6) u70 70),Z1330,Z1330⟩,(R (R Z2432 u103 103) u109 109),Z3272⟩,⟨⟨Z725,Z5402,Z725,Z725⟩,⟨Z1512,(R (R (R Z7035 u6 6) u70 70) u118 118),Z1512,Z1512⟩,(R u36 Z2650 36),Z3489⟩,⟨⟨Z898,Z5789,Z898,Z898⟩,Z1645,(R Z2857 u103 103),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z934,Z5852,Z934,Z934⟩,Z1791,Z2879⟩,⟨⟨Z385,Z4910,Z385,Z385⟩,⟨Z1183,(R Z6761 u118 118),Z1183,Z1183⟩,(R u44 (R u36 Z2231 36) 44),(R u121 Z3132 121)⟩,⟨⟨Z592,Z5125,Z592,Z592⟩,⟨(R u91 Z1384 91),(R (R (R Z6956 u6 6) u70 70) u118 118),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u44 Z2453 44),Z3304⟩,⟨⟨Z764,(R Z5462 u22 22),Z764,Z764⟩,⟨Z1546,Z7435,Z1546,Z1546⟩,Z2680,Z3564⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4093,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1005,(R (R Z6038 u6 6) u70 70),Z1005,Z1005⟩,(R u37 Z1879 37),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z450 65),(R Z4965 u22 22),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1231,(R Z6859 u104 104),Z1231,Z1231⟩,(R u46 (R u37 Z2284 37) 46),(R (R Z3210 u110 110) u118 118)⟩,⟨⟨Z642,Z5183,Z642,Z642⟩,⟨(R u91 Z1421 91),(R (R Z6978 u6 6) u70 70),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2554,Z3352⟩,⟨⟨(R Z801 u8 8),(R Z5503 u22 22),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1584 91),Z7683,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u37 Z2720 37),Z3644⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4749 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1031,(R (R Z6081 u6 6) u70 70),Z1031,Z1031⟩,(R u37 Z1974 37),(R u121 Z2973 121)⟩,⟨⟨Z496,Z5039,Z496,Z496⟩,⟨Z1252,(R (R Z6902 u6 6) u70 70),Z1252,Z1252⟩,Z2392,Z3259⟩,⟨⟨(R u46 Z684 46),(R Z5314 u22 22),(R u46 Z684 46),(R u46 Z684 46)⟩,⟨Z1483,(R (R (R Z7011 u6 6) u70 70) u104 104),Z1483,Z1483⟩,Z2626,Z3445⟩,⟨⟨Z824,Z5691,Z824,Z824⟩,⟨Z1624,(R Z7817 u104 104),Z1624,Z1624⟩,Z2827,Z3743⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4799 u8 8) u22 22),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1143 u85 85) u118 118),(R (R Z6713 u6 6) u70 70),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,(R u44 Z2175 44),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z544 91),Z5084,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1347,(R (R Z6930 u6 6) u70 70),Z1347,Z1347⟩,(R u46 (R u44 Z2436 44) 46),Z3276⟩,⟨⟨Z732,Z5409,Z732,Z732⟩,⟨(R Z1524 u22 22),(R Z7120 u104 104),(R Z1524 u22 22),(R Z1524 u22 22)⟩,Z2654,Z3508⟩,⟨⟨Z910,Z5799,Z910,Z910⟩,Z1649,Z2861,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z954 27),Z5858,(R u27 Z954 27),(R u27 Z954 27)⟩,(R (R (R Z1814 u97 97) u100 100) u103 103),Z2894⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z4933,(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨(R Z1196 u85 85),(R Z6776 u118 118),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u44 Z2235 44),Z3158⟩,⟨⟨Z603,Z5141,Z603,Z603⟩,⟨(R u91 Z1389 91),(R (R (R Z6960 u6 6) u70 70) u85 85),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R (R (R Z2483 u104 104) u108 108) u110 110),Z3312⟩,⟨⟨Z771,(R Z5478 u22 22),Z771,Z771⟩,⟨Z1550,(R Z7467 u104 104),Z1550,Z1550⟩,Z2688,Z3575⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4343 u22 22),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1014,(R (R (R Z6052 u6 6) u70 70) u85 85),Z1014,Z1014⟩,(R u37 Z1883 37),(R u121 Z2939 121)⟩,⟨⟨Z475,Z5005,Z475,Z475⟩,⟨Z1235,(R (R Z6885 u6 6) u70 70),Z1235,Z1235⟩,(R u46 Z2341 46),Z3233⟩,⟨⟨Z650,Z5189,Z650,Z650⟩,⟨(R u91 Z1425 91),(R (R Z6983 u6 6) u70 70),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u98 Z2577 98),Z3386⟩,⟨⟨Z810,(R Z5507 u22 22),Z810,Z810⟩,⟨(R u91 Z1591 91),Z7703,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2764,Z3666⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4755 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1035,(R (R Z6088 u6 6) u70 70),Z1035,Z1035⟩,(R u121 Z2093 121),(R u121 Z2977 121)⟩,⟨⟨Z500,Z5051,Z500,Z500⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z6909 u6 6) u70 70) u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2404,Z3264⟩,⟨⟨Z700,(R Z5323 u22 22),Z700,Z700⟩,⟨Z1496,(R (R (R Z7015 u6 6) u70 70) u104 104),Z1496,Z1496⟩,Z2636,Z3463⟩,⟨⟨Z830,Z5736,Z830,Z830⟩,Z1631,Z2831,Z3749⟩⟩,⟨⟨⟨(R Z322 u8 8),(R (R Z4809 u8 8) u22 22),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R (R Z1147 u70 70) u118 118),(R (R Z6717 u6 6) u70 70),(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,(R Z2217 u108 108),Z3089⟩,⟨⟨(R u91 Z555 91),(R Z5090 u22 22),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1355,(R (R Z6935 u6 6) u70 70),Z1355,Z1355⟩,(R u44 Z2440 44),Z3280⟩,⟨⟨Z749,(R Z5431 u22 22),Z749,Z749⟩,⟨Z1531,Z7143,Z1531,Z1531⟩,Z2658,Z3521⟩,⟨⟨Z916,Z5819,Z916,Z916⟩,Z1653,Z2866,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z924,Z5840,Z924,Z924⟩,Z1658,Z2871⟩,⟨⟨Z334,(R Z4857 u8 8),Z334,Z334⟩,⟨Z1158,(R (R (R Z6723 u6 6) u70 70) u104 104),Z1158,Z1158⟩,(R u44 Z2224 44),(R Z3101 u108 108)⟩,⟨⟨(R u44 Z574 44),(R Z5098 u22 22),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1377 27),(R (R (R Z6943 u6 6) u70 70) u118 118),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u46 (R u44 Z2446 44) 46),Z3293⟩,⟨⟨Z754,(R Z5443 u22 22),Z754,Z754⟩,⟨Z1537,Z7239,Z1537,Z1537⟩,Z2665,Z3539⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z979 91),Z5872,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u44 (R u36 Z1827 36) 44),(R (R Z2911 u104 104) u118 118)⟩,⟨⟨(R u1 Z408 1),(R Z4957 u22 22),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1201,(R Z6813 u85 85),Z1201,Z1201⟩,(R u44 (R u36 Z2240 36) 44),(R u46 Z3175 46)⟩,⟨⟨(R Z615 u108 108),Z5165,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1395 27),(R (R (R (R Z6968 u6 6) u70 70) u85 85) u118 118),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u121 Z2516 121),Z3325⟩,⟨⟨Z777,(R Z5485 u22 22),Z777,Z777⟩,⟨(R u27 Z1559 27),(R Z7601 u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2697 u100 100),Z3602⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4659,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1022,(R (R Z6066 u6 6) u70 70),Z1022,Z1022⟩,(R u37 Z1961 37),(R u121 Z2944 121)⟩,⟨⟨Z483,Z5022,Z483,Z483⟩,⟨Z1244,(R (R (R Z6893 u6 6) u70 70) u104 104),Z1244,Z1244⟩,(R u46 (R Z2351 u38 38) 46),Z3245⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z5214 u22 22),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1430 91),(R (R Z6991 u6 6) u70 70),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2589 u118 118),Z3415⟩,⟨⟨Z817,Z5591,Z817,Z817⟩,⟨Z1603,(R Z7794 u118 118),Z1603,Z1603⟩,(R (R Z2779 u22 22) u38 38),Z3691⟩⟩,⟨⟨⟨Z188,(R Z4766 u8 8),Z188,Z188⟩,⟨Z1041,(R (R Z6095 u6 6) u70 70),Z1041,Z1041⟩,(R u46 (R u44 Z2118 44) 46),(R u121 Z2982 121)⟩,⟨⟨Z508,Z5065,Z508,Z508⟩,⟨Z1324,(R (R Z6918 u6 6) u70 70),Z1324,Z1324⟩,Z2427,Z3269⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z5372,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1504,(R (R Z7032 u6 6) u70 70),Z1504,Z1504⟩,Z2645,Z3472⟩,⟨⟨(R u65 Z866 65),Z5750,(R u65 Z866 65),(R u65 Z866 65)⟩,Z1642,(R (R Z2853 u103 103) u117 117),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3837,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z931,Z5849,Z931,Z931⟩,(R u102 (R u98 Z1757 98) 102),Z2875⟩,⟨⟨(R (R Z350 u69 69) u103 103),(R Z4899 u8 8),(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1180,(R (R Z6729 u6 6) u70 70),Z1180,Z1180⟩,(R u44 (R u36 Z2228 36) 44),(R u57 Z3106 57)⟩,⟨⟨(R u44 Z583 44),Z5113,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1381 91),(R (R Z6950 u6 6) u70 70),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u46 Z2450 46),Z3301⟩,⟨⟨Z759,(R Z5457 u22 22),Z759,Z759⟩,⟨Z1543,(R Z7372 u104 104),Z1543,Z1543⟩,Z2675,Z3550⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z989,Z5982,Z989,Z989⟩,(R u36 Z1837 36),(R u121 Z2932 121)⟩,⟨⟨(R u65 Z437 65),(R Z4962 u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1225 u8 8) u22 22),Z6837,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,(R u44 Z2246 44),(R (R Z3205 u110 110) u118 118)⟩,⟨⟨Z621,Z5175,Z621,Z621⟩,⟨(R u27 Z1399 27),(R (R Z6973 u6 6) u70 70),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2541,Z3339⟩,⟨⟨Z796,(R Z5491 u22 22),Z796,Z796⟩,⟨(R u27 Z1571 27),(R (R Z7664 u104 104) u118 118),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u37 Z2708 37),Z3618⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4739 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1028,(R (R (R Z6070 u6 6) u70 70) u104 104),Z1028,Z1028⟩,(R u37 Z1971 37),(R u57 Z2951 57)⟩,⟨⟨Z489,Z5032,Z489,Z489⟩,⟨Z1249,(R (R Z6899 u6 6) u70 70),Z1249,Z1249⟩,Z2382,Z3252⟩,⟨⟨(R u46 Z675 46),Z5295,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨Z1469,(R (R (R Z7006 u6 6) u70 70) u118 118),Z1469,Z1469⟩,Z2618,Z3437⟩,⟨⟨Z821,Z5647,Z821,Z821⟩,⟨Z1620,(R Z7814 u104 104),Z1620,Z1620⟩,Z2815,Z3726⟩⟩,⟨⟨⟨(R Z192 u100 100),(R (R Z4784 u8 8) u22 22),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1067 u22 22),(R Z6317 u104 104),(R Z1067 u22 22),(R Z1067 u22 22)⟩,(R u98 Z2163 98),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z512,Z5077,Z512,Z512⟩,⟨Z1344,(R (R Z6923 u6 6) u70 70),Z1344,Z1344⟩,(R Z2433 u103 103),Z3273⟩,⟨⟨Z726,Z5404,Z726,Z726⟩,⟨Z1513,(R (R Z7036 u6 6) u70 70),Z1513,Z1513⟩,Z2651,Z3491⟩,⟨⟨(R Z905 u22 22),Z5792,(R Z905 u22 22),(R Z905 u22 22)⟩,Z1646,(R (R Z2858 u103 103) u117 117),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,Z5853,Z935,Z935⟩,Z1811,Z2884⟩,⟨⟨Z387,Z4914,Z387,Z387⟩,⟨Z1184,Z6762,Z1184,Z1184⟩,(R u44 (R u36 Z2232 36) 44),(R u121 Z3138 121)⟩,⟨⟨Z593,Z5127,Z593,Z593⟩,⟨(R u91 Z1385 91),(R (R Z6957 u6 6) u70 70),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u44 Z2454 44),Z3306⟩,⟨⟨Z765,(R Z5463 u22 22),Z765,Z765⟩,⟨Z1547,Z7456,Z1547,Z1547⟩,Z2682,Z3566⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4095,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1008,(R (R Z6042 u6 6) u70 70),Z1008,Z1008⟩,(R u37 Z1880 37),(R u121 Z2936 121)⟩,⟨⟨Z455,Z4972,Z455,Z455⟩,⟨Z1232,(R Z6875 u118 118),Z1232,Z1232⟩,(R u46 (R u37 Z2285 37) 46),Z3211⟩,⟨⟨Z643,Z5184,Z643,Z643⟩,⟨(R u91 Z1422 91),(R (R (R Z6979 u6 6) u70 70) u118 118),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R Z2565 u34 34),Z3353⟩,⟨⟨(R Z803 u8 8),(R Z5504 u22 22),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1585 91),(R Z7685 u118 118),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2754,Z3658⟩⟩,⟨⟨⟨Z139,(R Z4750 u8 8),Z139,Z139⟩,⟨Z1032,(R (R Z6085 u6 6) u70 70),Z1032,Z1032⟩,(R u36 Z2016 36),(R u121 Z2974 121)⟩,⟨⟨Z497,Z5040,Z497,Z497⟩,⟨Z1253,(R (R Z6905 u6 6) u70 70),Z1253,Z1253⟩,Z2398,Z3260⟩,⟨⟨(R u46 Z687 46),(R Z5318 u22 22),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1489,(R (R (R Z7012 u6 6) u70 70) u104 104),Z1489,Z1489⟩,Z2627,Z3446⟩,⟨⟨Z826,Z5728,Z826,Z826⟩,⟨Z1626,(R Z7849 u118 118),Z1626,Z1626⟩,Z2828,Z3745⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R (R Z4802 u8 8) u22 22),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R Z6714 u6 6) u70 70),(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,(R u44 Z2177 44),Z3052⟩,⟨⟨(R u91 Z546 91),Z5085,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1350,(R (R Z6931 u6 6) u70 70),Z1350,Z1350⟩,(R u46 Z2437 46),Z3277⟩,⟨⟨Z733,Z5412,Z733,Z733⟩,⟨(R Z1526 u22 22),Z7140,(R Z1526 u22 22),(R Z1526 u22 22)⟩,(R u36 Z2655 36),Z3510⟩,⟨⟨Z911,Z5811,Z911,Z911⟩,Z1650,Z2862,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z967 91),Z5863,(R u91 Z967 91),(R u91 Z967 91)⟩,(R (R Z1817 u97 97) u103 103),Z2903⟩,⟨⟨(R (R Z403 u70 70) u104 104),(R Z4937 u22 22),(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨(R Z1197 u85 85),Z6777,(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u44 Z2236 44),(R u46 Z3166 46)⟩,⟨⟨Z605,Z5144,Z605,Z605⟩,⟨(R u91 Z1390 91),(R (R (R Z6962 u6 6) u70 70) u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R Z2485 u104 104) u110 110),Z3313⟩,⟨⟨Z772,(R Z5479 u22 22),Z772,Z772⟩,⟨Z1551,Z7482,Z1551,Z1551⟩,Z2691,Z3589⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4407,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1016,(R (R Z6056 u6 6) u70 70),Z1016,Z1016⟩,(R u37 Z1885 37),(R u121 Z2940 121)⟩,⟨⟨Z478,Z5008,Z478,Z478⟩,⟨Z1237,(R (R Z6886 u6 6) u70 70),Z1237,Z1237⟩,(R u46 Z2342 46),Z3234⟩,⟨⟨(R Z665 u69 69),Z5190,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1426 91),(R (R (R Z6984 u6 6) u70 70) u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u98 Z2581 98),Z3388⟩,⟨⟨Z811,(R Z5508 u22 22),Z811,Z811⟩,⟨(R u91 Z1592 91),Z7704,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2774 u38 38),Z3668⟩⟩,⟨⟨⟨Z172,(R Z4757 u8 8),Z172,Z172⟩,⟨Z1036,(R (R (R Z6090 u6 6) u70 70) u118 118),Z1036,Z1036⟩,(R u121 Z2100 121),(R u121 Z2978 121)⟩,⟨⟨Z501,Z5052,Z501,Z501⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6913 u6 6) u70 70),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2406,Z3265⟩,⟨⟨Z703,(R Z5324 u22 22),Z703,Z703⟩,⟨(R Z1499 u85 85),(R (R Z7027 u6 6) u70 70),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2639,Z3465⟩,⟨⟨(R u1 Z836 1),Z5737,(R u1 Z836 1),(R u1 Z836 1)⟩,Z1634,Z2837,Z3750⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z4811 u8 8) u22 22),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1148,(R (R (R Z6718 u6 6) u70 70) u85 85),Z1148,Z1148⟩,(R Z2219 u108 108),Z3093⟩,⟨⟨(R u91 Z557 91),(R Z5091 u22 22),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1356,(R (R Z6937 u6 6) u70 70),Z1356,Z1356⟩,(R u44 Z2442 44),Z3281⟩,⟨⟨Z750,(R Z5432 u22 22),Z750,Z750⟩,⟨Z1532,Z7144,Z1532,Z1532⟩,(R u36 Z2659 36),Z3522⟩,⟨⟨Z918,Z5820,Z918,Z918⟩,Z1654,Z2867,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3826,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z925,Z5845,Z925,Z925⟩,(R u37 (R u1 Z1672 1) 37),Z2872⟩,⟨⟨(R Z347 u69 69),(R Z4885 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1164,(R (R Z6726 u6 6) u70 70),Z1164,Z1164⟩,(R u44 (R u36 Z2225 36) 44),(R Z3102 u108 108)⟩,⟨⟨Z576,(R Z5099 u22 22),Z576,Z576⟩,⟨(R u91 Z1378 91),(R (R Z6944 u6 6) u70 70),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u46 (R u44 Z2447 44) 46),Z3294⟩,⟨⟨Z755,(R Z5447 u22 22),Z755,Z755⟩,⟨Z1539,(R Z7268 u104 104),Z1539,Z1539⟩,(R u36 Z2666 36),Z3545⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z980 91),(R (R Z5954 u6 6) u70 70),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u36 Z1828 36),(R u57 Z2929 57)⟩,⟨⟨(R u1 Z411 1),(R Z4958 u22 22),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1206,(R Z6816 u85 85),Z1206,Z1206⟩,(R u44 (R u36 Z2241 36) 44),(R u46 Z3178 46)⟩,⟨⟨(R Z616 u108 108),Z5168,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1396 27),(R (R (R Z6969 u6 6) u70 70) u85 85),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u121 Z2523 121),Z3326⟩,⟨⟨Z778,(R Z5487 u22 22),Z778,Z778⟩,⟨(R u27 Z1560 27),(R Z7603 u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2698 u100 100),Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4711,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1025,(R (R Z6067 u6 6) u70 70),Z1025,Z1025⟩,(R u37 Z1962 37),(R u121 Z2945 121)⟩,⟨⟨Z485,Z5025,Z485,Z485⟩,⟨Z1246,(R (R Z6896 u6 6) u70 70),Z1246,Z1246⟩,(R u46 (R Z2353 u38 38) 46),Z3246⟩,⟨⟨Z671,(R Z5215 u22 22),Z671,Z671⟩,⟨Z1446,(R (R (R Z7001 u6 6) u70 70) u104 104),Z1446,Z1446⟩,Z2594,Z3418⟩,⟨⟨Z818,Z5601,Z818,Z818⟩,⟨Z1606,(R Z7811 u104 104),Z1606,Z1606⟩,Z2806,Z3692⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4767 u8 8),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1063 u22 22),(R (R Z6100 u6 6) u70 70),(R Z1063 u22 22),(R Z1063 u22 22)⟩,(R u46 (R u44 Z2129 44) 46),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z509,Z5066,Z509,Z509⟩,⟨Z1328,(R (R (R Z6919 u6 6) u70 70) u85 85),Z1328,Z1328⟩,(R (R Z2429 u103 103) u109 109),Z3270⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z5399,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨Z1506,(R (R Z7033 u6 6) u70 70),Z1506,Z1506⟩,Z2646,Z3473⟩,⟨⟨(R Z878 u85 85),Z5751,(R Z878 u85 85),(R Z878 u85 85)⟩,Z1643,(R (R Z2855 u103 103) u117 117),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3841,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z932,Z5850,Z932,Z932⟩,(R (R u98 (R Z1762 u97 97) 98) u100 100),Z2877⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R Z4900 u8 8),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1181,(R (R Z6730 u6 6) u70 70),Z1181,Z1181⟩,(R u44 Z2229 44),(R u57 Z3117 57)⟩,⟨⟨(R u44 Z585 44),Z5115,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1382 91),(R (R (R Z6951 u6 6) u70 70) u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u46 Z2451 46),Z3302⟩,⟨⟨Z760,(R Z5460 u22 22),Z760,Z760⟩,⟨Z1544,(R Z7426 u104 104),Z1544,Z1544⟩,Z2677,Z3551⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4033 u8 8),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1001,(R (R Z6030 u6 6) u70 70),Z1001,Z1001⟩,(R u44 (R u36 Z1838 36) 44),(R u121 Z2933 121)⟩,⟨⟨(R u65 Z441 65),(R Z4963 u22 22),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z6848 u104 104),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,(R u46 (R u37 Z2278 37) 46),(R (R Z3208 u110 110) u118 118)⟩,⟨⟨Z639,Z5176,Z639,Z639⟩,⟨(R u27 Z1400 27),(R (R (R Z6974 u6 6) u70 70) u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2548,Z3341⟩,⟨⟨(R Z798 u8 8),(R Z5492 u22 22),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1572 27),Z7680,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u37 Z2710 37),Z3619⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4744 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1029,(R (R (R Z6071 u6 6) u70 70) u104 104),Z1029,Z1029⟩,(R u37 Z1972 37),(R u57 Z2953 57)⟩,⟨⟨Z492,Z5033,Z492,Z492⟩,⟨Z1250,(R (R Z6900 u6 6) u70 70),Z1250,Z1250⟩,Z2388,Z3257⟩,⟨⟨(R u46 Z678 46),Z5307,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨Z1470,(R (R Z7007 u6 6) u70 70),Z1470,Z1470⟩,Z2621,Z3441⟩,⟨⟨Z822,Z5648,Z822,Z822⟩,⟨Z1621,(R (R Z7815 u104 104) u118 118),Z1621,Z1621⟩,Z2821,Z3727⟩⟩,⟨⟨⟨(R Z193 u100 100),(R Z4792 u8 8),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1068,(R Z6319 u104 104),Z1068,Z1068⟩,(R (R Z2166 u108 108) u110 110),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u27 Z518 27),Z5081,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1345,(R (R (R Z6924 u6 6) u70 70) u104 104),Z1345,Z1345⟩,(R (R Z2434 u103 103) u109 109),Z3274⟩,⟨⟨Z728,Z5405,Z728,Z728⟩,⟨Z1516,Z7073,Z1516,Z1516⟩,Z2652,Z3495⟩,⟨⟨(R Z906 u22 22),Z5793,(R Z906 u22 22),(R Z906 u22 22)⟩,Z1647,Z2859,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z941 27),Z5854,(R u27 Z941 27),(R u27 Z941 27)⟩,(R (R (R Z1812 u97 97) u100 100) u103 103),Z2890⟩,⟨⟨Z396,Z4919,Z396,Z396⟩,⟨Z1193,(R Z6766 u85 85),Z1193,Z1193⟩,(R u44 Z2233 44),(R u121 Z3144 121)⟩,⟨⟨Z596,Z5129,Z596,Z596⟩,⟨(R u91 Z1387 91),(R (R Z6958 u6 6) u70 70),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2471,Z3310⟩,⟨⟨Z768,(R Z5473 u22 22),Z768,Z768⟩,⟨Z1548,(R Z7463 u104 104),Z1548,Z1548⟩,Z2684,Z3569⟩⟩,⟨⟨⟨Z88,Z4107,Z88,Z88⟩,⟨Z1011,(R (R Z6046 u6 6) u70 70),Z1011,Z1011⟩,(R u37 Z1881 37),(R u121 Z2937 121)⟩,⟨⟨Z459,Z4984,Z459,Z459⟩,⟨Z1233,Z6876,Z1233,Z1233⟩,(R u37 Z2291 37),Z3219⟩,⟨⟨Z644,Z5187,Z644,Z644⟩,⟨(R u91 Z1423 91),(R (R Z6980 u6 6) u70 70),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u98 Z2570 98),Z3382⟩,⟨⟨Z805,(R Z5505 u22 22),Z805,Z805⟩,⟨(R u91 Z1586 91),Z7700,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2755,Z3661⟩⟩,⟨⟨⟨Z141,(R Z4751 u8 8),Z141,Z141⟩,⟨Z1033,(R (R Z6086 u6 6) u70 70),Z1033,Z1033⟩,(R u36 Z2028 36),(R u121 Z2975 121)⟩,⟨⟨Z498,Z5041,Z498,Z498⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6906 u6 6) u70 70),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2401,Z3262⟩,⟨⟨(R u46 Z690 46),(R Z5320 u22 22),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R Z1494 u85 85),(R (R (R (R Z7013 u6 6) u70 70) u104 104) u118 118),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2630,Z3447⟩,⟨⟨Z827,Z5734,Z827,Z827⟩,Z1628,Z2829,Z3746⟩⟩,⟨⟨⟨Z300,(R (R Z4806 u8 8) u22 22),Z300,Z300⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R Z6715 u6 6) u70 70),(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,Z2207,(R u44 Z3069 44)⟩,⟨⟨(R u91 Z548 91),Z5086,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1351,(R (R (R Z6933 u6 6) u70 70) u85 85),Z1351,Z1351⟩,(R u46 Z2438 46),Z3278⟩,⟨⟨Z739,Z5417,Z739,Z739⟩,⟨Z1528,Z7141,Z1528,Z1528⟩,Z2656,Z3517⟩,⟨⟨Z913,Z5814,Z913,Z913⟩,Z1651,Z2863,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z971 91),Z5869,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u44 (R u36 Z1823 36) 44),(R (R Z2906 u104 104) u118 118)⟩,⟨⟨(R Z404 u104 104),Z4945,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R Z1198 u85 85),(R Z6798 u104 104),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u44 (R u36 Z2237 36) 44),(R u46 Z3172 46)⟩,⟨⟨Z608,Z5145,Z608,Z608⟩,⟨(R u91 Z1392 91),(R (R (R (R Z6963 u6 6) u70 70) u85 85) u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R (R Z2486 u104 104) u108 108),Z3314⟩,⟨⟨Z773,(R Z5480 u22 22),Z773,Z773⟩,⟨Z1552,(R Z7504 u104 104),Z1552,Z1552⟩,(R Z2694 u100 100),Z3591⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4539,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1018,(R (R Z6058 u6 6) u70 70),Z1018,Z1018⟩,(R (R u37 Z1888 37) u38 38),(R u121 Z2941 121)⟩,⟨⟨Z480,Z5010,Z480,Z480⟩,⟨Z1240,(R (R Z6889 u6 6) u70 70),Z1240,Z1240⟩,(R u46 Z2345 46),Z3237⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5191,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1427 91),(R (R Z6988 u6 6) u70 70),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2582,Z3390⟩,⟨⟨Z812,Z5568,Z812,Z812⟩,⟨(R u91 Z1596 91),(R Z7707 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R (R Z2776 u22 22) u38 38),Z3670⟩⟩,⟨⟨⟨Z175,(R Z4759 u8 8),Z175,Z175⟩,⟨Z1037,(R (R (R Z6092 u6 6) u70 70) u118 118),Z1037,Z1037⟩,(R u121 Z2106 121),(R u121 Z2979 121)⟩,⟨⟨Z504,Z5053,Z504,Z504⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6915 u6 6) u70 70),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2407,Z3266⟩,⟨⟨Z709,(R Z5325 u22 22),Z709,Z709⟩,⟨Z1500,(R (R (R Z7028 u6 6) u70 70) u118 118),Z1500,Z1500⟩,Z2641,Z3467⟩,⟨⟨(R u1 Z842 1),Z5747,(R u1 Z842 1),(R u1 Z842 1)⟩,Z1635,Z2839,Z3752⟩⟩,⟨⟨⟨(R Z324 u8 8),(R Z4819 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1149,(R (R Z6719 u6 6) u70 70),Z1149,Z1149⟩,(R Z2220 u108 108),Z3096⟩,⟨⟨(R u91 Z558 91),(R Z5093 u22 22),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1357,(R (R (R Z6938 u6 6) u70 70) u104 104),Z1357,Z1357⟩,Z2443,Z3282⟩,⟨⟨Z751,(R Z5436 u22 22),Z751,Z751⟩,⟨Z1534,Z7165,Z1534,Z1534⟩,(R u36 Z2661 36),Z3524⟩,⟨⟨Z920,Z5824,Z920,Z920⟩,Z1655,Z2868,Z3822⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21569 ok21569)
