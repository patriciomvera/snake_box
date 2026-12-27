import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s44414 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 141304358756543) (lf 9445795903220870905888) (lf 155655)) (node (lf 1335331) (lf 900827139535339566) (lf 1335331) (lf 1335331)) (node (lf 103916399599773) (lf 8412616104405159706654) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010329633) (lf 135802974240838) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 112711552966797) (lf 3326223) (lf 8191246184813662093372) (lf 112711552966797)) (node (lf 128655344124076) (lf 783712106733486108) (lf 128655344124076) (lf 128655344124076)) (node (lf 9445602264933595545776) (lf 9298276000423524368428) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6912811049) (lf 8781343810401557757964) (lf 6912811049) (lf 6912811049))) (node (node (lf 3825475609) (lf 3260747) (lf 3825475609) (lf 3825475609)) (node (lf 3288703017) (lf 1026930675867746376) (lf 3288703017) (lf 3288703017)) (node (lf 13893165199) (lf 891811141905858572) (lf 13893165199) (lf 13893165199)) (node (lf 909421) (lf 7305631307199385174030) (lf 909421) (lf 909421))) (node (node (lf 52229017165851) (lf 125357412974692) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362543129) (lf 8264916049926136627228) (lf 4362543129) (lf 4362543129)) (node (lf 6376087579) (lf 999887084515123232) (lf 6376087579) (lf 6376087579)) (node (lf 2023655) (lf 8707655920994969059354) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1351813) (lf 70927023808577) (lf 8707755005684329529380) (lf 1351813)) (node (lf 10773348927599370633253) (lf 1008913531397734458) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 4362592315) (lf 9297996775047603634216) (lf 4362592315) (lf 4362592315)) (node (lf 1153045214564941984) (lf 122052099571763) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 927828394321764486) (lf 3440927) (lf 8781713131959281877052) (lf 927828394321764486)) (node (lf 12685025453) (lf 864777999537930270) (lf 12685025453) (lf 12685025453)) (node (lf 12027736546106405347334) (lf 9298167918430513791028) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8255299691) (lf 8191093036038052151308) (lf 8255299691) (lf 8255299691))) (node (node (lf 102814874558611) (lf 3342685) (lf 102814874558611) (lf 102814874558611)) (node (lf 797232803100295312) (lf 1135030261064368224) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8043744303020015894674) (lf 1112477078420455438) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1056849) (lf 792711605111881742) (lf 1056849) (lf 1056849))) (node (node (lf 87421577519247) (lf 1135014318682636312) (lf 87421577519247) (lf 87421577519247)) (node (lf 1531963) (lf 7084387479601361141788) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 990882084149420068) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980598971) (lf 8781641055673546145818) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 10268844167) (lf 141304358969569) (lf 9445795905419894161444) (lf 10268844167)) (node (lf 8412526040113556504708) (lf 1035937878545055816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325179) (lf 9298275998224501112872) (lf 17114325179) (lf 17114325179)) (node (lf 958565) (lf 1112518865097424988) (lf 958565) (lf 958565))) (node (node (lf 188435) (lf 3359031) (lf 9445804931310846591046) (lf 188435)) (node (lf 130304812884133) (lf 1144006673993547816) (lf 130304812884133) (lf 130304812884133)) (node (lf 876623) (lf 9298113886230101524552) (lf 876623) (lf 876623)) (node (lf 8389501029) (lf 8781496932788888633356) (lf 8389501029) (lf 8389501029))) (node (node (lf 6241361947) (lf 3375481) (lf 6241361947) (lf 6241361947)) (node (lf 93091568025198314593337380) (lf 8412490000317058220056) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976631447) (lf 1153057303823384590) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023603) (lf 9445624756539425865742) (lf 2023603) (lf 2023603))) (node (node (lf 53330676293663) (lf 1135014318951071772) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738222026797) (lf 9298059818845317169180) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053717661) (lf 990888681219186736) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792886373586534460) (lf 6936768493214165762080) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 900803498022584452) (lf 3252619) (lf 999895880608383024) (lf 900803498022584452)) (node (lf 3288670245) (lf 1035953271707844708) (lf 3288670245) (lf 3288670245)) (node (lf 106115691421873) (lf 8265006130714777223212) (lf 106115691421873) (lf 106115691421873)) (node (lf 127008828350631) (lf 7305550241306580729868) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1243039680132513810) (lf 3408193) (lf 9445804943405474496604) (lf 1243039680132513810)) (node (lf 131404458762415) (lf 1008905282241953844) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832738445) (lf 135799215906830) (lf 14832738445) (lf 14832738445)) (node (lf 1957999) (lf 9445723834631716569100) (lf 1957999) (lf 1957999))) (node (node (lf 121506840682651) (lf 3408255) (lf 121506840682651) (lf 121506840682651)) (node (lf 1515671) (lf 6420223628153316507676) (lf 1515671) (lf 1515671)) (node (lf 14295834777) (lf 1062947928685772826) (lf 14295834777) (lf 14295834777)) (node (lf 16980582645) (lf 6493974574551758274586) (lf 16980582645) (lf 16980582645))) (node (node (lf 123708011454623) (lf 878307491728326696) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570810925) (lf 6346436652957855711262) (lf 68723570810925) (lf 68723570810925)) (node (lf 105785658223678075989245982) (lf 1112497972228702268) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 139104127525053) (lf 8707755003485306273824) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 1106053) (lf 9445881521099734106334) (lf 792723699739787300) (lf 1106053)) (node (lf 1368227) (lf 878304193998700596) (lf 1368227) (lf 1368227)) (node (lf 139101174472885) (lf 9298194927933650157598) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010214945) (lf 999907975236206643) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 918828892453732493) (lf 3277077) (lf 990895278289190972) (lf 918828892453732493)) (node (lf 33538393350181) (lf 900805697045331996) (lf 33538393350181) (lf 33538393350181)) (node (lf 9445602263833815416992) (lf 7084387492795500675124) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8121000009) (lf 6936696424625011425292) (lf 8121000009) (lf 8121000009))) (node (node (lf 12416458905) (lf 3244369) (lf 12416458905) (lf 12416458905)) (node (lf 97318524526761) (lf 1144024266179592264) (lf 97318524526761) (lf 97318524526761)) (node (lf 1071978770998018190) (lf 76973800554508) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1056879) (lf 8707583856803861233678) (lf 1056879) (lf 1056879))) (node (node (lf 52228882915351) (lf 139651064135806) (lf 52228882915351) (lf 52228882915351)) (node (lf 8120639513) (lf 7379481341585722294300) (lf 8120639513) (lf 8120639513)) (node (lf 14832853203) (lf 1071944679626792992) (lf 14832853203) (lf 14832853203)) (node (lf 16712114361) (lf 8117414153830718210074) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 2617368583) (lf 8658067577) (lf 999889283538616356) (lf 2617368583)) (node (lf 125906229436579) (lf 1144021520219095098) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228341807) (lf 9150485872852442087464) (lf 4228341807) (lf 4228341807)) (node (lf 15504023779) (lf 129754385449040) (lf 15504023779) (lf 15504023779))) (node (node (lf 9731956877) (lf 3326241) (lf 999907975236288582) (lf 9731956877)) (node (lf 11611185293) (lf 1026907586123563038) (lf 11611185293) (lf 11611185293)) (node (lf 8486466157489772093634) (lf 9150539925943575281722) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846266603) (lf 6936768482219049484300) (lf 16846266603) (lf 16846266603))) (node (node (lf 837756402579759250) (lf 3318163) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1466419) (lf 1144039659342381156) (lf 1466419) (lf 1466419)) (node (lf 958549) (lf 806241099852414990) (lf 958549) (lf 958549)) (node (lf 1007733) (lf 8781442890692871716878) (lf 1007733) (lf 1007733))) (node (node (lf 122608365592719) (lf 878297595318222876) (lf 122608365592719) (lf 122608365592719)) (node (lf 11585104751532957909018) (lf 9150422815860589019164) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12839492374438441861204) (lf 1112518861339328548) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16846119099) (lf 8781713113267584204826) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13490135175) (lf 141304224751809) (lf 8117414165925346115632) (lf 13490135175)) (node (lf 6912598055) (lf 1008922877850550356) (lf 6912598055) (lf 6912598055)) (node (lf 1581121) (lf 6862999537914772619308) (lf 1581121) (lf 1581121)) (node (lf 130307497681061) (lf 1071978764487606323) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 10403111059) (lf 3391803) (lf 1153042459476590672) (lf 10403111059)) (node (lf 1433647) (lf 900814493138354220) (lf 1433647) (lf 1433647)) (node (lf 1695949) (lf 9298276015816687157320) (lf 1695949) (lf 1695949)) (node (lf 13429788191944845590572) (lf 8191246158425383026700) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 2214830093) (lf 3473785) (lf 2214830093) (lf 2214830093)) (node (lf 9002857885867424759972) (lf 9297969744653746339864) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711868629) (lf 806234503587856410) (lf 16711868629) (lf 16711868629)) (node (lf 1859795) (lf 1071934784022380558) (lf 1859795) (lf 1859795))) (node (node (lf 53330676293657) (lf 878307491057238046) (lf 53330676293657) (lf 53330676293657)) (node (lf 33539064504349) (lf 9298113862040845713436) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298167940976811344028) (lf 999897535378866224) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139105067180253) (lf 8191147090228696973344) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 900812294652559492) (lf 3383707) (lf 8191345257408394657840) (lf 900812294652559492)) (node (lf 11879653543) (lf 1135033563021803622) (lf 11879653543) (lf 11879653543)) (node (lf 141300197744817) (lf 9298023798844391161900) (lf 141300197744817) (lf 141300197744817)) (node (lf 1108012517094375590) (lf 8707502790911056789516) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 5838725143) (lf 3178821) (lf 5838725143) (lf 5838725143)) (node (lf 12819226767) (lf 864793392700719162) (lf 12819226767) (lf 12819226767)) (node (lf 5436465223) (lf 16576544819) (lf 5436465223) (lf 5436465223)) (node (lf 7449927727) (lf 8781713105571002810380) (lf 7449927727) (lf 7449927727))) (node (node (lf 103914654638221) (lf 107212853870620) (lf 103914654638221) (lf 103914654638221)) (node (lf 1466519) (lf 7822176177757792567324) (lf 1466519) (lf 1466519)) (node (lf 16711950489) (lf 1112479278651703328) (lf 16711950489) (lf 16711950489)) (node (lf 16980549861) (lf 8707583863400931000346) (lf 16980549861) (lf 16980549861))) (node (node (lf 123705863938193) (lf 1035935127954047016) (lf 123705863938193) (lf 123705863938193)) (node (lf 95509714830349899919687724) (lf 6641602572536254922782) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 9371954918371161194702) (lf 135802303152188) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445872513899808129212) (lf 999887084515360800) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1204359) (lf 9408965512754617893054) (lf 8781442902787499622436) (lf 1204359)) (node (lf 29140078370853) (lf 1008913530995081268) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100905971869) (lf 9297933724652820332584) (lf 139100905971869) (lf 139100905971869)) (node (lf 123710025212065) (lf 1071965570347876403) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 9961593105863866925062) (lf 3424537) (lf 1153024867290447932) (lf 9961593105863866925062)) (node (lf 59927477755949) (lf 1035913685866692636) (lf 59927477755949) (lf 59927477755949)) (node (lf 6778691657) (lf 9298023803242437673012) (lf 6778691657) (lf 6778691657)) (node (lf 991273) (lf 8191075021639542636556) (lf 991273) (lf 991273))) (node (node (lf 1269787) (lf 3359063) (lf 1269787) (lf 1269787)) (node (lf 97318524493969) (lf 1135023663994601556) (lf 97318524493969) (lf 97318524493969)) (node (lf 5704933395) (lf 1112518859728715788) (lf 5704933395) (lf 5704933395)) (node (lf 8657952817) (lf 738668409583337486) (lf 8657952817) (lf 8657952817))) (node (node (lf 88521357615247) (lf 878296495538143256) (lf 88521357615247) (lf 88521357615247)) (node (lf 16711622837) (lf 7084360458003596869660) (lf 16711622837) (lf 16711622837)) (node (lf 16846151899) (lf 1112485875990003748) (lf 16846151899) (lf 16846151899)) (node (lf 8523849851) (lf 8707755000186771390490) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1237127) (lf 8658067521) (lf 8191345250811324891172) (lf 1237127)) (node (lf 125905424130181) (lf 1026927930309902400) (lf 125905424130181) (lf 125905424130181)) (node (lf 8523341871) (lf 8486457129393218813992) (lf 8523341871) (lf 8523341871)) (node (lf 15504007331) (lf 130853897093200) (lf 15504007331) (lf 15504007331))) (node (node (lf 11879456911) (lf 3309861) (lf 8707854103567829532742) (lf 11879456911)) (node (lf 15906218125) (lf 810740301567524904) (lf 15906218125) (lf 15906218125)) (node (lf 8486466157489704943750) (lf 8265096213702441074752) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958123) (lf 8191147079233580695564) (lf 1958123) (lf 1958123))) (node (node (lf 981886983952621714) (lf 3309933) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 417811) (lf 1144050654458658936) (lf 417811) (lf 417811)) (node (lf 1761367) (lf 135799216144398) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 8117414147233648443406) (lf 2023669) (lf 2023669))) (node (node (lf 8191210140627843104910) (lf 900827138327379996) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12685107355) (lf 8265006121918684200988) (lf 12685107355) (lf 12685107355)) (node (lf 12839492374438441811996) (lf 1112492473865175088) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889492541) (lf 6936714450018637217824) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 11342651525) (lf 1157564759124410560) (lf 9445579739234849751088) (lf 11342651525)) (node (lf 11745419427) (lf 1144030866671910996) (lf 11745419427) (lf 11745419427)) (node (lf 70922862567473) (lf 8486313016404165951532) (lf 70922862567473) (lf 70922862567473)) (node (lf 134155788370084) (lf 1071986461069115443) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 3556974611) (lf 3178813) (lf 1071986461069115472) (lf 3556974611)) (node (lf 11142328850567662002214) (lf 1026915282704957484) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1695939) (lf 9298194957620464107604) (lf 1695939) (lf 1695939)) (node (lf 139104127590573) (lf 990868890010124300) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 51129505521677) (lf 3219847) (lf 51129505521677) (lf 51129505521677)) (node (lf 516153) (lf 7084261378811794538524) (lf 516153) (lf 516153)) (node (lf 15101255833) (lf 891797393312735258) (lf 15101255833) (lf 15101255833)) (node (lf 2007157) (lf 8781641049076476379150) (lf 2007157) (lf 2007157))) (node (node (lf 10625756967207516209176) (lf 1008913529518686238) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723570860061) (lf 9371954881531346681884) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 1071953475719815216) (lf 1826911) (lf 1826911)) (node (lf 141304224719069) (lf 7305757417884556427296) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1155085) (lf 3260685) (lf 8707863098672456384560) (lf 1155085)) (node (lf 12416589993) (lf 1144052856904466556) (lf 12416589993) (lf 12416589993)) (node (lf 106115557105825) (lf 9150485875051465343020) (lf 106115557105825) (lf 106115557105825)) (node (lf 8121016421) (lf 6051225687487578062860) (lf 8121016421) (lf 8121016421))) (node (node (lf 14429659287) (lf 3293509) (lf 14429659287) (lf 14429659287)) (node (lf 131404458745999) (lf 1035930178541109306) (lf 131404458745999) (lf 131404458745999)) (node (lf 6375989319) (lf 806229005090111500) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452463) (lf 6493947546356924235790) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 846764701413228684) (lf 107214061830190) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1368215) (lf 9297915703657241051164) (lf 1368215) (lf 1368215)) (node (lf 1117015867253227672) (lf 1112492472791433248) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16443547829) (lf 738675006653104154) (lf 16443547829) (lf 16443547829))) (node (node (lf 123708011454617) (lf 878304193461829676) (lf 123708011454617) (lf 123708011454617)) (node (lf 95509714830349899516968988) (lf 9150359766565317345310) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371954918370892693662) (lf 999902477677985843) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023726687) (lf 8191345248612301635616) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 1597587) (lf 70927023841377) (lf 8707709969688055742500) (lf 1597587)) (node (lf 10773132750418941878306) (lf 1135014320561684532) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 9298023808194401697948) (lf 8264952085320225423400) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 17248821469) (lf 1153057307581481030) (lf 17248821469) (lf 17248821469))) (node (node (lf 113810124972175) (lf 3244315) (lf 9445723861019995635772) (lf 113810124972175)) (node (lf 59926403915789) (lf 756691608480841758) (lf 59926403915789) (lf 59926403915789)) (node (lf 21744091220) (lf 8265096207105371308084) (lf 21744091220) (lf 21744091220)) (node (lf 7449976939) (lf 6493992581253686394892) (lf 7449976939) (lf 7449976939))) (node (node (lf 85232590957989897477251082) (lf 3195229) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106114751766673) (lf 1117010364996714582) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 1153019920293822476) (lf 14295916691) (lf 14295916691)) (node (lf 892977) (lf 8781388847497343172622) (lf 892977) (lf 892977))) (node (node (lf 122606352326807) (lf 954870333587488792) (lf 122606352326807) (lf 122606352326807)) (node (lf 12416524441) (lf 8412526031313100505116) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956933029675162) (lf 891811143516471332) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255266875) (lf 1071941381092147226) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 11208351879) (lf 8657838145) (lf 8707863092075386617892) (lf 11208351879)) (node (lf 6641602578041397330052) (lf 1144021520621748288) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575583) (lf 8486529186987256873000) (lf 12953575583) (lf 12953575583)) (node (lf 7315693667) (lf 140754065293392) (lf 7315693667) (lf 7315693667))) (node (node (lf 97317584773261) (lf 3457327) (lf 8781650087062056714310) (lf 97317584773261)) (node (lf 103915728511117) (lf 1026913083681701928) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436416071) (lf 9371954901322555981888) (lf 5436416071) (lf 5436416071)) (node (lf 8389501035) (lf 846753701128798220) (lf 8389501035) (lf 8389501035))) (node (node (lf 33537319477275) (lf 3391859) (lf 33537319477275) (lf 33537319477275)) (node (lf 1466515) (lf 7084252369413516525592) (lf 1466515) (lf 1466515)) (node (lf 14430134471) (lf 1062927585371848718) (lf 14430134471) (lf 14430134471)) (node (lf 2007219) (lf 9445579720543152078862) (lf 2007219) (lf 2007219))) (node (node (lf 18144022470681) (lf 1026927927893983260) (lf 18144022470681) (lf 18144022470681)) (node (lf 16845856923) (lf 8265042150715703230492) (lf 16845856923) (lf 16845856923)) (node (lf 121510733455517) (lf 96762392371248) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672658419772) (lf 8191093047033168429088) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13490135185) (lf 1157563659344150720) (lf 8707755012281399296048) (lf 13490135185)) (node (lf 15503515783) (lf 1117015865977405536) (lf 15503515783) (lf 15503515783)) (node (lf 96718788228421268288241696) (lf 8264979109117012951084) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449927751) (lf 1153057310265835630) (lf 7449927751) (lf 7449927751))) (node (node (lf 5704687645) (lf 3309885) (lf 8781650099156684619868) (lf 5704687645)) (node (lf 16040468655) (lf 837768496401563700) (lf 16040468655) (lf 16040468655)) (node (lf 1925315) (lf 9298185957018279116896) (lf 1925315) (lf 1925315)) (node (lf 1067481769849749676) (lf 1152998479011381260) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6241624093) (lf 3441021) (lf 6241624093) (lf 6241624093)) (node (lf 93696104730989123072213014) (lf 8264852999531353325596) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101239497) (lf 135800021450778) (lf 15101239497) (lf 15101239497)) (node (lf 8389566565) (lf 9445732842930482954254) (lf 8389566565) (lf 8389566565))) (node (node (lf 88521357598865) (lf 1135014319085289502) (lf 88521357598865) (lf 88521357598865)) (node (lf 35738221912093) (lf 9298194926834138529820) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825364418591) (lf 1153018270221000752) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224522429) (lf 8781496943784004911136) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1206988891270258698) (lf 3211535) (lf 9445795912016963928112) (lf 1206988891270258698)) (node (lf 12550774947) (lf 1134990678645768216) (lf 12550774947) (lf 12550774947)) (node (lf 141300197695665) (lf 9298113870836938735660) (lf 141300197695665) (lf 141300197695665)) (node (lf 843849) (lf 693631313797922828) (lf 843849) (lf 843849))) (node (node (lf 14429708439) (lf 3227975) (lf 14429708439) (lf 14429708439)) (node (lf 3288719405) (lf 1116998270368809024) (lf 3288719405) (lf 3288719405)) (node (lf 6375989263) (lf 1112479277309526028) (lf 6375989263) (lf 6375989263)) (node (lf 1076488969238724782) (lf 8707556835206096961550) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 990895282651873420) (lf 109964250185800) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362543157) (lf 7084324429206577840156) (lf 4362543157) (lf 4362543157)) (node (lf 1794139) (lf 87968916832288) (lf 1794139) (lf 1794139)) (node (lf 974951) (lf 7305703371390492999706) (lf 974951) (lf 974951))) (node (node (lf 8265006124671624773784) (lf 1026927928967725100) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139101174472891) (lf 7379508364282998194206) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010329693) (lf 1153024870713393212) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358985951) (lf 8707863089876363362336) (lf 141304358985951) (lf 141304358985951)))))) (node (node (node (node (node (lf 286727) (lf 140204578824415) (lf 9445804910420125663264) (lf 286727)) (node (lf 11208532131) (lf 954870335063883822) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021021) (lf 9150539910550412492830) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010313297) (lf 990900775847247923) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 774704907479523460) (lf 3178773) (lf 8707755018878469062716) (lf 774704907479523460)) (node (lf 128655344107682) (lf 810733704497758236) (lf 128655344107682) (lf 128655344107682)) (node (lf 9445602264933595545760) (lf 9372062976718496792620) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 991333) (lf 9445426597056309575692) (lf 991333) (lf 991333))) (node (node (lf 1261038684137005078) (lf 3342667) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 4362477613) (lf 1035937875122503752) (lf 4362477613) (lf 4362477613)) (node (lf 16040845519) (lf 1112497969007476748) (lf 16040845519) (lf 16040845519)) (node (lf 8657952877) (lf 720654011073822734) (lf 8657952877) (lf 8657952877))) (node (node (lf 18144022421519) (lf 126456924602470) (lf 18144022421519) (lf 18144022421519)) (node (lf 8120705081) (lf 8412490002516081475612) (lf 8120705081) (lf 8120705081)) (node (lf 6107586587) (lf 1112511164489383968) (lf 6107586587) (lf 6107586587)) (node (lf 2023639) (lf 8781442897289941483546) (lf 2023639) (lf 2023639)))) (node (node (node (lf 11074117765) (lf 8658083937) (lf 8781541981979301953572) (lf 11074117765)) (node (lf 99517145063587) (lf 1026927929907249210) (lf 99517145063587) (lf 99517145063587)) (node (lf 4362592303) (lf 8412580081105698816040) (lf 4362592303) (lf 4362592303)) (node (lf 1859683) (lf 122057803939920) (lf 1859683) (lf 1859683))) (node (node (lf 927837190414786694) (lf 3178785) (lf 9445795918614033694780) (lf 927837190414786694)) (node (lf 11879686285) (lf 900806796556959774) (lf 11879686285) (lf 11879686285)) (node (lf 12027736550504854511622) (lf 8265006138411358617658) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13355992209000642732130) (lf 8707601870102859120652) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 120407060603027) (lf 3162463) (lf 120407060603027) (lf 120407060603027)) (node (lf 864788446912544912) (lf 1144037460319125600) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 738668407637180430) (lf 1744981) (lf 1744981)) (node (lf 1056817) (lf 8117360104038119899150) (lf 1056817) (lf 1056817))) (node (node (lf 105014032031887) (lf 1144021517937393688) (lf 105014032031887) (lf 105014032031887)) (node (lf 11584834534455804051482) (lf 7379535384781250838556) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332555767837) (lf 990890335318802468) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114816747) (lf 9445723842328297963546) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11342585991) (lf 141304358969537) (lf 9445804912619148918820) (lf 11342585991)) (node (lf 8412526040113757855876) (lf 1117002671837872200) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819226783) (lf 9372062974519473537064) (lf 12819226783) (lf 12819226783)) (node (lf 827429) (lf 1071977664975962163) (lf 827429) (lf 827429))) (node (node (lf 221203) (lf 3424567) (lf 999920069864292432) (lf 221203)) (node (lf 130303739076749) (lf 810742500590780460) (lf 130303739076749) (lf 130303739076749)) (node (lf 647179) (lf 8486529204579442917448) (lf 647179) (lf 647179)) (node (lf 7315693613) (lf 9445579719443640451084) (lf 7315693613) (lf 7315693613))) (node (node (lf 33537051025421) (lf 3408249) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916265447589) (lf 7379508360984463310872) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976533143) (lf 720660606197432346) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056419) (lf 990869989521752078) (lf 2056419) (lf 2056419))) (node (node (lf 35736342732825) (lf 1144021518205829148) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738222026781) (lf 8412670146501176623132) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053652125) (lf 990890336124108848) (lf 139103053652125) (lf 139103053652125)) (node (lf 141304224768237) (lf 7305703374689027883040) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 900812294115606660) (lf 3326211) (lf 1062946276331094064) (lf 900812294115606660)) (node (lf 10920724719606218145828) (lf 1117018065000661092) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115691421857) (lf 8412580083304722071596) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407143297191) (lf 639588118269378572) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1243039680132513816) (lf 3440961) (lf 8781713150650979549278) (lf 1243039680132513816)) (node (lf 131403519221903) (lf 1026919680751468596) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906480269) (lf 135801497608240) (lf 15906480269) (lf 15906480269)) (node (lf 8523735147) (lf 8707863078881247084556) (lf 8523735147) (lf 8523735147))) (node (node (lf 103914386186381) (lf 3441023) (lf 103914386186381) (lf 103914386186381)) (node (lf 2023609) (lf 6641584557038233780252) (lf 2023609) (lf 2023609)) (node (lf 16711852185) (lf 1071941381091909658) (lf 16711852185) (lf 16711852185)) (node (lf 16712114405) (lf 6936696432321592819738) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521223381137) (lf 900827139132686376) (lf 88521223381137) (lf 88521223381137)) (node (lf 68723570810909) (lf 7379454321087469649950) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862815) (lf 103359462211635) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513900345131228) (lf 8781541979780278698016) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1204357) (lf 9445881521099734106302) (lf 8117360116132747804708) (lf 1204357)) (node (lf 1859747) (lf 878307492533633076) (lf 1859747) (lf 1859747)) (node (lf 106115557073053) (lf 9372080983420424912926) (lf 106115557073053) (lf 106115557073053)) (node (lf 12987084341976450695200) (lf 999907980940656710) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 918828892453707908) (lf 3326229) (lf 999902477678149692) (lf 918828892453707908)) (node (lf 26941055082509) (lf 954848892573876252) (lf 26941055082509) (lf 26941055082509)) (node (lf 1630403) (lf 8264979113515059462196) (lf 1630403) (lf 1630403)) (node (lf 8120999977) (lf 7305631306099873546252) (lf 8120999977) (lf 8120999977))) (node (node (lf 1319065) (lf 3260753) (lf 1319065) (lf 1319065)) (node (lf 106114751783085) (lf 1008922874427998292) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510223433) (lf 135799081926668) (lf 6510223433) (lf 6510223433)) (node (lf 909393) (lf 8781370833098833657870) (lf 909393) (lf 909393))) (node (node (lf 52228882915343) (lf 878287699444989976) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953526453) (lf 9150368772665060474908) (lf 12953526453) (lf 12953526453)) (node (lf 16846135515) (lf 1153057305031344160) (lf 16846135515) (lf 16846135515)) (node (lf 17249018041) (lf 8707709964190497603610) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 4764852231) (lf 70926889590881) (lf 1062939679261327396) (lf 4764852231)) (node (lf 99517413531813) (lf 900827140743299136) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228341791) (lf 9298059825442386935848) (lf 4228341791) (lf 4228341791)) (node (lf 15772459235) (lf 129750358917200) (lf 15772459235) (lf 15772459235))) (node (node (lf 88520417992845) (lf 3178789) (lf 1062958370958999622) (lf 88520417992845)) (node (lf 15906218149) (lf 1116979578671136798) (lf 15906218149) (lf 15906218149)) (node (lf 7896134315035445444742) (lf 9298113878533520130106) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941739) (lf 7305703363693911605260) (lf 1941739) (lf 1941739))) (node (node (lf 981871590655615122) (lf 3342687) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 434227) (lf 1117019161089736806) (lf 434227) (lf 434227)) (node (lf 14832804051) (lf 846754799298174990) (lf 14832804051) (lf 14832804051)) (node (lf 958515) (lf 9445525677347623534606) (lf 958515) (lf 958515))) (node (node (lf 7010483411371519295630) (lf 878300893853155356) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819341499) (lf 9297996768450533867548) (lf 12819341499) (lf 12819341499)) (node (lf 12839366271999406669852) (lf 1071946878650048548) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9372081034554964132026) (lf 9445795899922336022554) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 10268844165) (lf 141304224555201) (lf 8191201142220318539824) (lf 10268844165)) (node (lf 11342766243) (lf 1026937276360065108) (lf 11342766243) (lf 11342766243)) (node (lf 35738222010417) (lf 7084360466799689891884) (lf 35738222010417) (lf 35738222010417)) (node (lf 134706081079461) (lf 1112519964743286878) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 14161207443) (lf 3440955) (lf 1062971565098647632) (lf 14161207443)) (node (lf 26941189316623) (lf 954857688666898476) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679555) (lf 8412724220483030745172) (lf 1679555) (lf 1679555)) (node (lf 139104127639781) (lf 8707754992490189996044) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 4093911069) (lf 3506553) (lf 4093911069) (lf 4093911069)) (node (lf 1098981675520925874) (lf 9297996766251510611992) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14430150809) (lf 792718200235491354) (lf 14430150809) (lf 14430150809)) (node (lf 1859763) (lf 1152999578523009038) (lf 1859763) (lf 1859763))) (node (node (lf 10625612834976808796184) (lf 900827138461597726) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723570860085) (lf 8265105201110486532124) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298167940976811278492) (lf 1062946276330856496) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 139105067180221) (lf 8707655924293503942688) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 106507) (lf 3178765) (lf 8707854091473201627184) (lf 106507)) (node (lf 101716705222821) (lf 1144040762276560998) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197744801) (lf 9371810775139363586092) (lf 141300197744801) (lf 141300197744801)) (node (lf 1108016365720617126) (lf 8781289767206029213708) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10268893331) (lf 3195205) (lf 10268893331) (lf 10268893331)) (node (lf 16040583343) (lf 954865385248292922) (lf 16040583343) (lf 16040583343)) (node (lf 6376005711) (lf 135804450734131) (lf 6376005711) (lf 6376005711)) (node (lf 8523735087) (lf 9445795892225754628108) (lf 8523735087) (lf 8523735087))) (node (node (lf 121506840682637) (lf 107212988088350) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564839) (lf 8412471988117571960860) (lf 1564839) (lf 1564839)) (node (lf 16711753881) (lf 792721498770374688) (lf 16711753881) (lf 16711753881)) (node (lf 16980549845) (lf 8781370839695903424538) (lf 16980549845) (lf 16980549845))) (node (node (lf 123708011454621) (lf 1116999921246863400) (lf 123708011454621) (lf 123708011454621)) (node (lf 95509714830349899919687708) (lf 7084324430306089467934) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 8265145767599913156766) (lf 990895278289027123) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9335178535360133824700) (lf 1062937480238071840) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1335431) (lf 2105473) (lf 9445525689442251440164) (lf 1335431)) (node (lf 55528357437477) (lf 1026927929504596020) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100905906333) (lf 9371720700947792756776) (lf 139100905906333) (lf 139100905906333)) (node (lf 17248821471) (lf 1071965574978715718) (lf 17248821471) (lf 17248821471))) (node (node (lf 9961593105864873598986) (lf 3490073) (lf 8191345264005464424508) (lf 9961593105864873598986)) (node (lf 59926672416781) (lf 1116978479159509020) (lf 59926672416781) (lf 59926672416781)) (node (lf 21743960136) (lf 9371810779537410097204) (lf 21743960136) (lf 21743960136)) (node (lf 598057) (lf 8707583855704349605900) (lf 598057) (lf 598057))) (node (node (lf 32437673631771) (lf 3408215) (lf 32437673631771) (lf 32437673631771)) (node (lf 106114751783057) (lf 1144030863249358932) (lf 106114751783057) (lf 106114751783057)) (node (lf 12470404365078758055954) (lf 1071933684510515212) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 7449747505) (lf 8117306060842591354894) (lf 7449747505) (lf 7449747505))) (node (node (lf 105014166282395) (lf 878300893584719896) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953526441) (lf 7379508363183486566428) (lf 12953526441) (lf 12953526441)) (node (lf 14967070875) (lf 846766893926080548) (lf 14967070875) (lf 14967070875)) (node (lf 8389615675) (lf 990876586591518746) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1368199) (lf 8658034785) (lf 8707854084876131860516) (lf 1368199)) (node (lf 99517413499013) (lf 1035935129564659776) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341855) (lf 9150539916047970631720) (lf 8523341855) (lf 8523341855)) (node (lf 8634112179769926238370) (lf 135805658841168) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 97317584773263) (lf 3457321) (lf 8781641079862801956934) (lf 97317584773263)) (node (lf 103915728511141) (lf 837761899331797032) (lf 103915728511141) (lf 103915728511141)) (node (lf 1646665) (lf 9298113881832055013440) (lf 1646665) (lf 1646665)) (node (lf 1925347) (lf 8707655913298387664908) (lf 1925347) (lf 1925347))) (node (node (lf 1286173) (lf 3285391) (lf 1286173) (lf 1286173)) (node (lf 1482931) (lf 1144052853481914492) (lf 1482931) (lf 1482931)) (node (lf 12618104422856248672278) (lf 990869989521514510) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056437) (lf 8191201123528620867598) (lf 2056437) (lf 2056437))) (node (node (lf 8191210140627843072142) (lf 954870333855924252) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16845873339) (lf 8486367050803601473564) (lf 16845873339) (lf 16845873339)) (node (lf 123709890978005) (lf 891809487940640816) (lf 123709890978005) (lf 123709890978005)) (node (lf 70926889361469) (lf 7305649331493499338784) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 13490135173) (lf 9482770506747171569856) (lf 891809488611885104) (lf 13490135173)) (node (lf 15503515811) (lf 1008923977362178134) (lf 15503515811) (lf 15503515811)) (node (lf 70922862567457) (lf 9297969755648862617644) (lf 70922862567457) (lf 70922862567457)) (node (lf 1099008066820260004) (lf 1071986465699643500) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 3557007385) (lf 3195197) (lf 1153051255569743952) (lf 3557007385)) (node (lf 11879702695) (lf 1116987275252531244) (lf 11879702695) (lf 11879702695)) (node (lf 1794255) (lf 9298276022413756923988) (lf 1794255) (lf 1794255)) (node (lf 130307497500845) (lf 999876089399083020) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 51131384602653) (lf 3375485) (lf 51131384602653) (lf 51131384602653)) (node (lf 516147) (lf 7379409283991684235292) (lf 516147) (lf 516147)) (node (lf 16711868617) (lf 891811142845382682) (lf 16711868617) (lf 16711868617)) (node (lf 8389599349) (lf 9445723835731228196878) (lf 8389599349) (lf 8389599349))) (node (node (lf 88521357631633) (lf 1026927928028200990) (lf 88521357631633) (lf 88521357631633)) (node (lf 35738221977645) (lf 9150611967044938924060) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825498701911) (lf 1071955129416925232) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224719037) (lf 846764696245076000) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 147336437276682) (lf 3293453) (lf 8781650074967428808752) (lf 147336437276682)) (node (lf 828759099802173604) (lf 702645114417414168) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 141300197728433) (lf 9298059827641410191404) (lf 141300197728433) (lf 141300197728433)) (node (lf 6913040457) (lf 6493947545257412608012) (lf 6913040457) (lf 6913040457))) (node (node (lf 10671546515) (lf 3342661) (lf 10671546515) (lf 10671546515)) (node (lf 8781505959783715618958) (lf 1116994971833925690) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449731143) (lf 1112473779751305228) (lf 7449731143) (lf 7449731143)) (node (lf 140203773255855) (lf 6936669404126758780942) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 990879889489084556) (lf 107214464483380) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 2023591) (lf 9371702679952213475356) (lf 2023591) (lf 2023591)) (node (lf 1117010369560772760) (lf 891800691847618592) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16443416757) (lf 8191093043734633545754) (lf 16443416757) (lf 16443416757))) (node (node (lf 123708011454609) (lf 878307491996762156) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557187765) (lf 9297942726354516951070) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371950412022486253726) (lf 1062952878165819452) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 115457138711704186634747966) (lf 8707854082677108604960) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 1597603) (lf 70927023841345) (lf 9445579732637779984420) (lf 1597603)) (node (lf 10773348923201055662114) (lf 1144021519816441908) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 9298023808194401632412) (lf 7379535391378320605224) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15101304993) (lf 120952453726259) (lf 15101304993) (lf 15101304993))) (node (node (lf 113811198713999) (lf 3277083) (lf 8707863105269526151228) (lf 113811198713999)) (node (lf 59927477723149) (lf 774706006990356510) (lf 59927477723149) (lf 59927477723149)) (node (lf 1630279) (lf 8412670159695316156468) (lf 1630279) (lf 1630279)) (node (lf 7315742819) (lf 6936714439023520940044) (lf 7315742819) (lf 7315742819))) (node (node (lf 85232590957988797898440714) (lf 3244381) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106114751733905) (lf 1144031962760986710) (lf 106114751733905) (lf 106114751733905)) (node (lf 14698602707) (lf 1153057303689166860) (lf 14698602707) (lf 14698602707)) (node (lf 8657936465) (lf 9445471634152094990350) (lf 8657936465) (lf 8657936465))) (node (node (lf 105014166282383) (lf 1008913529116033048) (lf 105014166282383) (lf 105014166282383)) (node (lf 16711622825) (lf 9150395794262824747036) (lf 16711622825) (lf 16711622825)) (node (lf 1810525) (lf 90165322604580) (lf 1810525) (lf 1810525)) (node (lf 17114833147) (lf 1153006175592775706) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13355835527) (lf 141304359002361) (lf 8781650068370359042084) (lf 13355835527)) (node (lf 8412526040113757855906) (lf 954873085252239432) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114341567) (lf 9150611973642008690728) (lf 17114341567) (lf 17114341567)) (node (lf 6778806309) (lf 999920069864292403) (lf 6778806309) (lf 6778806309))) (node (node (lf 11879587985) (lf 3309873) (lf 9445732873716808532038) (lf 11879587985)) (node (lf 130304812916909) (lf 1035920282936459304) (lf 130304812916909) (lf 130304812916909)) (node (lf 663625) (lf 9298276011418640646208) (lf 663625) (lf 663625)) (node (lf 68726792478821) (lf 8117414146134136815628) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 51129505521691) (lf 3424627) (lf 51129505521691) (lf 51129505521691)) (node (lf 1482805) (lf 7379400274593406222360) (lf 1482805) (lf 1482805)) (node (lf 14967038151) (lf 1112518859862933518) (lf 14967038151) (lf 14967038151)) (node (lf 2056439) (lf 891790796914212878) (lf 2056439) (lf 2056439))) (node (node (lf 53328528793629) (lf 1035935127148740636) (lf 53328528793629) (lf 53328528793629)) (node (lf 9224227824150620029082) (lf 8412616103305648078876) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766813) (lf 98418102501424) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658288700) (lf 8707601881097975398432) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13490266257) (lf 3162371) (lf 8781541988576371720240) (lf 13490266257)) (node (lf 8486285992611741450374) (lf 1135030264486920288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96718788228421268288176160) (lf 9150422824656682041388) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 6912794663) (lf 5903597691702104670220) (lf 6912794663) (lf 6912794663))) (node (node (lf 1243022086335823890) (lf 3326269) (lf 9445732885811436437596) (lf 1243022086335823890)) (node (lf 97318524477583) (lf 864790094165835828) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925339) (lf 9150621013826612281444) (lf 1925339) (lf 1925339)) (node (lf 1135037413930401964) (lf 8191345237617185357836) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 51131384569869) (lf 3539325) (lf 51131384569869) (lf 51131384569869)) (node (lf 1515699) (lf 8412426952121298173980) (lf 1515699) (lf 1515699)) (node (lf 16711950549) (lf 990876586591281178) (lf 16711950549) (lf 16711950549)) (node (lf 8389566549) (lf 9445795893325266255886) (lf 8389566549) (lf 8389566549))) (node (node (lf 106113677910169) (lf 1144021518340046878) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723839311917) (lf 9298275991627431346204) (lf 68723839311917) (lf 68723839311917)) (node (lf 105784551419033653416149022) (lf 1153057306105086000) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139104664527069) (lf 9445579730438756728864) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 86321394720901) (lf 3244303) (lf 9445804919216218685488) (lf 86321394720901)) (node (lf 15772115117) (lf 711654512695427100) (lf 15772115117) (lf 15772115117)) (node (lf 141300197695649) (lf 9298167914032467279916) (lf 141300197695649) (lf 141300197695649)) (node (lf 843817) (lf 8117261023746805940236) (lf 843817) (lf 843817))) (node (node (lf 14429642887) (lf 3162443) (lf 14429642887) (lf 14429642887)) (node (lf 3288719401) (lf 1135012668878323776) (lf 3288719401) (lf 3288719401)) (node (lf 7449731087) (lf 806241099718197260) (lf 7449731087) (lf 7449731087)) (node (lf 1144045712696787118) (lf 6051252710184853962766) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 990895282853224588) (lf 116561319952468) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 3825639449) (lf 7379472334386467536924) (lf 3825639449) (lf 3825639449)) (node (lf 6376104027) (lf 135800424103968) (lf 6376104027) (lf 6376104027)) (node (lf 974935) (lf 792718202181648410) (lf 974935) (lf 974935))) (node (node (lf 8265006124671624773776) (lf 1116999921515298860) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 103916399665325) (lf 8412526032412612132894) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690051105) (lf 1153057306910392380) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304358985919) (lf 8781650066171335786528) (lf 141304358985919) (lf 141304358985919)))))) (node (node (node (node (node (lf 286739) (lf 140204578824383) (lf 6936768495413189017636) (lf 286739)) (node (lf 1351843) (lf 1026927929101942830) (lf 1351843) (lf 1351843)) (node (lf 106115557138605) (lf 9298113863140357341214) (lf 106115557138605) (lf 106115557138605)) (node (lf 53332555735073) (lf 990900781685899334) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 918820095555379332) (lf 3195157) (lf 8781541995173441486908) (lf 918820095555379332)) (node (lf 128655344124066) (lf 837755302262030364) (lf 128655344124066) (lf 128655344124066)) (node (lf 9445602264933595480224) (lf 9150539919346505515054) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 827465) (lf 6051252709085342334988) (lf 827465) (lf 827465))) (node (node (lf 10805780631) (lf 3178833) (lf 10805780631) (lf 10805780631)) (node (lf 4362477609) (lf 1117002668415320136) (lf 4362477609) (lf 4362477609)) (node (lf 14966972559) (lf 76971183071244) (lf 14966972559) (lf 14966972559)) (node (lf 7449976913) (lf 8117288046444081840142) (lf 7449976913) (lf 7449976913))) (node (node (lf 52229017165839) (lf 136352529252472) (lf 52229017165839) (lf 52229017165839)) (node (lf 3825541145) (lf 9150359765465805717532) (lf 3825541145) (lf 3825541145)) (node (lf 8255135771) (lf 1062947929088426016) (lf 8255135771) (lf 8255135771)) (node (lf 13872528070710259515448) (lf 9445525683944693301274) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 1105927) (lf 8658083905) (lf 9445624768634053771300) (lf 1105927)) (node (lf 125905424130211) (lf 1116999922454822970) (lf 125905424130211) (lf 125905424130211)) (node (lf 4362592287) (lf 8412616109902717845544) (lf 4362592287) (lf 4362592287)) (node (lf 6778806307) (lf 135804584968272) (lf 6778806307) (lf 6778806307))) (node (node (lf 927837191354318991) (lf 3211553) (lf 9445804925813288452156) (lf 927837191354318991)) (node (lf 15906250925) (lf 963857191340261406) (lf 15906250925) (lf 15906250925)) (node (lf 113812943986823) (lf 9298023806540972556346) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040960235) (lf 8781388846397831544844) (lf 16040960235) (lf 16040960235))) (node (node (lf 102815008776339) (lf 3211615) (lf 102815008776339) (lf 102815008776339)) (node (lf 864788446912512144) (lf 1117018061578109028) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 696403) (lf 806234502782550030) (lf 696403) (lf 696403)) (node (lf 663601) (lf 8191147080333092323342) (lf 663601) (lf 663601))) (node (node (lf 122606218076303) (lf 878288799225069596) (lf 122606218076303) (lf 122606218076303)) (node (lf 11585104751533025091634) (lf 8264979100320919928860) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 68725987057693) (lf 1112511164757819428) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114816731) (lf 8707863086577828479002) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 13490069639) (lf 141304358772929) (lf 7305757426680649449520) (lf 13490069639)) (node (lf 1368103) (lf 1135017070347386952) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 9372080988917983051816) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 1153042459476590643) (lf 7315693605) (lf 7315693605))) (node (node (lf 679955) (lf 3522871) (lf 1062970465587003472) (lf 679955)) (node (lf 130304812884109) (lf 837764098355052588) (lf 130304812884109) (lf 130304812884109)) (node (lf 876635) (lf 9150611991234194735176) (lf 876635) (lf 876635)) (node (lf 8389500973) (lf 891789697402585100) (lf 8389500973) (lf 8389500973))) (node (node (lf 51129237069837) (lf 3424633) (lf 51129237069837) (lf 51129237069837)) (node (lf 134702859460773) (lf 8412526029114077249560) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798001593970114710) (lf 1112477079225761818) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056403) (lf 999877188910710798) (lf 2056403) (lf 2056403))) (node (node (lf 53328528777241) (lf 878297595452440606) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723839311931) (lf 8486457122796149047324) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976811344076) (lf 1112510066051481648) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224768221) (lf 792721500716531744) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 900812294652477572) (lf 3514795) (lf 1071953475720052784) (lf 900812294652477572)) (node (lf 97318121824421) (lf 1135032463510175844) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197744829) (lf 8486367059599694495788) (lf 141300197744829) (lf 141300197744829)) (node (lf 1108016365720846534) (lf 8117206980551277395980) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 2080579607) (lf 3522881) (lf 9445795937305731367006) (lf 2080579607)) (node (lf 11745419407) (lf 1116991673299042356) (lf 11745419407) (lf 11745419407)) (node (lf 129757137707148) (lf 98418102820912) (lf 129757137707148) (lf 129757137707148)) (node (lf 7449960495) (lf 8781650055176219508748) (lf 7449960495) (lf 7449960495))) (node (node (lf 121506572230797) (lf 3539327) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564851) (lf 6862945485923151052828) (lf 1564851) (lf 1564851)) (node (lf 16711950537) (lf 1153006175592538138) (lf 16711950537) (lf 16711950537)) (node (lf 16712114389) (lf 720660608143589402) (lf 16712114389) (lf 16712114389))) (node (node (lf 106113677893785) (lf 954870334661230632) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570745373) (lf 7822176178857304195102) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202699612319) (lf 103366106153020) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445872513900345131196) (lf 9445624766435030515744) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1335429) (lf 9445881521099733975230) (lf 8191147092427720228900) (lf 1335429)) (node (lf 1351717) (lf 900827139937992756) (lf 1351717) (lf 1351717)) (node (lf 139101174472877) (lf 6862963506918730334248) (lf 139101174472877) (lf 139101174472877)) (node (lf 15101321437) (lf 1112511167039520838) (lf 15101321437) (lf 15101321437))) (node (node (lf 1171471) (lf 3375385) (lf 1062952873400860732) (lf 1171471)) (node (lf 59926672416805) (lf 1008892088102420508) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728707) (lf 7379562419573154644020) (lf 1728707) (lf 1728707)) (node (lf 6778593321) (lf 720652911562194956) (lf 6778593321) (lf 6778593321))) (node (node (lf 12416458905) (lf 3342673) (lf 12416458905) (lf 12416458905)) (node (lf 97318524526737) (lf 1026937272937513044) (lf 97318524526737) (lf 97318524526737)) (node (lf 1513262256791076936) (lf 1112510063635562508) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 909361) (lf 9445453619753585475598) (lf 909361) (lf 909361))) (node (node (lf 86441664369572614550765582) (lf 878288798956634136) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12416622761) (lf 9297942725255005323292) (lf 12416622761) (lf 12416622761)) (node (lf 14832853147) (lf 792723697793630244) (lf 14832853147) (lf 14832853147)) (node (lf 1153058410315284664) (lf 9445579727140221845530) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 4764917767) (lf 70926889590849) (lf 1071946878650286116) (lf 4764917767)) (node (lf 125905692598437) (lf 954870336271843392) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341883) (lf 9371846801737359360040) (lf 8523341883) (lf 8523341883)) (node (lf 15369789603) (lf 135805524607056) (lf 15369789603) (lf 15369789603))) (node (node (lf 97316511015053) (lf 3195173) (lf 1071965570347958342) (lf 97316511015053)) (node (lf 12684992653) (lf 1134993977180651550) (lf 12684992653) (lf 12684992653)) (node (lf 8486430125394151096454) (lf 9298167921729048674362) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943843) (lf 792710505600253964) (lf 16040943843) (lf 16040943843))) (node (node (lf 981886983952629915) (lf 3375457) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 483379) (lf 1135033559599251558) (lf 483379) (lf 483379)) (node (lf 16443482325) (lf 78070694699022) (lf 16443482325) (lf 16443482325)) (node (lf 1007667) (lf 7305757407988951777294) (lf 1007667) (lf 1007667))) (node (node (lf 8191075032088930599054) (lf 878304192388087836) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105016045559963) (lf 7379562406379015110684) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839492374438441861148) (lf 846773490995847216) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2072701) (lf 9445804907121590779930) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11342585989) (lf 141303956119745) (lf 8707709976285125509168) (lf 11342585989)) (node (lf 11745435815) (lf 1117009268907638868) (lf 11745435815) (lf 11745435815)) (node (lf 35738222010401) (lf 7379508371979579588652) (lf 35738222010401) (lf 35738222010401)) (node (lf 134156258156770) (lf 1153043558988234803) (lf 134156258156770) (lf 134156258156770))) (node (node (lf 14161240211) (lf 3473723) (lf 1071978764487606352) (lf 14161240211)) (node (lf 34637904994319) (lf 963864887921655852) (lf 34637904994319) (lf 34637904994319)) (node (lf 1794253) (lf 9298185950421209350228) (lf 1794253) (lf 1794253)) (node (lf 139104127639725) (lf 8781541968785162420236) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 6241394717) (lf 3539321) (lf 6241394717) (lf 6241394717)) (node (lf 1098979476296319140) (lf 6346391615862070296604) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101255881) (lf 806241100657721370) (lf 15101255881) (lf 15101255881)) (node (lf 1728691) (lf 8191345238716696985614) (lf 1728691) (lf 1728691))) (node (node (lf 10625756950164884652056) (lf 954870333990141982) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 33539064438813) (lf 9371909845535072895004) (lf 33539064438813) (lf 33539064438813)) (node (lf 9298154428528259072156) (lf 1062947930162167856) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139105067049149) (lf 8781442900588476366880) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 122891) (lf 3195149) (lf 8781641067768174051376) (lf 122891)) (node (lf 11879653541) (lf 1135043458626453624) (lf 11879653541) (lf 11879653541)) (node (lf 106115557171361) (lf 8412616112101741101100) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076870067985174806694) (lf 9445372553860781031436) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10671562903) (lf 3227973) (lf 10671562903) (lf 10671562903)) (node (lf 16040452239) (lf 1008908580776837178) (lf 16040452239) (lf 16040452239)) (node (lf 7449747535) (lf 135805658841139) (lf 7449747535) (lf 7449747535)) (node (lf 7449731119) (lf 9445804899425009385484) (lf 7449731119) (lf 7449731119))) (node (node (lf 121508719763613) (lf 107213659177000) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564823) (lf 8486258964412544385052) (lf 1564823) (lf 1564823)) (node (lf 1117015867253227720) (lf 806241101060374560) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16980549813) (lf 6493992588950267789338) (lf 16980549813) (lf 16980549813))) (node (node (lf 106113677861009) (lf 1135014319756378152) (lf 106113677861009) (lf 106113677861009)) (node (lf 95509714830349899919622172) (lf 7379472335485979164702) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9371954918371161194654) (lf 990895284127760444) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445872510601273245884) (lf 1071944679627030560) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 1597575) (lf 70927023841401) (lf 846766895268331556) (lf 1597575)) (node (lf 55528894308389) (lf 1035935128759353396) (lf 55528894308389) (lf 55528894308389)) (node (lf 7084401006900703232156) (lf 7822203205952626606120) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101321377) (lf 1112519963132674118) (lf 15101321377) (lf 15101321377))) (node (node (lf 81605370723245044522893318) (lf 3162395) (lf 8707854098070271393852) (lf 81605370723245044522893318)) (node (lf 33538124849165) (lf 1134992877669023772) (lf 33538124849165) (lf 33538124849165)) (node (lf 21744091208) (lf 8412616116499787612212) (lf 21744091208) (lf 21744091208)) (node (lf 8120770601) (lf 8781370831999322030092) (lf 8120770601) (lf 8120770601))) (node (node (lf 85231410240267290920763402) (lf 3539287) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106114751766697) (lf 1008923973939626070) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430150867) (lf 1071955127001006092) (lf 14430150867) (lf 14430150867)) (node (lf 1056877) (lf 8191093037137563779086) (lf 1056877) (lf 1056877))) (node (node (lf 122606352326811) (lf 878307490654584856) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953526425) (lf 7822230220953321111580) (lf 12953526425) (lf 12953526425)) (node (lf 14698569883) (lf 846775147242684452) (lf 14698569883) (lf 14698569883)) (node (lf 8523833451) (lf 999883785980477466) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 1630343) (lf 8658034753) (lf 8781641061171104284708) (lf 1630343)) (node (lf 125906229502117) (lf 1116999922857476160) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575611) (lf 9298113868637915480104) (lf 12953575611) (lf 12953575611)) (node (lf 1876069) (lf 140746078945331) (lf 1876069) (lf 1876069))) (node (node (lf 10805715085) (lf 3457325) (lf 9445723866517553774662) (lf 10805715085)) (node (lf 97318390243469) (lf 954855489643642920) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416071) (lf 8412724209487914467392) (lf 5436416071) (lf 5436416071)) (node (lf 2056427) (lf 8781442889593360089100) (lf 2056427) (lf 2056427))) (node (node (lf 2214830107) (lf 3482023) (lf 2214830107) (lf 2214830107)) (node (lf 1532083) (lf 6346382606463792283672) (lf 1532083) (lf 1532083)) (node (lf 12618104419007622332438) (lf 1062927584633184270) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007267) (lf 8707709957593427836942) (lf 2007267) (lf 2007267))) (node (node (lf 8191210140077751713934) (lf 963877533110681628) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138001394393243) (lf 9298023790048298139676) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890977949) (lf 891811144321777712) (lf 123709890977949) (lf 123709890977949)) (node (lf 68726792364093) (lf 738678305187987488) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13490266245) (lf 1157564759124213952) (lf 8117459201921619902512) (lf 13490266245)) (node (lf 11745419399) (lf 1144031966183538774) (lf 11745419399) (lf 11745419399)) (node (lf 70922862469153) (lf 9371756731943835041836) (lf 70922862469153) (lf 70922862469153)) (node (lf 134156258156708) (lf 1112519965682810988) (lf 134156258156708) (lf 134156258156708))) (node (node (lf 5704491033) (lf 3244349) (lf 1153052355081388112) (lf 5704491033)) (node (lf 12819243183) (lf 1135001673762045996) (lf 12819243183) (lf 12819243183)) (node (lf 1925327) (lf 9372062998708729348180) (lf 1925327) (lf 1925327)) (node (lf 1135037413930598604) (lf 1062926485121794060) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 4093878285) (lf 3391869) (lf 4093878285) (lf 4093878285)) (node (lf 417815) (lf 7822131141761518780444) (lf 417815) (lf 417815)) (node (lf 14430052505) (lf 84667764465690) (lf 14430052505) (lf 14430052505)) (node (lf 8121131093) (lf 8707863079980758712334) (lf 8121131093) (lf 8121131093))) (node (node (lf 106113677910173) (lf 1035935127282958366) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738221977629) (lf 9298185919634883772444) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332690001951) (lf 1153018270220443696) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224653533) (lf 8117414157129253093408) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 147337511018506) (lf 3326221) (lf 9445732861622180626480) (lf 147337511018506)) (node (lf 12550791341) (lf 810731505474502680) (lf 12550791341) (lf 12550791341)) (node (lf 141300197728417) (lf 8265096202707324796972) (lf 141300197728417) (lf 141300197728417)) (node (lf 6913040425) (lf 6936669403027247153164) (lf 6913040425) (lf 6913040425))) (node (node (lf 14429642899) (lf 3162439) (lf 14429642899) (lf 14429642899)) (node (lf 1450033) (lf 1135009370343440442) (lf 1450033) (lf 1450033)) (node (lf 5302181903) (lf 1112477078286237708) (lf 5302181903) (lf 5302181903)) (node (lf 1144045712696983758) (lf 693632413309550606) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 990895282853224602) (lf 107214867136570) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2023575) (lf 6641602571436743295004) (lf 2023575) (lf 2023575)) (node (lf 1117015867253129368) (lf 87966299349024) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 991351) (lf 8707601877799440515098) (lf 991351) (lf 991351))) (node (node (lf 7084274890716363292816) (lf 900827139401121836) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115557187757) (lf 6862999530218191224862) (lf 106115557187757) (lf 106115557187757)) (node (lf 1843297) (lf 1112518862949941308) (lf 1843297) (lf 1843297)) (node (lf 115457138711704186634616894) (lf 8781641058972081029152) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 873787397950718084) (lf 8658083961) (lf 891802891542118436) (lf 873787397950718084)) (node (lf 10773348927599102173218) (lf 878307492936286266) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 9298010295745849426076) (lf 7822257249148155150376) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 141302345474209) (lf 120958292295760) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 113811198828687) (lf 3326235) (lf 8781650081564498575420) (lf 113811198828687)) (node (lf 11068532865974057410572) (lf 810734804009386014) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 12027736550504854519879) (lf 8412724202890844700724) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 8255283307) (lf 738667310071709708) (lf 8255283307) (lf 8255283307))) (node (node (lf 85232590957989897410068490) (lf 3277149) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7084346957107568115856) (lf 1026943870007279712) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14430134419) (lf 720654009127665678) (lf 14430134419) (lf 14430134419)) (node (lf 8657936433) (lf 6936768483318561112078) (lf 8657936433) (lf 8657936433))) (node (node (lf 122606352326799) (lf 1026927927625547800) (lf 122606352326799) (lf 122606352326799)) (node (lf 16711622809) (lf 9297969746852769595420) (lf 16711622809) (lf 16711622809)) (node (lf 68725718605909) (lf 98417297195044) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599019) (lf 8191345245313766752282) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13355901063) (lf 141304359002337) (lf 9445732855025110859812) (lf 13355901063)) (node (lf 8412490009117514285188) (lf 1008916280780783688) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325103) (lf 9150620980841263448104) (lf 12819325103) (lf 12819325103)) (node (lf 893029) (lf 1112511168515915868) (lf 893029) (lf 893029))) (node (node (lf 792721505079378060) (lf 3375413) (lf 8781713137456840015942) (lf 792721505079378060)) (node (lf 130304007577741) (lf 1116985076229275688) (lf 130304007577741) (lf 130304007577741)) (node (lf 1646791) (lf 9372062987713613070400) (lf 1646791) (lf 1646791)) (node (lf 59930565189677) (lf 8191201122429109239820) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 1946378253) (lf 3539315) (lf 1946378253) (lf 1946378253)) (node (lf 4094074917) (lf 7822122132363240767512) (lf 4094074917) (lf 4094074917)) (node (lf 14967038103) (lf 1071934784022142990) (lf 14967038103) (lf 14967038103)) (node (lf 2023651) (lf 8707754993589701623822) (lf 2023651) (lf 2023651))) (node (node (lf 35736342749209) (lf 1116978477548142603) (lf 35736342749209) (lf 35736342749209)) (node (lf 1548349) (lf 8486403079600620503068) (lf 1548349) (lf 1548349)) (node (lf 123709890928797) (lf 96765009854512) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792889672121417788) (lf 8781388857392947822624) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13490266265) (lf 3195139) (lf 9445624775231123537968) (lf 13490266265)) (node (lf 1384489) (lf 1144037459110920203) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268019740704) (lf 9297996777246626889772) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 61029808365639) (lf 6051171644292049518604) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1243039678521868306) (lf 3350935) (lf 8781713149551467921500) (lf 1243039678521868306)) (node (lf 131403519221927) (lf 900818891184865332) (lf 131403519221927) (lf 131403519221927)) (node (lf 1053962173398220994) (lf 9298276032309361573990) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9298226494919463764140) (lf 8707854071681992327180) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 88521223397517) (lf 3359103) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564857) (lf 9371657643955939688476) (lf 1564857) (lf 1564857)) (node (lf 15101239449) (lf 990890334647713818) (lf 15101239449) (lf 15101239449)) (node (lf 8389566517) (lf 9445804900524521013262) (lf 8389566517) (lf 8389566517))) (node (node (lf 106113677910161) (lf 878296496611885096) (lf 106113677910161) (lf 106113677910161)) (node (lf 68723839311901) (lf 9372062967922403770396) (lf 68723839311901) (lf 68723839311901)) (node (lf 105785658228184424664121374) (lf 891816085010481203) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139104664527037) (lf 891800692518862880) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 95118293082253) (lf 3260687) (lf 891816085681651772) (lf 95118293082253)) (node (lf 102266259734690) (lf 756690508969213980) (lf 102266259734690) (lf 102266259734690)) (node (lf 141300197630113) (lf 9298185928430976794668) (lf 141300197630113) (lf 141300197630113)) (node (lf 8121016393) (lf 8191048000041778364428) (lf 8121016393) (lf 8121016393))) (node (node (lf 7895918115861830975622) (lf 3195211) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362477615) (lf 1144019868133081152) (lf 4362477615) (lf 4362477615)) (node (lf 14966972615) (lf 1112485874379390988) (lf 14966972615) (lf 14966972615)) (node (lf 1144045712428351662) (lf 6493974567954688507918) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1302559) (lf 117660831580246) (lf 1302559) (lf 1302559)) (node (lf 8120639541) (lf 7822194192156302082076) (lf 8120639541) (lf 8120639541)) (node (lf 6241869851) (lf 990879885126164512) (lf 6241869851) (lf 6241869851)) (node (lf 2040055) (lf 8117360110635189665818) (lf 2040055) (lf 2040055))) (node (node (lf 8265006124671624741008) (lf 1135014320024813612) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 103916399665309) (lf 9297969747952281223198) (lf 103916399665309) (lf 103916399665309)) (node (lf 70925010329681) (lf 108857020432435) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358887647) (lf 9445732852826087604256) (lf 141304358887647) (lf 141304358887647)))))) (node (node (node (node (node (lf 1161947396767301638) (lf 140203773386943) (lf 7305703376888051138596) (lf 1161947396767301638)) (node (lf 15235063971) (lf 1116999921649516590) (lf 15235063971) (lf 15235063971)) (node (lf 106115557138589) (lf 9298185920734395400222) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010313249) (lf 1112510067527876678) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 918828891648401540) (lf 3227925) (lf 9445624781828193304636) (lf 918828891648401540)) (node (lf 1417261) (lf 864776900026302492) (lf 1417261) (lf 1417261)) (node (lf 9445602264933327044768) (lf 9298276001523035996206) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 827433) (lf 6493974566855176880140) (lf 827433) (lf 827433))) (node (node (lf 1253527) (lf 3211601) (lf 1253527) (lf 1253527)) (node (lf 11215908654132681343016) (lf 1135017066924834888) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16040714383) (lf 98415686582284) (lf 16040714383) (lf 16040714383)) (node (lf 7449976881) (lf 8191075022739054264334) (lf 7449976881) (lf 7449976881))) (node (node (lf 52231030448159) (lf 138551552508028) (lf 52231030448159) (lf 52231030448159)) (node (lf 8120639529) (lf 9297933718055750565916) (lf 8120639529) (lf 8120639529)) (node (lf 14967087323) (lf 1112518861070893088) (lf 14967087323) (lf 14967087323)) (node (lf 17249018101) (lf 846761397710192666) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 1543626759) (lf 70927023611969) (lf 990882084149657636) (lf 1543626759)) (node (lf 99517413499043) (lf 1135014320964337722) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523358271) (lf 8486403086197690269736) (lf 8523358271) (lf 8523358271)) (node (lf 6913024035) (lf 129749620490291) (lf 6913024035) (lf 6913024035))) (node (node (lf 927837191354310790) (lf 3277089) (lf 990900775847329862) (lf 927837191354310790)) (node (lf 12684992677) (lf 1008893187614048286) (lf 12684992677) (lf 12684992677)) (node (lf 127008023060679) (lf 8412670162993851039802) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726115) (lf 9445471633052583362572) (lf 15906726115) (lf 15906726115))) (node (node (lf 120409073901723) (lf 3277151) (lf 120409073901723) (lf 120409073901723)) (node (lf 864788446778294416) (lf 1135032460087623780) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 761941) (lf 792711603165724686) (lf 761941) (lf 761941)) (node (lf 8657707057) (lf 8707655914397899292686) (lf 8657707057) (lf 8657707057))) (node (node (lf 122606218043535) (lf 878294296783290396) (lf 122606218043535) (lf 122606218043535)) (node (lf 94905178124558541550665754) (lf 8486340029205837201436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 1062947929356861476) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114816699) (lf 8781650062872800903194) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 11342651527) (lf 141304224751841) (lf 846773492338098224) (lf 11342651527)) (node (lf 3154452519) (lf 1144024269602144328) (lf 3154452519) (lf 3154452519)) (node (lf 17114325151) (lf 9150368781461153497132) (lf 17114325151) (lf 17114325151)) (node (lf 7852564517) (lf 1062971569863491678) (lf 7852564517) (lf 7852564517))) (node (node (lf 1812127763) (lf 3359035) (lf 1071977664975962192) (lf 1812127763)) (node (lf 8707709976289488437388) (lf 864785696119324716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1486246157188972554) (lf 9150620998433449492552) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 68726792429613) (lf 8117459182130410602508) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 51131384569883) (lf 3449251) (lf 51131384569883) (lf 51131384569883)) (node (lf 846777897163571364) (lf 9150395792063801491480) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 15101255893) (lf 738675004706947098) (lf 15101255893) (lf 15101255893)) (node (lf 2056371) (lf 1062927584633421838) (lf 2056371) (lf 2056371))) (node (node (lf 53330676293661) (lf 878300893987373086) (lf 53330676293661) (lf 53330676293661)) (node (lf 33539064504365) (lf 9150539909450900865052) (lf 33539064504365) (lf 33539064504365)) (node (lf 8265136760400524181660) (lf 999895880608145456) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224768189) (lf 8117360113933724549152) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 900812294652559494) (lf 3547567) (lf 1153018270220681264) (lf 900812294652559494)) (node (lf 11342766245) (lf 1117019164512288870) (lf 11342766245) (lf 11342766245)) (node (lf 106115691323553) (lf 9150449846254446313516) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108016365720846502) (lf 8190993956846249820172) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5838675991) (lf 3547567) (lf 9445804944504986124382) (lf 5838675991)) (node (lf 16040452263) (lf 1135006071808557108) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 135802974158899) (lf 1695823) (lf 1695823)) (node (lf 8523735143) (lf 9445732841830971326476) (lf 8523735143) (lf 8523735143))) (node (node (lf 121508719730843) (lf 107212585435160) (lf 121508719730843) (lf 121508719730843)) (node (lf 1466535) (lf 7379454319987958022172) (lf 1466535) (lf 1466535)) (node (lf 15101141145) (lf 738678303241830432) (lf 15101141145) (lf 15101141145)) (node (lf 16712114357) (lf 8117288053041151606810) (lf 16712114357) (lf 16712114357))) (node (node (lf 106113677893777) (lf 1026927928699289640) (lf 106113677893777) (lf 106113677893777)) (node (lf 95507501207548606221221916) (lf 9150341752166807830558) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 140202699579551) (lf 103362079621180) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872513900345000124) (lf 990879885126402080) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1597573) (lf 9445881518900173848766) (lf 8707655926492527198244) (lf 1597573)) (node (lf 29140078338083) (lf 954870335466537012) (lf 29140078338083) (lf 29140078338083)) (node (lf 139101174472861) (lf 7822194198753371848744) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345490653) (lf 1062958375723958342) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 9961593097067773902854) (lf 3408153) (lf 1071960072789819452) (lf 9961593097067773902854)) (node (lf 33538393350157) (lf 1026906486611935260) (lf 33538393350157) (lf 33538393350157)) (node (lf 1859779) (lf 8265006135112823734324) (lf 1859779) (lf 1859779)) (node (lf 991305) (lf 8117288045344570212364) (lf 991305) (lf 991305))) (node (node (lf 1515673) (lf 3162451) (lf 1515673) (lf 1515673)) (node (lf 106114751783081) (lf 1117009265485086804) (lf 106114751783081) (lf 106114751783081)) (node (lf 5839167571) (lf 1062947927746248716) (lf 5839167571) (lf 5839167571)) (node (lf 8657952849) (lf 6493992582353198022670) (lf 8657952849) (lf 8657952849))) (node (node (lf 88521357615255) (lf 878294296514854936) (lf 88521357615255) (lf 88521357615255)) (node (lf 12416622745) (lf 6862999529118679597084) (lf 12416622745) (lf 12416622745)) (node (lf 14967070931) (lf 806241101328810020) (lf 14967070931) (lf 14967070931)) (node (lf 2056315) (lf 891797393983979546) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1171591) (lf 8658067553) (lf 1153011673150914596) (lf 1171591)) (node (lf 125906229469349) (lf 1008913531800387648) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228243487) (lf 8265096200508301541416) (lf 4228243487) (lf 4228243487)) (node (lf 15772475619) (lf 130849266335795) (lf 15772475619) (lf 15772475619))) (node (node (lf 10805715087) (lf 3227941) (lf 1153030364848586822) (lf 10805715087)) (node (lf 15906349229) (lf 1144001176435408926) (lf 15906349229) (lf 15906349229)) (node (lf 8486466154191170060422) (lf 9298276008120105762874) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846282987) (lf 8117360102938608271372) (lf 16846282987) (lf 16846282987))) (node (node (lf 981886983818403986) (lf 3441003) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 417827) (lf 1135043455203901560) (lf 417827) (lf 417827)) (node (lf 134155184283858) (lf 98415820800014) (lf 134155184283858) (lf 134155184283858)) (node (lf 111830139851395718072385586) (lf 846754800640425998) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8191210140627843104918) (lf 878307490923020316) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 138001528627387) (lf 7822284264148849655836) (lf 138001528627387) (lf 138001528627387)) (node (lf 12839492372788973043740) (lf 846775148047990832) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926889492573) (lf 6493992592248802672672) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 13490069637) (lf 1157564759124410592) (lf 8781496952580097933360) (lf 13490069637)) (node (lf 15503532199) (lf 1135023667417153620) (lf 15503532199) (lf 15503532199)) (node (lf 35738221944865) (lf 8264952087519248678956) (lf 35738221944865) (lf 35738221944865)) (node (lf 129757741858980) (lf 1153057309192093790) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 945853788618670227) (lf 3522875) (lf 1153043558988234832) (lf 945853788618670227)) (node (lf 61026184060943) (lf 1008900884195442732) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925325) (lf 9150621005030519259220) (lf 1925325) (lf 1925325)) (node (lf 139104127590605) (lf 9445624755439914237964) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 33537319477261) (lf 3187075) (lf 33537319477261) (lf 33537319477261)) (node (lf 1098981675319574692) (lf 6641539521041959993372) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711950551) (lf 846761396367941658) (lf 16711950551) (lf 16711950551)) (node (lf 9224480056518695862450) (lf 8707854072781503954958) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10625756967207516225564) (lf 963877533244899358) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570860077) (lf 8412724189696705167388) (lf 68723570860077) (lf 68723570860077)) (node (lf 9298167940976408625308) (lf 1062946277069520944) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224719085) (lf 9445525687243228184608) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 221195) (lf 3244301) (lf 9445723854422925869104) (lf 221195)) (node (lf 12416524453) (lf 1144050657881211000) (lf 12416524453) (lf 12416524453)) (node (lf 141300197728441) (lf 8486403088396713525292) (lf 141300197728441) (lf 141300197728441)) (node (lf 843877) (lf 5903651734897633214476) (lf 843877) (lf 843877))) (node (node (lf 10268893319) (lf 3260741) (lf 10268893319) (lf 10268893319)) (node (lf 131403384938639) (lf 1026922979286351930) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465167) (lf 806222408020246540) (lf 5436465167) (lf 5436465167)) (node (lf 69826438324271) (lf 6051225688587089690638) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 121508719730829) (lf 107213927612460) (lf 121508719730829) (lf 121508719730829)) (node (lf 2023615) (lf 9150341751067296202780) (lf 2023615) (lf 2023615)) (node (lf 1008923978503880856) (lf 846764694902824992) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16443547861) (lf 6936714446720102334490) (lf 16443547861) (lf 16443547861))) (node (node (lf 123705863905425) (lf 878300894926897196) (lf 123705863905425) (lf 123705863905425)) (node (lf 95509714816837451367415836) (lf 8412490003615593103390) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9371954918371161129118) (lf 1112510066856788028) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2089087) (lf 1153009474127659040) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335443) (lf 8658083965) (lf 8117414159328276348964) (lf 1335443)) (node (lf 55528894341157) (lf 1116999922052169780) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298023808194401697964) (lf 9297942731852075089960) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 141302345490593) (lf 1153030368271532102) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 96217938927759) (lf 3195163) (lf 8781641074365243818044) (lf 96217938927759)) (node (lf 59927477723173) (lf 1144000076923781148) (lf 59927477723173) (lf 59927477723173)) (node (lf 178127595274312) (lf 9298059832039456702516) (lf 178127595274312) (lf 178127595274312)) (node (lf 1925227) (lf 9445453618654073847820) (lf 1925227) (lf 1925227))) (node (node (lf 85232590831888008332066826) (lf 3178845) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97318390276241) (lf 1026938372449140822) (lf 97318390276241) (lf 97318390276241)) (node (lf 14698586323) (lf 1112519959240359948) (lf 14698586323) (lf 14698586323)) (node (lf 893009) (lf 8707601871202370748430) (lf 893009) (lf 893009))) (node (node (lf 88521357582479) (lf 900827138058944536) (lf 88521357582479) (lf 88521357582479)) (node (lf 16711688377) (lf 8264952078723155656732) (lf 16711688377) (lf 16711688377)) (node (lf 16846119067) (lf 891802890870874148) (lf 16846119067) (lf 16846119067)) (node (lf 8523833403) (lf 1062934181703188506) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 10134610055) (lf 70926620958785) (lf 9445723847825856102436) (lf 10134610055)) (node (lf 125906229436549) (lf 1135014321366990912) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575599) (lf 9371900844932887904296) (lf 12953575599) (lf 12953575599)) (node (lf 827491) (lf 140749501890640) (lf 827491) (lf 827491))) (node (node (lf 11879456909) (lf 3359023) (lf 8707863110767084290118) (lf 11879456909)) (node (lf 130304007577765) (lf 963862688898400296) (lf 130304007577765) (lf 130304007577765)) (node (lf 598087) (lf 9298167925027583557696) (lf 598087) (lf 598087)) (node (lf 1941613) (lf 9445525676248111906828) (lf 1941613) (lf 1941613))) (node (node (lf 18143888236557) (lf 3359091) (lf 18143888236557) (lf 18143888236557)) (node (lf 1466531) (lf 6641530511643681980440) (lf 1466531) (lf 1466531)) (node (lf 14967038163) (lf 1062947927880466446) (lf 14967038163) (lf 14967038163)) (node (lf 2007251) (lf 8781496933888400261134) (lf 2007251) (lf 2007251))) (node (node (lf 1318945) (lf 1008913529384468508) (lf 1318945) (lf 1318945)) (node (lf 12819325083) (lf 7822320292945868685340) (lf 12819325083) (lf 12819325083)) (node (lf 139103053766869) (lf 1112497971423395888) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792889672658419804) (lf 8117306070738196004896) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11342651537) (lf 1157564758855778496) (lf 8191246178216592326704) (lf 11342651537)) (node (lf 15503581351) (lf 1026943873429831776) (lf 15503581351) (lf 15503581351)) (node (lf 96718788228421268288241712) (lf 7084387488397454164012) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892455) (lf 1153052355081388083) (lf 1892455) (lf 1892455))) (node (node (lf 5704687641) (lf 3277117) (lf 8707863122861712195676) (lf 5704687641)) (node (lf 11879702671) (lf 1144008873016803372) (lf 11879702671) (lf 11879702671)) (node (lf 1794243) (lf 9372081013107238862932) (lf 1794243) (lf 1794243)) (node (lf 1135037413930598572) (lf 1071933684510752780) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 6241361933) (lf 3416479) (lf 6241361933) (lf 6241361933)) (node (lf 516119) (lf 7895918118056491204636) (lf 516119) (lf 516119)) (node (lf 16711868569) (lf 98416626106394) (lf 16711868569) (lf 16711868569)) (node (lf 8121131061) (lf 8781650056275731136526) (lf 8121131061) (lf 8121131061))) (node (node (lf 123705863954589) (lf 1116999920575774750) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723839311925) (lf 9150620974244193681436) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825498701855) (lf 1153019922709741616) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224653501) (lf 8707709967489032486944) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1206988891270258698) (lf 3162383) (lf 8781713125362212110384) (lf 1206988891270258698)) (node (lf 15772016813) (lf 900803498022076440) (lf 15772016813) (lf 15772016813)) (node (lf 106115288670369) (lf 9150539918246993887276) (lf 106115288670369) (lf 106115288670369)) (node (lf 991335) (lf 7305604284502109274124) (lf 991335) (lf 991335))) (node (node (lf 10671546503) (lf 3211591) (lf 10671546503) (lf 10671546503)) (node (lf 26941189365801) (lf 1008911879311720512) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449862223) (lf 806234502648332300) (lf 7449862223) (lf 7449862223)) (node (lf 1144045712696983726) (lf 8117261024846317568014) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 8117414157133615939724) (lf 107215269789760) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9076653869361316282518) (lf 6862963500321660567580) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117015867118911640) (lf 98417028759584) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 1040503) (lf 6936768489915630878746) (lf 1040503) (lf 1040503))) (node (node (lf 8264866511433774596240) (lf 954870334929666092) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115557187741) (lf 7084360459103108497438) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332690051153) (lf 1071960072789655603) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358985967) (lf 9445723845626832846880) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 1155205) (lf 70927023808609) (lf 8117459195324550135844) (lf 1155205)) (node (lf 10773348927599370608674) (lf 900827140340645946) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 9298023808193998979228) (lf 9150422822457658785832) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17248821409) (lf 135804450734160) (lf 17248821409) (lf 17248821409))) (node (node (lf 783713206245908614) (lf 3359007) (lf 9445732868219250393148) (lf 783713206245908614)) (node (lf 11879686309) (lf 837756401773658142) (lf 11879686309) (lf 11879686309)) (node (lf 12027664488512367419398) (lf 9150593965840568942644) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 7449960547) (lf 8117306059743079727116) (lf 7449960547) (lf 7449960547))) (node (node (lf 102815008792731) (lf 3293533) (lf 102815008792731) (lf 102815008792731)) (node (lf 864788446912544936) (lf 1117015862554853472) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14698569875) (lf 806232303759261710) (lf 14698569875) (lf 14698569875)) (node (lf 7315529777) (lf 7305703364793423233038) (lf 7315529777) (lf 7315529777))) (node (node (lf 122608365609119) (lf 1116999920173121560) (lf 122608365609119) (lf 122608365609119)) (node (lf 9150449853405299277976) (lf 9371756723147742019612) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725718605853) (lf 135800692539428) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599003) (lf 8707854079378573721626) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13356032135) (lf 141304359002305) (lf 8781713118765142343716) (lf 13356032135)) (node (lf 8412526037914533249156) (lf 1026930679290298440) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819325087) (lf 9298194933431208296488) (lf 12819325087) (lf 12819325087)) (node (lf 7315693605) (lf 1062970470351863900) (lf 7315693605) (lf 7315693605))) (node (node (lf 1204243) (lf 3424565) (lf 9445795924111591833670) (lf 1204243)) (node (lf 103915460010125) (lf 1134999474738790440) (lf 103915460010125) (lf 103915460010125)) (node (lf 745551) (lf 9372081002112122585152) (lf 745551) (lf 745551)) (node (lf 68726792478765) (lf 8707709956493916209164) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 4093878299) (lf 3252619) (lf 4093878299) (lf 4093878299)) (node (lf 7852171301) (lf 6641584554839210524696) (lf 7852171301) (lf 7852171301)) (node (lf 14430036119) (lf 1112519959374577678) (lf 14430036119) (lf 14430036119)) (node (lf 2023635) (lf 8781541969884674048014) (lf 2023635) (lf 2023635))) (node (node (lf 53328528793625) (lf 1116999920441557020) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738222026805) (lf 9150485866255372320796) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218653) (lf 135801497845808) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852565098911132447113276) (lf 9445471644047699640352) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 756688309946728580) (lf 3227907) (lf 990888681219424304) (lf 756688309946728580)) (node (lf 31339370061861) (lf 1144037463741677664) (lf 31339370061861) (lf 31339370061861)) (node (lf 96718788228420168508112928) (lf 9371783753541599313964) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 131407143526599) (lf 6493893502061884063756) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1243039680132481042) (lf 3375425) (lf 9445795936206219739228) (lf 1243039680132481042)) (node (lf 105015240155279) (lf 954862086713409588) (lf 105015240155279) (lf 105015240155279)) (node (lf 15906611405) (lf 9372081032898448162936) (lf 15906611405) (lf 15906611405)) (node (lf 1135037413527748780) (lf 8781641047976964751372) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 103914654638235) (lf 3383707) (lf 103914654638235) (lf 103914654638235)) (node (lf 1515687) (lf 6346436651858344083484) (lf 1515687) (lf 1515687)) (node (lf 16711852233) (lf 1112511164086730778) (lf 16711852233) (lf 16711852233)) (node (lf 7852433461) (lf 6051252716781923729434) (lf 7852433461) (lf 7852433461))) (node (node (lf 123705863954577) (lf 878300894658461736) (lf 123705863954577) (lf 123705863954577)) (node (lf 33538661785629) (lf 9372080982320913285148) (lf 33538661785629) (lf 33538661785629)) (node (lf 105785658228184424395685918) (lf 891816092325429308) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 139104664395965) (lf 8117459193125526880288) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 112710479126669) (lf 3293455) (lf 8117459208518689669180) (lf 112710479126669)) (node (lf 128654538801314) (lf 774704907478728732) (lf 128654538801314) (lf 128654538801314)) (node (lf 7121298999747529801888) (lf 9150620983040286703660) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8121016361) (lf 8707556834106585333772) (lf 8121016361) (lf 8121016361))) (node (node (lf 1253401) (lf 3244363) (lf 1253401) (lf 1253401)) (node (lf 35737416605737) (lf 1008916277358231624) (lf 35737416605737) (lf 35737416605737)) (node (lf 16040714439) (lf 1112492471449255948) (lf 16040714439) (lf 16040714439)) (node (lf 9372022478413690945710) (lf 6936696425724523053070) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 18144022454287) (lf 123158389719136) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362543145) (lf 7895981168451274506268) (lf 4362543145) (lf 4362543145)) (node (lf 8255168603) (lf 1112510064977739808) (lf 8255168603) (lf 8255168603)) (node (lf 2089207) (lf 8191147086930162090010) (lf 2089207) (lf 2089207))) (node (node (lf 8265006124671490523280) (lf 878307492130979886) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 139100906021045) (lf 8265042151815214858270) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332689952801) (lf 108863664291910) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304358887615) (lf 8781713116566119088160) (lf 141304358887615) (lf 141304358887615)))))))
set_option maxRecDepth 524288 in
private def p44414 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeea468d27911a14a561b0847e912b225406e894f11054a4e35a874ea523042c0fe528f85524a361028282a5171ac4140528982aa0564768527b852249ea943c2c705da4a1635891d4927324e439748d1898612fc46851f1a3e22ed2941c0130479493617686b124994a061769202a4ff04e473c527d935e137293dc287051247fc81548d187da046488288d0a4f30e8493a521789d213cc86884e7242d49de27984e909ce1ec490b90d4a4eb0bb490752738c7a44b2938c175010922164a88884a4df0db423f526d888e2032935c3a107cd49a60708887927e221a933c895129e23a2932c205047d498e35a92618d661d3a92fc02f0152028a92ec2ed2421496e3fe9204a367161c8d95259805e007c0548062a4af18642e548a991ba22a292ac4dd24a71abc356874ea4a306748e9524f889e073a926c2850026029a925d0b9215a13dc85450b989da13ac85c5249834a05c28f9c19523e5491e31a833b0481491600c84dca4870e8414152418b2604b291fc20b0509474e30b91d2a47b1cd43a187eaa4771ff437d49a5934a07744d752398ec21faa90cc023243148de26e9235891e1d3a919c6b124630aa48a1522f840a09f2916c205047148960ae92250109234e4a888d2a4570e5423f52298bf216b2913c39309014896266812aa32f130c25f9196a447002c097522189b60a1290fc2610c7e086a903c023040a481a90ec5930261486e49988d690eb237443a52198552022a453c933114d485e01780a92385485635891d7850a475c140521392a22462908c6b10df5483e358828500361372906c0ab24170bb405252098d621372903c2a90471481630985eea40700bc05352018b0e1ff430785eea3ff0bb48fec6b1228547ee3b587e4a3f300bc05480a0a3ef00bc05780a0a3eb1ac414251f38b2604aa8f8cc6900fa2bea8f7c7830efe17ca8f6c7830efe17a28f5c4cb099212f489e51e9817e479e102801ca3cb0d9c3a58666a3c705b40ff51e18166477e17180a2a3bb0ec409651db8c7e087a8ecc137237a030c8c8489b9266226a8ebc205058d47561028284a3a71ff42f747c78f8e1f4c3a751d1854e473e102823ca39b0acc18e446b88d611ec1bb51cb8996472619c83370039471e12e8064a38b1e1c3a751c385da028a45dc9291175470600591bf89c6022a892c4df224946f6035814900e524c60cb819b06ed17c649489308bdb17c426985eca377135426d85eaa2b71dfc220915a901b1dfc40651b98f221ddc40b86eb0fe546de199838f069546d674381451f8d46ce30885ca9207240c26351b191d6241a8d7c075235b14348d5c87511ba24328d4c43b0901469e29185c4a34b05447be43a7865a044c1d351a3865a0e9a8d0c36106ba06aa8cfc8df12bb257c4ae478d8efa0e6c3c6519d8b02062c08b519b86da121a8ccc1e70909465e0618116a32b462403a519390f223ae4a888eaa323045c8c7d10510d54636039918b8926462643a88dd11e5461e1b881aaa30b23e449f887a91cb2394473895a917f251c45f48c792be231a8c1c24f0cd146063be878ca2ff1c9c38e871121a145f60858060a2af1df48ab517b8a7617aa8bcc10b03f145de295874ea2eb1df41cd9156a2d3111437c4911a2d224428b9c76d069945c60ac8e7aa2df1dfc3cd8808a2db3a2c25a8e8ca2d70ccc204838b0eda0d2a8aec78122b945a64af89409297238c4a2c947128925263b487e690cb040c432894a869f0ccc1a748b3916624d44a441b186660e2c1a541ad835a0db40d85167828239ba8b2c86d22c72544452486790ce23928b0c6290c9945668ac81029123251c448515f8efa1d8c8ae835f0f1924de3be876707221e32434c869126e1cba8aec6290cd1456e3d3880c918321a44608358a2b322444a388e2a2af1d843c651558e8e0dda8a9c79b0e9d45463b8834c9127042c032486590ca224a8a7c3350efe1e9c3a7434986660d221a6c33306994536214914b8f260e9619683a4a293257c48851478f36202a8a2c6ab2287081413f4889911203728a0c20304b5222647787ed926622223f4c58d02550d1e19983468cab1fb439987e88c9f1e0412986310ccd122632787350ca91216244835d090944fe3b7864c88f3211421d880c88d311e42348376a27b14ec255513b8586138c011808691db24fc476513986d61202256c48b095944de15a8086917324d445c5135849e19aa899c2570c52199a898c0a10146018c03080f908860e6487c512f85b21be2896c07510c321bc43088ed092944ae438912992662472893c6450929449635584dca2471a9426e512191e222c649488b0a23f163c3a743ad875a064c094511d859e024288dc2b10db544662c984dca203440403ac06b00e902460368090a22f0984321821aa22b0b5c051511380c601841cc8272a2230e54243510f8a661cbc4898957127123d64a788f4917b0d041ac88bd12be2302886c26d00c5442e0158090a21321ac43bc94f10ed441e0828376a20b253c44a5103912e254443c5101843643fe43788af927e22ba87ec5a10eb61eea87dc50f0a6543e63c0824f06ed43de22087a7077543d628380a684630894118801c88bb10940e0845ca1e71dfc37890f184ae19b2877c66f0d0e30f2876c24f0ccd03c62a280f10aed129e12784a70cd143ae03e81e302f543a61bc83bf08ad) (q (ReplayFast.packedGroup 6 0x13cc83e49558b0e45ea4a8c02f2261253e39d9296928f01ac8c6493f80de4762078c78301e124f6283929e9277140c8e9493980de467249ac4fd22790ea619683a887470cb41d145338ef614ca3fac77b21f51e163ba87848a6b1dec29a47778eee1fd23f9c7770fe50476037811c822b01bc08a411b80de046a08cc06f0231045e0378116812701b4049434186560d0204ac06d0129023e036808e91fb1084874407380d601ca03cc06b00f1231647e88c4925f141c92e49298a0a4a92491c03523d523f627490b891cf140c90048cf91ce233a46ec94711f90d664a3835890c7237443148db91ba236a44ec8dd1139222e46e888a9103237444048c392a2230a003c951000d22b64a888ac916b24d445a490f92ae24e2480c95712a923264ab88c8916f257c45b489f92be227a46cc92911b1217e49f885e91f324fc47c4513929e144a42ec94f10b9216e4a7885a91ff253c491472f927a1cba47ec93b0e5d1a8e49786a28a27243c28944c79202131a47dc8ff098d230e47e84c690bb23ec263435991860d62003c85d000d218e431800690bf217c003485b90b6001a885c4f500da442a8dcc4312371460e3c09182a28f1dfc8a344798efe11e2899c781226544d63c091348963122c25844a9891612a2404c77f101120463bf881090171dfc4054521891a1482407c77f101d033e19c80ce86970ccc1a546698f0219a2878c78121e119b63c0866c8ccb1e0433250ed8f0243b2333c7810ccd19ae3c0866a895f122c25744ab891612aa319c48f0c65129e3c184a68a8b1e0c2a250bd8a0e42f23a0c74123c945161559144a59f148c2e352cd816624ce01d85012229249e4998926a32301ac09e80c3232201e213cc01704f204ba965c29f22854b2625e8060a58f0a7c11e52c584721dc40d852c389fe1372261c58b0985479e01091e6a58309c41348193257f063c1bb52bd8c5a007295dc4fd22f54ac6138826912624ac40fa52b98992134c2e352b585324ad480a52b7816606443f481fb002203242338477013e0b6e16d8376a56b0a1c95a528183224a0295ac2d7040a09f48a184d50d6a0eec05251df8a0e477a958c9310166119c1878377006e027a957c47724ed4ab614c864522594a763d08282a50f05f40fb5277806249da940c13d1f0d49fe23382e1064949ee010826d239d492e05a924aa4ef00cc1bb52518a06161c30885eaa49713840b59217803e0212905c20522fd48160b087e880d30b2413f406780ce0024034517f8d620b6413f42438f6a16b203bc07704864234273907d09e6423c38e909109e24944845424389d21c7c841423b8486003411d50bd80720bbc0514c6b8ed21faa46bc1a106ed130e2c4874e80ef01dc26188d709e2319e38c90ca91af130c468c7192155231692584f109e64332261c4e909d61c7c85b407789ce23140ce84c3256a13a403b80a509e60bb48bf44c389ce01dc462819d014a4ac417684c2918b481495a84e918ce052c90292b509d213cc8bf8077118a2344273925c91a313a4279917f18ce113c17a848511a2195457d48d1900649ec633844f05ea12142738587241605f40d283bb11a2138494e48c5a40a4ad403b88c509ce13a4279925d22fd231627484f322fe49ec633844f05ea12142738803241606941dd929d24ee485a436c10f00bd130e95690bc87db0fb40a7927e87db3a340a18f6482ef0d6447388c480ef0bd4261886d02ee02ac9028655256a13a42799281251245fc957927b256e4ae494383a107da235c499887100ee31aa95ccb8703ce31a295bc4e908a24ace38c90d2a40b139c958920524a24ab291cc8552472215a902c4e724094ac627384e9240b494485e417790da0bd42739205256a13a42798c6722fe113c93d9281255e054c242865518d205dc03e8bb4a55f1ecc3da90d2a503431438e90c882ef121494081a502ee2de494390f724b94816273920524a31ff492e489792a2225a91fd23f028e054c7b2523f9fce04e47c95205a55e48128b1c6b3247d24668b18918a40b139c85e87fd24a2481427380972421494627384db05da1bea926c3a102fa4932436c86d256a13a438c872321a521b6273858710da494495848d1a4f6139c959871d11a23e5a959c4e711a23e6a8bfd17f21a921b605492b709d24acc633886d029e31ae76a871d1db1319e7f5871d1fdd21b617a92b3090a4ac495b84e924f6139c26187191fd63b54869844f00ee21cc436892912a2236445292b9104620bc41983ed07424a1c6348c6b18ce200c3b087e4a573493c0be9280a5674ac427392b2a56f4ac427392b525671ac495952b5a56a42ac39390bea56b1c7438f90aea5671ff490080970df54ac685e92af89d24ab6279871921a142f695690ab09da42f2956c7070e3e42b293ec45524f94a962c981a525494aae9558e891cea04ec75d52aba55604dc0a88f88a5573f540a28f62a55325444364ded9bda37bc1bb52a7891a137287bc33521ed207e5178a39103e28d248ec91d126623ba952c12b254700440504e7da5463b6c0a38e7ca547050c0ad8f9c8f4b1e94406427784ee1372950c2e906ed4a7e3ff82f10df54a5621c929503654a769438ac687770cd421f83baa5334a640a7813902a639ea94dc2ed21e94a6694c815b028e39ba94cce8f02863d9a94bc7430d5e19a437f5279866a) (ReplayFast.packedGroup 6 0x3ae4040908d0d7e131400f80b501060aa480a864525e223bc89492db24b931f605c82a32632003404146bf810201b484692ef21f6130475c801f016a020c15182a9208e405432292f111d24bec42e46bd8e3a4242040c33f099e1334977859b21f6130475c908d026605740408f870afa030c293917b0d7a1aec97089390742422c141928f1276082c80a90910caa19143d78c7d18f21dbc32946bb8a4e226488288ed122e4bc435d85ae8d7b149c35f86bd263b16bc48e92f0a2f7423487d92ef067e133c09984c11d7202040ae8f872636411c061807f00da13348bd889d12721c74845893b21214c6e061857d05b24b2c14090150742191408d9317a4ce4bc297dc71d25f51a6e00880608a271ebc848433fa1f6130475c9317211a4bbc87d84c11d72378c6f3806d003e02d404280870266057415485271f0e40542be80c30c8a4bc447488ef220a21743f6912925c224e408b869b0d3a038496d85af0856422c19f87af074a424446587fd11ba17b42988512a6330a8c8bf52e7a5ce23a298bcf2f0a0e483298ac0b925a544662819118a62709cc02f5311806a0072251c4a30cae1bd2987c0c30afa01b498782c9012221e444b800725c20804921530f84fe0a0410083a110be226408d52ef89823ae49259088a263030c08b50fb89823ae4846908f22623cbc05590fb21121c1c82392ef211e423438390470e06424423e91311e5e130475c80ab261e423c8468707208e1c0c848847d22623cbc2608eb9015643ec844869902ba3e1c037857d0186240c42e888b122e4b6c29381fd01fe0372985c10b00cd4c060119300925315f42bd8f871252422a87dd08d21f6423a898d08d211e130475c91310e0e411c05c92ef09823ae48468707208e02e4381909108fa4c2c987c61f03f54c3648b85aaa6174234898806d0d32130475c815d1f0e15f4293885d11d2245c97886c10b5d4c2693b805ea6030aa404152ef8546487a905c06d09823ae4143921f003e482c041521f8266022404184cd001604ac0a08f86a41742342608eb902ba3e1c2be852710ba23a448b92f10d8e16ba8bdc9030af215f47c3815d0256002c0415131a11a422487dc70709823ae40b5908d208e02e438190910c3a11f40fd44c1a11a45ec84490fb09ce44c489e908f09823cbc0ce908b09e241f401d91e125a5130689e908f2416130427c908b032a3e1c0a2921f00f144f627b84fb211606747975131a1f645ec844908d2262423c90592e5211a43ec898908f22f64224977913d1e5d4bbe898908f098213e4845921f8e32411c43985f124164bbc31e86c8a2631c1c27d904712ae3cba87dd08d22f6422487d920b25ca43ec898817d22f64224435921f1e5e06740c8908b1f0e15ec980513da54a4b4a898d08d22f6422489892e521f642348bd908910e244a489e81570d7213142d693072116140c34b87150e32424482387fd05b21bea983c5f50bf2424408592d3260b11f4975c0bb03f944f6035908d22f6422487d886b10ba4bac89e530385aa0dda980d17b21120514846807100d6441497381190d320e8484782ed23ea141c90a801323c14bfe37f85ed25fb195c29884a2a5f74bac84852ef8f5e4bbc30b9090a5d315f408c521f82fa21ac43b88712252441443988b1211a482c8bd908900e2055c97490470126023c1648003005641f490a83a125c23e1c09290e9243e4052974d20b25b2055c0be806b1bca37a405d92e9098a46447c382d9032a063c84591e525f242443d79228a5f311f419252f7919e2592905c2932416411a97ac00d04fd4bce2c9893aa5e3149c24c52ef8f5a1ebc848847d25db1ff442a52db8bea4b6c2d652eb8af215ec49d908aa5d34b9c7c38195211615ec42e52e78afa2172972c15700f14b8e1ac8962a5c315f496fc0c302354b7632c84a0a5b71ebc30f9090a5a30084136805ea52302ec948406980d2442a957c467255d4a7e29885eca52f1f44929517b8c3645ea87dd0fb211945ee94f917b211a1c0484792d324164a5c05d8de51bd207fc076810925b2479496852d982fa067c0c9908b1f0e4b5e2c09190a5ab4abc02f52d38e32411a905c2870532482c80a529f8c364a7a968c37705ba0c9295ac4ff09554a7e8468719253d4a9605982e30a0e029294fd08d22f6411c05d81fb252f11f489e525d821607da85cc19121723e1a900c4d504fd47ae47287baa3cf140401d80a6a3b3140c27e908f20fa474e167910aa32f062c49c918d8002023a8bdd08d231a1c640b08f870266411c8cb917b1e5d465e7c380b312ae4ad485c517b89ce13d427c907d211601cc308858710d644148cb817d22f54636846871902664234898807910d644140b08f870186411c05d91d3231a3cba8e9c13302c23e1c846913100f221ac88280c31272422c2c38611208e02ec6f28de923b2474c0cf81d50332479419282d921f54796134827106ed474e8e985eaa3b304cc0b08f87211a44c403c886b220a030c49c908b11ea14c48ec853b20f94766015849f0cf2128a8e9d08d0a0643ea8c6d0b923194676280803b0141463616b80a5013e13542828013050a422c1d08581023544f638a9090a2630a1c14c8293202a411c102917f21f71c04847495589fa2552874c0350916479a85cc17d033a46444afc5812115255e27380b3014a0284171803b211e))) (q (ReplayFast.packedGroup 6 0x13d4015810b0c3607dc0ff817d08ce11f423b9277275a4b4480a930726ae423c47486a510ee23d404a93af89420b2432b86f8a75b00ac27a807709be020426984d50b96171c3e48523092623a443b88f5012a128416486570cb2423c281880d0ded4eae2c69124a7531db436e53a789861d3c35484dca74b1a245b753a385da0a129d0c15700e54e7e31a8494a73b230c492539b89e64c1a9ccc5390a414e5e2cb83b9025d4e5615286d8a727161c2c6908b1f0e4d8e27c9362a723005c11e538f8d4a4b0a9c6c877271744f48855389894246148855387855608f29c2c58b0b1a49e29c1c2c927031aac152827ea6ff000c880410d821a07fa9bed36521114dee1438074a6df137c325864926dd4de62ca874ea6ef0bb48a2537589be1b549b9c7db254f1f2426192a70e9d4dc626f85cb0b8e1f6c3e485230a56124c3a788e90d4e081c47a86330cae12829b7c4c30b96171c3e49176a6db0204059892900d6441442e8081125201dc34b82a505ae0a0413f83a10026027c0be81911f0e051408c536b827a44c29b4c6a5056e1b629b3c7e91f0d4d960ab8527128d4d8e0c5808ea6c30a1c9afc6ab0db14d7615586d8810301dc040933f89c6007c05a84c18562021a253c50723f10206253813300ee3ae403c886b10de4414476933f010240549ae8f2f09824d14844535d9d72129c99f80af217246729acc52701b94d1632192f08103122c35581330556451410290e9050602fc09083a1087a3e1c93c811b0f5216042be908b0102422299fd07d26ba3cbc017933f20fa3ae4253813300f221bc476935920fa423c9ae8f2f00ee4c549a2535d9d72129c099807910de23b4435887700ee4d6e88582c9228a4d669ab90148d4723743515357896e4d3299fc50705da4cfa9aad1e500bd4d4e3e7874ea6a3137c9a7c7d50da94d363218494a697149c249527f856e49fa9a4c38d0ee60d2a9a3c61f10b116d62dd85870b1616d44088854a68b1c34823534390b2215c9a0c79b10214cfe05181d3014d4cf622087a710214b7627992dca67718a433353398992135436c4037814200dc1bb53378d4a1b62253c077050e129c271801f016a021a999c89b098d4c9e31a86d8894f01dc2538f2f264e4cc4823914505da1c348475331804202bc017826d265f042c02f5327894e3cbc75c828700ee405414590470d560b5c059828104fe004c105809f014606441dd84c90e664cba98ac2d72289150e1c6834a894f3ae414380771bca37a42a186a5262a0a2c823917f05b2005c009800d0416082414080bb06420c8c138846703aa11f40f2837700c203f425386f90dee140c8ad531580ee1a941438133202a01cc4359145040a21dc88282c90506442c1d0907d21d2130405f812121123e1c96ac57d023549fe01080bb04da0c8493f832705ba441c96a45439d724c5480a828b208e02ec75c9315202a0a2c8238287211e4054991907d006a01dc35581331bca37a432193270016003413f828305a60b54998908902f24bc4293811f11de44a48839333061e47940fe85430bea422c99ac57b0b55441e0849106a66712f403345438a8603f2107c0e1041e216a998c4df02c249e43998743265f1e84996c6510db94c9e75c908f264641f43218035264e1254099932b91e64ca643a80728983122c099807702c23e1c061893909814c9e259917ca64b21ac039532389f600ac983c643096e4c1a990c8f511d14c7e29f80fca62b423c27d808d050e04cc03b931503c601cc435886f0d564514102887711da0b241418091087a02ec010802505e6093411e80650c6a12cc24a5315a11e13ec046828700ee1aac8a28205050610f498a826d2637099c1795315804208f411c86350c9646dc02f8067004a00d4259907d260f125432c88e911ea128296dc0bb064544f61649144929f10f493c410588fa185c191832705aa47940828199260913068458587010313f48924077a11a130475c93150102139c4a7807698fb4c5c977495780460ad4041494f810213ec84784c11d72253c8468c7d25a5253e04084e7129e01de7978077227a0674847908b05da13c4051803b20f901de03b8080929f020427d908f09823ae40ae8f8702664b6c844908d25a61ac4151931a80ef255c8ce8077208d1aee3fe85e88103130475c908d01021aec797819101564c1c34b8699211e141c85e82ed0146004c01d8285077643dc4a75307a5b6422435d8f2f0102067484581911f0e1604037817d25f7131c44d92ef8186050408b52db8982492c75c525d8f520eea35dc4c11d7202d435d50fb86ee03cc07b801c8d774bbc84684c11d721aec00f8083050e0a8c1549047202a191497888f121f6487e458920d8006445a87dc08102fa23a449dc877011d1aee04092ef12764234036817d09823ae409990fb113a1aec481517b913621f404750fb826605748988f86927715f42bd8f87032a422a35fc879011d0cfe30d85ca8103130475c90fb067e1324040920d1e5d167e1b582728103130475c90fb010231f4823833f099a423497785270d7e45ec90f859f0552131480a864525e223bc894871d212224ec845925d211a4c1c2d4525d8b4a122430f8b1ca4171dbc297517b898202d475c459f8d7e01b484692ef09823ae4905921f0552405432292f111e223a42f8885d0b3e1b2235fd2ef0982) (q (ReplayFast.packedGroup 6 0x34675c80d1211201dc7e9815100e621c489488a710d623fc43b88bd1bc6379c48a93eb20fa122c29a53f5a1124d6e25b9364922b01dc7e9815100e621bc476886b10ee12f49ad907c917b3ae403b8fd3237a3ae403b8fd301a242240a8908d117a41f49fa848b1bc6379c435887110ee23fc45391290a6b00d449a908b09f206142fd857b280a176c2ee8093039a073c2d58029004e10c41c0850f02ee245429a541b8afa05fc8bd8116a72708241bb5367802608fa45ed08d1d7201dc7e980d1211205449fe40d180ee034475c81491fa5034675c88bd27d6034403b8fd300e621ac882887709be41f42458de51bd24d9c0128001126a422c27c81851272024c7c382c90b1a4e3c84782cf208e1aac152827f0502003410483b7272614fc32784aea72747941bb810f00c94e3e245938ea6cf137c24580771fa64e4ca02908b09fa183429d85eb26ce50660be808ea82f06140e65413a80a0734a08c8a710f922f675c80771fa6052445e540b8202072c1bc80da917b4fac83e848b1d720344846940b004a24d4845800100ee3f4c039886b09f2061443b80932822009c01480031d7201dc7e9807310de23b431e849910e2229c443808d1bc6379c2949413202a505407f81cb01b6108c1bc88bca82b0084030806504da02f2a09c63d05321a4c880541180ee3f4ca07c14927e5503601f8376a81701dc7e991bd00ee3f4c4358877280a422ca04c48b006a24d2a02c4f92809501e06180dca80b06140475403891e4dd2a00c5370a414ffe0a493fd896e4fca9fdc02b09ea05fc09b93f9811e4fde8848072a7d73ae425b93eaa58f081496340d1897a03429f7c6a522314d9e27384fb09ba1a9484740d19d724fe483e93f7211a12cc03b8fd327de00ac27a80771fa621dc068808f003205f40bf9366a7f341f401584f51d724fdc84684b300ee3f4c099807310d621dc47a808f2726127c0be81850a62422c068860d09a217aa068c4df01a14fde03b8fd302924fd625993f38c7a4fc64308072a7df21ac8de53eb805613d403b8fd327d621ac43b88f52216023c25082c9030a195c32c908b211e4fb628186b10df14fae03b91bd1fa5034601584f500ee3f4c43b88f5011e12840bf81850cb23e1c845908f01031ac488c40778102034403b84e327c14fa613f8283049a4f9e21e82f2a7cb17e42d453dd89c64f729f1c27f001a022a9f0c01f016a02129efc4e30586008c04553dd8562022a9edc4e301720af404453d9a3124bc29ebc07327ab1fb443853d3910e22629e8c28b00e94ac627f84fd211e422c16792d8a173062c8c84929a792442a068c10b01a202bc01789291d7202046f28de900c2019c01090152562411c14590b9013e07d412693cf872609ca958c0af2561034608580d0a6fb0b4c13f5371926a422a96cc4f90316024a4afc2230039034675c80d12112083e0ab936500e621bc476868525e103467978eb901a2411c040807709be083c80a8643051609848808075000621ac437887711da186c9c992cf0931083e7978eb912520084107907d006a0194137808100ee37946f4861b26de257c291852d0a564f1496c807510de23b424993618d0a126296cc2872781257e26f85cf0aee1f548ab420f896e4dc2068c9290176019c13690150c8609c475c806b010201dc1a392d92112055c978852711d223bc47987ed10ea4b9414386ab12be1324068907d006a0184256800d22fe09fc87691330e921cd42978bc281a312dc0158b3b17260344107495f80ee1aac49480bb00ce02046f28de912be0184006827f05060b5418791e50db607d40c787a107754b6649480811bca37a405d806704e2186c0fb81ff08ce11f48f280f90aea15bc3b2918092bf24a405d806704da40541388eb9010201dc6f28de9004a00d493b907d08ce4e6c0fa908f26c24b62494c10b1d72257c844937d015e12cc040892902ae149c24988e911de441489485ab0bea07dc0be819125de3e1a9b6c19d0a0a47da940c0af0a0e42f449891f6a3c302bc01791c38a0e470a4afc10b1d72257c823937d015e12cc0408de51bd2478480a828b0c861254479887500f24a04998c61b03ed4786057802f0042478402f52b78c3a172a8f0c0af005e099c1378931013e07d40fb84370c3a12024afd37d005e12cc75c9331202a4784847895f2112190c25e849520fa23a4279936c92bf4df499890151d7202bc2598643092a23a4882861b021602046f28de9256e07dc7c3817d033a257c9b551e18a0e47829d6c10b25a14df62598eb926fa12f49d653cd85164f2e321912ca79321e49e3d2a900e94f1635493c38d4e1d3a9e0c4df0db14eb67978eb9275a411c259907d26e240549dfc28b277b46549ab53718c3600ac27a8077010237946f4913d26de442c9b888790b1a4aa47c393bb827a01ca9d6c4bd27594ee63b8834ea76f08445b453ad89663ae49d693b7202a190c24a88f310ea23a447a90891e5e01dc83e84f500564c1c250908f0cae4b943529361099244ba9dbd08901763cbc25980771bca37a401082b724fe09b484793b720fa00d49688109040a4ec29dbc4fb004200ac32c84a1040a23dc11e88eb0c6a4bc29d6cf2f097a4eb29dac0c3027a24e29b0c6a5050e4d8436d876922fe4ece1058650a76308e411e864b06954eb605d84b3010201dc6f28de920fa) (ReplayFast.packedGroup 6 0x4d2c48e933485b7034401584f505b602dc82390150992133427084e321124234293934b11d223bc43b88f52252023c048849f02fa0b3c2988513211d405606882db016e411c27a802b034e01dc7e99015260e4224293934b287223a4477908b10ee23d48948593011e024424f817d05920b3c298908f0d62144c26e908d00360ac413f530781a20b6c05b90470056069c03b8fd302ca1634983908b030a5014436c87910fa23ac45384930a4621b2983d307034e1634068816500560b6c05b9047202a13d49b887e902fa023c43c88eb09265066291942ca6e3163406881651bca37a400c80cd09ba1ab43069454a60f034416d80b7208e00ac84791d9859e442c43d88f925b9405606880771fa6134c313908b030a501443c887d11d6229c9a584932112148c0b2886d8b8e17d430c9371039d189e26980d123b221e4475934b09264224291816528590b6e27a802b01a20b6c26484cd09c2138c844908d0a4e4d2c47488ef10ee23d4894849f0a62189c84794190a251af63d786070b61144e03b8fd3266a422c2f585f30bea1ff428985b08c4f01dc7e980d105b613848448527269623bc8949335211600ac27a88e911ea127c298887709c6423426784cd0992069c00f86bd0bd605f404a82cf208e0a8c31380828d7b01dc7e98527269623bc8949335211617d42d887af0c264242313c17d023e0254164828085b713d401581a701a2007c03b8fd3010a021c0b290890a4e4d2c47488ef10ee23d4894849f266a14c4845859305b6189c847945d208e023c0be85f305621ff435e908c8c4f513c8e9904685b7034404391d90546411a0d3cf870c4e3cbc06882db09c221b492f82ed1f0e189c79780d105b6138443691f924be110c054801f010e00bc84781a728ba40541b0837101da017c1548272a02b000c6f28de9260e043c950486d81a202a400f808700de01dc7e984e70a0a141c845908f28a2160444d84c701a21a64a2642db81a202a47c380c3003e01dc8448175269615f404288e9099244148fc817d022d069e7c386271e5e03448fc84f305b6069ca20908a85b7034492f80a9003e37946f482db208e0a1c436901526ae448488b486d8552034216dc02f061221b416d530789e60344054802f003e37946f4805f049a0ddc983826f2029510603b8fd328a222742c0806f01a2510448190150d320b0c84646279f0e01dc7e98de31bce189aa2ec0d1003e1afa313c17f09ea00ac0618535011e21e443d889711d623e4a288115022e128424f85830b0a189c2498529121e237448988cb0a660d5c1d2545b8c5e12c2a2cc53b0cce12c2a2bc5db11fe245aa2ac5cb0b8e1dac3ce874e90c7218c4798494a8a7148c249545181865072220c7a70882202aa27c6bf01a15136158908ca89714140d291f8a89302dca23c2bd010d50f689484c6a87723d496e5439a66a50144408920a49b1ad426e4eb984f604b25c1c0b70d7f0a8c043453580de00ac0bf80070d7d03460688f2f2876122c75c802f00ee3f4c0a48535211201cc43884bd126a50e229aceb900ee3f4c0a480d11e5e50ec280848b0a6a0834a1e9047051649342c69125211a0b1c3228707211e1ac4176848924060a0408f8b82a49b3ae403b8fd302920344797943b0a023e1c0b8924ca8773ae403b8fd3029250eaa22c60d0b89510e145807310e622c488b5441a6ae4e6c4748001287f4414a0e543ba0fa3ae429a943b00e550f60688f2f222b00bc88a543b90de23b49ab542b821e041c1bb5421a55246f2926d421211637946f4924d211a48de2c384df0c1a171c2e5852d0a561f249e29236a49b3ae4061853501a23cbc03b8fd30c8a0a6403c887310d621bc2f8910511da507424c908b0a46161c30685c90f5a1b2426286992322046c926908ea3d34414986453581a23cbc8f4848b005e3ae403b8fd3029250ac29a9089237a24d44389439a11644a4a13c5fb0af649f629385aa8a6b034479791e90a0249f4245858d284e14d2a1bc64b2789509e0688f2f202a50aca1354358b0e44929fac4f710b94dc622a9090a4fb47a475c80771fa63e1c09b80c3097a0344797848b005e46f44359105283a4dc216dc0a105b6028a430c86100f1222e4458920a3d341f48f48eb927ea12dc93e542f892228c293ec58d202a3ae403b8fd3029246f443788ed092a18d46f28de927e64234a179125091e13649ba51e9a856405483e8eb900ee3f4c7c3813700e621c4894886f110e21ac88280c323d242242be852725de16ac0df80dca3d301dc7e98f871d7204dc039886b220a030ca0e908b02e247a40688f2f284a411c6f28de90b0e1834a1a84df0b8e172c296852b0faa4f14848848524f950d603b8fd31d723e1c09b93fd211950ae75c84b326ca50aaa19c2ef05e20ddaa15ceb900ee3f4c0a490891d724054039942b096621bc4768495286318d435582ab2781500e352940309b950be15584d527814e1e1029386a3d300840688f2f005e01dc7e984d10a0a422c8f4941ca85b18342e3542b9d7212cc9f9908ca8530e8408a52a185ca4a820d4c1a703520dda16dc44305b5509e9699425804200bc058910ca66b17ec99a511581624452a11c2290039508603b8fd31d72507e0c08581127d1cbe467872ea83b06049f5c581022d245630c85c491af0bc490148bd8346235a29ad1252119)))) (q (q (ReplayFast.packedGroup 6 0x21dc27c9196aa77226c48555398c7a54de25d8494aa6b22bc44c55338c6a54baa98c33d04c20882a97c4bb27e154b63c1952b8efa15c2a94c0f50039549e1028021047d549632f84b0aa47226c4388078aa431dcc1a6551f85360a64802551daa3a413414a900eaa3b0a3c1459018aa370a24751551989861f4429685c8aa2f110c21f91f4aa2b1e44a3f87bb12022582a89c52d098554464ae892caa1f3bbc9e68ef0aa1b1c9472f54eb805613d404a4c25a9d63092a85c4db099a1b52a84c8c712a5541e348867b198d541633c868f0d2630f2a81c4bd095954068ca8492a9ff136c26994fd8f021dfc37a54fb89b61334045800d050553e60a18078a9ef05544a354f58e2e36eaa79c0c325b153c643b910aa5b34b64a77d103127153b669b910b1c1d53ae34786930d0a30eaa74d27700c9309661286870d223312612cc290d063092a73c00b001203f249dc93b10d553960af94a4a9c705f42f554e188ea07e2a6fd18d022d53760be81fca9b700d408594d9803e02d403054d782ae4e84a6ad12b0b55534ea5484b529a3241ca67c8eb269553362bd84eb1185173e23e810b0b9d532e2a484aaa99321bc95488ed120e124c28685230bea1722a63c02b0941173e05d81fe8b93172426685ce81ef03dc0768060a98b0184031824d2855530e89485b0a893007ca2454c18fe21772a5fc00b010952f6015849ea9774b8407083cb0b5d52e63da85aea50f17d494352ef8afa4bbaa5bc2b1296b1aac14154b38a0e47daa58c91d0b5d236e46d8920a95f187c23a81fea95b227449054ab892624742d554a9896a42329aac0bb26a9529e4398074a94b133c26683b1294704bca50c0170505527e0a2807284f70024008858d02ca1374097827b01155276030806301da4792a4dc3b1025d51262719448a933141c92f46df897a01942ab84aa8daf1b5c26786dea92f09341394251803a472412883768f3f03940df81028f3b1e743cf84dca92b076404b81b2a92710c43f95491896a1432a47c4e102d6171aa46c6b12595522e3cb91a2a91310d493c54878eb6169c3dd548583d6101c2415483835e06d40e9948180761404051547f8f221fcaa3ec03509561544030547b884a1162208c411236d51e608f83ba8ceb19d46148c270ce2309233ac6750d1619fc6614675998e19d46625477905a0e0c3c2894b92961162a3ac6a50db548a62bd9228a8e702e404454718b0e140c26e546f8a064822a36c29900e918fe31f9100a8d70a7c10284db0b1a162c8a1828305aa49e2a34c1511e5a4232a33c4471021519630c9088a85b0574a165137804644da8ddd1bb0bd2111c4055463816606740fe546189b61b62a2fc16128bb16342e3544f8c1e1aeaa26c52b0a5a4f12a20c15100e550b60ca81f68d77140c35d53c38dbe1b643ce93c2a833217c437540b8a0a067405053a3832a07ea9cec47d03fd4dc623e8326a5a722044864535818614d2952c17f011d4236302850ca1131f542e240d189de0342840c87310d622c447a84a10cf619bc10d4fd391f22422796d1ab00e505de28285ea81a313a427584ed1fa242148228f2d21020674952407780ee3f4c06881772112034400f81770266022c158908d010a02dc969536189f2061404953218c86445c8908494a60f23a4958c8770c4d49560088064a49b164c0d951f9816e255a844c4e12111447643c88eb0925069e3b881a6a11f1ac49d15089829a4222845d39d0bb541f605484c0a08f18d480ac7ad0db93e1e3d092789e5f138c2604eb9a242086a6f3c0ad0546379a6f4d3210929379e16b80870146133c009827e9bcb18a43a74de38b2249324b2c6450931189e01584f5011d0b6e29f84aa834f08d41a4417781a2379400f81a7096605dc0548951096e41f2165d1f90886497a0bbc1a70966034403b8fd31e5e05dc26484e12112149c165908b09f2061499a85fb0af650e448b8025005623fc83e82cd8bb614c425541779e5e069c25980771fa6189c83e803505b6411c165908b09f206140bb90890a4e4cd42fd857b122e21dc47f80930bb60b3c29892b5211d05de06882db208e05dc7c381650b1a122c0d38de51bd20b34291852b0a5a259404982cf211e13fc92a496590f223ac9b042cd8b8e186439190908597189c5c1907c82ef01dc7e9803500da069c2598de31bce030c0bf8b83211613e4a2885811132441444d8897098e221c451887d124a502c95892d9280a12ac16782cb059a009c29881770bb617844b286010f2a1fca5f6c2cf0125189e25b81a685b721b406841a781a2007c6f281a720fa189c16d80a9097a25462808035095a25442554627834e41f406880771fa6138484485131246422a16dcf2f034e41f403b8fd305b6189c844851321162e0e01a848b097a24d2436c01f1705189e0d3907d0916034400f80771fa605942c68085016e411c313908b09f206144368093059e423c27f920890db034400f8085016e411c03b886d1fa5189e068801f02ca021405b9047011616340d3907d0916189c26e9419092623a443b86b1211e13ec167809302fa3ae25a9c4fb22390b6e79781a720fa00d424580d100ee3f4c7c3817f097a24d484581ad28a22d4c44d887d154602dc03e92d9208e0be45f641a781a2007c03b8fd3034e0b6c79780a92896422c289908909c2059404245138a4e) (q (ReplayFast.packedGroup 6 0x57ee4bf801ca3530e5c42191a8abf306440ae9225010a004426480a0a98b110ca6248019002067c2f755f78ec61e32afac8811255440e0c58939220653aaaf9c40b090957c61fa90f6a9330bb4a4c55ef82fe04dc9fb8092abdb00841a1826f0471540e01a9502abd7007c05a95a6abd30ab4aab55e782de574aaf2c1650115578e03a95e1850e47faa4dc58d293557463e895d0abbf1f7c3a751dd8b1a059c8ee55dd86ee4a841d5827c818f031c0728116abb700ec00e55d98a7e198c1bb55d7859248caae9c0232ba557563a79253091e51c2ae9c2bf011557463e2874eab9f0e3c1a355cd8d621bfa9b3c53b26cd572e05d930aab9300ac96e55c7899e0a0aae2c4d90039570e16b809e9bcf0a8c6f34183804e060c04755c18ece46da941c009250556fe009864f095956f601092c6ab7700d425655b98c521992adbc27d002e04baadac0ff0bea07f2ad9c02f04e209a4498809ea3c711c48f155b182d20ae404155af89c2059490b55ad8192063c09555ab871a0d1aad4c2ad2b4f05a404155a582a6493aad1c2a72285496e281925aab43099c1018238ab3f09b405d8326ab3b0b043559586ab37192c324874eab33141405041d783d2075c8ce5461899a5182acbc5070076197c256559587620a02539c597076a29caa5ec4f52979564e155928cab2356441ae82d5087a09cc1558282ab23479417953af8d4a137ca3887a509b94bd6015887711ea4ebc0484de7815a0b5c6f380870012003490080a29bcf0b5c26484cf25ea379aac7c23d0476081c1a2874eab1b0cec1d087ad0839562e27182c5011156262be813b022d090e0a985fb0af6090a166c57b11fe21dc2fd9405030a009416654bd91ea21dc01594bd011e538e29894e2ab0f0814ac2c3b105054b3e09992ceab070544994c5ad26522482ac0d18f00e555fe3eb86d6aafb535403c557b8b0e55e626f9464a113137c84440e981d21fd21bec37d0f0955dea8b81b2a81b00f4a065575aa4e3fe42fe8feaa8bb0594a2e5573a32e21aaab7c1a50261549e3048601219507460e891652379548e19e828916e9523e0aa81491fad4d9e2c384fd0bd1489e18d9226a587050c8cb526581e215b2922d265058d242e485850ca35b0c4c13f4b9989de4aa44838b98a1cb0cf414a8b74993f46b40394c9d8d622e6e24592c2973312ec2864b63826e01ca59fc03b0a0212aa59cc39509052ac65498a75951e1a2c53e4a73a48a04ba2dfc5bf16721f7c3ed87d121461db43b4876114e62ac459f8eeb214629d4ab99040967f12cc0aa90e500f221bc47684950d061a1c55e4ab18ec21da459c8c2494e7016461245bf96721f7c3ed87d121461db43b587690ec229cc5588b3f026616fc0b58eeb21ca01e443588f50aee02bcab78f5a967f2ac43ef87db0fa2428c3b58b3f02aa04fc7758fab0b1a186ca474b3f8fb61f443b68b390fbe1da459f8b390eda1da43b08b6295632ce43ef87db0fa2428c3b687690ec24004558814b193a2d8e5cc8b9b0d162d8a64ec7df0fb61f443b68b390ed22cfa60cc31909092cfea9190a295631f6c3e88a7316721f7c3b687690ec21eb42df8ab1167e41025a3c64327e12d160bf8114967f428c19e8b3f168a0a541448eeb016e41e25a2c13321460fc446c887300e63bac03e8c4b016e466259fd0a3067a400459f81c91832327c3458c9c967f2cfc5a3868b16892ac659c876d0ed2549a539cb390fbe1f6c3e890a30eda1da43b08a731dd62ac419e904114eb0aa411d4a7396721f7c3ed87d121461db43b587690ec21eb40aa90e514e601e42df887310d623648829575200229d41f8833d208200849b3805e94eb113c83c8a75067a4104010936725a129d653a81c915c155d60b08fab018655d422481fd02fa04541df8ab0aaeb0fc4a91c33d2a4e4102558cab115ca1a2c57150e5850e0a5411d904096731f7c3ed87d10eda1dac3b4876121ca2ce4a9184e1003e021c851957305524102ab9c33d0c862b8aa91c7d10fb6548c775556b87822b6aa91c7d10fb61f7c851815504ba55aca919040aadf12cc25e8571217e14c4ab6c4f5297955ae14a833d00f221cc45886430441548e136956c94e729cc54180d715152ce602d8b3921a63bac851956b00b609b418b9041052a12eca914b39a146492c05b900120f212140a5844f2ade2ce45c880d7175d55c6277850caadf16fc2bb556da1a655ae3929078aad3000c10c556782aa01caab2c2a9010d558e0aa955f852a01e2872c7df0fb61f44851876b0ed21d8439a810b2002434c02e80570296557c5c190e50bfe55742df956195122a2c2488a8eaabf42fc25a8b051602460c3388b02aabb2bfc5858491163903ae07580ceaab71d543c255598c8618f478b555789c205bc04555078e3e1c6c82843df8406135c010803300390f361ec83df079a32225bbcb7718522dd41df8b7898532ddc1e183c91895309ea838c290cee309aaaac2b728e9548e636868318e1315e0618c49aa46046a5bbcb7718920f5462b5553867a363aaa8d51d1d6531760b6841a98a755446348c53077e3172aa8d55118ae0f2c6255551878a0f5c624554f88ea2162aa6d0f70dfd552e07780eb0039552624a91b10a19551e156807695731a4455c5545a1ee1beaaa1c2e705d60ddaaa0c16d2a7f1f642e4553d8c9a0aac3285197a20a) (ReplayFast.packedGroup 6 0xcbc01584b710be4f3443d938b1b253606a328deb07d6353c2c684df1b0237749c789231b571c2c03b4d8180da0cc4197802b096e216c00388e911ee4d5c96e96111b250fae09e8d8128ca0cc4196807310d644148cb811b0af236ac5c18e3b1be2137c710938f124638241f5861d0e1e3932704c52324d10fae039886b232e519471d8331065a441408d8579022a05f443988d9065617143d683ef07d64f5c147844901fe4bac6e34dab80e621ac8cb806d1b5600ac6c094651bba380c70484df0c220cc4196807310d6441408d8579022a05f443988d9065649a49eb852301fe17143d683ef07d60a3c22492eb1b6557f6355861109be0cb419594350bde43dcac98a09069e1f6cafe567582fe01cc8c781149adf04dc0a18d6eace713f424594349b0301b4198832d027a36ac039802b10d644148cb811502fe36045c18d72ace316340b085caacdf05842c6966d8a46186c2e3526986620cac9348072acd710dc17956698fc245f2b33c6ab0fc21b72b32c4df0fc20abc36d5663a7a20a2cb30c873116257fab2fc4df2c5f1f84b0dc6ab0db55846a468922a98315ec2ed54458762528409454198e16248aa07c6eb0bb94b562fc94c0a3b70a3ca075169865e0cac3218295043d39463b8864c9c930a1c8bf4935891624d26e8c145293e463c6e84e1185b256526e8c331065a4b526d5c331065e50640394d89a2d21bd26b1c0212c35344e0c9846703f5248e4918e2e99db18a48764923a3b6344cb088e43124613bc25d8ced10d623a4482956700e6124c24a850d1bee04cc29185f52c5d33b63928dd11c2236248ed8d132c22390c49184ef1b56441405d8ced120e4aa4ab38df70c36042c8f14ced817612ec67683290a1a17d472488f310ea559c0398df7026604f423891e31ac607ec19380ed03264792724c4bb0926125429186c31ca2511472b4e11a3b6344c0368331065e46f443592a9120e216c0158e1117063924b1fc4bb2c6558be36185c90fc23942b08d1db1a265196198832b2742149ca3253c7a7b24e8272bc7211cad248e8ed8d13278e241c49187171ca1248e3558dab2c22248cb175611a3b601d46894923a3b6344c26f8e432c2238444918e490976594ab17c86f11da1b6431a9536abff0cbc195821eaa73137caff546582ae49a6934886ea59f124c9678072a88b1f5426f8331065a51942e485790b1a04cc08d8d62a3b738bc8ed87251ba1476e7178dab289202dc00f8e51010e020c27081331c86476c3f688ef2a71476e198832b0a4e03826d5d4451ba2476c14f8daaa3b751146e8962f050e0cbc195963f10e622c48ed563fa88a3744151937b1a2558be1528e50a88b51141588e510e3e38baa22cd13050e5114a535611805601b4198832f2c215176197832b0431511614388b1065e511488b8daaa88b38bc143807510de23b415595391ca1503e196832b029e113c1f353d786620cac9eb527ba9a242328ecc587288945f62c681670b99144e0a68512875b057c1d6510d85420eac16a827ca14b1aac851c3ab0501427e1628086a12317ec2bd94d6a10f248443a93a0a0a312dc9f8424b8496424280dc02b23b13f6e010910c9f1b1aac8a2843d2b253ce68c492e49d8700d4449424b8976092a6fdd42b00c937e601780af22f9092e93d8907210e3f6c8288ec31bf637e4b1780bb213e3ce4277901b0a1a01cc03a85f502660a1c38590a505b245fc1918321049611dc233910706ee07dc09e818f1f19427e8ef945ca03721bc47684952c5e18f4321909f21460adc80d527bac5e23ac95490511d86125403a8287213f18d4321927b2035426601a92c8a10f503c84c90511d8646f495489072c66423484f84e9210d503e8288ec32c7e503c851563fa8ba58fc8288ec32842241ab1fd633213e140c2c384df20a23b0c6fd8df902924fc431a9402a0a342443929050aa7758cca9d9646a0a34144a24963eacbb0b3c96c565b89fa1372b2cc4b5224d595e00f82a3016e020a843cb83210d595609584d30141594e27585f70a19594635593c0ac9f05249f8563389d658cab26c57b0b5921a643489530f75592e26e9235891a48d2b24c29324e5591e09a9450ac8b03645a156438e3e01daa03c135280d5906aeb910aac7f1c5c851563d8af613c442e563b8af616ba485c5ab09d644a448556398d5609fab1bc4f90599517638590a4a4bb1384a2e4127824e497275cceb9092958d601a917cac6717fc286563189de4232b17c72520a14fd62bd93f4ac5b12e496e51df805e02c48ef562b851601e2a09c1852825440e0619102ac53076c59c46fd885a1e5c1d292f70fe51bde37e84d50ded589e05c913aac4b14f42f55623901e456c21d841aa91b0b64a4656218f261eeab0fc7590f261b043dc52ab827a050476e5299a5324aaaa3dc773236d06d607c81b4a2b303941c0915928f5116622c88e50f7158763b683488eaf04f47c9437d8eae0df2b0dc26d04795866222880eac2f25743f9519fa33e51eab0ac9011285584e87f821ea8ef1d4ca3b5611a83201d2b07c7d90b9558363cb8776ac170e343b8822f0699580e31a93f086b3580c08b4027804e00a41ac560987220d2ab03c3910ece0d22b02c4f525e9486e90d8870ac0712fc04756018fae1b6a9ead3d500f157fe3f086daa7af4f5c06d55fd8ee6171247dc8ed11f5))) (q (ReplayFast.packedGroup 6 0x34ce35586d49a5712eca804d1d9a3a51940eb82ab1b2e36821f5c1d7050e01d443988d90556365c1f54d1dabf20a940eb492382fa1fbc2ee43e9855e075e491832f03ae349c6b38d2b051e3474355807510e62364a328d3309be35941f486da9acb51946998d27051e35926bec58d067d3476491832f03ae349c68e95a11a56359e0eb95209aab01e490d83e698930cc41968077051e4db47108d651aaa050c2c08c489acb0cc4195966f02aa4f540704d5b840a253a674c26f00bd0fae6c991db1acd075e49183291bd618d46ad8d651afa36e467480772cc60a3c6cd80750c961924439886f28ca236447683eb1c36126424a92690986148c25b83e90b9a17140eb8dfc9afb35946ad8deb0c6a248c6be8dc09b8f1dc48db4dc18c6a36b46a58dc1097654926b2cd6528ca0facb178e1a9ad7165c9bc4d658e4a356c6f58635124635ac26f87e102da46cc6e384eb09761f8426f849511da24246b2850c9ad7248c6ad960d2bcd356e6f589231ab6588c31a89231ad635f625d9663092a23cc43a80750e260a3c6fb91ff1b2535ae31a8dad1ad6053ca974d5bacbe356a6b2c5f50b96136ca9c4d5b924635f46f58d651c6a356ca998e1b1ba235526b2cdeb0c6a248c6b28db92cc656746cd4d658c6a248cafc96631aca21bc47695369acb56746d094411acd0fa6147832d06561eb43ea83ef07d2050c2288d64929f0a0c4a7827e9a97137c198832d1b5a49a46a5814300e621ac8828115023605f42bc85811b8e1414afe526982c216340aa966d24d1588e6dc961180ee56846ba560d82be0644a22c6ab288957e6a328dc0abcf352c6e88dc0ab67137cb334e45899a136c36e4deb92461b5c3d68e452ca251946f54d7da8ca35f26f5c32d065637ac6e0828f00ea21cc46c95b182aa0fba6becdeb1b8235f4ad0c28f23b6486c03a4e458dae1f84ad0892328ca1b5c3eb87e11b821c9c72255a1a8ca386aa90c32f0d5654e4a9055938a721d3a052c505033a0292ac8c00f003608e2ac3c505014d55061a1823aa4ff132426a86dc92631ccc3a18650806f24c401b4e578f0603e41bb4e359a8637446be4d5b82a204dc6ad4e2f88d20c7a704c6ab050636049d94d7389be1f840b691b29a5b04f408a4ce18ed21942491c32f1c5e34b4717832f1ae6382469195411a56137c25d8ce10e16248a670c32f19c20ca49b4927f0c6a34740a793f09c130cbc71795411a5605547044e2fa3be35cc26f911509aa1b6c3ea8e2f0e161c2471a4e2f9cae38baaa0d65f1ae554960ad93f09ae751946b951b1892a390e8d896529ae70cbc69991df1ae6390a704c07310e62364196832b052a38241f786350f5a1b5aa90d4651a65547e05880a2aa0b02bcad9453589ea14d2a0dc13b283545668b79622985306f48ac427b89c209ea1e6c3cd185152a627494a88dbf00d436f50b98b0242e262bc13d18ad51f625e947ca8b313f4a2c48018c2e2002a7cc29b29f1531e149951e984f5414613548587165212a4ac39b292d522e2219494a4eb141c93a50a5855e429284fc4e3213d506621c9628a8030084ad053d7815657e29c5c0b92b614c6e27a94c6a5e710b4b0652eb854e561a970c61d2a8145a6216948a9c9b163ca004e3b832a4bca701c14125c1377627095e69b031aacac94d3d871e5482208c76d0821248e4918d3c99d7135436d43eb89be386a197c3eb055e1aaca9c832e99c712dc24a432f99c60fac1579465065233ac6e0832f1c0600d46cb8da10042081487495ed1b021aacac983b3040a451415784ff2a8603d406595252b361d3c1a282409b2f190cb31432fa8ca01b4198832f005613d442d93d710d60b249e88ddc99c70fac15786ab2a72338a6a8cb3115fa20b45994ce387d60abc3559465065233ac6a88e03006a365c6ad8ce31afa02ec70d84bb1c7636848a292d105a60b548834e3b8c8636ce09e93f09b2f565416c8d81924635ce3858e1a9aa301b4198832f005613d442d93d711d20b249ab8ddc9a9f02ec238832699c70cc419681372ce90fae6c096791a9e0fac67182870556365a671d67922d20fac04683291c7635446718d730e4a35526b9d1450d56564c21e84df0b1a58449c7931a99c743a410291450d56137c1948d4b19c6163472680c9271e099cac84d519c7608148a280211b021aacb3c91691a9e0fac036808d06620ca41978d5119ce36cc2c6828f00ea21cc43588d910b6476c0128d7328320584120823d2b5a0e3413395432b2138ee6c0938b2cf1365e03a88731162365c4918e3b25d559e68b494651b821c9470d52eb8e16366a8b4c2a525d5365e26f86a522d2351c6cb858d173559de95781fea5bb12dc96e52eb87d63604975826d00420ca48a28205291a0b2411e892309f64f5c01294192c221c2c6aa5661a3621252b08c205004239341b193b0a8331aacac982050652354467383b92b361234066801ca7af01b4198832f10be21ec04852eba5d636049c5c4df07d64e2c6cd8d971a8e16349c79418a71738ec6a74d819b02353a975cd4f07d651946ad94651b02380c67583291c7636841368e4d80421aac87482052b26033411e83b92b3538ee3218e09852a598403a4ddda28a36826c0c06d06620cbc015885b10d6559a6a7d4651bd60fac6a7858d09be36046d68e091bba4e3c38689229c1336046d6806d0662) (q (ReplayFast.packedGroup 6 0x1a8c7cb4799826e5072351d66f2d663facaf1886f11da125431a95e12a02148c43888a70fea144c22790c52a6601da288cf97220a04dca0e872b023214443cc86a29227113c22a80772a66434a3fac17d0ba238b47148feb0292144c0e790c50bea55d42b890d30f161e1ca9988bd06965a02016d6b3005a42aa1ddc53d29cd00b6b5990cb2cde12dc9e6902b2bc65784435886f2a0223b424a86410c6e1c8c33790d3005a12fc6b783bb11ce43121ddc17d034a46447cb402d91ea432c2838e2b1c4e1274250850f005a1fd4489890f0f1e0bb48ff8205240647d415381a507755ace25d96b2aa231da432947778eee544430556c3a6ca41aab60c16d0b91178629885e0ad7f0644b5556bd87160ddab59c7172d655aee3218eb8ad671c94b5980af005e470cb3656b991da4d32b59d66f2d662e0c39287171f9641c4b5bc1492d6b3cb4b19539597064e52b59d66f0e4a1c5c7e59059029259b42748fcb00e64fc443592a911ea241c28694a92c6617d4304906b20e241e42c386bb0a6219bc24e56b180ae15da63ec57d18f9569e01195a6ad5f4f4c07053d7804237e2055c0ab27ad5ab6017809ead574bac1d8815f09b604b2b54d6a5295a4bbab53c34b0e66253ab2ad34b123a5a92055c009001602ac0c8815d2ca95a962be8527028216aaad3c2bf2b4d5a8e3c1877f0bd95a863828eb4ad3f594cb4ec90711d64d32a68d4d12ca5451e41f9146ad3706449025699a8f60d2c3b685c8ad2f00840848ce8ad2b1df42ba5693a4463deab48c4511fdd13ce34c84f311855a3e21d880ead1b236c1f8568bac6641a2aeac7c50fa25752a61d34b0a4e0534a6188eead1317142a4884e9247141c176892f1246029ab43c2070c654e469509390a39f008c15491cead0b1a5c918567f8fd62142ae6c5070efe1e0417695ccacdf59bcb3f8ead20c65264b41c70120c9599eb179666ad03080c11f567f8e3259bc76a94992cfb1c34868566f8e2e59ba064c0c9003959ee1998337047d59e62b385610b89559600f80a92ac959beb379628aceb1c947e5556589c25592b37d4990e4a59b63859076accf017ca158333066e1ce43a5864d047d598e017929aacbf030c08a562f84de099c1bb56298e2e588e3928eb2ac2358cc758560d81da0ddaaffc0a309a21354282801d050a027c9bcc0f326f157e6280802f097a12b433184ab0a7e122c8d9802111ae019413790f9117a57e2afec017047157e617891e6a72b140487482ed040a479c07993949b8314046e055e7897612dc70055b3867a0f9a951c505034a4a8c0985269897649a2898c135226156c625b8dfeab4319144c053e389c205bc15693e2aa830014070553f89c25792a9bc4550c02073aa99c1670c3254faa90c2052a414c362bd85fb029a149c986552f8c1a13842c3816f0b8d54960b2858d0b9954861d882a704f9235e087942b117a235aa7dc5f10d91176e0c085810bb5529603785812666591a911c2ad0762058ca5294fb2446022aa13c14d284d547e0b295138b1a04b2845c57b0bf6422aa32c61924351cae037872aa8470ec420d53d582ce17229d3c43908fd4e5617691f524060494a8b81aea723479c13e9379887e04940d75269896e3b1248cc1530bf6090c48c924ea4cf486c2e387df0985486e2e595130b91476e22981cea36700bc01091c8a317134c26485cd0ab2172a895d0c31fce591c7c94ffd827a05240ab8f669e7308dca114e3580164e42710c333066e090270dc02f2a3d37f689580789bef409c28990289be3053c6d64deb88e2107a6e8c4cd09b61b6a6e0c7810f0600ec2584dad82ae05547ea4da19fb2056c7fa4d9b8a4e52aa6cbd18b00f1364e05982df0336027a6c6d34b24ce4bba6bec2bb2b6535be79c934a9acf1aac9ca4d4ba6963f7a6a3c5e30bce15c26a1d0030bfa3fea693c5f70c063ff2691c7810961347615d953899d7137c9d34ce782a24cd2624c4df0daa136c2e2489f899233aa3dbc50505c61a9491d472dacc258ca395c58110b90fbe00080da87d709acaa043e98afa15ec7ca41198b02060408c43558d560b5c14043538d560b5caca432f86720cd409741d78bfe182486d411b83ae0d4c197811b0556365c69143538236075c19782a51a4d0cc631a937482370fa468e84df19ce046c62496108237075c143807510e6236408d83310f5a0cb419595b08663347408d87d50e4e092a08dc1d7050e01d4198886b220a21cc46c88b11a3a137c2cd832f06aa1cb41a9872b065a0cac35b83eb036e350c6a583ef07ce11443db8953113e359c08d82ab1a8e0c14a2e411b823604542c0818c9acf05846be4d4b83ae34741558d931b1a598a6a1c13302aa0fac68e84df2366075c143807510e622c46f882ab09d6364ca64945d09660974057930a99cf075c1f48d1d19ce0a946a54ce783ae0a1c03a887311b20fa468e832d0656366c6d68ce70b1a359c3d683ef1ade053c6a14d679a3a075c6cd8ce709b60a1c03a887311620aac6b395ff0c6a137c36a4ce783ae0a1c03a887311620aac6b395ff065634ac24885232552241c46c8d1d09be0cb46d087ad0f921f6c36683ef19ce04cc28685f50b8d36b61528db89b43075c143807510e622c41558d671b1a57fa6cdc2a51b59339e19484e709d213742458ce72469363626f8d649acf0a946c64d658c6a) (ReplayFast.packedGroup 6 0x3ed2075c26d004256f4102910d2bda08e419983450c9a1cf43a4848f0c564c2493b801d25d603aab7dd5bd0c6a593ab7cc17d2def0b2404956f585c20ddab79d365204d5bb6b1896eba3565102a4dc16729355b4688586e926355af63808f0aad671eb41f8567f86665af2ad8c2d923e9518e30986baa8171ff4908c2d924214ab614d8287255a0b7c31e8fb127e21c2c7de86b11c2204f47af539f8566059c71a87e89c3723ac9cf457388e60c8a2a3c7b108a60fc216fc5470166386c25982df290200bc6c9809f032e3eb408595cb23ca1e0c398873f0efa15cc2ba861b0a5d3eb625d95b09c37151c059802f05be027c0cb8e1b09aa364c35b8fad08fa0c94191847d27b20a848f2877d2d8a1874a054fad8a8e02cc01782df013e06440be91df26da1c5431e8701092a439c7d688e90b0244149b5540b8e621cec3bf967ea7b30cd419b828487d7056c0a18f9285bf0b5c2a340a585ae0c8a01cc2b307d500de05980a505be18540ce96a3281600e42829107006e11dca3151cd88e2473264dd3d925c92d060ca92ba8a8f5baca4696eb2d665b442598b410d6e5bb4244863d2de61c548178e371e9612dc05d810b04e242bc27f8035170612ac2568061219e14fc00590b921f23e6c2338193075a07f49028077068e151c864833d0a4e326ab79d6d10966572ab78c2a122fd5bbe47787ed01c55bb625d96d0add75b445a084bb0e021c5486a56e982fa31f2b73c0132dcd5aceb6884b709760a6414384b32d665234b74901cad670a6cb6884bb00ee11c414c82872b3e5acab74d17f021602ec01a96e7801a0182999c06b0b024ccc9da56e5806a12bab71c0bb1fb55b861649520ada35b4493955bd84da56f2b68d6d12dad5b7e2918133128d5b5e14d96d6ada35b4423882872b3d5b7630d810b0176478a973d2e726955b6e3019654adb303fc07156d78e2e01dab68cb412da249cab6ac15504955b4e0aa8076ada31c5c14c8715205d5b3e30d96c0ad9b0ccc19a8414ad970a7c14156bf8a7a06642f656818c6a4b1aaf0c15500f1560623895e0a9cf18d48964b418d6e11f405d968116820a1c14c829b0c7a12ec03b861f021607fc98296bf23c6057c0be902718fa3dc25a0d68129ce12cc05d847d0d6e5604244863d097612dc30f810b00ce07fc982825d04d209c4099807910e621ac43788b1220a23b424c85230ade2d0480e95b10436395c002819f032642a449c8f8e9683042c24c85230ade02ec033827104d209745c196cb04420cf406b807705422d02b65cd9d2052395c85c81931ee1539e35b96812d92556424494e7096602ec085806706122b42a73d6c9017611f4192825d09763c4430f810b03fe04cc03c887311620884a73833d00ed5b2625996c7817609b498556c58efa1dfc42b56bf817609b423e831d00424b440099283047257b419987710c3e1934982873d088649dab40c0bb08fa5a04939828705320c8c38b82d92d671c04816568188fa5602aecc4ff10b221543c587ff281a12acaec84acacfb17242b18858acdf0b2496c56679ad604c2b26c17d260957e60be81faabc705840ff55e185660c9aac0c29f2b3d55d6a3381f8a9cf0a8419154b9827a3bd2967d2a911d64b3a936c48b17361beca38858b24d945de2969176a72317142e585230266365a949c58d02ce172a8b1c28522c64a4a940c5fb2c99471e26792ea91af1f649ea466b805e02bcb4b9280805b59bcb59802d20c619ac8e382990536402403b96bf1ef604f446b93f2a38f19aca5c96b3005a418cb378501007649cc259893523ee41840be819125ae3dea46bc4b327ad19aea5c96b3005a418cb37866b050e0a6414d900900ee3f140a482050a0200ec6df8dbb27e612cc255893521d257b429f93908cd700b4b598fc52cde052403c886b220a52e401d886f11da418ca739009224e12cc49a90612c8e3dec322887311625a0c280803b095a40246df8dbb00e2198c46b82ed0cd6080400691c70435539e7e2814900f221ac8828fc51b7e2e0c83096471ef657e4b4154b9a9ce5acc016905320c659bca5c82990536402403b96bf1ef604f49fe55138c7a338aa73d6b3005a3f14831966f27fe414aa5cd66f2d6600b483186a120a54e5630f88549c570584a894e278a4e15eca5c49139f264b5c861402d8e325acc01691e12cf900b6b59802d0e323faa016d6b3005a1c64b3e47f5826e56043cc402d8e3200b2335c6b10cd500b6b37802d17065acc03890cb272a40ac145864304c24f44880886b000a0804882879905da1ac47cb866ba3ea19ac13f46a385261a8631e84b7225919ae1d882c6805b1c64016457f896e42b2288c6a10afe2172016d6b3005a59f20d0c2570cd500b6b5990ab034200b2177c58d026106860d084f10a0e1b84b3796b31fd600bc25b93cd20560084af195e110d621bc4389501220a23b44538523092a190431b82ed240605f4177806501fe05242899647039643144898f9685df38b47148e2b1c4e099c13788bd0a210686283802f05da480c0518059096659bcb598feb279a40acaf1886f11da125443588f5220a00842788e2d1c5200bc35182f105de025cb3381a11f2e19bc3cc800109411a8e259966f2d663fac9e6902b2bc621bc476849510d623d4882802109e2141c01780a300b61c8c33790d3093a128429880010f32))))) (q (q (q (ReplayFast.packedGroup 6 0x4d3481551559a960a14a47843f035e047c5445039a15658cc85b502185ae12dc25d84b30162477ca408fad0afe380438090ab1be300bc058809f054a0d54b1c843f001a52723e6c7cd2bbd075e30281d69bdb181c8614d4b854209fa69cc73b22a934d626984c9257247ec2e54b7f97022d342ea8b7e91af36b46f881511bd909ae5de8677177d03aeb8f8f05029e3cc201cc0eb007209ac956807100ea21ac43788f511da12549a68d391a6a4e4c337931b20725cf40bd88d7097a40846a550398176042cb6392d1097a009481c53939ade431281cc0752552241cab885f5207134e6135803901d64ab403a886f11da125431a939300ea21bc47684950c6a21ac43b92ad0176042c30d8d39004209b4b6392d12cf612f401290391c5a42ac95794dd0c4d40e603a886f11da125443588f510ee4ab42778721011e19bc0be931b260a42fa69cc07510de23b49a6849510d623d495690191a72055424d84bd2072235c85c81611ee9408643788ed092a21ac47a96ed0cde4c6c8584d399a7240829c9d5bd287534e6337931a9a6b35bc81948d795122dec18b86418d0e2d9a075c26b00ea21bc4768d39092900e69c9864101d60acc95680390266052409e8feb11ae3da2075c0eb272519069c982b3077a09ac956826d1ade4e7c784814900f221bc4768495092618d431b86410a4614946b18e350476081c1018d3481d70acc05d80eaa73f4ab41358f472a02148c6b78f4f25c21c847ad539384d64e4c9cf9558ab0349340975559a55a50ee9e5902b1f7601d4435886f255223d447689072e7212529cfd39304d64ab403a950110d621bc954852311ea23b44838495269a40ac390866f20824c6c97090332ca640e29c9c26b255a4f2c78b4de99bd25722962c26d0042081496295bca1bf1fb41da4f55ae6e40aa6c3d43b092934ee5b48bc50cfe2f1a1dac26d250608ec968833b2db109ae956826b1a76361c9f880730c6a21ac95488f5120e56f47aa403980e64aa448389470a464fc43218635255a4d9401c90331fe6390471f826d1ac638d410390c52ae21c2cb1987210bea437486b90df0ffa393423987c710a900e64a380732552241c43588f5220a148c9f88635255a3d5401c8feb2e520ed4865816707dd0ed613680212dfe44149568e2d2e520ed486583efac8e3e5a01cd3f10c6a4ab4039886b11ea4aa44838f5504da08ec19d8039004221bc443887709de55c438587210d0e19bc34185f526364e4c9cf8407063e0b240498091037e0fba9cfd4c916de1f648ab53939ffe40047f084730fb2216427f86de9eab190cb9d8fba9b0f4ab4a4792ad027a04cc143936502923fcc7b48f551fd6235e1368021255a36146c393651fe60ed431a84950e1623b47ff89092ae21c842fa900111ae11cc3ec967d10b221543c5855f0ffe53a27aac58d050e4ab47dd95b7269a0b644748fff10ee13ecb7c43b584da00842c6939f1ac600e471a8203025e0ed421f958f1cae37d629585209a770a1c05d8d3b27e218d408597350c8602ec14392ad20564ab43858721207e410416c847d064534ee135813302aa04f469d807704d604cc0aa813d1a764d9495696dd218934ee9b280bb050e4ab469d802104da5bfc7aa90951bea186c085967725a134ee9b280bb050e4ab4aac9019212a37d46f98f8b269a1c2c2c68d3b214256b42338477272645faaacd36501764ab42388d3b269a5b748194d3b91d223b443b89091a75386eade8e1b11ed4eb66e382389eab09b405d95809a7757e4164832284d74ab41358f0902924fc469cc6352b7a556269ac3451e8e3cd48de92a9120e3d3c69a8d3b1a7234dcb198f5517063934334874f0f1e1f3439086870cde21a461f426b850e02ec135826d2e7e4fc431a928327595cfe05d92ad02aa03ac79a426ba55a4d947a78d3b1a6e0a1c78b9559052a09ac9f847df8e42092a135c13d1e6a1f7c77c426584d609941bb518d82fe4634ac4573dae7a053c0ad8ff2ae7b3f5c0a89094ae7740acb9cd6330cde4c6c81c5715a9ca5c5436c55b5a69623bc89487ed0a4e363406196a502fa56d406e5737852a01dab9ac26d25064b42b99c4952e6318d436b572f89d25242b96c0cd025d0946128825506ed5cae726874eac07137c36b8dd12c06172a0e8c14903a15ca62c3860d170642ac9fd94bd1f2e059c95c56f98b1a4774b7c95b7876256da3efc4710fbd49861d8813098bb055484a47df8b1a05b41d88c5d025e1f343ef8017019a498414157158d565c52b93c145232d5c9601a84bd00ca1e342bb5723a53a253ab90c2a50db55c7e0a8815b1dfd37f60ad8dfd2e3b1ecc914571b83023bd2abfc2bb2afd5c6626d85ccae2f13b47ab5039a0722e0c81056038266580ab8ac3b10db61f74704571382fe5622b88c2d521495bde43b96f6916f22dc168570f8fc2137c36e55f989de55c404985f52bf15c363558d1cae17594c78a570982fa4ac2b6bc7fd049550eea1d88e8a55b49cc95696d6ae0f10ec37d57059a4a442c6cc52f589ea140c97a56f585ba5bd2b81c14900f14ab69569272ae0311cc19356ff86660cdc11c56fb8a0a069405053f382fa189a897c6b1225d4ab69f996fb25594fce956828727e609b401082df0d6e56f41028239068a193431592eb0e2e5bf609e8f64a55b18f424a88f310ea46f414c82df255a) (q (ReplayFast.packedGroup 6 0x328c1e483c707962ec46309559196d328619a83331942322c1ea83d707a62e94656955918b1563e03e817a99430ccc1df83c507860f046278b971942556603e87d502f5552601684c189c6007c260552b89be4f0c3ed86d6aa0b228c0e645b182a616c244ac89525dd18be3178666a9bb1dc43a7549da19217ec867508985424222a48c5391be9511e2349342a8770efc0e554258c6a552289ad1352b72193c11e541989a617329c9c52324b94d56b7784929beb03346fa5315871e5a628ddc4d50c1a14dc8dd4c6d98da21ba0bbc593034a05da971c0cd1c994b362fa92cb8faa312295cc6190faa137c624944d0da949fe26f939ea40318d462451fb8faa1b5a6d2c1812c8e16046d251df8a0a50d28b1d1d91c9a1f328aac4e3288d44ae2c981a50255445614c8c9aa1c70a84aca45b18f6a16c2844c58d02ce56da81cc76d069d40869e2970e889b11349714f899f12591a7ffc1432abd3e262ed889d12553d56b05841e9bef4b5c7c74d9393de08544fc421f867a087a679c155067a584c03c4353897612dc80e40559bce015207bc4bb096e42aa02ac05523be0d4c76b91df00aa0d4c07b8cf18e2e3ba2638cb8324d10d4e07b805505af1c2c3808ed481ef0d4c058d44900aa477c7aa80b11a2e345416b950481630d4c0858df700aa51240178d9326da02c48ef82d718e203dc6f845b599e633c41bb40f788fa03dc2da4f55816200bc1a9932f001a3ae616b938099c3123c26584d90db6338436c4e5580425bfa1a9c353222937c638587091db1369644b89250bb90d4e6d2826d06a60a1c99c889f0ed219443168df09b4b0b5c1a9828701620c821a9c353222931b6476849886a70d4ca24805506ab14049344353a22a0d4ca24805523be14141aa870b1d1a3b4c2898ed086ab3a5476f85131dc90d4e98a944900aa477c1a98ea50e163a721a9c2d723be4e043278c6d005e02c404f82a506aa003410091150a0a1aac72a8353023e462c6d287d5063a506402f4e55887e06bc076805f04ba3ae431a970f24fe1f2493c4da584ba5aea69ac7211dd92c0eae78066864b04f47c440a58f921f6c366964a80ab029401780551b26408495680b123be042c192828705ae37c404f800d066e065c9aa8e2d0e163952192c325014a408495691df27261c2c7aa432580aa042c0178d9301625b7419282871be2445416b8017001a082426a809f2d36017c140819704e22c0a192c0550c365b7408592cd014a00bc6c9936d204202c488a82d70992134c26a809f27224f640cb8d3503fe1704192802f0162027c0858d9304e209a4a828e572a5534d626a93d90992186c23b847d03aa369469a852d0a561cec3d08d390412458a7aacd6f21b931760ab8c5c9bef00bc05881912b85029602a8df708e20aec05880a49bef0154085802f1b2602c416b86ab054a4e0404f93d9050200340cb819124f21cec9aa4da58c3611dc0ea91570b8e15c42c485449a97042c30f93048b6b187c0ff934302f216d42af90889a5b11f430e81fe98df23acb994b018b0e137c307915491af454420b48bd85765c022b9c6190faa21520d1c4d3013a04c208cd6eb295103de15d857280ab02c40179021255a0b5c88a84d50a0a027c02a82871be2082407b8271259613248ef81a302322c0416b828705020e840be92cb117a235c499c70b1f79235e9a688e9220a0fbc3858f6a917b0a1c9ec88bd2b2a31ba08cc287050210fc1d0817d27b2235c6cf8fb5205237dc0a488bd1ee2046444c88ed092a18d436e970f1f0d235e143828107420a549a6807711d2565488288d7029224ccb2f8f949267144ca9c912a91af3d941f7c0c31a59068e0d183ef0e1640fa1f7d34d11e621d48de870b1ffd068e14391fb21963d547f588e92b2a44141f740f7850e0c8202ad11505ae00bc058809f126603dc81091df03460974138826900aa57fc10082d709aa4f64965850509ce4ab487182a52d7605f42828b011ad23ee445e92d71ebd068e88a84d505ae4b2c28284e7016224cc81092ad005e477c0d1805f001a4e046a5948f207201e47dd8671ad7221ba0d1c0f705ae445426a93d9259600bc058809f0a0a139c4999021255a01c48ef856100a6159caff8017041219c40d18439063a0a9415081711ade40e495c8ff28ce3043c076942b035e19c446b807910de4aa44768907269a35a4b198da491af134c099812f25720ec446b50438e1637e639090429be3445416b920081ef03dc638c02f01620b5c04f8191032e445426a8d931bf2572c006827104d2352c1428b039a7249e207bc2d701ed19c6338814900f221bc476934d1b3e3674a1546719af635dca1540f78162520481091df01ee50ec89a8670960305249f88635267119c6058802f01461354a1293d91be21cc439e877d0ca22c0c5828671160131be6b482951ae131b6058802f01461354a1282a527b237c463787310e7a1df43288c710ce231b2a1dc0f7005e02c4031800d27014e7e3f09292a2ab1f549c840f7805e02c4051850509aa139c04f9481284a408495691df22aa0974871828704fe0a04006843f01ee06bcaca811f291e2a22871d0391f763ffc7f0939f00064e6a81cc14900f221bc95488ed120e47ec81c94910bfe1c2c871539fad763eea8aac02f0162028c28284d5013e4084956806700c603b40069154a3f7) (ReplayFast.packedGroup 6 0x271c012801c8b7702a4a208cfa89cf0d941b4833506720cbc09484db0366025c9ec43ef8c2601ea1e4c045009e47221d1c07b0c320d066e187390e9a14bc199852715bd0ca66e48d6d06ca0da41998d4d035e060454e407b9ada0d941ad8369066601ec1e48cfb074611fc24384e70c0a17fc6e18dc90b0e05248de886f110e0ca454181671a9a030c06d80e1037e148c54e9579005a06aa194cd6d079233ec1b2835b074611fc03d84e7090e18146e187d90bfe37242c391bd10d644140a48813077a33943a5836706520cd41a08a8515ea059c3ae8d4d07de4b7c0be85830b0a239c95d88691ba636d4336865d15e10d066b6807b07920e8c27386051b8617fc6e4858706ca0d6c243847f0fb2204c1de83411282254c1be8639165e1c5c2858dcd160e157cabc43419ada0f2467d836506b60e8c23f807b09ce121c3028dc30fb217fc6e48813077a231c4ae92f30682256431c85bb166518e63ae96208683052440988bf128a0df41a0840b152e210c54943418fb218e41de834115ae210c56946399666210c59743418f261d741d28337066a0d441a0829905061aac6e644e786ca0d6c243881308fe0ef42248cfb1ada0cd41998aed15c2139c59087930eba1b2c099840b0c721adc3dc895912a62514463895d0f7646f40b988710222229c8d1842b039d1f8e1a883a48f771b2c1998ae1066a2bb440981671a9a030c3fa92f31646210c1be8b1e8d972a340a881371b8628846a646399b9a1b1456744e78fb2103c6e1815115190e8e6b683c919f601ec19a833309ce36bc3dd86391b8618140a88aed15c22a34210882d1642104c57b86cb11fa237c46388e307451b2e3a38739066e0cd440987e30d960a0a57bcd6d0c72370c302807b079233ec0a88a8d09ce36bc3dd882d1642104c567833315c20cdc58e82171b1e2a7e0108240905b0ccc570833515da108467d8d6d1b860544546873906b62a7c41688fc953f1e4c46f88c72346238e08881728c7335b403d83c919f6139c3dd8daf066a0ccc2cd863915da2b8447187930eba2a7c8f588fc953f1ce41ad882d902620b48c08b1e91c72c843ec87e11bae1c6c6e646399b5e33941948335066618242ff81c10392071c6eb8dc90fb2161c20c841702ce0a1c6a680792322030c439886b10de13142c185850be2441444383ef01ba036c47e85230ebe238c470957911ba24046e6863921fa1b223ddcdaf066a0ccc5748adb15ee182430285ff1bae370c6e487d915f61e4c3ae87bb12a625749798afd0b771ff43858dd289cf35b41e48cfb00f60cd4199814f09ce2a7c5748adb15ee25dc1e586090c0a17fc57d8dd71b8637243ea85c30b763734382946f1ba52a7e1e48cfb1ada0ef403d8335153e18142ff81c11b8637242c38171237a4a8c4358d2910ee189c5a4cb831b692a7e19a833315da0efc57043c9879236bc1b2835b08fe01ec6b6833506662a7c6e1860515da2b841df8af6953f01ec1b2835b079211fc6d78d6d0296139c19b8369066a0ccc19c816516922b645768ae912ea554c0e08023153e007401781aa969301ec1b2835b079211fc6d78d6d0296139c0b2836906662d245708adb03822a74aa481aa96930f1caa983bf05522b1a273c33506662a1454183bf150d0f2603d83c902de138490b43c99ada370c302807b0e721d342978527161501ee6b6807b09ce0f22580c2c5237d139e0548d2909de007c6e1860509ce00d4a698db48d9b030ca0d44e79b861ce43a691c90a5e149c52443c980f6370c6b686050e720cdc3a68333067202f467d802f023236d424591b3003a363c026852f0a4e4f1c64c8215185d01ee03d8d6d079237242ff84e702de28846a681350d9928862c6832e8d9b37246b6836506d235340d7818116b1139e6b683c91b9201ec67d8bb109be4e7ca0f8d4c879301ec6b68587079233ec5d88b8309be1f846da85c50b9612d4b6f43c98b0e1d2c39c816f1bba13842e5832f1b1e1f643f08d4d1bae373432981350c1219145e7407b9ada36bc27386090c0a17fc6eb8dc31b9201ec0e381c103920f241df83c50782161c1998b831b6a12d436684e10e2e37343ea8b492cf2325a366ccfb16022ec21e4cdaf066a0ccc1e48bf5171e1b3492480bc8d9b0d941b48165015206aa1e4c3d714420cdc19a83390faa289c5a5804b0082007203dcd6d09ce18146e185ff1b92161c3048dd71b5e0d941ad847f066a0ccc03d8c89143a288426f87d50b963294aa983e10d9a314a03dcd6d09ce17fc6e486051b8618246eb8daf06ca0d6c23f833706660ce41e48a0b174a37345d8814b172201ec03e801d18960a5c6c780432dfd2ec601680bc974b161c1b2835b08fe0cd4199833909be1f542e58c91079e312c03e80bd2ade05c21e4cd6d09ce18146e186091bae36bc1b2835b08fe0cd419983c9078e0f2c51087d5146e2ed462995530d9b01f43664a218e2e3732273cdaf06ca0d6c23f83350666139c5108c8f194628bc1e483c7176232846304a21866a0ccc6278c8b14420f541e98ba519423162627c333077e0f0c1e08c4f172e2844650c07d058e1b368d980bc89cf36bc1b2835b08fe35b43a38739066a0ccc6508dd708a6323c6518a2f07920f1c1e58bb118c232dc03e87e70b86170436886cd19f616ec6588cb509ba124427391ae99430cd41998ca1191e))) (q (ReplayFast.packedGroup 6 0x12626dac63d0c863a8a6d3c4e31ad9368ea1088789b334dac8c793ba9b2b02a4ad74d8f8faa4ada6c2c7d524ad35b60ae93e085c7056471340b381660b8c97c4d618a061be26aec17b2481354e2c9848b2cb5353616295569a93225c43b918c9a6f00bcb7d4d29a876036a35dc60f0b0e1aec3fe85372baa5a22692c6270216593268ac5032815343e043800d129d340630b92ec99f7163c2c884db0a061ff4a3a86d90dea1f3c6f24cf7858a33be3eb947499cb00bcac3463184a618c43344ba182fe189a5bbc89f0df50f365bb83cd17422e3c1e08b9097430f4c1e38ba081df03b407780a0996b3aec0a08e749963205457d46338d4e18ca656c55f2995329605184430141328e3cb83a49943008411e838d2c5e49dc0644c9989be1f54a3a40f58a3a03d40674c978c32583a648c7170b75323e01d85010959323644b8116968f05a49ef45bb8b761eec5a34c8b8a0648ea62cc7e12d812ed60b4958a866f0cdc19c848b2bb52d1e2dd8bb500422d1a629c6a509be51c25a3c4e709762ccc5a34bb58b76139c5da8c5906ce0d6c1398c531916349469493cd19dd322e03d802f015e4cba5dac5bb16662ed2629c07b09663b0c7d64bb58b760cd46c084ef011a16ec2738b1f18a60fbc14382c9176a2d1c25a8d011bbe01d419e815510d621bc43b88870122000c0008cf3191312440704b478e4a2d1a5dacd9519ee5c148849566968f363c6d78cfb0e8f05545a345bb80f6318469b8c891a1e492c5788e3f1c1e12d42dd8dcd176a53b4a6788788b7701ec6448d0f2496007c05a874b0e8e1ce419a83330b764e2c6d386531be61fac3218aef15c60f2c5934c8998c216c43928dcc98c301540164bb585920b3c5da4c2f866a0ce46174abb8cee1a4455d4c59866a3602629c6ab27b1313e17993d8985f057c0944bf9866e0cd48474bb5866e0cd48fa8e52974b00bc87a4b4ba7e201d409994c896930a1c58f4b438c0a49ec29384bf29552cce1578b1f866e0cd4a5a4b1d89d2534a57bc6d10ca52b96158802c95c3113c4f94adb889e26ba510c08711c7133c947475d86ce0d9419b833504fa0a0c35882f28b5b2b6c57483cb15f5139e19b8335296d01ee392807b09ce1d7447185ac8b6312ec01c45ad8b5a1c5c69b45ad89de16b42d8817f026e28841438337066a01cc43596f704f928862d680390b5a16c409b807909de05fc4358877011e0094313919709661c5c70789351c8d16c62d685b1117f12d401c45b18b62288457088bf066a0ce41774ae186ca0da45c181b29443383c54e87051c2516c62d685b10e2e38fc0a8807310e244a4a138b831c8d16c67078fad255916b63a587390b5a2b8451085b1016e007c1f785bb15ca009401591c91c1e366432995a095cb007c1f7887709de0cd419c808f280a05f45728d53243a382a572c4ef10ee023c0be85bb15ee3584572890711d659646a445bb856a16ea57bc335067204c4266886c917f1c5c6b045b1920a288457085ad003e0fbc57288bf02c62bdc2d894a91c1d16c648b84ef0c0a534c29385b11bbd2bde38b8e3e95cb007c1f78d5d2952354a2d6ca210b5a2b8638b8d0e8b5b0d941b48111035605fc277806d15c204d40618ae50c0a15f4ac4889b220a131c48b85ac95cb05fc57288770c4e3814578c01f07dd2b9609a817f022223a405b801f07de29ec7028175057216ecb2c8da28b5b1ae42d64ae19c7e13bc061941b0056007c1f78e0e9443288456fc4e110d928866878a21153b0cdc19a95b094431c1468a48e38f7601ea45fc36506d20cd419c8129249a0cba416d2b110d51d7603d875d0f770cdc19a82a529691d7638b8d848e9b01d4365c86f11da197625d934c8c7304c4094858d02f516ee1368e5489cf015403d43a389be4e3a194c2e30a0e1a9437c407b9ada0e8c6e4807b19f646f495489072c7d01ee03d80a92a9101ee6b6801f07de36d41d18dc9065201ec2fa836506d20cd419c8d2903660614015862710f2484c44b84e72c8e504c6a680d70262547c2bc85ab1b85139e19a8339026604d40948d4c87df0cdc19c848b26210f260b28a2087472d2427484b90746370c93d8d6c8747183403d4341976a0f2c5d043298746375c1b2835b090e35b419983c907de2b6c56e84531b5e12d46da8b8306520d040b38a2087df0f2432e83a306ca0d6c2438d6d066e0ccc19c84e7003e0fbc00e8c8d006a18e2273c07b1ada33ec8de886f255223b448384bb2c664d2c6e4860d1b850fbe32e8dd7066e0ccc19c801f015200746948035008236d41f784b916850fbe32e83370672007c00e80351b6a13bc01284531b5e070c0de808f10ee241425c83332c622e4c0b78dc287930d941ad83a3090e01ec2fa8d6d066612cc1f783c900b2122c50589931b6a070c0de84e90a1a241c48292a910ee01cc3138cfb015234a21f7c3a31bae0d941ad848700f60ccc56d8565106a2b921d1c3ef1b920e8c03d8d6d09ce16ec32e86cb2392007c67d91bd10e244a430c94271b851b2e6e48d6d06ca0da4199802f006a34a40d98db5030a12d45fc465d8666122c5068639896a36d22ddc3330792283c29385ba89cf0fbc1d1807b0a46139c2ddc6191b85139e03d85f51ada16ec099813b09ce35322ddcdc90af635b41b2833706d20ccc19c85ab124221d42dd8d29017a06cc0c29439003e) (q (ReplayFast.packedGroup 6 0x2942708fcf20ce37646ea921701523cac01390750b0e43d43068b830b8e4174291911d1741009e0bf84ef018604d42ff9647232e52946d292d91136228c3ca84310dde21f40e69493280a040401389629727419c25d90671bae41bc6ad80a51b2a3cac0b2858d09c23f3c5c985f50bfe171c83a85231706124c82e88e9297a21dc47a85032da241ea5c9d0671bae41bc6ad80a51b2a3cac277801f09c257940b2858d1f9e55c44838905121a23ac43b88a90926148c92e85cd0c1a41d497c8185004a00ac049905d059212f45c980ff0aa20734255814b09aa4f8c1254b9380ca404c59dcb3b01aa591259dcb3b01ae2e4a809c38d045645ca75bc10b2661356e83384bb1bae41bc9258eb720ce356c7c2861b0e2e41e426f927f28be092c29194f69bb74b340394d5b9bae41bc9258eb720ce04f46ad8f2b00e621ac8cb907521ea2e0c966905c9ab7419c25d936d20ea160483384eb1bae41bc01684df0186492c75b813d022201ac6ed817d27d64b5c44c889b050e23b426384950d2e18d436e970f1ab5376e057802f0c36042c9258eb7013e07f40fb843702da092c2409697202619c6338955e9baf419c6ed90751bae3f3c9cfc4bb0a25375e6ed90750bee4eec6eb8eb7273e12d4a6d905ca73f376c83a8dd71d6e15ec293940b2955376e6ed906721ea500c2fa939f27c202d40858133028207dc0ca8f84a8074d2c476890911de44a49cf96a51f0a02acab88f2aa73f3f3c9cf934b11de23b4894890920ce58c43028f2b2d4a512c7c253e1a806419c87a8ddb016a007c30a810b0d364f847c281952449500e6ed80b5096618540859402a81702d400f813302b2020c156824aa7774eeca05857b0966149ca5585f720cd502e0a081591f0a488c1255403a7c250b47c253e1a69623bc89487ed11d24414293857d0186363496f85af01c205f41e581f702d2092a9ddc4b326ca3ada87ac4b521e946ee14c8c6ca1274b7ca5696a4814b02948378ddb9d6e375e9dd9364814b3f3c75b80a520ea4eec0a480732552241cb199066814b3adc7e781491bae376c2c393bb1706183482e91bd128e4fc42918635259a3cac282802d09be312484987c9014a54ac8dd86d8a73f2e0c9cf53d98a4e42429ddc4bb20cd4e7e25b905ca1fb14b48ec4d5b84960a1c14a90fd20261f243558d5aa72b005c098538980ce018c019942aa1eb2e0c82e42f185e243d228bc5190a2e04ba9a0c76f0a5e1d2489f48e590620f1422b88e52c3d0c2618494948f831e4c3dc87bdaa12468a394c7bd0e521f02987c333071a0dda0f0c43903c206ca8a5c4452681117e215914a88b7117c1a8845aa5ff1c7c382904ea5f358cc9699404a5cf02a490b410d8c3e04326c7c4df1b1d349e157944492a31814693427b802a09ea19bc33712a1081e3248206994710b46514cf789c633da6fac5891be945962ca9490a1430814b654e118d623842076c0ed291535de03d8d769c5316ec714509b82824c3a84ac50325fd424e26f9402a107136ca2a4bed97da01da826c7a309b9406625b80389faf030c0a092d89f17459403942cd859a4c9279ac593034a496a5f6cbed1b56424c7eb861502163cd47c58195214202d40ae81f69e6b12ec630909b21263f5c0618c611e6a4064841802b097613bc036924b272a4254474857d02824b9c882885b25be1a5c10083a10e4a41341518282a12712ec6308f3509de49ec85092f92125428663084bb213540665f68ebf970636aa62ec17d02552fb66308f352712241c48292a910ee4e7c8268bed1d7e4f4403a807320320a1c850908327763172850d10b23a60b248fe90a0a7774e2448392a9273e41345f68ebf27a240640108075040a23ac25d84950c6a0a1c120823d071a124c2918073291e0d2c08584bd0c361d9c2bb4bed98c23cd49cf904d2712241443b890711d612ec27793951fae06145f6809321420b243968643246640629cfd389120e23ac44b84bb18c200e475f80b7272a3f5c2498527212a56bcb238f8aa72b12ec925934b21294e2663084bb2c663f5cb2990952496426e84d8ebea5f32b7c84a524d8baa36aa84ec02b0ffa140c37d86f50592195c9c4509b8072424e392904ca09713e4036885c821b11ec0864f3385da06946724ebd88fa4e526d5c077097636ac84e924d1d7a1c9438b87212096426c12580550d4a3ccc27792f921264cae3ea9351193218d4988c28716954be603b924d1d7a4bb625d9364a59b21ac43788f511da4aee98d866f09294ade25d8076a4af3184054913a9a93241c6a48904a49b01dc92b924ca563326412552a3803e4f7292bc0772892495a946c2b10db918ce276870f0a1a4b341254207840e197c31940ad815a00b292bc7252095493638b909aa4931154125523b89aa1b5290ec2872c3547ae1d08d80a3930814b91519389f62fb28c8c02b237a21ac47a92dca31f12d42494e118542384234dc00b0d354616153928ca1fb0a6c1479078a11f149c0ab957c9d8712445654e7582b6557a72ac19502f1394e962959e9c8f4614ab64e3f899a1324a7594e32ad9389e8c994ea9c27102c707c3f70505382e005801100c53816a63951c9be7004c00680629bcb149c5454ddf85160a4c8194dd3896e35ba6e4c8351b9132ee40e8825102e32ea6e6c44305e537264188cde98db31b403c4dc3a656) (ReplayFast.packedGroup 6 0x1ae63da81590a4e2f22319cb81170e16845be45a9871e0d2c3b88d6281cf093404b8dcc81a3309c8ae8c2480df01dc068806f1d52039c97f8fc081a301bc75480e71f822e642d486b91e3a042c03384b3097a01dc016904524c218cc06846b98b5236ac0738fc11732042c03384bd00ee1ae482245a980ee16a46d580e71f8236c46d78ebf1e3a19ac9dd4ebf8042039c7e08b990d7241145ffc03502164b2235cc4b921ea1c5c2498bed20fa149c82445a99b56401403b86b909662ffc78e84bd0b5241125ffc6b917fe12f48224bff805a01dc0738fc10e42092c30f80d180de3aa407380d11f811ae6ad5807700de3aa40738fc11732042c25d86b894ef15ec2fb905c8d732b749d58a768c67186c82445a9a1ea4d5a19bc57d127217dc8f4406f81ce3f0419b8f1d01563ddc037936d1b5616a403b433780da01dc19b8dab0b53039c7e0924b209217dc00f863317fe2fb457290450af617dc293934b11d223bcb1e91290d7216a25ffc0e71f82492c8248da72caa3dda572c10b006a12f4a6c463381ce3f045cc84b3096a58d4822433780ee0cdc25a9392866f01dc0738fc1249641249c980e71f824d2c47488ed10ee23d44848627221655b498d95710c2a05f429886e90c0617b4b6b904e81cf06dc5ff9049066e411403b84b501ce3aa43198f1d00564be49698daa8c672e645ff904901ce3aa42708ae481cf0cdc8228077096a039c5ff9049173225e475f8f1d005a05243194ebf80ee0cdc82283bb896a4b3a073cbff209201dc07384df0775039e03b84b317fe41240db80e71e3a3afc1dd40e7896601dc0738ea917322b9600f8ae5010d039e5ff9049036e2e646d88daf00e21c5c5f68ebf1e3a41e40178dab01ce5bec0b84337897a2ffc8248b9900ee00d45c18dab0bfe4f84754801f2b5e0cdc0308f771e3a03fc09a817f232e54129f0cbff209201dc5c18dab0bfe4f840a491bb8976327a5ffc07709762ffc75494412552241c8dd4bff89762ffc78e802d173244ec802934d11da24248ddd1bb21192ffe27793ea97332e64754807701523c7427780b51f822ffc82493eb897649ea9e4c1850af613bc3028879124a503c0494b9980ee4f248228bff20924fac78e8b831b5617dc5cc8bff274241229f5cbff209202bc7e094412552241c8dd84bb21194f2603b8bff209212d49b2532b805658b297fcb830c2a4caa891c14d28712ffe03b91231d5202d40548f1d17fe4e4c969c4e11b6236bc25a8ebf17da541c35d92fe97ff448c75480a91e3a02d47e080771b562ffc82292cb896a07325ffd1231d5202a478e8dab00ee2ffc83e86192a0e2fb25ffd1231d5202d40548f1d00ee36ac25e907d09762ffa891c07722464114965861b25a5448e03b807127923f0405e84bb22454f265c18dab015e4f2478e53e189da13a427584ef209e41146d58f1d0916314c01653c9a0fa0eea965c4e9096a3f049e481492596327a9e4c071017a00b426f8fc11b5641e6b1989072552225c83c91bd1d5141e600f80a91b2a02147bb813328a13afe83e90791d7d4e4e5c1904497ff36ac7e085ff005a3c74b19818515fe241c5ff80bd11d606b49c98492a0f300ac7e092f91b561c2c82786a520f141f627784bb20fa3f040c29633120a1cb443b8643012644f4802507d89de492c75487df097641f49ddc70b209d4eae06b80d3128d4cc60b293dc804f13bc6d287f1004d36660c58d98a59717d45c1904525964b4c7e0532ba08a4b4e06883baa5974b2c78e8b83208a4b3e0a48ddaa59717d4930936d20923f04304824b20de00b2930d2610bee18146d5936d1f8149860ab8c9f237713a42758ebf9d7e4112068cdb11b5e12d49b2904909be0344099813d1eee16342e592cf1b1e1f6c3e48907049648d4b9785fd0e1e36ac9f7904e81a312d49b29049093606dc0688ddb193e251c9f88f1d0a4618d49b692cb237636aa8c7d0f5231d44268849404a3ef4f24a02512380ee122c01685010c6604dc891463380e64fc44a392a90c6a148c48386332c6636ac629904ea37717f412551738d560aac6c082050db21b6c32586492e461e8491a874f0b2a1372891d3ab1eed447600f80a9010d443e0c29192a1eb13bc47488ed10ee23d448486272ada1754286507d8d4a4caa83dd15b0ded41e627484b9213a1f7a83ac2d9251528861548a208f471e8c404506f89be161c3ea957b2dbe172a833c6452375417629394d69f9f0cf41104f85849a0bca795c7730481376628391229baf0504ada4dd58faa17221ddc71717d909a608595cb04e209a41dd819f0332395cb4a91e48777572c08580bb2d4607f4957846700c20eec8f24d5b8d560a026a4c7a9129d302e3a487430b312fce5f986eb181534a62f181ae972719ec61d4b418d2219dc3418c3892c718f43218fba8f2b13bc6a496308ddf189c969972e8c4b06640cf962e8b0b06448fb42cd89f205441664583826e465c4358b62839b00ac97c41178c2a164c5a0411582fa4982080c4db2c09039e2829236814b375c8378d5b014a138400f80e71e5641f401640e79bae41bc6ad80a5020205bc1258b931f0a030c7e7813520ce37646ea817f004e41d487a8b8320ba14d45d0887910f621f4442889711d623e44538117022a124c24a956d0b0a160c69485290c4a039c887410197263e146eb906f1ab6)))) (q (q (ReplayFast.packedGroup 6 0xe3c004836b08fe076c0f68aaa874f10ac1d3435194f6556c1a891a302262a6233ac38f046600241b5847f03da2afc119838f00120dac23f81ed06961dc4593868b165d089e1c7823300120dac23f81ed28f62c441c7823300120dac23f81f128f607b45858051071e08cc004836b0902204c23f81db07be51ec2d28227180632a4215811307a21e4c8d188cf12b60d2c3a88258844f01442d2838f046600241b58481102611fc0ed83df28f61d4c11383870d1619d412c87bd92b225143c24675a8f60e3c7bb8ca684b30f44b10422797ca3074215811307a21e4c3de962080a30e3c5c98dc7071e08cc004836b08fe07940f68ab080130e3c5c98009167209641138b41046619d41c7827300a2011c02e822f0446238c4d88689137e00724d8c9b90039238e4d8801c8ceb2ce41138b410012371c471867500b22ac27bbc77106953c76545875515252f463aa875b17b52efe4ae92f2968307940b84227844e13848db87712b9e00848224a7b870e556a113c2270eda10441c7961d27be1954424923d001229ec02b8b3904b200247bb836f1f820c84a3d833316da19a45a0866694f70e3cb0e84110046020c0d38a930d062a3a113c0091eee10e41908233044e12140f281ed28f62a2c24281e503da07c41c795cf0696008c3b38085155e2a3454a85a114f620ac40c8bdc94f729ec86d4bbb844608ac13e4b6b96d61a4c5dd467d8cfa2efa471c8e30d1a4e92471cbd30d2a2daa113cb3906663ddc1b7846b02ea09641ef95cf11c60e3c1a587710ece1cd4ae7802317a2022c042822700b2010478e848b152d2ce67bb843904660f7ca3d8b39099e136c096813103ca10448db800b090a1dc4ae7891502f641165e891cea00b2b24569868915a133662fd85f71f892f461158057010d2a5e334867294f72a3453d85d7152d19d633a8bba97473fc47f484bb17452ce67e083df23aa573a004cf7708723f041ef8133001204b4ae784db23a903c659c8bd0801303c411981f1090a212c0998fc107be51ec1c7825919b2411426c84cf200a022c004800d1e3941161ef8fc105024016ae7838f034e08cc07881f1090a213411585671849336609992991646475c9a881a709be1b6a666c4c928312c865908bed02a6051c7b44cc7998e168c2d28ccc998f332c2d38cd896432fb47f981391f3d03c61198b211eee10e47e0832107be0e3c1a587672b9e008439b947b198e016402080570ada401407891e7017a0e3c1a58771239e573a802c133262a573c9208aaf04b20c940458227003a134426b85ee998f573c0108133262a331c9208aaf010a0c92663d5cf071e0084099834b0ece1cdca3d8cc7010a020c26584cd044e04b412c8f1d009200d49324cc7826640146634b2182663ddc21c8fc107be07b45909005825204b400b922097033b6c7708ed1154a17f42aa955c964304cc98a95cf064a28860118a20963704cc5c08b20962b056403b4aaf899213342f74aa5962a2c6c55785d3154939f673e8daa963717542eb8b1a9eef0e3c7bb4fc1871e10dc7bbd67f0e620d2a78ec01d0042573a75fc1db1d5310e40d74255886e0954b3f4259871e09626f7c1db16cd35fe16982092b8a0a1267fc829174d331e0999315064932d6101823c9877132c26b85c6864b30ec65a8157064932d661d8cb49647133cb8c43ed87da01da074c5d901d12c565918b150bb22a9a61ed6e5095613fc3274bbd8efa1dfc4274ba797b620745ef4ba3976e2f042d08bb884670e3c1198b938ece0d2a119c3df2b9e08cc1898319245d2db65c986910cee2db25c9cb6f0cf62f5a5b3c439198519f65b3867d0d2a2db25b3cb670cfe2ef255ccba30cfa2e9a459c5210f561d3a190c77f087659fa119ccc72b9e2e4c1908233046a2ae461e4263870e098c459878499b7122c3344cc7987a2e4c55d8cc5886e1e0412b967e965719ec5954cc3979a06aa5dfcbbf16de1a045eb4c3d846646dc3b88b24972709b4ae74233ab9e0f7c119830f062a088c13e4b4189fe1bec26d939924a52ce633786850d06331a2d4c6350d062e4a119c233071e0d2c39a86350b522d0461e84bd0cd20dac02a8b390cca159c8b5884f0ffa573c15b82b5096600e4661863d1d263b5473481cd1d9516a6ae78cc5001a16a2662d6812b9d330e31e8ee2987b18d46124c3b82aa04fc8b8467596ce1a2c5df46738ce619d212cc34b0e6e033a119d5cf03da18d45a084670f0259fc12b8321046609649974c398e121c848664673987219cc3468689187930e661c867d0d0230ea61ccc390d2a336a5e8cbd10cf21a3c66d4bd1998a19dc6614bcdab0204a25e5c01b05092e4e4f5868714c50f7e1ef95ce96832d048778b9319b52e662d385a514912e062d385a516150f7e1c7843507be11fc102829f0b512d765ae8cf51a1a054c67f4b5d96ba37bc0a78d7e96bb05440ad8d7096b312ecb764b5796ae2d645e585d917a12d662eb85d517992d5e5ac8b570ba62d721efc1e503da07c41d0947b08920cec98a916b26020f7c14382ab053e2e045cc81551aa92e065cc8b811dba05646d8cb21151a16845454b81970236be768871f1d5d2e66037964317d92e063da8b21952a2c442d18b2087bf10d41c7834b0e661cc4a448771040a0ccc1ef801919410f7e0ed81e5071e0d2c21a87312cfe1ccca4483df0255) (q (ReplayFast.packedGroup 6 0x34f40048405008e11840ed826d0ac22d02023c0df0012101c20280511a7a012c3b98a97081215742b08675008e14642974047808e088c010895f2bf625a42d2898683b7008457640df8012101c20280511a7a012c13e8a9714ea0fcc1c7833301be076c23c8b25159e2c3223cc051004234f20edc04b03b5037e0048407080a014469e804b04fa2a5c7578a971a1a01443b98d3d0a460024202840707e60e3c07f833b066648bc8c28cc504aa4a84aa184d50d661ad47328edf0e9e145c28a8e7b0962030c76380df23a621dc441427d8046020a0edc0510ac2002420290048097014469e800900ae012c8e84053899a132421c843b0be5014613e863d00a618dc0048407080a2c9c0ed8b29152e1a2456a8e8f00a209f41f984090fc655742a88b1108f21b145ea44798fc6557409a8b171cf604b4920859708f23b6c2ec8b0896231b1460347e3955206ec54740538c6e00242038405164e2ca454b868915aa34340288a75066610e43f18eaf00a62ce256acb270012101c202840916222b523f1c009080e0fcc1c787e300aa002c6f74b1180a22c9c004827d08121b145884ac9829a459a0edcb270012101c20481f10eee076a552c1411ce5076e004847508c6076c23881f1164e1a2454b8a75080a101c1f9838f066618dc5648eaf1a1a2ce491791852a86135426d86b5101617bc5c0463780122c9c0288405154909f65938689152e29d4004827d03e2101420383f3081218dc564c0831592022231bc7771db909f6593868900a22a5c53a8009080a101c31b827d1653007c041427d9d263b74293814d17862ca45db42538f023314b3f825304f92c9e1c7804b00ae0144004840507e647441a68767164e33143394b2784fa4a2c3278672960f149c5be4751ac2a5882363c259290e1e4462f468980a21d44344805718491a2600484070d8e1d44028815715122a3c3448a9295ab2b5453f85a715952c1621c84372d591f8e202833308c22bbc1a6873123ca4e22363c7e303e21d440288a970012101420390050d8e2a3c5938293053205247e395bd1f6d1b1e02887510d8e2c142488b0e8d8f002420280510ea21f8c80281f10d1200242038409160e2a243638b268fc71d440288009080a4014004840708121ddc3f14b298d122f1a586d185245e2c348e84b259b8a2ca48c2922f161b1ac421b824d25420bca577c26d0ce92b2600695c68fc71d440288a9714ea002420383f308120ef4aae956116222b240ed8b270d8e2c945868aef10561d4c3c9825912b2254c4a288c70fc6556a593ca9714ea05247f94ac9880a101c1f983bd164e1b1c564812d0252136ca504ac980e22b22593cb2515de2aa4415875315af1e4c1d3950904b12b3623a893695934aac7cf4aa595923b0c56847518ece0144004838f069a008431b805723a118de1c78767069a1df40048405066619d449b84652c5d014eb17867480a315ac00484070812159c02c8777001201440298405080e016404184b3152e29d402a80391dba1c5c768405180b200241de840907e610142b38555080e1ddc31b8321159a014454b8a7500a6020c59c805d1c6a2b3cb3f843908ca17b455281290ea23e72567ce4105263432566cacd15aa2b145678bbb164e2b5c4a985d3177d18de0048409080e159c3bb80510aaa2a5c53a840507e60ef41c7836b0216014c243808310262f9459c8ad1159a2b545628acb0ef6143c3ac832d0f2618dc4344be580a60024202805d196918ce6238cc518fd01460048409152e29d4202840718f22f942b3900b201e18cc361805098f3014c004805d23a12f962b38be50ace01643bb8c758e2e41aa5f2c64300a2417a594d06b053247448054051998e0142319c63317ca2ca463d4be58b4e169463a4bbb905620646414b399bbe3b741468e9e9653168c63c4b2795aa2b1456987532c412c4e26b801c96132ca4589849116112c465888b2709222c1a54bc009080a2ce42ae8409080e2c8c1f994a1152d2e4e21c81e100aa121a54bcb390aa22ce45c98bbb09962a5a5ddc00908122ce42ae84071726173426b8a978efa1cf439883730f020e3c2b3834d2dca257c54b4b938012101459c81f10aba10242038b2307e60e3c30c8bbb1726121a5e7c01f2aad2eee004838f16721024203855d0ace2c8c20283f306661184b3f927723ca2eec0258d7e977737cc1414b93886e0a025a0d67f0f0219ca59cc009080e10242e48d3d080e10241f98b0b0b962c6e26791849617136c8c24aed84ce32d24afc021008e257a575c01f237d2ac605e8041014d2aae0c596a8954f13e4999456d81ea033c28c856c8ceb0084941806288671df43c18aa51abe393c33a843294eb002420484050dad1dde58d8db08ea310cc33a8a750d17050409e8ee08ceb19d43458113151a20ac54a468b95ea20ac5764675954e20ac556443395262bcc0898aaa87bf25644a98945118e0f7c8b48b31158229ec58943df95e62acc53d8aea86a33fc476d81371f3908ce26584d90db901465ea8bc30b422f3a004c3df001201441268bbb2b9d01468b5838f172601441c7823300120dac23f81ed07be2bcc1c7823300120dac23f81ed07be1a4455942278f22175c219877680a3089c1c7823300120dac23f80510902204c0ed81ed0cea169c3ad83d10f2609644ac8953128a231c1d383510466) (ReplayFast.packedGroup 6 0x24129840507e60e1c12342f7846e08a43b883331e72571458982d0848f0024441804b080e1ef40048253041a220c029804b080a101c204824684c701545828486848f2a0453e8a951e3a2a4c5468a7f05ee091c415826285a31eac91a4253871e45440234053808e582c02941e1827a05246a2405385a20e3c00483f3008e4544585838f0012101c20281f103c215440239151046e014c12980df07e6159c0978e0b070f096491742d180120fcc203838f008e45442ae84091646461214ec815158109ae2da813519e9014e59480b72aae022c24380530c41094e0258009080e1ef4004840704a62d841358567171109ae004840700961a545c5425384a607842ae804b0012101c1f98409071e07c4135848708760be40528cff174e205c5ee426b8ace0ef417a826b17b62dc434a8bc084d71b141358bc7137a2ea45b78bd10f2610a48a68247119a233c45c88b512b60b4414e87bf0dda1b942ce885d264909ae414869116ca4534a84894484a7012c0048405080e094c23c4259886e0c4c24342538aba012c0048405074a0e3c00483bd07e61014025855d03c209ac129875b070e10b412c88290d22303456b8be084b31d6c0258009080a0fcc1de8c5b0f262fc41d388cf12b6096438a87be885b07c42f18b92870f1d6c0258009080a0fcc1de838718b6320c40b842d2a2a1bac3738632870f20a431b8953118e25743488c13181a1e443f183a717c109ae0258009080a102460886911901094e2d383a483c3220c0f0825304d6169c422800910261574025840507e60ef41d286c502820e1c4598c1c870f17cc3a98cd5070e45a466788c9198a25848dc8c848be71f042168cd50d2230da1d2c6c7181d0e1e21686e722d24bdca3f426b908a002423288130aba0fcc20483bd071e0ccc1c38cab19ae09ac61a90f919a21b9c37e426b80120ef4204855d1026094c1c383f31956211466b86891282012c1358cd2870f002402583f308120e1c65788830d2230821c3c845070e012c004840919be011cb05869118890e1e12988450012119440983bd070e250437e804b0012102437586e7074a29ec6438cc519b90e960048409071e0e9461f805716590e961998cc521f2305a1c3c8c712ba2312135c3870ace1e143aa87530d2a3302129c333071e00242038405009611941298b850d2209ac5af42538be60ccc1c78009077a10241f98407009615744098465108a094c4a28bdb17be0e944a0895f16e209ae87c856704d50e963cb842d118e25741d287f3171a1b9c6628bd8928b1e4c36287b917a21d4c5e345f386660e3c00483bd07e6101c025846504a625644a98945118e17cc12e895f0f261a441d287bd1715257e00488130aba012c203840917b629ec5e445f392a62574199838f001210241f984070096204c232884504a617cc5b88bdf21f210b43cb87f30dce2f622f9c953118e0ccc1c78009077a0fcc203804b08ca211412985f312a62574199838f00120fcc203804b10261194422825321f2159c1358bd717ba10b4373947e84d71a3c135425397521a445b290f90ace2ae20f0c00908ca10141f9825303c2220c0258009080e2db23deccc516d917ce6518b72874b10a41d241e18f7a17cc0f0800908e607c42fa8047080e11241c780ff22a2186418081d127be1b1483547bd8be6002402583f308121ef43488cae8f7b17cc42288130f7a231c4ae88c50096002420488450d22337a462c00908120ef42168797074e45a497987f30222174475f8bf3198a1b9c60447bd8f7a17cc0048813009610244a08a7b0ace1a4c66447bd8be600242ae804b08121ef43488cd28d131e5c463895d074e45a4979868918091ef62f9855d009600241f987bd11671a4465447bd8be6078442288130aba012c00483bd0f261ef466a86c50e52254c463895d074e45a4979868918051ef60048813077a0e1c3a987bd2c4117ce441884510261574025800907e610241de85f3186630dc60e8c35085a1d4ca8a86e70dd630c46628c149107582c02345f38012012c1f98409077a17ca3f1d16925e61a2608885d11d7d17ce42288130ace184c34485f30222044c75f8be70d1e2f8a344cc1b0d1e307a2f9c5f318861a3c61645f3a2d21e5c467895b290e31043478c2a83c32114004881303e215740258047080a101c1f98409077a582c2b3861903c211e406f81110be6303c6088c0d0d12304a2f9c5f30d8f1a4463b46898c6e54248b445f381be044434486370be61a4462d468999021a5463946378eb61b1a2f9c953118e1a448b48c8288f32e143488b5e83a33abc0e88fc683c30e3c309856700121014023960b22a208dc3b8840707e64f7c041808b24b2010426584cd03c23ce409680cf0e921932025c0470012101420383f3071e454411b804b1636022a12ac43b1086121a111d2f10a4e5bba028c02b25b9012e0048047071e4544b05856b0ac615a42ab804b00a2010411184070812172411b82290ee21df420283f301fe0cec19980bd17622cfc324889f1ba224dc23288432cfe17a412a8097286604b446280df16ae2e8c23c807310de221c31b85f3116518deae285f3817e036a23ccec91db6534c7694255a28219943528b76844711cc49b40df9ffa2b2473d81351d1d014611b960b0efa10141f9806304aa48ba025cacd0011011e028856300a2))) (q (q (ReplayFast.packedGroup 6 0x242e77f84d9099628dc36a8635045a08d44f08a0b0d260f8c9f848cf85622332464c6650cb228ca029ceff1e1a23243d88f0900a6233c48582c3067a3bea485ceff1e1a0f8c14387b11e12396c03c886f11da242c1558efa9217122c9ab8f00919f014c77f8f0d119e3bf4228848511921ec47848a0b0556581c1f2c8291469014e77f8f0d119e3bf4228848511921ecc78289f300760f941f083cf1cb626bc5058a1d02ca10cc87b80531469233e7868eff11921ec478484d909965c82464cf0d1192233c48188b5054a3c22481c48b096e3c02467c01b22fe3c0c3878f0a919b136426586da91933c3477f8efd090a114451b48c58f961f7491a48b989b2006c92186ec916b4ab41518e5a8f5f15ec3d793e491670824172963891070ac4355850705da58e414080130036029c093877490d3030c2be8527269623a447791050fda44a4a5d484b89c2022a415c7e12a721b5440cc28729cd1f8e05d810b1a591f0629385ab122e246c42e88ed0d2e4c9c97847bf91d24d2a134c61504d11ef62fb857b12151e8e1368aef1be64eb403341018a0623a408087548f2318d46b1477b851a01ba3bbd7230db51dd635584e309b91d76421880a874f1e4c1d34415875e10523adcc8d10f11d5625a88e911da52f448485f52e5d1d46015909a8ddb4c5c701403b852600ec331c7251fd50e3635a83b3230900ee147828b050e0e3401d87251f6900ee39286ab22860b2403b92eb095a00ec78186631fba04f4039886b232e2e0c7f44663896e442c331887880772c7c6bd8d810766566c35592eb095a450c31a9377226600ec7ee84b71b6500ee280803b0a7212c21c6c2870dae0a1c145828f2ca21bb47db838d163e1aac3d687cb0fba1f5c7df87552b2a1d4425647558dda0a2c143828f2ca20e347db87d71f7e2c7c3e58d690fba1eb435581570ea212b41d88283002e082cb33817d059201cc435887110ee44a49148fb9034a3bec04984ef1f691d460ab8d690afa527c994886b10e217e488291291f72380c2d783a10a460a0c00b820b2e551bb61438205153e0a1c145828f2ca20e34ace84ad1ffa0cec6c083a10e4a3f9c70180c30a4e5aba1c6cb1f0d563ec46b89143040a360421e86ed0466008411e8241071a3284b5346ed840a008411e8241071a1b1e3b6834a8a87150c12046898c1e41ba331d2a911d601cc24a86352e1e3ff22f9cca5035d12b62f98f64807f00fc33184ac8cff0ac4b1c45f38be61c947b046378c6a4d42319c4e3056244722f9cf65097617cc7af8f650c6e39bc9a693650e1623cc7b38f6b10ea18cc03a467d806a12f47ed46379eca512431b45f38be61c2c7b246378e2e3da2319c633291a3d7a319c299052a3da47b186238d4a34722f9d48d1ed516d625b92ac8b4f18d46c3459da98a0282113c5a1037e2064113456d886a212c1fc848281d31d5407489110f09155641b85548ac30e5c8c045558706071c4a5955a8a1f110c87d447988865832230c5910bd110ce3b39608885b1d9c1c8834c81f703eca944009aa960022204c4031f0d0f7e3d1916f0db50e9634c84fb12050e1e6488e30865b23ac9ab43219a0e2bc46ff426b8ffa48e2129c04b153a324471887bb0e0238a211bc55f0ab221620f0c7f11b49074665d8dc9197d012ea7a804a82ef16ec6ff41298bf65302029c8151471012e2dd8dba80932fe43ae404795ce0efc57a4041885e039446040098216014c02580470012101c1f98409025209ac1298041009208bc4098771077a006426584d7192e10a409780df074a26cc4df89c1135a269c5e88a7b0b421d42024c009008e1dc420283f300921cf4704864c80930e3c00483bd08120fcc20380470096014c094846504d6094c0208229046e007411788130ee20ccc190856100b215540bb877703a2078408883870eea1a4455f8ab5156e2acc3a9850f065a1e4cb10804910d10e1e088881303a21ddc5978af3161e2c6419687930eb61dec2878869290e0126311804907bd07463bb843282ef0024203840900a60e3c1298047045208dc020801d064212f42aa805902521194b3f8405009611cc135822f066642f4adc81d102ee0e1a0e8c5610b92016422480ff0eee10b40e84433951629f454a8f1d15262a14b10961514f510b62168abb157910b6348830115a5074682f90691f8e17fc0e8438783c229f4549867f15210c86004812907e6101c20280470096014c1358253008208dc114822f0ee20ccc190862b05050c862b680cd00c611cc05e874f0b2e04b404b922e84fb3f2466c8fc6809303343a785970ff206cc0964041871e00241298047046e08bc135812908ca014c025840707e610241998011009201040179277179a1e040f0867c84d7011c1c7915100121014203801f0116133c131c3f3230904a61c38128848f465424c41298012094c20283f3085a0e3c1318009080e1014129827d0252011c11b888300a60fcc204833303c22f3470585610b921ddc1238ee10e423b42123c1491fee1c847f341e181be17242b08063271200cc0f0826a82530e3c0048253008e08dc4418053080a101c1f984090666091c2a58561070e098c0318e0b1bde00cc09483210bda11e42308433271111e6243842d886e48ba1c3c38f00120e1c1294429891a132c2e5852e874b26dc79c438787e610141c34247871e) (ReplayFast.packedGroup 6 0x46f21ccc39908f12a963cd876110761f9245ec8bd154a3aba573c82f15cd2c4621b8313161f07b49154b0d840a0a9caf64b0b9b5a2bcc0ac8e8e96131e843f548658ec61932331c6631f950d5e3a994770f0a0d5c4324af584de00840338df3071e08e2579caf30292053475d4af39b5a3a22064c03101912306072842511812bbe392806e880f101c0d84aed90921582573c5a10e512b5e3688c6a95ab047c21f840895a7187c49b4acf87260c542404acd83ca48aa564c393062a11fa560c42308ad10161c5840508fd0106020888d0f3d12c6a0684b095771d942b04ab98bf217dc7cd4ab781b203544c94ab5822606ec2564ab3934e26ac10a89b88493005c8fa40418ef209240204a9f83da444254bc38b080a120212bc78104ae0dda548d1a1274d2a3637a82570df52a2e49894668dcb18c4334848f00391b8e2bd84ef00da18149e494cd0dca1b8c04995f50bb92a163ea84df056e4ae436d8dd10c964f14295957895031e0cb4a4a7b8d4a137c28394fd246a130c6ec4479849a11e253ac2c10dad2786160902092bb18d4abf4953871a566a45cc61d2c1d0e5609e87e311723dec1ca86618e323e5a1cac7e3027a04cc0a484ad117a055403b88b90c3635646ab84df0fc20e542e5890b2d9e134c29186610cbe254c7c7465f897a197cadd46618fc25b3c291861b09be172c26d84d31ab2355c485839512a63e3c25e95bb0cc24cec36a4953896e540245cc1550fc601dc45e8149027a5b7425647e3916a052409e84ad117a055409996dd0fc61f7a45ac7251169214e4088852916b22e409e88b49173052409e84ad117a04cc0aa872500de12ec45c494b8a462cec2198576917b04cc09e8157029212b40388325117a3e4a4a2c2af2c7122f639287170e423df47cf8fa3017611c4abf82bb0fae3d5445e43959ab2355c143839509be1f849b78e450b95242e90d92670a561f32481c2a723f9233e355966489531e0c3c084a891731f8426f861b0b96136c41548b58e2e3e022a1c36106ba06ca1cacf7b05163dc2131c7d7055e51d202ec2a9040a150c8e740539206098c31a80531dfa017472d803b225901761ca82ad072a017426c84cb0036003c707808a80a70e54481805300ba132c007894508e6396c78682b90116555c0b18f051e065b6c256439580a63c2402e84d90996006c0078395128a22d472d91ad010d0e5677f84cb001e3bf445c8e5b072a021c131805312ba122245cc0531e120a441318635120644b21cac90b1dfa3bfc13180531e12017426b84cb091e006c10686530ede1da43838f0b117211fc1ca807d0b9a1ae478248b9886a10dc8fa439580ba003c00a83950726017a131c0531e12017445c82631df6252c77f88cf052e27e445a847f07160cf4509494b80a6017426c84cb0036003c4a58efd128a396c15c808701160c4c1fb82849297014c78482631df622e402e84d700320a344fc840b07ea0ab44dc812f1cb604f4256426392960a9c131494b92a6003c00d805d1296233c23f495380a60174265801b001e25144a98e5b047a0c6c89b494b87160e4c11f48cf80ba136400d88189173014c31e8f08903310d421b828484c7017426c801b001e098c120405389163c0425b80530c6a017426c84cb1a42347c36c86d5081a244424282b71031014e78180531a42347c48887211e19014e0298e5b092a23cc43a84d909964dec36d40538562003c265808b1a42347c02995571192058c7828635117212b2029cd211a3e014c488894a80a7233c029405d80ba3c0a4dec4d909960b144b0c8c50db501763928efd00ba25841528ce092c3006c78489451cb64c643828f0a9193231416282329033190c77d405d89163c04464805d0552396c25b881892a70adc15a89451cb50176464863512a6396c481849511e621d426c84cb091e006c007848d1a42347c02e823912be1dc477e874f128a1b6c3e587c901d601ca02ec635092a23cc43a822f04da3bf401d89f513de01e402e80d31321257e01d807492a7003c265808712a625762458f01091e193489f84b70ee2564402d8057141a265c06b8a3a92a7233c4a5cf0d0e423c0a467c4cb1a42347c48894751e161c2c78148c99192252c72d88cf0586254a467c8c91296396c4ae8f090552233a4aec28712a63c2438b8f0292a7132c26c86d89297252c4ae84d90996006c0078953056e4ea412049539a3e34844ad89531dfd25764a58d1f1a42256c77f895d056e254e77e895308a23c324aec4cb091a4f0a4adc8c5058208ca4a9cd211a3e244415582329297122c7808f09128a1a8c77e4945920600e2467c63d13f1232646788c91e12123c31e8a31227e122451689451cb637742938f04928b2324784863d146212242458f01096e233c01c8efd00760a9c4f948cf928a23247848eff119e22d45d88976928b232477f88cf128a28c41548488928b232478488cf0c8a242e1548efa916b240c45a48cf91923c2400d89f305223bf48bf96bc9193132c2688d211a3e233c4f988c91dfa242c77f828922e63bea485c8cf13e6232477e803b1cb6003c2468d211a3e23146a682331e0a149c9058a2c9193233c00d917f09163c0424788c8919f233c1528efc919f242c46748c991923c2a485cd211a3e24443918f0c919f0abc2458f01119e396c48593bf1df524463e187cf2469)) (q (ReplayFast.packedGroup 6 0x2b860ef80ad04662b845ed8ee095c301a40568233096a346c0ef807b06621364265848f091a1f345708879120e5cbc2fa92932a723a0c6308ba11cd92b860568d1b03be01ec265848f0032225c47584930a46458c6098ee72c8e3a0a4adc6350db23182119c0690662136426584b50292376c9f886350db2318401c8f5b0e3e0292034c331015a077c76c8fef1c7238dc03480a512b625bc03a8bb110de23b408a88c5046618d46714115814a0cc40ef8ae1049501a60568ed90662136400d80551e96045403a806910d504560568ed903be3fbc02a8f4b27f63e6c01584f509ae00645bb8149022a4fe25bbce37015a3b641258bc30536434a4adce3705160a4c817895b21a52b862428ae086632ddc05683311dc2122c76781df17b73a5c58e8ed8866302b45bb83311cda2f6c76c4331891602b45bb8ecf1db212d40ef83311a36346474b84cb091e00640158bd125f2124c773852322c530568c189829827132c247848d0f9a45f2608c52713653026b529407037e4bba5bbc33116ee0154157802c96ef0cc414384d70996123c246848b16ee385c70c8f41215e13bc60490b50f9a30448d785f5272130462458b77181f12ec8574c0989162ddc7a090af18120a1c03a92a9120e12ecb184b7796ee0a1c03a886f11da0cc415795131eb52dde604828700ea21bc476886b10ee0cc49fd862702fa2ddc15795131f552dde26b8b769813077c2458fe5050e01d443788ed1812544c8004c0da6ca3fda604c2af0661301e43b88f52da1300e01591f6979b19dc33d89ea977f460c37c46bf849e19b2198c24b050e02b40ef848b0d7e01ec5df8c03119202941988ecf1e82053c25d96ed27e24ab431a8bcc86631afc5df828718062324052824b050e02b46018331054a1c5c7754331896a077c03d84d9091e13440a78119117e2fc49f88f531a820cc2601c0ad03be122c74b8fe507f6014c966807497b701545ed4bcd89b2123c268848b1c3242fc9ba90b4977f01545ed86bf850e02b476c824b03be3fbc0a7807910de23b435f88c9014a2efc01c8495056e190c8174bbf89162f32464c24b015a077c17a844f090a02f44bb46bf891642bc25b81df050e02b476c824b1fde053c03c886f11da015401686bf1c6e38e426c848f09a2125431a937502f51afe14380ad1db2092c0ef8fef029e01e4435887712d230644d7844f014a1afc02a8f4a8d7f02b476c848b215e077c7f784d700324fec3138c5d1f3502b60ef86bf1fde2efc60180a5015a01f4156824b090a113c0a589ae815b122c35f90af11922efc0568f4b005613d40ef8fef0996003c0458c072aae058c86486cd1f35301e60180a50d7e232486981df1fde092c242844f052227ca601c0b7177f132c00780870546132c0078085010e1afc0ef8fef014a57cc4bb844f2a8d232635f8bbf057a232471b8e3909b2132c247801b09a21b6436d8769254e4a743f34bbf8562029435f8e371c72077c7f784cb09a223241258485089e27cc1448bbe9193132c007808b0d7e38dc71c81df1fde35340b188c921923e6c31a8c7d02fe44747a54bf988060a0a5f9c773069d2f96a178a2c97c3279c3488a6297b301f41414bb7816e44da35fc725014a02dc35f4991916a27cc1e38a0a916b0f041df89ee8d7f1c9435f43fb83be122c25a8fe483bf2edc05a8bd9014a077c3928ed883bf2edc05d8be1176e136426b84cb0036134400c80a517ca13d401583fb03be04cc0f481d300e64fe443588772216474c16490d5241e09fc2008287116a48146e990c8931f001410c48b589ae13447cd90f7031617bc86741df87f6042c5f08be5005613d405284d909ae132c00d84d10032077c03993f910d605f443b812b2216474c7cd82c921aa062c907827f219e18542f795f103f1077e1fd8e371c722edc26b84cb091e00640aa8077072a055c09590c903be242a1fdc10b176e2f845f28bf1014a2fcc25a8133014a135c00c88b502aa036406a812f0496264c4cb83f307f6016c4ca899105fe263a5f9c4b50926540447482f929e12fc625a8dda97cf241cab84be589162f8e5ed90ae8fc7136426584d102aa1f8c539824a97c32edc0578bd9014a1c947a54bdda64e44b25edc72501492f6605d8bb697af136426582bb12c12f462458ecf09ae134487a87551dcd2f3625b90ae9787092c71c84cb09a20a545dfd173205d2eee25b8ba68d7f0294265800f0d7d2ede247800f002a122c9979183130619bc33b89812bee26124adce3905ea123458d895392a6256a5d5c72517531c3486a4ba7827e21a249dc28f127601d21acc0050006441443b8358974747947174b9386c2466a034c87700d12e3673c81411da10d061a083bf07ae2eaa5c5c0a505123a9a5c4c58d07452e1635583b1055e4e541414b8191da2424b974b77803204ac200813096e70ec415794a296e306549204b6f87723602400c4f1005606140478591a822493a29ec6490c9654f4b0d44618ff218542c8880108c214f42a9962f29d10d660bf835886730ce4066959a96cb0d7c1a5940096c31c2c7724b5f8e163b7a5abc72516171c840524af39616052c5794b418c6a4f1a59dca8d22ba1bd259cc4b71bd12cb684385ae964f1644acd4b25963e130a58dc24b051e029258cc7691c112c5e24792bc8ccf0dac3ff866696270b846454479a212) (ReplayFast.packedGroup 6 0x30f232fc8251b910f4627f865e874f0f441d34255872e09524aac60d12a9039e18880e6861308b41844a9d8ec22bb201fc4ff007d012654e8048957710ec8a341e58f5a079254bc00d1e5d294627f926c94935b14aec4a2989ea427250dc4b7259928462668cfa93bb0a5467949a3899e420a417c14d168515fe14f92c48a2313dc2884463897615fa1fdc2892a610f960f28115146e0f94189898687cb01a40f28a5b07f61364268848b0df2457c53282170d0e27b210bc48f0916460a0f5c12f01bd0796034882903c906e60dc8113095907960f580690fde085c1f2843b03ca118c243835f0726205e247848b179a19a45334463842e261423181eb0ebb136400d840688c7085c0f5846306262612231c21703d601a43f783e508760794243848b091e43cc53383931799101e18c827e87cb20a4537421783e215941f242118422279c4ef821713b90f960f8855b03d61fbc1f28c7314a2286c2b480d713450f960f281eb03e20e5c12a83e5001e005465043e58ab657dc18d898112f212444bd41f183d62aec03481f107ca07940f583970fde32bc12a877d0876120c17a825317ae135c26585c508c6316c1598ae10ec6135c247848d0032453c203812f1862037c620446380d220bc21ccc97149107c62b5855f00d207c449b882f142107c6034882f1492035c4cd41eb822a01a40f88c7b022a07ac50581150ab628b42b480d7132910d60c584ac83d724dc63d41e5822a079403481eb03e320bc51741eb822a079465381e5022a205c2ad8c7f135e28b406a899483cb205c0f281eb0ab607c449b8435132626ac06a8a0e886b2adc4d980d71315079640b87ef09ae1234268848b03ca0db41b2843b087210d4168846314be28a44ed85ef0ece151450d8a5507964932185c48d18b907960f28817072e120426c801b0eba0a0c1fb84d900363074034881718860c2a3aec1e5102e0e5c240840b152e310c034830b905e32344db41e583ca01a43f78caf08ce205c1cb800f002a0064185875d101e2f2c6bf8d389797135c268831583325892185c4d9186a0c2c5e581e580d21fbc657847109ae006c0078015003243dc8ad8441032a45fc0958319062a079402f4caf905e297a654c4d7099617140bc4ca783d225da40bc817105201a2640cc8103d607cc4b44c818036003c00a8019136e079cafd43f3886a0e2c1f98480902f01a408a8a3519021f8a3f7c0690fde205a640c1f3130931161c5843507e6120a168c4d909ae0dbc21a82d0902f207440b8a6c8fdf1fbc0348c451902156c6538c7319522864655c56901ae2682639c33318e532a640b8068994f205c5274c81902e208c52d4c738efa136426b8767246a1eac1f98432988b04546398068940b293c2488a64822b0454622848b140a57dc8af89ed0cf629a2502cc4500d229946408565148a12442ad8a4e93ef27e424889f6940728142488a02939b274c24889cc994722440814ca18ad2019264bc49114ad324624687730a5d323650880d914912ade55b8a0f01a62662639c817146d28e663988231471321e6398a2e990b1d844b0c96117a1320e26b84cb0b96156c2e64c81906220e452d4827885a574c219481f904e207a5f0c4d7003204bc5f0812a98ff07bc4bb4c7b83be01a263cc48f1ca131de247886498e720e44128a5e95c3006c0078ae1048102b641c80ac904f209c52f882114b1209e41b882714dd31ae209801b17f1045608a806898bf1dc43294c5d8eca14ba62dc48f0ec6194a623c48f0c99311641880689887135c3b28428988320bc4db4c3f89b2134461bc4372e0d30d600d917e98671b044fc4c318996003c0428319011530b6007801500c607b40324be18bc6456a346c9ed148a1a3453245a98b522f82615c48f0036003c244864d068a08e2610c4d90036384a60fc4d900360abc1414c1d87e60a0a109c76b0a5d08466c982110426284a60dc4d90996123c36d86d505822e2a60bc48107f210341414c1386be44e25edca670d0629825e8c77f0f3648d25e1c5a1136d2e2e3b1865096ef15ac02f4ae1abee08e24b0c35b0e7246024adca4312a71a444f148c9a706442a3f1c3fb14b220a452d43fb905e20cc53643e5947a20bc52243318bea46ba119c4d900360a9414141df822a0f9451b4115906a20c453640ad906a2962034c331015a122c0348ecf022a029411990250516077c85f8645091227e20efc48b015a01a476781df1fca04544ad8e191c2e0cc426c84cb12c108ce0ef848b00d23f940568ecf022a256c70c8e17091a08cc4a990be8467077c2458069015a3b3c08a8331014a1adc1498bb112dd04562458069022a42fc38b90ae822b122c05680691d9e077c7f284d10996385c24784d91c3204549b990b500aa3d045ac90ae822b122c19884cb28ea430438590ae80d302b40ef84cb09a201a403d87e304960fec1198d1b11920154630811522e62e2a464c0ad046601a473684b507f61f8c46480a517a20cc426c84cb0036125431a8d631d4e596436c8eea92b72c6c08a423384660fee3f1824b015a077c74b8155015a077c74b806907f60cc426c84cb17e2256a3f1c1df015a01a403d833109b2135c265848f091a2b8474b8d8b16ee3fdc3e68bc302661f8c8bb85cc97872fc4786953918c12dde03480ad03be2b8474b83fb26c9256e9f8895b1e19)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11740e3876108b51176029800f0996021c042841312de0efc4b6445b84fa25dc029848f091a094c037874f077e1e844ba437d84fa25dc029800f09960d24043808508260bd489b915506fa581c32a8aa50ec225cc409898916121fac21389750f1e22d21a4c27d00a6123c246855505ea25dc1be877d0ec225fc034883b1312094c213874f12221f1c3c787a112ea22d44b98391069209b43fc832686fb006c00c800f002a57ec13e897705ea014c4c2883700d2071c4b983330eda2f4442b41c784fa25dc4c28383106e014c1be894d10ce117447e896b12ea2b544b481c707aa116a361c0770d86116a45ac3bf11fa01dc361cbed11be1c14b0b455584fa25dc13e897f00d25b142aa80530d86104c45a806f12db01dc38f8bed0b76244245ac0530aaa1b0c13e897f00d25b1445a896d1222014c20989750f422c2456b876113021a0c4c2496f92ea09d417e897092db0cd44ba48b584fa25fc03496c500a60efc45a8911066625ca45ac0530d860efc4b990130ff327bc4b6868713011b0e13e897f00d25b14029848f091a25bc12987c712221b0c3b68b0917191b0e4b7848d04fa25fc03496c500a6123c12987c700de244400d800f116a1fe43b08c771612090436189f08ff325bc246827d00d25b14029848f04a61f1c03789110036003c42b8bd10ed209045fc86c30d0627e2361c3d30ff21b0c5094bf9942e0f4c4fd40ad815a28bc4198a3492ff33144bf4a399472321a4b7c30312dd2e36037896f078225d23e9c4d918d516862098bf88aab09f4029855503fe2e342d0876b0fa61db45798c5b931626cc06b89aa8b432e3413e855518b607fc6bb805309ae13445e8897f12d2262464b85a123da360a64bc48f091a1f1c64b874e971b25fc66280688aab32d402984d70036003c00a801912d257ec66280690fae1554129832f1c521c7c1ca8b8c8aab006c00c800f002a57ec65f8cc500d209f44bb8969077a014c247848d0f8e2f443be8989130a109c2aa8ca712f5331613e883912ed32fe13e897700a61f4c3b08069106e261265ac27d00a6135c00c8cb5065e4e5c4bb8969197e25cc1ea8cc10ed603644bd4cc18036006400780152bf6014c26b848f091a13445e8874f131247b42d08daa997f006c00c800f002a57ec02984d7091e1234268947b0eda25ec5e8874f0b4626248f685a11c7932d61928968995f0c944d94ca7891a14ba650c36306de11fa64bc4d700321e843e2812f25313236411881d14b1317e20784d90996123c268836f26e605ea60bc76b17a12f6e247848d183a16a43c083010ed2454a5dfc81d1066297a180c48f09162ddc332427d80a62f6c21d8bbf0f361dfc13e825d091e1234180874f0ed21d842d4430180a60d6c12982f506021204206896e97b72efc03480531312207454e8984977f09f402988490d2226122d0cc5f17b509f6029896d177e2aec13e89891306305c42485a0982f014c034881d22ea26125dfc96d16ee30fc5df839300a6136400d883f182d2efe26c848f09a2122c1878bbe94d71bac5354c7fa0a619648324c5f8ba2174c3c2897c93df08d44f74bcb9eda59548054a2d8816317a029c053145a2612029c05317952dce5b989a698bf136426586db185530765e689e90d22299a40bc817179a27a260aca6514260f5c5184bdb8bae25aa5bbc4d9001e0054268801909162a3437286f4945b014c5bb49f3a3061ba24d8c01b001e005400c86c1136127be2478c5e930f123c246833329b925e64ca8a0b01ae28b2472c9f307ae27ba3fccbed1c0a546caa84053891e122c0298c3d130a19dc60a46bf8efa1dfc428405380a609344c086bf0cde260a374cbdb0cde19dc53146bf891e336a029c4d109b2014c37d827d130619bc4c08c3d0b4319dc4c24053930e07940298843130a168426c848f09a2122c5df45a18b4209f6247848b0d7d014e4c381e5183a136400d800f002a134400c897712e20bf4029827d0ff2085c42086f9130657ec37490650bfe41ca3fcc97105fa108c26c848f09a2122c4c28bbf07064cf44ba88e5130233b42d0c677130509f64bb82fd04a607943bf848f091a09f2029c97112ee0bf4129898703ca1dfc247848d00a609f63fe87f90e9e184c4bb82fd03ca307426b84cb0036003c00a801910b257ec10b8765130617144bd86e90b4241b2029c97112ee0bf40f284d1002a028c60e84d909ae132c00d800f0032014c13e95fb042e1be44c1933d0dd225d48329073078a17dc03788b920d909f630f81e480a7014c60e8fc909163f0c26b84cb0036003c00a80191f8a12d44bc8c7f10b257ec2af85c504f931fe2458fc3096a43d430c934b1f8d1e16246848b01f215121c4c3890f0916762ce80a298f710f46c04c5d849a59aa62dc01b001e005400c89772bf607244b34c41849a3732538c64520c5045608a81e5146d1fbe0f287ef14e130f626c84cb091e2e2c3b1822d186b1b6c3264c33986a30cc4fe4c358d8a1b0c532480b8e66202a60ec48b091e30748c1898304da19dc33789851716260260ecbcb130a2dde007801516ed2f2e348896c96ef2ddc0314a558baa2952535c6e914d5108621083c508ad298633d8a609717123c5c548178d22205a5b9c691137d0b4621d82d0947317d451c4359826e0d625a1c6ab16e522e60b688b895db0aecb004ae1806a) (q (ReplayFast.packedGroup 6 0x2114409808501ae03b426c84cb0daa122c17c855d05fa0c0c36080f686071a0c53642fd94ca28c4531899d13720e0c1ee81c306ad0be602981e9010a035c07684d909961b542458bb100fa09f661980f681db035c04280ed182e077e347827c838f123c24681c681af021434780d681db02142458fac81af035c073825305ea0d941ad808501da01a417c8a3509020ef40ef42f98ed2123c182830313d60df44fd41df84a61c9c38e83351c52307c03b40ed81ce0cd4512877f0f36261c50b8769091e20f441f8a59146a142c1828303077e01dc4f589fb0fae104206bc085091e123417c833b074e108422280d706fe29343b7914f083216f429740d7810a0e9c21080d70d1e28d206bc2f9010a0e9c21084450782077c22e868f06f21d7c1de80d7133e03b4470890101b2149c4df96210e522894200842881db014c17e8457140e10944eb85e301d9117604282f900a60c1434789eb00ae035c4cf42fd85fa2b02222c08505f20e9c1e08421022a1a3c51a83d70916123403b84b50c3241fc293920b149910a636289fa87c30cec1f088e4884f08e42444421908a0f8e0f283c0837321140f2805303e610ec18c95f307ea2a7c5c989c117c2289c4d081b91a5227621d3c085074e0f063478a6c874f02141d3868f14b10e9e3f1806910b210ec26882f90c6a0214029800f002a142c1bf83a700ee0f8c1e583e1137e28944fd81e700fa1e9c13a8319159251e45588064874f142c3f1806910b2135c265801908e611d41d3840b07ea172c09789bf0b4a3f9c09a8f92874f014c26c84cb001e1b6c4fd802d17621b14aab808b02c63fac8628f971e8e05fc63e425989ae096217cc2f9142e0dfe347808485f3123c3b882f9046a194217cc77109b2132c2478c3484b31dbc21441c9936612444dc411380ca096ca1540e78ed22f42042c1131456096451e805309b2134441c8069010a2154523842703920c1417e830313c628044fa82170aaa09d480986f5143e2834073879707820de44e587f30382467a0e4c259147a044c515883900d2021442a88570ec2291c21396c5091e123412989110f8e1d3c3c787a1143e22d450682f9147e072436183c1088907260e495c1132d0be63b08c46810b044c12c8a3d145620e403484d90996123c2468085148a216417c83a70d6e1b5461e876313c6453c1bf8a1f078a1084470890115ce1ca451d859b06150e9e0898259147a28ac41c8069010a21642478865147e0e9c222c68713c50e9e10b866f14810be604282f90226096451e8a2b107201a442c96c509961364247848d05ea0c1417e89e3140230f422286d5005a3e143fb91c485f3044c12c8a3d145620e40348859148a132c26c8253060a278c61e8a3f0daa1b04714408585f2044c5158259147a20e4034883b010a2f4217cc259147a044c515883900d220ec5218253060a15d2089c259147a014c00d800f002a006417c838908ba10ec41f8069074e0cd41ad8253143e121c240872703ba079c6178d571396044c47145758fa2278a2b6c0530996003c207840d0fae11d40458bb088bb0be45238259147a208c034884908ba256a2aac48f09161b8437390f114811176411806910921fe21c4c38900a5101e1898406874f20fc5e880690ec220cc52142f980a60be41c4c3130eb90be622e82f9140229140f288431486122c24790f30cee290217cc575148a079422e884314861d4c21d881300a60be458789970712250446383a708fe0d7c1c98555102d0e9e02984d70036003c00a801903ba079c4e588e302560e9c87b8a1e8aab123c246848b06c20d7c2a287fd0cd90be652281e508ba210c521875304b2132c21d8813147a13641de84750aaa265c1c4856d12861b6c4fa89010d8a198c17c90630c0a1ca22aaca4503ca117442185548aeb29140f2845d108609642ba85558aaa256a3aec75d00a515d652281e5108615d22b6c01b001e005400c84050816283406988e28aab015c029445d8aaa11744f14555948a079412c884f042e30f42aa8a4087830efc1e08a0d202627d212cc2590ada1fe652187d1891e122c33b9183148115b612c839b0ada291442391568adb096410b8a410f5a30f42aac66f147d09664f189531486096452281e510821176180867b148109664a98a4300a6136400d884700d232145238825145607cc1cb82590ada0a1222dc25305ea121a13eca4d1486124453140e9932e12444ce4085891e122c39c876913e62f6a029c0e900d2021413e805312ee25cc41a89850ab615a44bd80d712cd1046116865286fb08b457b405380a60ccc3b68bd101d201a413e8977104a2622074c37d0cee03a21bec08500a6211c4c241c786661db43a740e9810a014c41e83011305021613e8977010a014c00d800f002a0064afd8cc500d21f540428053082217044bd848f091a01a43e887c5038e25cc1bc837d077e25d419a8ad5229e1d3c4b589890f061df44be80e913090df602980850f8a1f443ec837c8823021402984d7099625a42e3876b12fe01a43ec87c50faa071c4b983d506fb33045f6964304a50d261e989f0838f014c04287c50fa21f64247848d06661d3c1b186c6810b0d241be801b0032003c00a95fb04fa25dc2658087010a014c41c80692d8a071c4b984112026017a0e3c27d12ee20e40348053001e132c04380850826) (ReplayFast.packedGroup 6 0x3a47d68bd081d303a406b84d9001e005426880f900ca085c1cd86f501ae1d843be80850916460423189110e0203da07cc10b022503a6089805304a602bc08582f506ce0d9426c800f002a134403282170dea313a020c0d70636045400780150226014c07c81e300ca07a43be8085091e12342458fad0f0e1d3c0748041045610b2020c05301f204cc089831b022a02d4245808524d201cc43988b101ae1df43c3848f091a3eb43a7878f001e00540f180650736085c12e81e903a602ec40981b706162e2c1a98273048a0934020837903920cac3bc8a69142a27541eb8c2886f3109421189c4865707241c0832b13b2274c4e387590c7a0f5c22c41c9933a26844c981c90c7a191c1bc845886570e0461480e5052a040ca2e88c1111901064ca8a0b13fe28cc51789c906560dec020430b81d2044c029831b022a122c04280d70efa1e1c247848d1f5a1d3c007801501f2078c03281e9045758bc3fd8854839326841eb899281d3035c18d8115010a003c00a811300a603e40f180650736074c05d881300320dc407e82730a920724115841d010a27345f28c2901d108ae1f0822d140a2f9460a83d70922283a0e4c0850916035c089805301f2074c0f18015003203f42a4831b022a003c032839b01760dc413980b524d2204c26c84cb045e08ac4e68be501d21b7461480f7053627da07cc31b0226035c3be84d909ae132c247800f091a00540e483330ece1d3c56985cb22f2042c032830b0f5610fc2168c912c5e03e42b7430b8636045400780150226042c03280d703922b4c8bc877d0ece123c24683330e9e014c05780bb09b2006c8a784470fee3e1414241c98226042c18d81150226035c3be8085091e003c246801509a2122c641830b00ca0e6c7d687870c3e15bc3a781f90f0a11845c58ab703910c6e089831b08ea014c0f380d703e6310c26b801903ba04ac26585cb010a30b405a8c3d064a072218dc11300a6079c0f980d703ca24dc4e080d71432310c06c8a4e8227035c029800f002a044c1f183f70fde045412a831b00c90fde06b876107c6044c00780150f1a01921f1c11300d20f8c06b8085073a158c21083f70ad211143688429087220e45f2444580a61fbc08a831904a90fde21080d709b2132c1fb87610ec61b72214c2f9081e120c242944918bd108608980d7084210a408a876107ed10a606b856303ca1df4042848f091a0be43a78c770ec22812210c73307ef035c1ce811323010c3618682848227122c04280d71f5a0f8c3be805309ae132c0078015022624441fb8b8b083a01942b18915119a0b04875441d987a035a1f0c41d146e0f84505441d883a28641e989fc883b0f6c47243f78916021406b8fad0efa044c48884d909961b52089c0d70efa122c0428fad091e12343c3874f07c6014c00d800f002a03dc32683f7083a1fdc3fd8c330cca01f45d88317061a044a20ec3f7091e035c042848b0f0e193407b83e300a6003c00a8b77060230cc231807d14d62ec418c8317061a2154032855d14050fde2458085091e035c3c3877d1f5a12343a783e30f8e1e843e2817b00a6136400d8bd887c7035c3be808509ae123c246801909160fdc3b083e310763eb43a789110f8e1e843e2812f194e03dc5bb864d08c6072438283dc87c701a421083e304a61c7471443e381ae0fdc54e83f701ae1d845e8806907c61072210c421084f1adc03484d7001e094c17c85bb1aee0cbc6ab8455135e04e409b80771602341a210c06901ae0fdc3b083e317a208cc20eca390ad2156c55b89af104a270a119c77d0ec2123c246874f0f422314119848487ef035c3be83f7083a1fbc08a843b072e095417c8bd70905107606b877d010a132c247848d09161e1c7d6874f28ca329c20e92690822072431a84b709764f1c853441d87c6035c3c3877d0996123c24580851f5a519465383f727be2e2c1a981c9083a190c52543f787c6035c3be80850996123c24583f701ee3eb43c394650c9a329c0e4841d0c7a292a20ec49101b2284a208c4d90996134406f8a7315e50fde06b808500a6123c24681e50fde045421d839704aa120c18c8c77083a28143b2914e87c7035c3be8333091e12341c8841107c61f1c8ab43e381ae1df4199848f091a1d9c3a784d909a2132c2088a7307c60fdc2108c8301bd108606b876706661df404284cb091e27040f294650c9a32440e444118866035a1fbc0d70efa0ccc21988c518350f8e265882701ad0f7691f80768783058c58040ed87ea03b21d3ca17149a03644df438393be279406c89a686ff269c18289ae86fb006c26c929c86af0dbc1b2891085a30d94168430398f2006c007842685fb0e4c564822d0b3d035e06b808506021a3c33c8a6685f30d6c1b2845a84fb0b3c49441df991a2efc53740ad815a215c03440f181e2297c52a89da81e303c44e885d3139d03c62eb85d914a503b61fb808a81af021406b80ed03bd03a6074899881db0be407680d7091e122c8c180f081db035c26c84cb01da1b5413e802d0fc601a442c843b010a135c00780150032122c07b8065185a30cc915810708160fd40978b670d1a18f44d88a5713a62ad4511427d81da1f8c03488590996035c26c86d5010a014c245831904f90be6076808507c60be406b84d9099603b436a808500a6003c00a848b0aba019418b827c85f3))) (q (ReplayFast.packedGroup 6 0x2b40204059815a03a4056821701b10056007855b0ab2035a007c05309b2006c203806901aa016421d800f002a006424591a908fe0d7c1c9811280d3035402c843b015a135c265800f003201a442281b903ca293c0958a19188a521409785cd0116037c4e0412b908a07940568cab015a014c06b8a6d00b603a634889ec80d3308405680690256293c4e085a314b501a602c80e901aa01a442180d7096611cc05684d7099617140e180e7099618d424493f12ba636bc76e41c380b203a406a80691086035c05684d709961714029801903861224ae980df025e0fd402d8c2a8387016406a80691086039a095cb99178626ca06cc67714d101a621d80ad00d21f8c12a856107ca202a06ac0ad00a607b40f380d908ea079452789a101aa270206cc05303ce135c00c81dd025607b405684cb03e61714074805901b2071419289bf18b61a0c63c89b881b3014c0f381f3108610cc0f880d881d3016405681c301d2306c8d440e98996136405684d700a6070c07488cd0daa079c00c81dd025607b40f985c50fc601a423a847b034e10340e2c0b500a5036652789c101b228620e1c05309b2132c18c86da81d3016405684d90996095406b839b2236016412a843b015a136426b84cb0daa1b6c07485c509ae123c00c848b183a19a41af847f145a0fd40f58b7281d321140dc848480b302b402987ef00b2213406b805b0602307202cc0ad0082014c02c80ad09ae132c2e280e9109e1fba076c36124dd03a605687ef01d21e1c25980ad00a6016c63981c3001e0e5c3be84d909ae006c168847f1836311c5d8823f01da1eac91a8e2900f630cc6ce840b156e2aca076c4cb001e03b20e1c0ad00a61364265801b001e0c6405b80550db631dc1208c33042200e475140e98fde112402984d7003202d423a81e703ba04ac1928caf19022694074898a81e329844f340e99386089c4e040e7891e122c37491830b5102b60738381038a02b451c8068815b07140e1838101ce03a42598053015a5b140e481df01e21adc3ea87c31222071c2dd80771c3a0c2c03e93651a0d03c61c080e7038a02b40ef80e900a6016c3b081c3026612cc1198c470602154c07893f1048b1a1c33789e881e3014c02d800f003608f403e8c6109b203c48508bb081e3135c26885e916ee12cc029848b03a60f8c0788ee51cce3ac480d8ec884670e0407381c5015a077c074805300b607240e184d90036581c141824d00a6136400d830d0489077e19a87a1065507263e981c2838b0714029805b01d107160e1840f00a6079c0e282f5090a32840e48357066624420e4c0530386079c20781c505ea12144248ca1091e2ec403e85a90ed2194cac8837d038d07160e1840f00a6079c1c080e701d2006c007825307121214650884912222ec403e81c908fe0e2c11c834883870e04073805309b2006c0e180ad080e07120e4c05300b602b4247848b06d630fc3368c1c838b0e0407381c3015a136400d881901d2014c02d81c316e60e0407381c3015a077c2b681c908fe0d840298233194203a402d802d038a0c4c3d092350ed216a2189c4d7091a134400c848b025e330c2f7854501e236ac17cc14b027e12b20e2c38101ce070c05681df03920d94129833305ea15b20e1c1df046607241c080e900a6135c00c884905f20cd41b4836504a60cbc6bb807b1aae0bd4016805900b634bc66181c306fe05fc0e2898c85f3077c3be82330392135c247848d00320cac3e387a10f8a04bc17c8b210e2e0f7217cc0e7078603a20efc1c90702039c074805309ae132c007806903be28e43be876106360be491a855f0116171c20889c3104626da0e1c9b71336070c517423383920e04073831306b601a4213823314710d6e3be81c909ae1f543eb88491222094c1978d7700f60f7456d8076862707241c080e700a6136426b84d1015a077c03487d50fae0d5c19989110f0647b4a7e8ca118620c4c5ae89a9138626dc4da86eb0ba6392a199c35b04a60bd423f41c980a602d41c080e9066630ec2af805306660e0405d80e901ce135c26581c903be01a445c80e901ce0e040ef80690faa014c02d8c3b0ed612cc00d800f07aa0d8c1bc86c7047e49141088cf91b2259246d443d5a46a1f140ef80688393014c02d81c886670e0407380e900a60ccc03483d503da15ac40f43d58702039c19983d503f201a454e81de87ab01a402981dd14710cce1c080e700a6136426b84d107c20f5435b87c30fae1f3c1fb80ad03da07742f7833312221e0c3c094fd01e239f472589c30dce26ea199c333194e10361928c5a87ef0cac2dd8ca71c3a0c9460843e38176014a1f0c05309ae0064197812f02561e840ee832b01590f5607480e700a60f0c02d848f06020f544f4866f179a279c3b0864c87ab03a4029805b01ce0c04247848d183a1df43b0864d14c20c9431e8e290f8d0f0e029805b134e0c0433d89ba8737016c029438181d2014c02d856503922f6a1bcc769091e006c007864d0ca21f5c36893b0869309342d4432b8efa1d8491a431b881a3062185c991143a0d24504424d891e5442122c053001e104c03e9244845708ac4d583c3141108ae1ea83bf1359078eb798e9c81f316ec6ce40e781d2014c02d80f90392039c2d441c9801e005400c848b06ce044e372881681f31d8441d896081d3122c04280d70ec2) (q (ReplayFast.packedGroup 6 0x8cc15b83051d2a0d2464c87211d2d0d261198019060a3a5402a8e5b15e63a3c29384b50f7a0e04748430580aa396c25a8e1b265508ce00c838883cb079400c83a7069208cc25a8055060a00e2119cfb100aa055411943a79d26015472d83a7096a2bcc747852726961ef44748c0707c73a441c08e9487c356ac58143d580aa22fa182c4b5269a23cc43a956300ea1c2c7ec828706090e9e15283a68787003c62943a7801e137c25a870b1d2a314c99b824d1d210e0635284b50666140c74b96050c062414b974349869212d402a870b0c864d349f888f301d6368443a90f50202558c6d543499f623edc02a815b04672fc477d41e58032079411984b9058e0a1c274838900ea46bc43785f511da04ac9a68faf0e4e3efa119c1e5003212e411983a707020e2403a886f11da125431a92cd2ca200b41a48fca874f3ebc7428fbb0076137c35584b517b9079600c81e509722bbc1c093cb07131c947434381852a0a2474341e589d23ebc7428fb11f6e00ec0ad8bf1096a3bec8d781e50e4e17dc4978fbf0ffa3ee2119c4e900de2fb425a8727256208ca1bfc2b9165209b451083fd240d0d8e43b88f51c7d096640386fe844f5c8c39987432659006600c8adf044d022ea7793628033007c1bf822722aa07141bf8389044e00640458717096a007c8aa83632695022e00f91551fe6022ca468fb6811712d4b2c838104b100661bf801f044e45541c48319038a007c8aa83a707860ae4594808702c6132426684ad096a00641f0870507aa022a1f0c4b51ff20f563aa934a8787007c8aa83a7003e45541e182a310da0f841ea826d0afe0c9a1f0c4cd099212d4b2c870521ea1d547fd43d58e0a3ef21e1c4b52cae21b409984c9099a149c9a587bd0eaa3fe21d3cff50e0a3fca1cdc7251df90e2618c801f06fe0e248aa87171e110e2618c8efd0692007c797837f816e089e00f82272bd2003c39283191dfa3f0c11384e1003e0e247e5870b1f9a1ac41bf94711f5e3f2491982a924320b24a9f8133220612b21cbd4652a321f148bb85c6871312d4015806d09c20ac4355953f095a030c36d86d92e4618d4100886287074e34482433196ca0bca115c5870c1a5c8c8d3422784561c947e1822706610dfe25a9659070243d47e4422786fe089a1c0c4b5020259621bfcfc7003e2c0467b8163014a12b4301837d896a59520f5c1eb09250da6293921311d6230c2d792f10d2e411a115c22b0e4a089c00784e31f8e0c6477e8fc3096a0da49f78fc906f343d49a543699f8612d47e383191dfa3f341b3cc070f7d0d8e25a810121ea3fe21adc88b01c10d5e3858f0a84570cbc11543498e3e3c2219ad19712090cce3528a288033062c00c43318e163f32197c01f02ea4f72195c443230e0bca18dcd4905050b2e8bd92e881df003cad78507059600bc00f84a7217a44ec62981af06c203bc9894277801e138488e85050b0e09dc92f43198c663182189c51f2b350c36355877686170ae4aab430599321f7a181c3290c623ae2180c5030b0e0b4630694bc84b70404a2991d884b343d47f842558ffa2cea127c5870d76140c8f6424d8c6a43d424a42458b0e513a11fc0a50c3204aa119c7270e263a54801812b00760cc2115c725044f1c5c7e54217aca63f22108c7251f8d07c638581ed8e4a3f320f5cc0711d107967de87131f5d077e0be81a525de12b20e9c7c326a507263928fc2838f1c2c7f141c58e2e3f820e1c6ab050906e6127915c834f221caa0412b8faa137cb01828727222d2c08ac4db0c6d044e2be893e81e31c5c83840e9867a550410f40e79036208459740d9a40602f206bcc272266309206ac00f0f4a413440640d381a604dc8d240d3a36a12b2056c03304b5021601a84ff00d312f4255405984fe450c9d94053852e1dea020c2ab0db9006e0c286e2801f014c056800f00b6010200cc5f70ddd0056274972f1fa61282007c0150032021400785650b51003e056800f022a1afc00a848f0916216442a8787003619a433283670fee48d200dc24501e1006605684b300810056056800f022a014c26c84d70996123c00a8b8b0ca2122406b87310e721dbc3b8885919c2016c48a861f003601a4576801900b101a6029958f01b1006e056800f022a216406b80530c3e135c265891500b6006c034958f04ea19fc5798b7280d3035c056800f022a21642b3805300b610041c1869116e6285c069899e8033003c056811501ae21642b3805312f2187c26b84cb00b6338400c92750179006600c805280b300545c580d70916014c02d95b91839006603e89bd04560e0c182806e802b006403480ad001e045400a84d709962454029848f091a2164428861f0ace016c06a823501ce19348a782c10586563c02c40e7846a014c32580d900fa563c1598bb081b30e0c34883a681ab136426586db0605022e86690d91eae3fec3ca8fa68033014c03485650ad602b400781150f161e1c623801509ae132c48a84d9091e123400c885518361b6c8a781a705860164654817b03a604c202cc01909ae04bc2064015815a003c08a82370081003e034808b01ce003c00a806900a603540f380ad00b20794045884f0876122c06c831908162b2423f835f22ba205a06cc4d90996123c36d913e81ab003c00a80ad04b201a4073808b8abe003a02cc00f015a0164536855f00d3) (ReplayFast.packedGroup 6 0xdc343849b003207343198ef0839b07347bf83c30e163e0a343c717006e138443687130e4a1a1c3a9864c8d0f1c4c39280370d0e44ec05487532a763c941e187288ea72e8443c887b11d623e495d46878e4a00dc389868701de18cc394c70b1e5103be0db80ef07861c9e7878f250e3f190c396468797421a1c19688788e2700dc24d924b003119360168f268893138415893dd001a0c6e3559539061909ae224826a857b140c20386b10635089e8aa800d057a1aac1138d0e80bb008c102894f0e661d0c326805c8dd30e846ad46e58e2e59b2362c16916011ab61ae83468baf0cd4b2940378d5a1b142eb8717006e495ca248f4e806f126c01b80190d5a1b142eb8717056a00ac97c80b7289244dc7cf90d70992133429a875504021e4424a45d78d8a1ab401b85d724ae19b63928f228baf126c00c87170cda1c2c9ef872520da05d47be8cf70bad1ab636286ad0dca1b9e38b944900aa3d3a372c70b0dc90afe00f82be8dcb1ab436280370c6e1c9439084e31e4641b40528cf702ea4b9a356c6c50d5a1c5ca2486768d8b126c01b8b1d00310afe05484e3213e49c201bc717006e0afc36296271f3e589c06180b9226e133426489570266008c15a925704da3d3c04590d70eaa125431a9283265d1b1615f86370d8a00da371c4e30d190afe01b82bf017244dc26684c912ae04ccb13802327162fb49a58527174e23a43de8fa524ae1854a5e8ef88d8b4f7c0b484e305861a36102830c857f00dc361802d057e3e043468ef90e2643d47d481011f490afe2be934b0a4e030c0a08ba711d223bc5f691050fda44a40b482bf1c060384ac685ae8d8702d489d46ad8cca1c9480540378d5a00dca2480550cee3d3a045c02b011500de35680b90b764d2c47488ed10ee2424b9796530bea180c35f86c3006e51240858ef91f564fcc98246c3a8923e9235fcba71bae11f4238824a8d5b1c9435680b526da1b0c35f8ef1269623a460381011f051b0e80586651e451afe1be8ba71bae180c037847501491abe19980a48d5b1c943568f7d29a23dfa356c0b5003e1ab4797906a8d5b02d41be8ba70bee01bc5da90708d1b4d2c7cf468780564be4385900d07864042341c4e305621aac54b87768cf705748f94679851a0a245f64259a1ba435cb7a82588cef1c2c86e903326ae43d408090d68cdb1c948354665a6ae43d433245d782fe175c05246658e161c949ab9069020241b2331c7250e2e3c9a329c4cd09921c949ab90f50eaa03c231bc72518e9095628182548bdf1bc442845e38d624baa2ecc59328c5175e30486ee87070e0c84645d3804208145869521001e4a821bac37506de06ac8f745c7878631822d4c58d0b5116fe31a85bd8d560abcb8745a982ce2d0a2d2c6a5269d168e05b921684b7052ca9b424f896a13841fb848f04b6093c35686af0b7e45dca9787e48b3f0cf49aa40ef815203ba2cec6b107ed15d6143955700a515b61568bce8ad7007c6a645698faa2ef495c446188c20294229806e8acf161c28282e88acb51342e2455b960a2b222aac6090bfe439a2a4c7db21f9147e30485ff2079143e38f96a08493189c885817d0592092409844dda5160a0c17582e709a113661c5834689af0ec4aca8283012e4e52268d42b2dcd132e05b82b902c62ca2253c02f0b3912866308f1688bb140c1fa845c81d30a240a580e8891f140ca7f91ec891b002c92a4481896a5984a5440158d4a0054732848125f2241476d972f0666182477040158652195c00a86090bfe3b843db8eda8917140c200845c890705f4b31448180564be4b0285031db51186227924884ff0bb413f445d8a0653f488f82e888b7054cb46928088b30a2419e87b307e1115e1d095b28853397401592f92c0a140c75041e58f5a4a020e3c635038b0ac4a309339085100660e481c7291a07940e28459003207947458fb30392115c3a6445983ca11647ef41c783ca071a22cc1e500324bb47454457852a5c347e844498a060fd20e4c1e50391111674b843f854a32621d9c3b3050503260be82c92129003e00780c88873003c2874251801e0942004c00f001103ee00780fa8853003c3ba4427801e552a212c00f1bb1108e00793ee8843003c8ef441d801e3ce2209c00f236510460078cea881f003ca1a440d801e4eba203c00f2411020600780808803003c3ce43f7801e51c21fac00f1bc50f960079118874f003c8924231801e08c2174c00f09b90076007801c84670eac174828081ab003c15782630d4a141c6ec82ed214a4a2cb1c83b3041618c43a786ff0b1e0352108c00f0d4a00bc2838dd905da4a6c09391f50c621be20f2c717046608441ea84b5046607941c08233096a08440f2805505760e9c35283e50e423034abf87d70c6a227c24a960511d10f969b28f0487c725447fb43a7846612d438593651fe9084611982111f9600b44af84b5259a3c22108c1e5046612e410883818fc20d5e2748357050e54048d78b4b0a4617d4900435798de241cb9785f52c0508469b28210860b5cc49f8423383ca00647498233060a0aec26f87e128ea0d263858e94860b0064747823300aa396c8b6934b21ea0f8c603870f11d23a5c4ae849483e30b24ad141e583ca0c140f8948d00aa0d2438581551fb10d265f8835683e359d40f8872500de4ddc0aa8bf11df90c160f280191d26)))) (q (q (ReplayFast.packedGroup 6 0x34c01b849b0c16196c02a8e670c8607ac28184810e4217d400c8e6d0216322c3fe9305162611f437a819910ae1e2c12b465b8c1606ec24d865b003218140f5465b81a600dc3928e5f26da3ac2305c1bb0bee07aa2cfc2af2b2910be06980370ec60e3e38586e683d72e049ab41bb871e00ac08080d3097200dc24d870b0e4a10bc00c81bb1d5e005476f41bb893610bc00c87210e160e3c01581010d6e16ec06984b9006e13a40f593570ea64be447488ed10ee2424313850d037e06ec2fa80eb1dda3b94740957b24fe148c2cf8ec0885f1c84392870b071e06dc25c84e926ae23a447690f510ee23d4484862722164c6c286842f0cb6182c45b892c83d71c8439280d3097200dc052935703d643d47584765a32e22aa1c7c1010d6e16ec069803709360e3c02a8e650e1603ac73546bb8e5a399a1c7c1010d6e16ec06984b9006e126c3b187250e423abc67e8e5f014a137c35d86431d621cb41c7476381a61d7601b875b8e161c9475a46e780aa39aa31bc8e7048a05f42988e470c4d040608080d3006e1c5c02a8e690e164d5c31b8ee88203034c392810081d7137c35282d9054a359cb1c947519321da4318820b01d5198e0c894b287ab0f5483b448b8c325462069c4b926ca034a140c61f273908fe05d866281a7122c14080d307aa08fc25c849b0dce00ac5f881330e4240dc199903125f200642e7c61f0b9d1ca6b848d4a891708fc06984b90e4a4d94805423f8e42034c11f83d505021a9468e84b906ae1f5412580551e3605545f8423f89161c8425c84e90e4a08fa33bc6191ba9122e06987170eb90a06069870b09720a041c0d36520690a06069870b0e2e40fc25c83570faa37e2075c2d920ea122c83d40d381a60e0427484b90e2e1c2c24d80eb00561d6c00c92f927f651a433b87650d4a0b64152872927020a0414a8631225e1bdc26485030ec6456a3b2cfa121b22fc42c98133029e2d0c84b476395da36aa3adc0eb01a6042c05d84b909d24d5c5f888e911da04cc43b89090c4e4a1c2864729805612e4274807510d6420443b82011191198e16c82a522fe41d4191863108ce11f489786f70a061e9c40640eb81a60e04385866300aa03aa332c6432c9d03ae27484b909360064a348f510c864fc409b80eb1c223bda331c0d3070213a425c8055021602ec332872126ae190c47693f1121204cc0a2815b0a1a594c2fa866303fe11c47794665897213a49ab864311e623b49f88875121204cc39095630a1a3d4c79885f508e607fa069c38109d212e4385849b01a61994a3487290031199625c86648e5313a425c87250eb60a54037810b26ae2fc447488ed026621dc48487210c4e1434052817d0bea5382069d3bd0e5213a425c8725052a01bc14387170c9a00dc24d80190ec21a94a348f2305da190caca80d327e11d8608c906c8e531c9439491e109721c9479193570c8623b49f88909028a1c84b298ef10ec20292394c4b91e5241b49b693571c8641ca329c631225d0e069de82950ca612e4274935711da2424390850d0bea0f541c0812b0495194e385872909721c5c3ad828b052a01bc9ab838121ea41dc329859d20e11d6e50d80748eab457437f47298e2e4ef414582950c9a0e04037471b8eb6189a389c0c3027e0382373c0551e251abe0b6890a8a1f05f42c98b8483d712d401b957b0666148c0f58eb4820312d401b8eb3005a449c72f850f21ea04047584381896a0e02336c4b5006e43d40808ee68c6f12d401b90f502023b8a2d1c7c310a10f262c485c4871f478400c432da356594a12cc02f1245093e4358503005621dc47a80910c4e0b240be86f925fa49420e6c6a5191503be3588c8a819300ac43b88f50122032431340ab8d5e3ac201bc0ab006e13842d1803702ca12e40e640ab897200dc0e680ab0e4a03bc6ca872881df1c940558037039a059424d924b00321c5c32693df01dd02ae01b81cd02ca4a8c01b81cd02ca138490c8037039a126c925801907921c5c392900f0e16190c83b872d0e4241c4306824e806f126c055832d097200dc38b85bb0c6e0ad4a248687016e01541368e41003244dc7a784c9099a133c01592f90e16435c3aa84950c6a358c0ed9283047618c4968838f020e0964a1546378e2e0cb405586370dce0b0c271911d0cd91b9e0168f4e8c6f12e401b80ab0046023431b93df0dce1c1610291451b0204841db801d00660bca373c49b097200dc31b80ab0723008c1e093df22760b0c10292331b020b9c090801d008a010c068920707224ec2343c0b902ba255a31bc637065b12e424d832d094320bc00c432d815602d401b815d260102ae25c868701561b9c34380ab0cda18cc31b40ab89d2126c05584a1065a0062250c4a10e260732331c1f703fe065423e8f588157128434381cd09d2126c3b180ab02ba4d2c9ed88ed1e2e2424382871b2ca63c6478d8e3b1e29128634381cd09361284331801909d20cb6846832d120d198e0558da70cc512860e684e909361c5c2508da70ec749ec00c47619c763c923aec725201d1a1e24d86870e2e006458e86770eba5124332475d89361a1c00c8b1d0eb91d7e392906c8ebb1c5c81987252892402a343c1cd0d0e1c4e0ae96568d0f1c5c0e687251ada369c26484cd20d64d2c87a875520e1073638b81cd15be00da0e6c0370e4a1a1c9258f810e4a) (q (ReplayFast.packedGroup 6 0x1bb428386a5093600bc49782ed23c2598c8e186f90dde18c43fe87f704fe0a14157947926f201dc108801d02b61b4c026804f0c822daa37fc0b30dfe4ddc7a146ff8d6e4d9402446efa79a1bb481790271f6a51040a8860708aa21c44538483039d1bb69e68f108dcf24dc916465b9262196a348c05b2d6119be97890c88cdb0eec024465b9816166439b86508c6f33bc9d8460bac0a1efa274c7231db10eee24d80b324d23b4475683bb01664d2c47888e9116221dc88582c9228a3a74321932107f608044a280768777126c05992691da23ab414386a501664d2c474887722160b248a2928b1d3a0e8414486430dda01dcaca8e78809302cc0248f470776012405984e91e8517963918f4a89d3007c27184b709d23c0c3628da700ee2e9c77a44e9a69623bc89487ed11d24414293851318123d142118ef487770eec024c04909d116966c68f7489d302cca4c8ed488534f4c97743038d222caa06ac07708c25a447e240498092126c181404981aa220c24d82c50091035606a84288973149c25b94b1269510a60598ed11d5a1a9424d9269269623c445893771d3a4c8432183fb040201dc157827e81ab035405980551e8e51241ddc0b31cc503561dd80b30851012627184250d4a141c17680491106573413f80d52b2a004c31887370e66166494d85e50dfd10a621482871cc63d0c7908f471e22190c9788527003e138c14488e911de021c03b91050fda44a405a92231e06302477a4429850e10a425c8c61050e0f5225cc2871daa3b4474e86a50c8600bc144929b00ee0bb40be959518fa39e224ec36b22ba36221ddc287016647fc24d8e631e863d1c1c884b727be3bd41dd813310d201da214d0631d5a0f56271911c8777398c7a395eb00464d2c67b83c11e0623bc7a58ef52252181cb52429b85360a4c03743578d5245da199c61704d502ae13680aa84af0ebc3d540b38e2e0052055c0bb239900de28483a6802b1c2c01b80ab0166005417a83d4816710a401b40ab816602ac15b80150936052400c80bb015609b400a87211a9e4dc4b6a40b380aa005421480b317e2005425a83570e421f547ae40b38852005405582b717e2015400a80ab09363d4408c872100323d7423e959e80f70b04a9c4037806e02cc03d801517e2126c39290770776006412b815517d9095e25a8721014a18dc97090710a46463a059c037016601ee25a801506ae1f545ab403780f600dc3928015096a5b0a01bc01517e202ac01b8725117a0554ace806e83530a3c53f407b893601ec00c81a90ebe12d49b28014835312e400a91e10e4a4d94791407b80f602ce392864c80f7005403d87250ec101ee2dd86a50e4a005408c8f230e4a1c84052893d0a0e005408c8dc5097213a48de814910d6327c9f8894711ea17d42ff866f0a4641a424e87fd0a6217b4546942b035100563858257006e33c42d2801504ae00dc1998d17036e01ec05980aa8b4b095c3ae459f8fc229d21c7c4df2cd1095e055948d04ae00dcb144257871e00ac00a859b066602ac01b84b90e42167c15b8c9925f2095a2cfc725071e0ccc01b859f25963ac22cfc3c300290e3e00a84df066606dc03d80ab006e0e3c15b93692aaa326432586490f9229ec3908e6c89031624acd438f806e0ccc00a84b90786137c3928e5f1d621094a9d858d1ce50e0e160970e802b0e0c00a84808707005401b838316bd005601b80150b3e02aca46833309720e3c274908d120a23d498d865710ee442c164802b006e4be439293ed1d61005601b83830c160e0c1c7802b066612e401b801487070e3c19984b9015613a41c1459f8e2e3b720d4c6132a5a15c43c581a8871f1c5c01b80ab071e167c76e93771cc9167e58e8332871f00dc1c7875c885352340554333866602aca46842886671c5c39280371d662c2c199842901560aac64c437989be1692199c7170b3e10a401b84b90e4a3acc7578721014a0ccc1bc8eb08b3f1c5c01b859f2c45182e3928eae8b3f00dca8680ab26ee10a2240c0370e1633c2214c0370e1633c424d80190e1600dc68b86b70b7602ac3ae82b70156008405d826d06534cbc957959e84b309b46a741db855645146c081db27cd0936a6788f681a71a9cb4340b38e422a1477640ab806e034c05580b30e2e3a8a059c49b016600640698037015612041268ea10bfe1c9474c80551cba0614377424d81a600dc055825907863a7a059c03701a602ac0598e5d0e163a9435282591d3e12e43908ea706664d441268ea0816700dc06980ab0e163a9435282591d3e126c39287211d323a9c19480b303724d4212cc481006e02ac06986a5097213a424d825900324234482842901a600dc055860a84b3120401b80ab01a6096475084b926da3974199859e84b300dc06980ab04b2167e3908ea684b3120425c9653120a21dc35280ab01a600dc24d82591cba10a4313801902fa352c2cf4259890212e4b29890511fe15ec2fb84e904b1182e02a859f8e4a3a62240c0ab01a600dc3858ea4885f1c8477542579dce0f0c77041eb8c3202920ddc2ed03990406355859e8157095c0dd842f0c1607ac05581bb01a6126c301860500324d5c47487290cd902ae080872101a612e401b8725015510be38580d3006e126c9ab864303d61d8c47484810e4217d443b80191a4a3bb212bc101085e1a940dd86b70b76) (ReplayFast.packedGroup 6 0x4c2a206c4b51bad0fb626f858d08490e0e293833d131e038204ac87701290d8e47485f506c50a1627182b10d060574044404d82b211443d9922911b61162024c04d05ea094c24d80eb0091096e7f39405218504b630091da811713d40158284809f0a5485c404d809a013c045411d80460b0caab953f0dc5022e305812d016604747468ed31d5a013424d804909be022c73c858d084a398c0159405030a21e443e88eb114e0e0c31a9269092e148c1c7957904b50e0e35283790706096e76c825b00ed022e059812d009204747468ed31a0e3ab402681810186591c09a808b220a398c45186410635051e0a38e78823b04b40598ed3025a02cc6838d0b009a012426f861b081a398c08e8e7902c20fb2206d37700990fb69b78524823b00ac2c080c303164d8c43c889723d60472026c049025a02cc1f6840d09be16342128e6302ca3c44790804d2b5e007c5758f03078201dc19e844f029614a45c88d85183114a626f834f0ee61f6c2e6440d87da04b4059840d1d5a3c8435282ed27c6220a206c3ed025a02cc2068435803e353403b86a509be0fdc925863305623c0c7888ef5035a3d1464c8181051210d2206c0b30936398c108c50709be1a9410882ed055e098c2de90a5116610343aa43ed825a02cc1f68ead0a5202cc1f686a509be04b475683f720c200ac7bd936310f2225c92596471f8915ae00f8d4d00ee492c1588301193215aa1f6c4df025a0fb42118529005602cc74e8ed3096e190c3358e8d280a21e445688eb07f6125c03b8523071d19ae32184df0c36517c93f852300ee125c2f2d12107f514a600f933087db137c35283f70056023409680b3093617940d683ed20523e547698fe9003e05fc6a6807705120c021f6c49b016604b401585e50d4a0924313887d114e0fb41438c990a5215ae1448f711f6a40bc09c953687db126c059812d00561794124808d035a0fb42b5808d017a0abc54d43ed893602cc096802b0bca09243138879115a225c04681ad07da0c0600f830127b90fb674e8e7907da3a34316d117000a50722f2c61b24963a747698e7926c649a43218879115a23ac24b85230bab31642e3c3fb00ed10d606a848515422fac15880bc863754dc76c43018562007c7978c99233203545f54249830a10d2096c049025a092430d85d509be02cc180945f24fe148c03b828f06361496352935c863718d412343018492012426f820505560c6a124c60b060204b42ea80490b8e00ac059849b04920a1c145828f06a601dc3f085a918de21e429245c781664efc788424980ea21ac43b810b0c36137c313817d0b8e16340b0945f0492481475b91791b1e148c1db800b00225404259927f244e01922e3c02b10de23b4435887701664d5c292cf7126c640a2180d1e1025b18b42ea80490166171c335812d00763c0c89e8928825b04b433580490baa18b405985c70d4a0c0403b828f029e300c25b93f10c6a0de42f24301870618d42d48301005611e2180c0b329724142096c66b016601242ea812d12be3fa4781886b096e0c02096c66b0092175431680b309be19b403b828f00ea21ac43b812d08463d1449482c90a4904b60598049078604b47a2466d8b520f0c7a293fb1f2919ae024862d26ee171a320c4df084a162c1bc86490c9629ea2e3c4df01661a947da85c71e2200ac1fb86408b8f02cc26f84250b8e15e42c690291ee219960c0893e8c8311e4814462da77e1752308c33d1aa9182e1e180488bab02cc6df8253009212dc2ea860b201219ac790802b0c2241841298dbf0cd63c8426f86a50c3618b4039813326de0e0cab380768c5b21ac437887711da4d8c2498f7b0a46517a308c0b304a617546df860b201219ac79084b70092137c35285031ae60f942c3861100ee3deca5e81432649182e2ea80b300924d5c47488f310ee21d4ab180771ae647842d490611e423dec01593628bab02cc25b80491f8a175480486a509be3f141fb9061029246f49f8886b10e218d488288a706f20e0cb2380a501aa3dec30081cf0b1a06142128f208bab12dc3324529aa7201da292d145205113762928529121d100e293815909c60ac40e294750c6a1eb4978931d11e223bc2bd88b10fda03a47f443bb8d4a0abc1d884dc809b198c6d38e6280930124059804d20be512476880551e861a9424d84b7077608fc7f343bb805602cc8de847910d64bd4861427fa93e5104256412d805602cca028ba11f2901269ad827f025a0122165c16927b504b601586a50166512425b934b0a4e182c47488ef09a6140c43b88f522523b4c88586272ada4c6c2bd942726c61754164817d0cae3a3473c94ab0dee352c099915b02590a160bf82ca84ff02cc02684b7009200ac27a86b726b619b4271801f04fe01dc5d38f7b1ada108c7e2851320c109fe36283c11f8a1b347bd40498d6e4d6c024404d809a0bd413f83bb0d4a02cc14284b7279a409c8a282c9221624a443c828f255201dc03992eb0ead0a1625b804d05ea09fc9b283ba84ff007c02784e30d4a09fc15884e7038a3cbc9ee947512621da43288e0900b21f9c39e86290c5a253c00781212a8600743c58043008a309a13fc4e30d4a0b1458086d928ea100c58c404f8586138ca3a93df0d4a126c919928f05d60e44204404d896e1bfc35b8049016601349e69026809b02cc35b80490dfe))) (q (q (ReplayFast.packedGroup 6 0x1c9425d84450a3f41a438f900a888b12ec417437981d61a9419684e3173603e41bc8b83097651240d6865b0e4a3ebc7e48643049212f46004379865a138ca2480f908461c9425d8fc71f5e5a7c7e443358d4a2e6c32d9460865b03ac07c832d17120cd4222851f0cde188c25d83792a1d19be5c4866f0a3d176e27585ff2c66176c2598531256919be25d83791dde1cdc7794379897604dc9f883790c861be228fcefb095a1974479887527a23ffc77e86231dfd111619a80eb065a13fc07c840f1cba12ec32186bb1cb50cd619683c3066a03ac1968b890cde137c35284bb105612ec22286ef026e3cb41bc851f2ae11bbe7b78f73029e5ad2337c33501d60cb45c480f9095a137c35284bb105611147dc8fb10287050c274d57300e5111625d84ef0c861b8c64c87d526210cd619683c306690d4630c8a48866b03e4075832d171206b41a884bb066a188c05e84451d42061425e8aa2888b12ec32187250e5a3ac219ac4bb088a3a847388e9b2c6604e419a44458976190c392872d1d621c8421f8ee686a31c94743872108890cb60758b83065a03e41a884e90cde3c4c3058f4c8cdf510443792a911da241c25d865d2e1513a607c832d06a239743058e6686a33bec782835b1e0d0cb60758b83065a13a433786ef01f212ec1a896b720610d4625d87250c861cb49f883511c2241a2377c0eb17060cb4274866f09761bbc48396331b5640c439bc14f0ce11bbe95488eb00e64d340a790168cdf3a7c76d860b8c86181e25d872c89d30cb40758b5909d1172e16c85d524220a943ff8ba289d313fc25e84bb2c62241c48288eb2c6e4d34750432d81d62e0c07c84ef0d6e16ec075832d09d23edc25d87250cba3f1c476872112123fdc28684730fae17d425e8a4889d30cb427780f90b963a147dc84bb0bee594c8d7890700764aa42748fae8b970cb407c83bb09761c94321865d27e223b40a28909095a594c7088fc889d3384413f432d81f213a47db8e851f723ec40ad84bb065a01ca274c0f90b9613a47ea45cb8b960d6c6d545cb88060eea274ce8f080719748c4956287773a441adc4bb2d3d0b860a9833d284e149c1ad41cd837a2cd2075c0f900920b8480e8f3b1fba03ac00f81cd2bd233dc11f90a7215e3e3c3038458839b03e41708049203a03ac158801f2892414c7ee8f3b00ee0a240e683c32a7e42a40d68359830a0c020e6c049203a190c7ee905300ee113c14482b1214e073424290af18c61ecc498894918d1073602482b109c638046ff860b080503ae0248fdd1c0237fc79d8ec501d6414c05e82610516073403b8643279a01d488084b310d60d641dd8f8e839b0a2c1308049089e053c03c887310d622ec43b8723060e42bc16481cd215250140f2c003288503ae0248dff01d60b6415290a727020544a20863110e244bc8948503113e0794854445982fe5aa2170c0f905c2116402487250562138c00c90071b6e1adc2dd864309761cb482b860b16ad116617080f9009211643928f1e88b3006439284ef200e3aac37782af08b2415464c8b5688b312eca3442e185b20a9483a93810c62082c89786f70a06227c99c915b0f9e194211fc01f078103e699f86a5047e172c5c183d101f2137c5c482e108b21f8439b87390ca21b5222cc077009e11641ca828f00f221ac3af8f112052465c7b8404fa0123c847569061009e3dea170c2f504a61cf207cc23f006a12f495a85390a7e13fc25483d11706172c024875305c203e40e984e90cde409c8178763205119be337875c8ec715ec2fc905c8cdf190c9e8886f11da1c8c337476184c2190c145910104020abcac2475d814a417c83085f90c8615ec0ab8757a5e2247493e44e989d23ab2170c2f504a602ec15d82e11a9d1d4e11f8035097a4ad429c853f07a22e0c2e5804900ee1d4c07c81d30eae1d74813902f201240a41478dfc8ebb2e0c14a875d0ebf190cab1887311620fea3aec0a520be37f4830475797063a747568ed11db2013476940f98d6e387419080f916921d563218c9a8ea700d425e92b50a7214fc27f83d117060bd412981d30ba91d36293931c85c30b848f2473d897a00d495a853907a214fc0e984ff0952186c26f86a52b9609c48f296f508ce2944948473782da13fc30d84bd07a212a448546e38dc61d32394c57b20b919ae0ab866a8dff0514ab9949e8df31c8478d46e3852a1f7a2e5c5cb0d6e16ec11f8035097a0f4495a853f0a722d5c0e9c4ff095200fc30f846b03a629222e5c23f09fe1a94a7e80bb0d6e16ec01a85ca8bab0a9483a915b2421172e5ff84bd001a572c95a82710a7e5bd49c0423f8dc6012411f85cb20a64074762828b0c8601d412388730a46186c45885d48b971b8c024823f0cda172c39290068b97012430d84df0dde35cc0b687e12d9e49fc2e585230af234ac1458f1f20ae36647bc46ef8d061d32371c0490dc6407476290a70ddb190c9e346e3809208fc33686e3203e0d4c9b246e3809212ec32193cd27e2055c82a4683852a1a0a362d15d0ded1a0e145806e8cdb1c9475542e185c2119c191466b8bf215ec6cd4641821652ba1bcc379193218d41438860850b2ed4142460b8d4a140c50882e88a4b49dc065801c834f0cf4ab189dd034e21ba24bc64310c10ece15783b288b3398c74e8e791da6190c09f80c307f654d449c44258966) (ReplayFast.packedGroup 6 0x3ac0dd80f907da39e41e18ed303020e8c02a8ead1a0e16242bc81b71b8200bc28381352262441445184bd07a24ad401f84110a7e072418d40df842206ec07c813703c606dc06f807310d621bc4389105110e44a410d9027042e3dc210dc07310d644143768f932c8e172a10bc5271811078e10881bb042e04dc07c80eb005e086c81381e3288212cc43892b5225214eca13902884371a949e8887311621d8432185c6842f084407c80eb00aa4024376905e842306ec09b80f91d3a3b44321814d25e2149c4779129266a2e0c76941bb81f203ac0dd83ed0786085c7468fe9095a01547e2803b09064b5a0ddc0f901d606ec8f08fb4837703e407581bb04220a2c8f087551fcd08468f08e8c837701548f08fc4826f03ac10880f900924074075805520a63b1409b821b00921c8c0dd90ae84370124853805520a60a2c8f08fdd02a251047c7886b220a21cc458862d215104de0248ec5026e3ccc85441378092429c8f093d91fb903e60758633009203ac07c872500aa401c74c821b1eda12ec12d83c3201a47847d781372d69096e02a900b170640342fb8bca8437015433183ed1f5e402c25d946909d62e0c80640f981d618cc07c41c98a5a1a9449e8619035e0bc207cc1c901d603e410d802f097a4ad429f8b83036e01543528b57127a0bf210dc1c91706086c12d826285e300bc5d282f1286650ac3c48576865b17cc0504263843603ac0e48dc101f21adc2dd802f00aa141c35284bd2b764ad401f853f23c212b425d934d11e621d47ff872100de02943eb893d06ee06bc237878b0bde2e9210dc1c91706086c07581c901f200bc02a826285fb06bcb31426389764d3447488ed11fe24243928e730bb63ac210dc0eb00aa47841c441c98436072412dc6cb27a107260758055042e072410d80f900923de43658b62843703ac02480550cd9085e8f080ea81f303ac79980f901d60fb432e88f311da21d4484872509760154b45944109760154b0840f981d60fb4799866300aa03e425d865d11e623b443a890912be085c7e340f987763a3a075c0f901d60cb410d8b8904b6098ca24801f1a9a0e8c1e180770af206b417e8f711e2240a4804813902fe13e4337856a85fb03ac196821b1712098ca2482fd086a3c8217ec0f901d60cb410d8b8904b6098c1e182fd035a0e8c2c4801f1a9a01dc578944909be13fc352817f097a0f44254841126e60ac464c86dd090a11843b8833d17ed0bf61e181ad003e353403b94491dea3dec7ca828906b1098e12d80eb04360cb41318b89072a2e2409a8e7884c7086c1e1825b01d6086c5c4832d04c63dc474e8f110b0640a2131c25b01d6086c5c4832d04c6398c77a8f4505fa01dc3118f210fea0014a2142fd9dea3d140c08e63052a4b5a131c0eb04362e2412d832d05fa188c13183a30af20cd40bf893e866b3dec7ca944305160c0600191f684c7188c26f8e791da63ab40bf858109f219bca9b82631db10bf607c80eb065a086c12d8077171206b43218301017a0bf4039887311620fec02742fd80ee39e4756817f04c20a242278aa915322a6c17e8aa0860303ac10d84ff087e175212dc0eb04362e2419680f91e063ed4256825b2892007c6a683c31f8a01dc7f481ad0512062c180425b81f20cb4075821b17123a34b7e80eb043613fc20780f9065a3a34075821b171212b478184e91fd1086e19680eb01f20de42609449003e146c7a1902720be190c10d8f9302fe2e0c1ee86a509c62e6c0d683350cb601dc5ad86ef1551086e2608379065a08fc03b814b01f20cb428d8f43204e03ac32184c12892417c130837909c6108c11f80770512086c8618185089e1a945cd85950b2e387c578801f006a073ca9b81cb0bea432407f84bd07a2019401f874f04e61e1c3e7839310b1086e45288a3115a21dc10d800304b5146e0758b830a350f760998b0107b9146e28f80eb0d4a13042718b9b09fe00d432d84bd256a146c2cc84012a15147e260944909c60de419680eb09fe08fc211807702a617947889009205206142fd851e8bcb0de419684c1047e01dc0a984e3084603ac3528b9b0af2512432185e50c860e6c83045cb9706430a260c379065a03ac2608f43204e3b440a48b830b96061486145cba18613e43218e1d1c3e13fc01a93f127f212cc00192b5007e510c29f85cb20bd13060758b8306f20cb407584ff0df23a7478890290982510237cc379029a190c9e3864306f20cb4769857b0bcb17ec3ab44c190d612f4b1b4379865a03ac07c8fe706f251247e284c10bca2e0c35284e317363ed43218f031fd206b419a865b049201dc1ee8b5b0ddf0a2435dc07d17dd179619680f928923f147da8643047e01dc1cdc5e525e10de619680f91f6a190c74693c71fcd0cb607c80eb065a0de41cd94490e4a2e0c25d8726873751241cd466f914a228c44b887729bd0de633780eb06f22e2419683c3003e353435284e3173615e4a248725097613bc03786bb1efe40340bf8139269a23a443b910529bd1aee25d9633120e2414475934d1eda04e48cb466f81f203ac1bc8b89065a0f0c00f9449095a353439284bb1f5e3f24037934d11d204fc8cb433589c60cd228fd24f097a58dc451437986f203ac19694490cde2e0c392851e866b0b1419a451f8976147c25d87952c625a747b6466f86f20cb4a2484e30846)) (q (ReplayFast.packedGroup 6 0x53a400995ed073e10cc11c40fd81be019428186a529fa01a459d88032b3612740ec826f04ce58bc3129277220e150406580fc83b301a406f80650a061a94a7e842303b21b4c17441d98a061a94a7e8b3b1006566c211849d045a0ebc49b81d906be03420ecc02124ee53a420e81ef03b214742f5434380323f72192c6d308b908de1b5843b086e1b120d7c3250745019606f82ab06a201a406f86a50dae51d444f94fd093a06bc03282070fee566c06c864b036208b2032c1af01be0d4436b94750d4a227ca7e8069093a081c3fb959b01b2138c3258dd119320d0c0328237073a2d948ae839e873b03642198553081e14821a1c1af01be0d4436b94750d4a227ca7e8069093a081c3fb959b01b208b42199346835f037c1a886d728ea1a9444f94fd00d2127410387f72b360d0c06cc02104de0894292962e80cb037c01082f106a21a9444f94fd0dae01a4a3a82070fee566c24e84e31ba20ebc05e802f00ca06bc42c855d0aa2043c06c41af817a037cacd839d0ac6155c06cc521020e0ce4a1981af01b10ebe010806315ea49da1a1c0df00420d44352889f29fa1b5c0349475040e1fdcacd849d245a08a41a19277003a032c1bb82e722890e8e9f88ec91d8a3b1c73085d71ced0e7e579817b16d90d46178806900922f8c391835086cb360401083f324590d465ab905285ef42d49e38ece81f3147407c42078d4a132459d41099c02381c8d88e0c81f701dc83f8dab256e46c207cc0fb0a8901ee25e835080d3037c03d82ab00d21a949e0407b81be0aac06f864b00d2081c03d836f06ca03e203dc07b01be192c0348b89040e042459283a300d1042639d92791b0101ee06f80690d4a01ea034c4bd01be01a408484ff006a00841608e21078e081c95a86d70fba1f2cac942578fba39120e4c035097a224a084c10901be095c03482c119de13fc35281c905ee09b41378c37090d0bde35284ff039230dc17b41d783ae0f4c1f78ded1fd10c4e124971b1e050bde06f806905820084b7f823589fe00d41e384bd007e37ea0e4c06904ae072406f82250626037c16082348393037c0348257040e192c01081c901be0b0401096ff09fe00d41e384bd007e4ad4032853901ea50acacd87cb100a0ebc17b841686271f2c189410980d2095c084839f01bd03ae01a83c7097a03aa1cfc2c10d4a0fe436d410981be01a416084ff006a0f1c0108109097a51f408592b503d2019429f85392d9a08bcb1784152b3508d61178225082e4e3c3d48312821301a412b80df058233bc32584ff0212460408582348213008413786df04de0d0c2368109073d095e06f80690906008401a91cb0d9e133427f83c70d4a12f401f80eb256a14e4acd880504ad120e0348b0d01bd10fe21f8831106a2cba21fcaf910522bea211c58f164d0fe61fc8d80880313fc01f84a901d5075e0eb949d1fdd0fbe30085f91fcd0f4e30489510bfa3fc21e1c68b072a3a0a16dc2db0bf2180c83042dba0d217f482f4123a5d605ca075d40d05b60dda034c06901be44ec05a93df09c64e3c0ba812321d101a627f80df004203ac03483d3078501a601a90990aae01a21e9c0df00422ffa1e1c0eb15e605ec25e8a930d1e2a22075c0eb01be00841e982f109fe1a9461b8b0f097a0fbc21f431389fe00d41e3802107de0074189938e846b00d425e8577256a145490540eb87a603ac06f80350c960d2c1b0823504521a9420e83c309fe00d41e380df16de0ce21e1c0cf0e8a253a066c0cd06721fdc1e140eb81be00840758057055648b2116c021245903ae21184ff006a0f1c06f802107a6192c10386a5097a4ad4032853f0a7208b49058b1f01d658bcacd95f72e4a20140f486fb087a0f3412581d10d9e100221fc4ff006a0f1c0108065256a089407d962e886b008423f922b19d1108e06f82f126ee02f20e4c4ff006a0f1c1f781c8881f002cafe43ed8d9e45ca1ddc3bb106a209459843bfa51201da0ddc3bf03750bf601f82fc87a70f8c1e980df004209bc363839a87d703d400e43e381be0f76010938687af01d476c43d381be0f1615586d686830d045c78b9d078a2e42073cd5101ce32c457c429d957e0a7455e43c78f06348a1e1c5a326a621421dfc3bf078e55aa1dfcad907a62ba21ddcaf9103a2bf20dace57036a179c54640478b5a011c1e283d715b10e6e10282ab0481051e0a380768713111c22186fa86f33b649e390c8828f0fac0a38ed086b31ff430b8856866b2f045bd83db1759074665d81d10cbe20a465e431b856e192c11781b1064d0bf672b940d25690bc6a4680de83af075c1f14263827e3dea12dc6430735086e3218756842b05343ab421182b21d5a0f1ca83151e085453e41d382b2366a0e4cd6b271d06ee5618ac5077e2b1a09bc185029e04b207cc4c3074503ae29c853f03a5037e075863301f203ac0dd80df07da0f0c0f181371ee2507c814413783c6084407580df078604dc1d183ed1b8203e4017828b27a221cc45881c91c464f3439191170966433c10092b52b2e122c17696632a2e14fca4141c983c606ec10880eb01be04dc07c93d110d6441443988b105160e8c2c483c307da06dc6e0802f0a0e4f3439191170966001495a803f2b2e1e646ab8f9b082214fc0e4421183c6037c09b80eb074615e41e183ed037603e402a8f7b0cca41820f1c0df026e) (ReplayFast.packedGroup 6 0x1bc75690090d063c84004807510d64b0c7bd82310326203c037822f201108c62c6816100de40240048e2b0a5211040aa833d173d08b608487211026094c02490091d5a3c8482f81b900ee08b437f8f7a83a31c840848813001238c48328f491dae012427c902d05164f44439886b11620744467807708a24b0c7cc823102fa483449d42319c560e840aa861083a300249e8886b0516431c0e88077045a5c9c7cc422d855e1aacb8a41098212081e05c828483d3431c0f48f4915563e620f9c57b0f810426084872103e5079e0b0858d04590426084872103ce01dc1148206845f05842c6833d02aa08b62948b9e84530a541148155092d08a632182950966572c12e8225867a558c87f8220840f002440982f504a6012439087092059079e26f87e102da0aec6e8833e821304240f381f380121c2476b410983ce204c17a8253009207cc81490c30c86042403b8295193507ce38481e710260bd412980490012431c81681b9021201da0f3c81305ea094c024800903ce07ca101d33d2c32356a0f9cb610e1e3a940f7c35b1dbd079e40982f504a60124004810903ce1c3c371903a83cf1c3c40981e70dc640d20f3c5fd0e51042617a8253102604220efc2a50dd107460f390c683730a546fe4109801204248b78471037202ec1dd41b9857604248ba8d4e821301240848009035f2d5c0ef41258a4e431a084c009057611c436b893110120744afb8d4e809304240048049004236041559145087a3e14179922d270e0d7c3b883ff0695035e0af972c809304240d780490fc2137c15b8009228a0b4c16a946b01f60584ad6959f08ee06e41bb4049821206bc3f084df056e00248b782050d564514a3582e9004214240f780d708ee01249d840d789be03eca3586ab05d20adcb2891451b0200241dd8311245a035c0b084a50c36371c20e812503f107be8ba86e6835f04240d78d810f422524ade41e9a18e17e486641e79bfa4332084c1090377137c0bbc6ab05561b6a084c1bb021244ec0f393de821305dc0dd810918260024b359144821300240dd968f021205dc15b86d70c96158405d82b70dae18d40f4824b03de42bc7a58ed92192056c50d807283df02cc85a90bb181e46c20f4c009056e1b5cadc826d06060a720efc7090e4641920ddc2ab037507668a281cd98f63e120ddc1772b3e002436b864b1b02451421e8330837338e43858e5882130aac084419d899248ea0bbc17706e60dbc00481af033905de16086d70c9205dca9c816d06ae2c8a0bbc00902ee06e40249144837305dc16081af06c905de7c682c1168e05dc36b863500121adc40781b903a20bdc00a837883730b0436b864b161a46020d7c2c104b10676179914482ef0b04084c6d70c92227c004810921da540a084c021039103f65bc81cd1699022e09d808a81f70aac34640f981020af206fc6190ad103660ce81de81a715546a140d1801603e201ec03d263d033639286e480d3137c6c24065816e0dfa02dc6b50765015e26f854880930c3c62e40458c92034a013c5ff004d010e01087a2808301b41d2400981be012403483510d6e05dc00487d70082016c1f1404186a21adc024806902ee002402182f10f861f5c06f823700ae18d435b81770726011423f95e70d86010202bc04901be01a435b81770012010c01086d122d648b2021c0df0d6e0124034817700120d443eb804300ae016e01086a5040a0aac8a2972326720bac00794fd2c5d015e06f83dd0087037c35b804900d205dc00483510faa010c9ef87d70d860e440ba404381be4ddc03480cd0372037c11786a506a2095435b804902ee0024368863505e21f0c3eb87d500ca03ec02180450ffe215c37b843d03760f340f480bc80871f0cacd81b9045e0894352825500421b44423883b0dee011421e81bb00ae010c02d823101f214642b740cd81be4ddc352806906a2095435b804902ee002406f86350f861f5c3ea80652b36034406c80cd07da1bcc8a240cd81be01a425986b7009205dc00483510f861f5435282550c6a0194acd86490fae2cec42b84d30a9a156429080cd035d036636780210da21a9441d855f0aa61e2c59d84d30a42005c31b40d1809201a435b817700120d4406f87d700421b44068804900d21adc0bb800906a2037c3eb80210da210cc91640d181a20d7c10193b0808336dc6f080411a050196af38108808b0364acd4041851e44b2004c06901be1a94032850301fa037c35280090082037c29e800981be0f1406f804500ca01a432582070da615843bf88071006566c06c82f1045a036401082290716002493b8487261210740f985190a3a15c2022c0650a0601a406f86a5008a03f63fe8b3b0789011606f83c501be4ddc032850300d2037c35294fd16761274401959b01b2019406f86490c961a9419280df00ca140c35294fd00d22cec401959b0846192432581d901fa012402281ef291a2f8c05e843e83df24dc2af840f1c990116a3a84df01be01a429b85030d4a2cec31a80490c2a042c11685eb05ee24dc6a3843f0a32011420e40fd81be4ddc06f864b0c92019428180690d4a53f459d849d1006566c0ec80d901f9076635284e308b903f607e80650a0601a4352849d29fa037c0ec80bd05560eba0ecc0fd01be019428186a529fa01a459d849d00420adcaaa831f09be0b74378942b282a))))) (q (q (q (ReplayFast.packedGroup 6 0x3e0203ac4bd02160584037894b29ed014e07881390052418c83585f70af64174759402981e204e40528075042200a438b805280f714c404240538116417c270825300a616047bd8165053a5a0a029c02d1e4213e42708fc504a618f40948f7b294a1a64832829d00f63f140168f2109f2529434b80c300de052c96c82c924624024029826e8253138430c825302ca497414e852320ca126434c904b11d1022e38b802d1e42414c7e281850c4e21e447581f0805303c409c80750422022c38b8fc5005a3c8427c8db91b7a15ec0148077025214c40c1808520c9060e7908041110222740c14129830a13e409489251256225c4408183a31a5a4a014c4f90bf615ec1218029122e1a64825408b8e2e022a014c1850af6090c0a98917124221dc47f904b115250140c180930bba1a740e78029292610c4226408b842201d409c80f11f8a414c0168f21030a01b427885fb0af6189c43c887d242613cc49382430bba01dc37e922301163dea108c0f10272029403a8717016a08440b4864084232b9482984b72496417c12c806e841f4b84133821080eb1c5c03a8139014a03c41078ead176208c47e2802d1e42160c7bd81670fb254cc29181491b861b0454a42319f8a3ab49ec905e841f04e403a80a51d5a00b4790820f25c20844118803504cf32b426484d3117108c6829816d0c3a11d48bc817d260e544a107d05f02b718f49e3413d8f0212ba03ac139014a03c40ad820f0e2e00b40378ead1e423f1414d813d180647dc7bd905300060094756807510e622c4129863d24e61c04259906522ca087c8049415021e08c2107c71701e204e4052815b00de00b47908ead027a3dec0b0829b00ea21bc476861d03e200d46df82530c7a49cc38082470966419429192b50b9214e41e895d083e3544c829415b81e204e438b806f20be3ab40ad829b00f221c489482e283970a4c03a4193ac5e08d209ed2c310d653e209cc725005a083c07887191e8e04f47f5819303963e5c0f88ddd057a01dc09c94f283e3064c2b6902b005a072c7cb8f471fd601dc33c8139232e22acb2380c3067a226c96c887d05f655a4a0241cb832613840b29219205600b40c981651e8e3fac0c2801f10960ab40b28077089e052c19e81cb0a864a541a38b9083970594a8f8b4f16a20edc2024193805a3d1c7f5818509f23b545d885831f2e064c81581f100ee00840e541f19e8e3facb708da30125072e0c284f9051e113c49d814f00ea300c01288712156229c0e580ff2591064e76a828b23ee487ca53413d81e21c64869820f249618740168f471daa064c7cb8267205607c4143828f17da05b43ec847510aa106c99e8903027a030cb3741f1831613e403a886b10ee4b0c395809317da1a5c0f84267831613e414593d1294e21ac458887705e1064e0b0858d2b5a3b540168f4709f238b471482dd04ce05f40c9962f05ee2fb48e388b885ef008449d802b039242aa133c1610c3a099c5f6847522f1099eab380211c5a38a413381c9143642aa16eced5005a3d1c27c902b05164f44439886b116221dc16e817d05e3483404742dda056058476a861d240a4774005828b00ee0b1c0aa952316fe56ac0e480d084df122431e826e846312f401a861907a213fc20092b5078e56ec333855710ae08c494b8c36853b00d430c83d109fe0f1c1cb426f82ca06b418986bb1551099e133861d02c21634ad6962f08d6064c8bc420f8e32083c39290c4841f1c94016871901e23d1c27c820f1fd6061414e826f057a024c16dc8792426509a14ec0f10e32083c8158feb0bf615ec0a6821a84df3fac2fd857b20ba3b52107c719041e0a7413742bdabae0b3c868429d95ca02d498080b52b4e01dc0ae8f9701ee2e9a137d02b016a007cad4825b00ed083e38c820f1da90966171891d269508de0ac874c8463216421d884e845f02cc85841f990ae4d0c22381f8845b0d7c17942118c3a1f64aa741f3960a2b320f4c1851231071e2bd81510bf655f2091c12302f5069e0aa81a681a3005c06840f1838e03c439281c680f712f43ec807b08de119420041e78526098431f41d18a32482c795852e838f319c830410989be1f8415d8d1d1ba21592024c00918720124026c00900990126a2480090e42079c02488cf00ee1c2476b80b100aa3d22024c1e70c021c84024881300121884084807708a607cc24281d102a61ecc0e3971d196e24848b788a919721fc40f486331e9107a60c2812c83a3431c388905e838f114c30088130af61ecc65b916f19721fc4ac18ed682130124409862103ce1804390800903e604243f884f703d2138c16283df14ba1c440e8905e8213180400490c70af604242bd814d038e1d5a0f9d44903d3079c39087090012180486387291dad079e024872100121c247f641dd9b8238520e8c14d03e502c609b814f1f1501260248813001202c40d74109a0ba3b5a026c813035d012600481090e420124866871120c101260268711009a1fc40e884e30e420424409800904a6012480481e902d6233c03782b1050a11241ef91c10b1a481419e852903ba079c62a83d9192507a616d905f0af607a403781c50c6a08420f4c0b5176901360e887210212204c0048e3120ca0124816924b0012431c0f4804d00ed07a6004922303d107460e8871103a21fc439081091026094c024822d119e) (q (ReplayFast.packedGroup 6 0xa405a807b014a0a1430b924b20be02d408695a702d211d480480c903f629c4b748f7a821b01dc831924b20be1ed40868f7b0afa18f411b410d8c2e02d4085942c80f700a405a828500f5022e25595bf07d501ee9598029016a007cad480292496005403d8719218901ee57288d10c2e02d4085942d00ee12dc5d3866080530054014808b1706414c9b6800920ca3c8403d8b38811704340148009011504360148015021a04546b996d2821b00a400a936d022a35cc03b828f0252002486a8f4b059e59cc08641299ae6137c3ea957b0a4601dc1478d6518d9045600a80291706002438690c726b642b207dc44b04be0c1a064c19502be07ea014c029019200a407d8ed50e023b5a07dc029002a2e0c9b680fb0e023d1c85580f7203503ee868829321a21a8485640c9a0ca1c04831402981f6005430a8b8326da1ac408a87fd005204a48628ed120be429c7a184f5019221ac0e5412991ce0fdc0ea85c31a01045607d801517064db405290d3219242bc76c8f4b052613d412783d680531ac42818b8326da1ff471d8c8b022a2a34175812911ce09140be81391bfe38a41298d2f1a0e0a4c1ca8028825338ec3fe8615218a3b4482f8e1d214e3d0c0a3812905262abc0be802882ef13d40644139833218542478503036a11ac3c5835881f71ac42cd80150a062e0c27283e501f6029402590631d5a22f43fe8c8b0a4e2a3417590670252402408a8021040a0a9c8c2825507fa090207dc0150a06166c27284070af21ac41f28b8326da03ec09c87fd08ea045437a8d010c62168209cc59b21a642bc76c8f4b07863e6c149852718ae24a483383a105924a1481741158d621854247850317061ff464584750dea2a348bc83590cd206643c5874b2a8503ee281859b09ca101c2c783f50d620f940bc80fb05920b9c175811502523b6458d810c8253185424787fd04d611ecb5f8376822b01dc2cd87391c5214bc3f586b8821b42bc76c89291e9503ee358954524290056013933f002902be2fb857b096a366a03ac0b31d99014e2779716809f32244ee4015802a0294013872500e9005600a80270012013c3ad80270d6e005402785bb097a042c30f8a8100a603ec26f87d501be18d405785230a5614b49e286db050e091a07dc04f00121c2c8398a7720d903c686c84bb269502be3ea84df097a2a042e2857709a616243c395bb0c521042029c027002a1c94027c61f0012014c08a80090c3e01dc07884df0faa59c405780fb009d03c6756905f021a4f1c03dc6350c86076c80440538c3e00240298ed3022a3b5c30f807700f6137c3ea9671015e39e473180c3027e597203dc10d1da201dc12d80f11d39014e30f810b0012014c26f87d500f659c403b8129015f12f40579481191e44cc6994129872a0a3c03c886b00121c347a48f9925864332029c61f0012014c08ac4750fae216442a8787267a0abc70486d680a701dc1df8052821b12f401a8501015e52048ce8c8f167e064465282e50e82395c0bc810c80a70a3c03c886f11da0024386805281e300840ec81c880a7431c9a58685278d0056013801500a5034630f812a802b1c940048015019b1c2c82d40158d6e0052029c02700a6029403ac0091751014e085800900ea014c03dc4df0c3e22e423a816d0b1655d42b9405380ea01dc30f84df0faa59c40298ead20a6098c25b921d00f5014e03b800900a6022e3868ed680a7187c26f87d52ce22ef40858009072a0a3c03d84b31f5a4ae40298635015e00bc63684250a4617142bb84d31ba20c240514053896e014a03dc7d509be4e4408a886080eb187c085807b019a11d43eb885910aa1e1c3c5800901a201d404540d1a4d23b4473c80f1015e375a03ac10b019a002499e80d1026601d40858009015e07f40be819b032e519c3a28d390a8a14bc2b784b326ca244c14388b280eb002403a80539e76014c854407580ea12dc1438304819b05e403b8009019a07dc0be81390252414c82f8bbb1ef504e69348ed1174e39e2094c077051e244c6e98df7215101ee30f810b001201ec23a815f0fae07e442a87870f164cf4068c41908360b041a6407b80ee01ec8308ed32152430c1478dd280f70efc30f810b0012033403d8191005e16140fe809f08f604a40688ead20a6417c2bd84b91ade1eb4143889e81a313241df807701a23b14768857b0972096c3d681771d390346269828f1b2e21842918635033a4ce442482750ae203440984129896610949eb949680f70efc03d8076824b12dc1b340f1a4d23b5c7628e6306ce3b42066c3bf00ee02bc03dc07b24d23ab476b8ec52036398a03dc07b0117414c9ad905e80f70a3c03a870d215901d6039886b10ee12dc6cb807523a6049203ac5271e85014e039886b10ee465c7bd8f8f23a63e62014c82d00f1009e0788139014a00a4029808b20c601d47e582530c9a02cc82c85ff09d6372c6e780cd1f02009c7c4807b20ed0336059905909c2059414e80cc811701d47e5808b20d5006e2bd85ff029a16ac48b801b2c6e13fc83b408ba73e418a03ad24b20c641ac03a8ae520b101d62fb857b096a01d41be8f8080eb02d40ae864103a601ba029c0f1027200a4052807500a6418c7e585ff176202cc82c8619097a12ec57f4075805204e405280f100a6418c759864d0166416430e80350976083c03780750286) (ReplayFast.packedGroup 6 0x318479380b320b2006c25d8eb309de052464f8b830bfe41c200dc0ab0e2e00446308f27016641645c19071097a00a40188bed1bba41ac293801a806300c4055cc610b62004401481b70e2e02ac05b83250cfa12ec250822e8157004401481b718c21c5c1088035097a033a014c01118c21c5c01480b301563c9c82c84ef170641c40a485ff237502ae0148c610b6100a625d87170052403c00880b320b22e0c38f9070806312ec008814b18c21c5c79380b320b22e0c83881850bfe12f441796332a7641ac4868f811152059409681eb177100a600880310052007c18584cb097602cc38b882f21623e7c5c1953b21ad00c62228029097602dc38b8bed15be40cc117833d097a0f8456e402989761c5c1088b831dc636d4396401198c20a7c2d88010800b0cf407180db092200144ee4011853e03040148011016e569c1a64011856609b401087170b76344474980bb015611c433e96dd1d964cbc76e840d0022004c0188e7f075a57b41284029853e03040148043063e12f400c40298e2e0a7c060826d00423a4c05d867d1d964cbc07087171dba02ec5f68159015e00a477140e182160cfa060c29f18c21c5c06080e1003e02dc18582b909960d6c7f98b29095a3c2400c81330186149c5c183371ff1038638b8e932dba3b7425d87211dd6352c2e7817d02be363473f40c1853e1c5c5f6810d016e097c572810b027e0a1438b84bb003e318419e934b0a4e05645d3935511e223a447788b111ea1fb407080bf000a000406280c104320e14081888d22920ccc0e984bf0af614cc10e849f244a065485b43338e2e17d42fb80b3216e50b47c8428595ca04fc38b84bb0e4241046a585cf02fa05742d2425f8e2e2fb400c8fbb097a12244b183e109760ce210ecf912ada3be210cc219043a0a1c12f815d165104fe38b84bb2496318485890331e9e00ac9cd934d21ba23a447a931b0cae21b4151965705b21ac4264907502ba5532086c71717da0a7c74984bb0e161c847748eeb08fa187c0868edd09ca0ccc1428ee2821b1c5c75184bb269a23a447a8db5091202ec6308e6917da0cf408684bd1d9600acae4956d1dd214c416c813f02c2173c217413fa20a01b45f68e7f018604fc42d893904023b8c8fa85870a0643dc2f4435b803e4e2a14fc717002a3f2a113c2df0029033ea0a826d00420a7c10290e9044e0c4c21380ce86b311a43338856819f1d2435992eb019d0d5e0b092c10fd10d461f08ae2869b19f400c4183852e149c0ac8182863f1a1c102831e869712cc5d3433f8c3602ec96880130afe578c18f4043816e0ad402141978a4e065a19cc33d192900a630a810b05ea094c01492af252239540ff4331970601d2192c0b709c244da18fc26d004256f414f82270e8618ac4a7431384da0084ade829f1b8e48b207cc205055203e211ac53f23ca08d2188c2a1075641d2187c72520b50c262598268860b193c9be933a86071db458442fb87364d249c342f79c8a1712116c22d27610666ace819885e71aac94642f19b0245141d3843d27090b961558d81228a4e1c1cd88b3087a4c3a16ec5bd074e0e3424042bd82da0aec3f08deb23c634f462c429da7b60574b1381ca84630a9423e861f2d8a0c8c16982d5220e08c495f81fc85374dc414096c506460e640fd42858bee15ec0e9406f8bfe46bcb198287120e3cb4637814f0fc201ba13dc049014909be4178fcc84d713b4275907284cf1f548fd86190db637445de85c50c560d5a125d2a911d601cc24a814f0c6a35f41254263829604b212fc6431ee9095635582e883b7137c0ed424f82ba4e8a123d6530e42439a118c35f06c2187c3c59446835713f491b816b046206aa122d30f083d08c60b2858d22ca138427e853b0c1a354c13d91ed28b6268a0d5c4e109fa14ec2c3837512aa08c417491a1088e12c40d583710c5d08de30c810883b71f540ed42318c1a4d9a113d2c71ca248b2108c0b31d95083e99e841683f31c8486040f3a3ba526c16a80f2827b1e0c09e41f78e423d720f9c70b1a6906ce3eb8ebc81e703cc0d941f182fe044a0edc6ab2e410766abf817883ab3cfc0048f3c839f3c240048f0a8397138c11341c989aa12aa0e2c57b209506d61528d5a833b491c070419b9a6e164c26b419996660abc355810107620a0c00b820904160bccb35836f06ba110c5c29667099a1f7446b86dc832f030c2be813b0eae4bc463e81bf111101f631e8489032e2d6c03e8aa8832f122431e8bee832300bc2ad81f300bd01fe5bc807f158d060e3da864512ca060c47884c529f5060ea588964828f06946ae827519c905160a985fb028904861028d8100420ee400783392c5e4e1a02cd3df00421c140ba403389c6007c35593dd0562071436d87cf0ca20164704843d08120bcc0908033162d05160c28591221d04e616486571ac104a6157942281eb43a41db80f4822b15f40a294d5293d04361f08c9480a713ac02940cd869e581c1a3838b0e66214a03dc33d02aa036a026c6351b8500a6398873f0a5e54b200ac029009a0052014c0290e420052014c02920c61c5400a40298e46005601480b3021a01ec004801517060332064c0e10796037203dc029002a0434064807a81bb15f406192ef1c0616bc06e80e108be0dec46588910f3d0436392802881931c5c014407b81662e0c82c4029802a))) (q (ReplayFast.packedGroup 6 0xa94b1c937d26050ea639783a887d3092416e43e58e020ce21f1d32306850f7e2278289060d0f76270834f0eda1dcca9243d9830a08ea1ebc17f043909562c9825487a7526c16343cda1d20efe6c083b70241004600883be81ab004406a43cb80220fa21e2c01118fd0c8600883208787004458a43bb80225b4a1dcc01121a10ece0088d58875f004471643ad8022387a03bc01100ed0eae0088d06874b004468243a380223b5a1cfc0111a110e760088ed4873700447114397802237fa1c8c0111fd90e060088d7486ff00446bc437d80223a321bdc0111cf10de60088ed886eb004471c4373802238ca1b7c0111c490dae0088d7a86cb0044698435f802240aa1a6c01121550d2600890ca867f0044869433980223faa19bc01120c50cce00890648663004482f4329802236fa191c0111da10c7e00890c486370044864430f8022430a186c0111da50c2e00890ce85bb00447f442b38022433214fc011218d0a6e00890d4850b0044830426f80223f12135c0111fdd099e0088fe684bf004477a425180223e5a125c0111f31091e0088f70847700447ca423180223e4a117c0111f3508760088f8e843300447bd4211802242b20fcc011215107de008901c83e7004476241ef8022429a0f6c01120a507ae0088e0083bb004485741d5802240a20e9c0112011073e008902e839b00447da413f8022409a095c0111d3904a6008902c823300446ce410d8022367a084c0111d5904160088d0a81e300447a440e380223c0a06dc0111e89034e0088f10818300447a140b3802234ba055c0111e7501d60088e6280df00447a3405380223d2a019c0111e4100a61d082c90369006600880151f89004638580750032015425d802900661c940598011001241b482d9469170609aa019c70b0022002400c8055016607740298501170600cc01487250976004400490110e3e41ca029c70b0022002400c805501660c3a014c0150051006603a870b0032004400486b7097601bc7a880ab039e0464a3481d51706014a055c01501761c2c00c8011001202ac13682b726e207da055c70b003200440048d3f0e423d7405580c080df00643858011001201bc00c801100121c2c03a86b701a6073c06d8f190166075425d8d3f0b762e0c25e8a8500a61554a1280e281b7006400880090976190c3968f570d1207da069c0150176004400c870b001234fc35b85bb01a6008413682b70651034e00a80190e16004400484bb00ea3c64b6e87471e6d01d6392807500aa1c2c00880090c663ad203ac70b003200440048e6b289201be3928f288067004417880110d6e16ec16e4031854a0c3200cc72500ea01c43858031011a00440048019036e034c01a8b83097a505407f806f00660524039886f10e223b4453941701e101be00c80d3170601d438584ef0022002406d9073097601ba06dc01109be0064069803117061c2c35b85bb00120adc1338555097604245f340d3803201d4059870b0062004435b85bb0012416c25d96ed056e42cc26f826703f1006603a870b006200440048019006a2e0c25e80db2dc6034c9768ff481b70044004810481a7004426f870b006213bc35b85bb00120adcb71826701c6034c25d9424803302cc3858031004213bc008800920b612ec00c826d056e02ec06d9371265e42cc86092830c065092084d42100e9041600a8fcc80eb1c94385803100420044004807528921b0c9ef82c31f9a04cc25d80b320b62e0c8399633120a465c7c1953f04de41b203ac70b006200440048eb5056e12ec08280751d2a2e0c25e8ee50e5a20bc31a8edf23f6038a082c70b0022002401882b704da02ec9b88d3480b336048a28059040a0ff40e6823881c7004415b826d0012358c11d864f126e19ca06dc031002209b415b8021265e4a0c00982392dba0c6a018c7250022038c06d870b00620024808860b20e5038e06d870b01662e0c0088009061d036e01880db16b21c2c01880110012041407190350c164362071c4ef0062036c008810500921c2c08484bb01c5042600880090bea142c0958554820b036c38580b300221adc2dd80091706408c8598e150c1a0424201908481c700448d7850d050e241c63787d50495036e00894490e16002475280db1dca07bc00894490e16002406d80491dda3b9468b80310d6e16ec95c86350c0d036e00894490e16002419840338022002430285ff21b100c601880330e1600a2019c0330062036c00880090e1612ec39086430cba400c9f888f3026621d4ab18fd90fae11cc467812904fe3fd2070c4df04cd036e0088009126500c60188032819f055400240318062033c38580150166004400484bb0e42190c32e93f111da04cc48485cf21c243045c1824681a311f414d40cf8022002425d870b070100c600a84ef019e5b743858030819f0044004904309760342018c6e30c360054008800908fa0344b628031015f2e0c2314033815e02340088009019e51240198b56819f00440048348815f00440048015289202bc0f980c1802a187c23e96c50062173c008944901761adc2dd8009054a08c419182d5268610b40bc81b30fae083a057c011002a5124004870b1a2e34d4055c011002a0a9405d86b70b760412018c01500221adc2dd8009257211f46a58a8b0ae500a6008800903d9006e584928e80231c9405587170022) (q (ReplayFast.packedGroup 6 0x1b340f3d427047504b61879647046103e614283310bf6103203fc07f0e32006203fc01f002a04b40f381ed03de0e5c0f5814d046a01dc148844f055248cc07c807f05d60b9c076967f2c5e48b211ac5e3086608720f3c0150d620aa4919928f05920bac17383a103ce442c43c887f112e23ac45d81fd046a01dc07c814b0522113c183807f04ba3284076967f240d08d62f18231096e4d2a0fec0c3026a2d120f3d23305920cc40f3807701f21ed431e84b725e20d8ca6141e78bc610cc10c41938c4e05f492d8655090a11848f8413980da15f40bf92fa825b04b40f781f90af617ec31e8214825b48cc164910b10f223aca89400f810a0054270812d069a0ce401581390b3a0d7c00a8339066e007c0468349030a501443c88972c8e09440b295e900ee0f740a5844f067a2d3c94a800e827313846ee8077029603e419b8ddd00ee0d244009527004d04b604284e10b3a1c54013400f80ee052c00f808d02ca1634a9f83dd04f22e44007833d2aee07540c28b50810b00541ce837d03e600ac934863d092a23a4358887711ea5014885931b02720c3203ec03f00fa5234042886d263213243294085873a04ac19182fd0c8a149c03b92f111de44a49348085061a144c3d786b105b2438c1be837b01761afa07ad2f111de44a429381970d7a08ba03ec07d15be0e7203ec03f291a122403e8adf010b345438a837880fb523431e808d00fa02dc92595af035a0c5c554407d825607cc18684f500564d5c4748877280a023c9b1837d02fa0dec05d81611d6d012e28182d0807f012c244807d007e0d7c5c186430692021400a833706720a2c130937f08f10216042853f17060d241af864307a212f471484ff006a0f1c07a83390176042cae596e723ca04b418f8e49193504b623380bb02165b9c30d951703f903d627c853f0a7214c471484ff237a05240c2858308f20b344358dc304a2000c18f88ff0a46277407a8077067e1f340b3842f0c022f542a785df102a2f4a01fc04b091200d403e8071097a2e0c042803f0a7e04b400a8bb12226002c00680150c7a4f1c0c98331027e0a3418782670602079a0c9c071002a2ec431e808d0326006416e829321722b4425682c7076255dc177419380e200545d8808d03260a6456882c72aee526c1ec8aa8832701c400a8bb103a60754149858315a20f4c123412d809601f417a825305be021429f853907a212f431e84ff006a0f1c09680f50326073488a826683270bd41298b830c7a46f443593c710ee04fc1879405000627740c9412d85be04b438a826a825b0bd41298b830c7a46f4439887111b2229c0968193053205244ee833d0006151c23c830a825b052417a8253170607540e78185025a064e0c9807681eb00fc30c84692ba2292203ec04b09fe122425e8b8301ea005403e839d066e0d241af8339003e190c218831f09c257a420380770b1a0fec0a5876504a101f624480f5010a14fc25e803f170600d411a801f0c7a005427f82f900fa0c3c0ea82dd0306065c03b9223047501f631e8015091213fc188807700fa00640e6825b04cd01f603b803f0c7a005424484ff011a10c40c2814b066204fc146807d04c2113c2a1929504e6308a188c08d055a488c0d6824917de0a342188c7d09590a36198828d027d0be604684e10d6257a41748077035a0c4417c807d062f0f641f44311852215d40e942358c7a0054046830d17620df48898185001a55dc55440f5810a14fc29884ff097a56ec01f83d1170600d41e3849b064203d41ce834906be007c57280b709f2190c11a947d00c20ce42a5855706b20cfc3008f891996094429395af063d03d604284ff006a0f1c24d832101ea064c03b82fd003e0a8cb2b823520ea0edc572817485fb04ac0c1832281eb18f425e849b06422b7c095819300ee0cf407a80bb06a103d656f812b09360c840c98077067a2e0c18680850a7e12f427f8035078e02341be818501ea0bf400b800d046a0d741a38311035a2fea188c6b10b1a0edc1c4813085fb45fcabb831717f6581c6124193810a13fc01a83c72de20c44006823481eb12f401f84ff006a0f1c07a96f10622134207ac6b1170612f427f8035078e01dc1f0833d17f6150c1c482fc8097064ca46804b002a023401a8071097a505401f808509fe0f1c71480f480972e0c2128085002a023401a8071097a505401f84ff078e012c07ac0f5285510ce31e8196886358dc986419389fe00d41e3849b06420084042853f032603d635882eb01ea4752217c7cd27a910b603b81830251089e11383b8884b1c7401344238f621ed418d441fa91a07da174c58d05d110761d1824b0b060aca20dc887280d020604083488833384403b441784964fec108441584de10463838338881b116410c440b866208642c193fb050a59cc0f6440980ee488c10e413b827605441bd43d7a3a60f5c8c943d982fe0f62079c0f3211110161a693fb04a1100e086932303d510069118076845b008435582ab1b02451410293e9087a08b21ffd22307950ff65d3825081bb050406e4191881606421c1c1590705072e89d81ca87d71eec1f540fb851203ea1fcc57d21250fde20985d287eb174402442f384124df2120c4e305e5035e2ca80d6847b08f49a4824087db13ec036869907d90fce42b914b10b10fbe386833687db23ec4b243eb8d56) (ReplayFast.packedGroup 6 0x74a014d1bd10d623d4014805103d900a610691bd10de23b4443887311b203dc0a4800700e200a403b8295067a03f4067808f054a1aac115408fa37a03dc014807709f621ac43b88731162023c0018220845705f40de926b0455033e067934c84570a0c00b863881fb05240038071011a05c41528b75068e573c8d0838b01f900a68de886b220a21dc27d822b232208740bf81fd0052024a115d1bd10d621dc27d810105924d84049910b0a1e07e20fac1f5043103de38080f7005600040128003237a21c4894886f110e21ac43b8873116205240038071011a0cdc1a6803903b22e0c25e82c90692160ca138251063e422403b822706be0a5410f833d1911089e189941484430a54321821e81ef023423c8701066e0d2401c8b8301ed07d6164952103a5077600783b9059e07669b0910b06922e0c1a6416185aa428a0aad395038502560ab8b2c807b18d418293b9044231443408c4c80634b7425b824c800f001c00a4013a7ee474a003c2f504a602ec113808d0216001c009803d2b9612cc25e8039012a00c415b92d1250618d424a88e911ea57240f781eb043a4abc6eb4095896612f40098395000e19c49a6807711d211c447a81612b9207ba01ec22700260e54003810b05ea094c05d82df001e01c412e826d007a025409e815502c209a4b7380dd8796149c1de864304364bc447488ef220a1fb489480dd04a208ec55c971100b620440d94161802602ec25984bd269a375c4748c0704390556007831f02aa12f499181ee82ab5c4408582f504a602ec13496e700b6204402481b3063504f61128076812b0e54038847d08e2119c567807702f256ac872403d84da0bd4129824706be04fc01e847d08e2073c03b804900bf0c245d3403d827e091c08582f504a602ec6eb84b304d20754555818b0bea17e463e81ff039e18d40ec401382160bd412980bb002611c40af81f500be00f4136810d258100f602f80bb0216004c238815f03ea00f4003808d2b9612cc01c959d0061017e05d810b002611c40af81f5007a07fc30a8281000e0bd4129820d08064b04ae584b3269a23a447a95c903de07e433581dc807b0bd412984bd006a572c09e92c0802702ec16f808d00ee004c01c80f7096619f4ae5835f04ba0892009c10b05ea094c05d8013097a00d4ae596e70d3604f413892c1007a0faa009c077002612ccae596c704ba08941a94013800e01c40088077021602ec3388031056e008413692d100264ec423b959e806f18549484031827e0d9c0fb40078176003c046829b096612f401c80070b1a058475b8195006d001e046829b096600e426f96dd00ee055433884bd021602ec00380310026003402f4031adba0a6c25e808d096600e403b81550ce2137c003861b021602ec27d8031056e00849688d630472009431a864b03621254948831d11d205f416480948063137c03b81550ce207dc123802b25ba23dc954889711d657849da8493050e0754355822a800f01b413681f7048e00ac96e80c311ee001c100803085375b7403b861b021602ec16f95cb2d8e5b9c34d8a8104ba0a6c112835f09be00c214dc2f504a60d5a113c00f055a094c00a829b0c365b7403b8155044e12ccae596c704ba04a4112c643052a0892113c00f06e6042c11380bb0ce204a415b867d04da4b4410892af25064a4418e863502fa0b2471384948537003c11382c50bea187c30a829f05360acc0ab866b0af612cc10d82c6858b003c162829f1ade326c2598643058f5b1c09442c5801e0a7c0ab8287001e1aac16282c700ee0a547298128858f132435582f30176353c23894e52e2209c412580eb08c6375a162c527001e1b6c36c87ad0c6a12643a688e90af615f447a82b3049609a45c1819509660844948956d15764a7a156c2f5002908d616283d482ef1aac1578b7d033605ca0adc411072104de30f82811a26441a07ac71906710216a20895e8103148c6e1407f81aa05da007c009001d01f65d38dd708e201da025c0dd2ca900fe061813502fe1c6a007c00f00e200fc02584e500fe005403e831f069a0ce4293802b080a448c040407d80fe005403e834326b6099a03ed3ff00f901fe046803901ee16d403ec15b03dd012e007803f00fa005403f834d067203dc01591bd080a11e4435858d00960d2203fc01500fe0064351834280ff4ffc38c81ec80fb003c0468039007e03dc16f807d0b6a0d0a03ec08d007203dc03e807f0e2a34540ee407f811a00e42da80f680fb46f443888a7029216d40fc863d08f2160c6e18003043a148c03e81dd2a6601dc4ee841e80fb04dc20c400f807e01f400a8085001e01fc18f8337069a0ce427a802b0d9a094407a835f2446064e12d807681eb0d34b20887911d603dc9a5407f802a00fc03f80f5039a099c32281830a4e4bc403b88e911de44143f69129244612b406e96a481eb01fc07a81ef03ee19140c18197081103d603f801509ea00ac07a807702961ac411a852703061ed40e986cd28720a44227824703aa05dc2c985d90a061ff40c9853110f623e425142358e320cc20bbc0770caa121421191f081eb00ac27a86b1055a488c11a82790a4e053436682470c8a259407a88e90ffa184c0bb428d8c8a065a13cc02b09ea08c4061813502fe4a9429a88790402225ca148282846b00ac27a83d90c4e21e49098897025a)))) (q (q (ReplayFast.packedGroup 6 0xee4092834c8113003c1f783b8807b01f40288089012202b42cd832f00a202240489449007a1c340e9403d81120244028944909c61aac6a9800f017a07b4015803c817b02b40c940afa3a621e436d88d32d6502b602884fb05621aac91180ad001e17440578025005602c42be817f2262226c43e809323260b2433f820b04125164a2481ec816307d410e40afa44613ec366824703ea4e6c10e40ad80fa12b45c1875106850246028807d011f003c2cd808d00b10226028800f00fa166c046808900b30ac4575801f28920162044c00f1706084401584f500a2007c35582b101120f0484d824a8113003c0289449066601dc12d812880a3022447b80508113000c29388eb18e2124a028c00f00060e8c5c1805103e501f60228003001e0e8c03e837b022e04940f9407d8006011402fcb83009749a40254045802a017c0078615008a02e4156825300fa02240e582508113013c02f800f0c2a0114044847d0e0608ba044c6150172003c022805f055a094c03e80770306091c89b84c9099a0c5426782b50766450c16a8265064d01f60078615008a0ecc05c816908e20ae404481fb03fe133c0cf82f3220d017e15682530c2a149c02b805f00ed015e0a080c3017205a423881fb03fe05f407f8894809f0ab41298615001e0ccc05c8309008a01f41254045817206540ae804f16e201142208aae80974d2c47791290fda23a48828527174e012a027c0b908fa093a022c15d297e19ea01ec3332736074a018c15f2d5654841d882a725d6310406b84db24c604bc1a2840e805315ec96a40138c020782003c15726b1000e00380290062004c1458003009e09f41a140038052004c14580450062001c038808d05ea02f40078057082a257c25e887310d621bc4588877110e2d4c01e8003000206641dd807707c2087c19e8c8915b9015e014803100260a2c027c14900f221ac43b81e516a5004e02280310052001c0e691bd029221ac009887703ee443c5c181d4808b001c014804510f24aa44af8da3008b0814014800700622d4c8e98025007a01141cb834303d60084383801d077e0772022c03d006200a417a8007009e2e0c022404f86d635dc1e68414808b0b3c887839b06de0f3438381d8807b00c4014919323a6001c18b8b8307ae0d0a018c02905ea003c003808d072246f44358877220a00c4149828f0516077403b81290332360407e824a8063003c0038391237a21c4453886f11da21ac43b814906e60e1c01482f500e200c41088b83083a0acc0c2953708f2000ca218129079a009a018c00f12524d5c9fe82c9025245140ee4029801e00a40038391066646f4438912900620a7c43788ed10d623d40a4837304a6023401e817d02fe061412582b317061834108846320324d5c98d956d128e137c02b81290cae14c429180451bea17b48a991d8807b00f403b800f0052001c1c88333237a21ac43b8873116201c40468627042200d425e8b83056611e40018221044e04a201ec00f0052001c1c88333237a21c48948031053e01c4046803d01e6107201ec00f0052001c1c88333237a21c48948031053e02345c1860d082e49fc231803880634d94a1380af056500a6129800700e20234014836b04de00f4018802b0686013c0e68643011e4f1c133408f800e00f4018808d06d600ac1a182a117060b7425e84fb001e03cc25683170e022a9c9da858106721a5c44b82370b7a249413583050fe21784b724031800e0234038836b007a00c41a1804f039a190c38093c70672233c133404f854212f401a802104da56f45868205282a08e4886810728560d141f582d322c202b2018c03d000e023496e9019096e00c447b826711d616fc24a403d800e00f45c1834300560f8c96e84b71c36073201ec077000e0b7401e8143095900f600383e5000e0eec039886b11ea21cc458800f007a01441a1403d854a1aac16e807707760dac03884bd079a073414a833d009e137c0ed826b04061fc462a803d27520d3a027c077039a0cf4133817b0a4e2dd45f98b7c805313ec07b91bd10e244a4014809100ee2e0c067804f011e4f1ca138635050a56f432181d4811f46f4435887710e622c4129830f075a50141e68003044204fa027c077237a21bc443886b10ee0524129800f000e01c404680b1017a0ca40478285097a0f3419e940507c2000c000804f15b902c635584df00ee46f443988d91162052400781db054a02c41b7830b097a0f3422981d5052a0cf401e901507e102c68de886b10ee21cc45880b1280a0dd400183cd0442073a067d1bd10d6441443b8007062e033c049840b025a0b240ef85830162076c117409180522e0c01491bd10d6441443b80f709f6094c0038091062e024c16480cf081604b415d80e103be160c384822e83bf08ec0ef81fc819f46f4438912903e2509c0fa4091a37a21ac43b80f7012204042d482c926c20c3a048c6ed005246f4435887701ee13ec04880cf26c2024c0be817f03ea56745c2859303a907d65c1823a819f46f44359105059206d406780fd874207f2067d1450202091a048cb83050a160c0fa9360805346f4435887701ee094c01480cf012207b49fd81f52215033e01480f704a6003c046808f012346f443588f510ee13ec048805103ed02468a2820505920b54048910b2bde00940f5821d0042048400e408f845a) (q (ReplayFast.packedGroup 6 0x3c1dc80b707dd006e00d802300020c7c001839d064a0222011c03d00060004191808d001e0eac08283a309f6008c01f8029037500fe15587490c9254aa014c2f105561aac3ed87c923921d3c8bb916525c61422011c2050556137c08283ab0fc2567402d802306f645dc014803f23b217d430c837d061a07841bc403f8c361aba01ec11d001e023489d80b500b100c6187802b970607ba014d177079245dcacd82f680471d2439a864913c1006e00d800302560d7ca248023039a0464086800f000604ac0468001027e06ac0fb802b025201b40e98b5310f221ec44b802902ca091c06181fd07420ac435582830402217a014c1d30b0e01a438881ce8047000c0958001249604fa00dc001000604ac1af813f2496000409f81d5001e04a4001812b039a061400d81d3221e21e443e8897114e0734b23824702ca163411f806900ee098c0e7401b800651240954001807a000c0008051061a00c40c581110756006c27d800f0b364bbc44d889710fa2494014837900460a947eb804106fa02ec01f40418bf61bac6d2403f88fa187c9b880d102f255fc0d987d72c16083a011c00300460422018c00300020144186803f06fa0b6c001800100820e740188051061a00fc1be818506f604141d5801b09f6443c08480930c4e0b240f984bd0d560a9417981b527020edc5d1853f15c1010600d869900060004028830d007e0df40c2837b0af613ec036804127ea422c44089170a62443c121810900ee50140498627004a0b240f984bd0392438a027c30d07ea0de201fc00100060dec000800300a2006c018803d007e01163868108807f1aac001861f020a0eac00782a508fa0bcc01f82d507e61e2c1bb818f1a9500fe152847d25b500f6001800105ae006a018c00100060de4384801a800300c40008207007900c6018803d000202442938349007e011412880570bea2aaa022d223007f00c404883490a4e0ebc01f8001007a02e417a82530036003c2cd8077067a0564151804504a20574a398083099a133c005812f05e64cf409b833f0caa1fc43d98bde808b062c2148712807f000401e8031007e01dc02296270d0e5b241fe4045800200f4018803f01720a741af403f81720b2cad3835e8063006c0368699007e011401881d527ea23a431e92f080630114018807707fe006c29383ec808b011401e4031807a011401f801b09f601b4018403f800200f405c95a70d0e44dc26782b50d6e017201ec03f007a013c2e8801b09f6024434c8139024a02c2027c03d062e0f2c02784ad25de2274000801b2892010419c404f807a0c5c1e580010036013c11d92ef113a51240208348809f00f418b83cb0002166cb2b8175289217ec03296a9042a09443228246807b488c03b803f02a6000401e944901220d242bd85fb0a26086c25980ad06bd00c60c1803103a900fe0009449067200f6380801a806315ec34c80308047464c00a8248800300f402781d3002a09bc01f86b701220a14271802300ee006c27d806d056201f4a02800105c101f62bd815906d221e2027c015011e00fe0118077002a00fc19b801b0d3209bc02780bd0509013e12181c5122d00fe00d800f0e0e056c0a28091069100c6a1e82e2804700c400d8023059e00fc9118015095a02447eb82dc807f488c0188091036e006c0118317232621e49098897006202440db8317079644c40f3403d8e1a006a018c01b0e0e008e9118019003608642be80c32e2622740118041066d008e00c859b007a03e200dc00f00060e8c01f824b2446003c01883b900060e8c03b801b072200fc6d3824a8037003c01883b900360acc011812900060e8c0c285fb02a6013c199844f0512569445288a311a621dc9b082c90562115c6ad404f801e00c41dc800328920e8a018c00f004600fc12580030746488c216401b801e00fc00d824a8047003c01f824b004613e40184023801e00fc12580230063006c15940238046003c01f824b00060e8c03e80310d0e05341c84031801e00fc1258373070e0234199804f072200c41e1407d804601fc03e800f007e092c00183a312ae058c03b82590966010a03fc023001e000c1d180b700fb1adc007803f04960dcc1c380030746166c0468333009e0e440ae80310552081490c8077099e1ed4148928f27d22e1c1819206809f003c01f824b00060e8c0f484008047003c00183a3004600fc125806d01220ee415984e327be0b0c1e0857b0266057403b8391030a17ec5db8333249e0da4452403f801e00fc159804f05923f5a027c00f0186050401f82b31272226c27c80030746013c2be806d2d0a131a027c00f02520504061803f056624e444c88ed268900fe007857d00060e8c0278391170600fc108401b81ae003c03e839100a2488c03b815301221ed41b983870d6e166c04680230552081407092e301e60ccc227829100fe184c00d8373070e4fa42679263010e1e1c348401ba39e481c3b881b124c6006c8f840f381c24b8c007807d07220144911807702a602443da8373070e1adc2cd826d239e481c31a833b0ee206c493190a10a4e088c5848cb3179206f408f8c0481c3081402882a90046488c04886b70b364d0411e40d7801e0144911842d0121033e9118a21239e481c08f87711b8e06c45848a7915f606f455640bd8e020242056c4cb008502465c1803d001e) (ReplayFast.packedGroup 6 0x21c4894942700af4d6c0584053800a01464678c608083004c01c800500aa0054088802318c20104467800e80830104021c03b055e2c1a020c08510d621bc4389105110e44a410b4035800a318401c8055002a00ec293817680531c34009c039000a01540848019005201dc0a78c61002a004c210800f02f62e0c293803503a600841559135078a2f1201ac00500aa149c01c801518c210840bd8109003201dc0a78683006a2df4435886f10e2051c88288872252085c10c4013800a015401c810900320a14020800500aa0a14630801304321634abc827a8027001402a833309ee00a4630801900720054088801302e219dc05240298072001402a810918c2006415788b300520a14021838f0b7a086431a9647113223b424a933b096612dc64781ec8087001402a801900834f640074029800a015401c810918c21aac15784210336003c0148218807f149c0ce8c9a80730c64002403789ee004c0134033aaca0012018c191008d00ae0d78009004b1c8c38a83368047008c1ca837c80470e5409a837a803f042422a8378800b00040028033003e1c64037401f8002001401980090e1a03c2002c001000a01bc012801f00ea008c06081510062034c321802b20a202aa011c0010062034c00f8075004600dc03b86710d26089201bc001004a007c03a800500de00c4069802309be00240788365016608dc3f080530b52097c01b91d901b61fc427b86011b4900de3218080806b053caaf4031ab7a0004011801f00ea18d49f8800101660d94002806f00622a1402984b3096e02ac01a8935009100c6000801f00ea03045a095bc800b000400280d3291a1c0407840238002007c03a8149004900160028001003e01d4439946c800b000400f8075016622c401c84c9004601dc002836106da0dc4075803e8047000400f8075255a19143498022800b00040028039003e01d401282992e0621bc476886b220a1adc27284cf00620d94059804104e21234a4d825f2c8e00dc06d4005800200e400f8075004a052414c970310de221c26792ad06ca02cc07f810f020e001403b804185420bcc0b08376807f16d405540398002007c03a86450532326c000801f00ea00940a480010182000400f8075053201e4435910520ce148c2f886450d6e00e406d803f04be1634380901901e23274055403fac8e009201cc0010072167407840398002161c34c86c90f5a1c0c2e2860f00a500c6000801f00ea1adc2598038803f000401880d3289201bc00f807703062b7c060401f800200c4069944900de007c01282b92aae132c060828d04bd00c600080b7003e09b419291f9056a03040998031096619d46f980670c6a08e407f833b044500c600091f902660c9406080b7056a009401881630a4e097c9a5819711de18d486f403180020c94060944900de01dc3da91f9016e09b401281b7019e05d2012c00101c600c4069802500ea492c1ad8687018201dc021834b04bd0096000803101a609b407180bb0216572c33e92d1096602ac012803900120adc07885a7250500c600080e301760834020805300a201bc0048031007e11c415d87e102da0af46b991591bd62b4c073403f800201440378077000251241148074806f00049ab8b83015500c6000944900ea02cc060803100ee06e473a80db10de09a447684b3269900c6000944900ea11c400080bb006200fc01b80da80a3000438a805280830004071805100de0004020924b00ad010600080c1008201bc02c818300ed0166000804100de0d6c02bc2df00e9014600080e303b60106000944900ea352c01fc00102fa030405d80310c86036c63e819504bd00c600080c10a4e055c2bd803101c60b7c037803f0bf2014c6a5847d0b9e05f402080d30c86069c63e807702be097a020c2b72b3d00fe00085272956086c25996c701a500c600080c10af6149c0ab85fb284e423c10a891b050e18d444383b50c86034a015c4bd170600d400086ab00121adc06d80c102ae4f640718015021602ecae596e3054a5b9c12e80d3050604f41d880dc801f003c14f4029818615f40a085272742045404a886b10de21c488288872252032496f401b829a04d4118400f8e1a0cc400080550181000e35582af0fae374426b400180021c6400d40018052003c00183a3001e0ccc56f800f00020a7c014c7010035008e14b8fce8037000c00d839d0006003c1d180450002000c191800f0746076c6f8401b8036008ca24800100524cfc133800f053e0cc4015910f23a600c2015c02900020cc400f800f053e0b3c99f826710f221fc44b88bb05621aac01f8077078204b413c802a807f09841ef402980524a8a01ec485172100a6106816f007a139c35582b1005201dc0b2816b02665124271800f011a0cf4020824b07660864144844f007e02bc18b81ab043901060b78077067a083401e86ab056200a40b2816b2892138c046817f007e01445f4804117ee03541ed87d517f9014619484e7001e023419581ad0cfe06ac100853503d901062428a910faa1b745fe8931079e52245fa403f8512113c5f48a91189500f69dc9039048100a60b7807702ca05ac099944909c6003c04683911aee0dac13784ad067a0b3c14480c325b20b742c381ab0686474c43c888505621aac38980af0a4655e406a402380460a8c0444023803e000418f84e1010e))) (q (q (ReplayFast.packedGroup 6 0xdc2278033006a148c002802f00aa0ef40db803d07460bc46c091450556140421e809b034207cc21a865918c900f60a78d96806f001402a801b006604240a783290042104c01783bd036e08141788d810d564514155801d0a0210f404d81ed086a048425b81712392462c19a4031800a01540e980350a4600c4095814f051e31846cb86ab0842053c039886b220a075426f9647048e0d4c28082e88063001402a8d95293209dc3198247025200dc0ea4029840a0084002802f006a00a402d4013800a002c0098021005e00d463082050556016a014c2ab18c1004e01a8523000a01540e9813f002602a4095828f038e07545c1800500aa074c095828f027e0d4c6b74013800a01540e9844f027e05341de81b7002605ec0958a870352001402a8b0524560a1c5648067003f12cc6b74013802604fa005c00518c218cc0a58005036e007c63083bd005205c400586ab067a00a41de81b702e2001463084df05d2026404d8005036e318426f83bd005205c41748501006a16e402a803d0a4605541d0803107ce235446c8887115e21cc03981090c8603a2018c005006a148c02a844f021207b425b8d96805300140db8c61077a083401a8bf3005e0154210833d0052134c2db858d0b662e5c0188b91068207040938b4e806306dc0768ea9065a029c5a78b11037e2cda00fc0050062007c00740438e1a0e8a018c013008600c2009c005036e31842718012808700d4291800500aa00f40a5864318d900c6191800500aa096c084400b82960014630833d041a0ef401a852d069e015401e858d005200c4005403d877a1a0c1448108801700d41de858d00521704017809f158609d4098804700160642018c0350b8216341d3809d023e356c0e1800d006100a603480d50079004e00283190026149c0278029212231841b7839b278e4d9432184b703aa0f340fc40298026010c02a804f061a509c49088a90b3605342bd85fb0eae18d40848c610dc200a403b844f2b4a01dca13891f11b205342bd85fb0eae18d41cf83a50222061c9af8287055604ac19e82e10c8e18ec22d83e7018a1e4c1d44029806a1aac15783b100521b7428b8212809f004c0278c608087004c016804318c2015c31983a280af010c6308527029a01cc438912919ce0acc027c50504a900b6004801b98c20012009c013000a149c016859b0036318400482bf00ca0e8a016c04f003e092a009c013009e1b842cd801b005a15ec2fd8513043612cc25b8247043a00bc0108501011500b6009802d00ae0dea016c013009e379c027859b057e00b2009c59b0036001463082bf00da004c02f830c80271b84009852300c901b62fd81812d5101962be807300bb24fca6b886f037e106a02dc1d10039014635b8424800300040c6404f8002097a021c00101e1010600080e28073000406d4035800a004c00fc00918c1004e01c801f006a001402a801502f60014009842118c1004e00f8013006a00e40028055002a05c42c68c612af201245d54035800a0144007800500aa010400f8133007200546308035008601cc4389129284e001402a801502e61aac09182af03360752021c043039900d602080130516001402a80150072007c0b9804f18c2003c01a82af00b2190c5684059800a318402a80150d560abc26b819b0af239143d687d703ae560a01ac013003e04cc01c80412c5621c4894828b000a015400a8173009e318400786ab055e00d429382dd159658ec26b87ad1c89013e0208b41001d010e35581228083007c01c8029800a318435582af046622cc0828055002a0df41d5802f00a6003c0b9942b0762066c141830d001a082c28985fb0af612cc10a80610c6a135c12b8d6a803f00e40028055002a00bc01483ab06fa04146308041055e22cc021804f003e04ac0108205161a0fdc1c68d81228a007421c95dd084e0dec1d080cb16aa2cf4acd81bf0b7a0fe4007404f800a00e46308055002a0df40a68023071e0c8a021c041000a00e40148c610a4e233c191401f841a0104002802918c21aac1578233116601540098b7d003e010c5d793cf04c22da2021c00500aa0bfc1398b68803f2df4002803918c2041402a801506fa0d840218baf003e0bfc3eb824516d1010e1b0967f07264edc5ca4041807200a40028055002a0df400980770296113c020800f0a4e2ebc021812b067a13645ca4043800a015400a803900520df403b814b0026113c020800f0a4e2ebc076848518c204141d580211b024514172843d254244ccb17878b1a7501060028039005231842108677009d00a6014820d0026010403b828f077601e443788ed110e21cc4588043001e0cf41c1852726962e54b038695178d010e0028c610d5610840098041000a318403b828f00aa00541dd807910e62364435802909be0834437888711760cf40218ccd0b9a0ba42bc8059089e19dc2428b9127721b5202cc33d220a0014630811b00d6015400a802f06fe0e4416e84f70a2212b442e936b01861c4c34f817d031201ec26e80a7111e0b2407d8102808701dc0028055002a1eb43ea80d507e100a60028c610026010403b828f077600a409482ab00862df4293800e8087451415582f1013629fa020c013000a015400a8c6100a6003c0ab804300a6003c0ab80410026001463080590202349c04b8de480b3001402a8015010a) (ReplayFast.packedGroup 5 0xd600c80090026010c02880550c6a00d400c8077051e148c1dd8c6c80ab0fd400484df0daa312435486a70a5614b402a874f01be0dd202ac055070d01463ea80190012009c5d5403380660b72015c02b0732014201fc157007d00c681c803080ab1c3400c4025804a0062020c04101dd01460178060805700bc031400d801a0062013c813005500660058018800b0014013402580760df2006c00d00a1001600680248007000c0024053a256001200cc00d0031009e006802680570034015404f801a0352026c0d90009012e79a800480935664002404781460012022c0a7000901061768004805f00bc002403d8142001201cc0a9000900de32181cc8067108400240318d5a0332016d36d0009000607280008053002c00a826a802f007400a8017007217ec0204017803a00a400b8055004d00a6006801d002a00a466c82848053007400a802900160b72014c015001217ec011c70d0721005e00b801d8a0a001200bc59b1026075c00ac00d0029004e15883d50009003e03b82350009003602a80048017002c03b8005001a08d4630400d801601dc011800d000a164c0d28b8518c10036011802d006a148c002800b00ee00a41d88013001e054401886ab166604041578283002e00340d18073128e370c43884b30c6a44a402c801d094d00c6014802d001601dc0118013001e00d4291944110e244a467382b30e020d22009c013000900a601683a3000a01540224023805a002c03b802300a6003a011c02d000a015401180450745008e09d8023006a148c0148033079600dc01885aa806f06dc490887504fd00c601a85230bf608ec0ea962b10de221c01840338276008c01a85231b86251c5c184b70c8607da014c0350a46001402a82190afa01748de4023800a31840148023006a148c002800b00ee00cc1ca80371b82579c4a34037801601dc0198395006a14b429580050826148c02689e0806700d429582c1000a104c2c6816724fe01a430680490b3e54e41ba94368047002c03b8023000a04141fb4023800a06dc630837b020a104c01680350a46002c03b8033001e14ac29689e109be008c9e286350186159c24c830d287e23a2019c37b005a0e8c01a8523000a04ec2be8033097a2e0c59f830d0a6213dc99a81810bf6515a019c04b06f500c608981bf280d00761d68ce706dd004e2d48c608017002c002801318c200c401983bd006e0074002835505e10076018814f003a00d4291943118d900de01e801d801200dc227803300420014209802f00aa0ef40db8287051e08141788d81228a04141d1801d0a0210f489a809b029607cc21a81210cb205c45d9403d8012)) (q (ReplayFast.packedGroup 4 0xcc0018001000a00b4005826702ae01c4012807910de221c02980bf000d000e0138033000a00b4005826702ae01c40128079005e21ac882804d00920064014817b02e6012c1c8870700060ce2000c027000a00b4005801900520004256804b00450006006803300e20014016800b004a00bc133815700f221ac882804d10e622ec00c801d008a0b2418383850ba215f462b936b018e10ac0008ca3114100160028009002a002c021400d801600540068033004e0dfc1c08267077a006c29386b7001e00240098025072201ac0ab8d6f19364b94435886f10e2221c894801105ba4fd4288963b0d3e1d6415787b912b200dc46e8021040a031401f40118966502425b8342801b0064008804f06721c1c1c88041001900460088033002e099c01c80250026008400f40118066005c1338039004a004c0bd80110a4e326c0158b7d055600da015c03304ce004c64d863505f600cc1338013003f00dc64d40178066007c00480130076099c015801d002e0b742bd908e805700cc133803b25ca21bc443886b220a21cc458807102f635dc1b5804f002200bc03b803d008e013401582dd004215ec0e6908f19360e0c2fa863504ba00c40f1401f803e004e009837c803f00cc133803b003d00ce00d88cf0016005401980350012186c021c0230031) (ReplayFast.packedGroup 1 0x16001401680010032004c07a40018066001401680710016099c012815700f221bc4438001000612b406180068007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44414 : (runProg 6 (evenMask 217) (s44414,get4 s44414 0) p44414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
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
  have Z4177 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6685 := (m.poolC false [46, 63] [24] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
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
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h38 h52 h56 h68 h74 h85 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u4 := (R u68 Z141 68)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u98 := (R u34 Z1712 34)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s44414 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3247,Z7487,(R u1 Z9 1)⟩,⟨Z830,Z4384,Z830,Z830⟩,⟨Z1534,Z5271,Z1534,Z1534⟩,⟨Z2445,(R Z6572 u104 104),Z2445,Z2445⟩⟩,⟨⟨Z293,Z3390,Z7700,Z293⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4754 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1654,Z5506,Z1654,Z1654⟩,⟨(R u52 Z2657 52),Z6930,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R u10 Z577 10),Z3666,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u56 Z1214 56),(R Z4862 u8 8),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u101 Z1997 101),Z6066,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u56 (R u52 Z2860 52) 56),Z7073,(R u56 (R u52 Z2860 52) 56),(R u56 (R u52 Z2860 52) 56)⟩⟩,⟨⟨Z728,(R Z4028 u8 8),Z728,Z728⟩,⟨(R u27 Z1400 27),Z5095,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2291 37),Z6329,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7340,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3271,Z7536,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z909 u2 2),Z4488,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨(R u27 Z1554 27),Z5361,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2485 u104 104),(R Z6609 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R Z348 u69 69),Z3463,Z7730,(R Z348 u69 69)⟩,⟨(R u85 Z1123 85),(R Z4773 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R Z1788 u33 33),Z5636,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u37 Z2714 37),Z6954,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z650,Z3749,Z650,Z650⟩,⟨(R Z1250 u120 120),(R Z4887 u8 8),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2112,Z6112,Z2112,Z2112⟩,⟨(R u56 (R u52 Z2876 52) 56),(R Z7110 u104 104),(R u56 (R u52 Z2876 52) 56),(R u56 (R u52 Z2876 52) 56)⟩⟩,⟨⟨Z761,Z4116,Z761,Z761⟩,⟨Z1447,Z5127,Z1447,Z1447⟩,⟨Z2341,Z6377,Z2341,Z2341⟩,⟨(R u121 Z3138 121),Z7386,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3296,Z7565,(R u68 Z172 68)⟩,⟨Z934,Z4572,Z934,Z934⟩,⟨(R u91 Z1592 91),Z5415,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 (R u34 Z2555 34) 52),Z6664,(R u52 (R u34 Z2555 34) 52),(R u52 (R u34 Z2555 34) 52)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3572,Z7796,(R u10 (R u1 Z408 1) 10)⟩,⟨Z1139,(R Z4798 u8 8),Z1139,Z1139⟩,⟨(R u37 Z1880 37),Z5759,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u56 Z2764 56),Z6990,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u10 Z678 10),Z3858,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1329,Z4960,Z1329,Z1329⟩,⟨Z2209,Z6168,Z2209,Z2209⟩,⟨(R u121 Z2938 121),Z7144,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z787,Z4184,Z787,Z787⟩,⟨Z1502,Z5155,Z1502,Z1502⟩,⟨Z2374,Z6469,Z2374,Z2374⟩,⟨Z3184,Z7423,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u68 Z189 68),Z3322,(R Z7662 u104 104),(R u68 Z189 68)⟩,⟨(R u52 Z1002 52),Z4676,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1634,Z5457,Z1634,Z1634⟩,⟨Z2636,Z6892,Z2636,Z2636⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z3615,Z7842,(R u10 (R Z484 u2 2) 10)⟩,⟨Z1183,(R Z4831 u8 8),Z1183,Z1183⟩,⟨(R u101 Z1940 101),Z5882,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2806,Z7026,Z2806,Z2806⟩⟩,⟨⟨Z701,Z3882,Z701,Z701⟩,⟨(R u91 Z1381 91),Z5074,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2264 108),Z6282,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2973 121),Z7295,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z813,Z4272,Z813,Z813⟩,⟨Z1518,Z5193,Z1518,Z1518⟩,⟨Z2408,Z6500,Z2408,Z2408⟩,⟨Z3204,Z7458,Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3258,(R Z7504 u104 104),(R u65 Z19 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4424,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1539,Z5305,Z1539,Z1539⟩,⟨Z2455,Z6581,Z2455,Z2455⟩⟩,⟨⟨(R Z297 u69 69),Z3417,(R Z7706 u104 104),(R Z297 u69 69)⟩,⟨Z1106,(R Z4758 u8 8),Z1106,Z1106⟩,⟨Z1658,Z5587,Z1658,Z1658⟩,⟨(R u52 Z2661 52),Z6935,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R u68 Z608 68),Z3691,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1228,(R Z4867 u8 8),Z1228,Z1228⟩,⟨(R Z2009 u104 104),(R Z6071 u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u56 (R u52 Z2864 52) 56),Z7079,(R u56 (R u52 Z2864 52) 56),(R u56 (R u52 Z2864 52) 56)⟩⟩,⟨⟨Z737,(R Z4048 u8 8),Z737,Z737⟩,⟨(R u27 Z1404 27),Z5105,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2307 101),Z6341,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u108 Z3094 108),Z7347,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u56 Z3275 56),(R Z7541 u104 104),(R u1 Z100 1)⟩,⟨Z918,Z4512,Z918,Z918⟩,⟨(R u27 Z1564 27),Z5379,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2516 121),(R Z6618 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u68 Z380 68),Z3475,(R Z7771 u104 104),(R u68 Z380 68)⟩,⟨(R u85 Z1127 85),(R Z4778 u8 8),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1812,Z5677,Z1812,Z1812⟩,⟨(R u101 Z2734 101),Z6971,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z665 u69 69),Z3756,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1254,(R Z4893 u8 8),Z1254,Z1254⟩,⟨(R u34 (R u10 Z2137 10) 34),Z6122,(R u34 (R u10 Z2137 10) 34),(R u34 (R u10 Z2137 10) 34)⟩,⟨(R u57 Z2915 57),Z7116,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z770,Z4136,Z770,Z770⟩,⟨(R Z1473 u21 21),Z5135,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R Z2350 u38 38),Z6392,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3150 121),Z7395,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3303,Z7637,(R u68 Z176 68)⟩,⟨(R u27 Z954 27),Z4596,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1606,Z5431,Z1606,Z1606⟩,⟨Z2574,Z6681,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z443 65),Z3591,(R Z7807 u104 104),(R u65 Z443 65)⟩,⟨Z1148,(R Z4803 u8 8),Z1148,Z1148⟩,⟨(R u101 Z1889 101),Z5786,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2778 u38 38),Z7004,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u10 Z682 10),Z3862,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1355,Z4989,Z1355,Z1355⟩,⟨(R u108 Z2252 108),Z6238,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2942 121),(R Z7150 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z796,Z4212,Z796,Z796⟩,⟨Z1506,Z5163,Z1506,Z1506⟩,⟨Z2378,Z6474,Z2378,Z2378⟩,⟨Z3192,Z7429,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u68 Z193 68),Z3341,Z7673,(R u68 Z193 68)⟩,⟨(R u68 Z1021 68),Z4704,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1641,Z5462,Z1641,Z1641⟩,⟨(R Z2644 u116 116),Z6898,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u27 Z531 27),Z3632,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1188 85),(R Z4838 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1959 37),(R Z5922 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2813 56),Z7034,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z711,(R Z3980 u8 8),Z711,Z711⟩,⟨(R u91 Z1385 91),Z5079,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2268 108),Z6296,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2977 121),Z7304,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z818,Z4296,Z818,Z818⟩,⟨Z1522,Z5209,Z1522,Z1522⟩,⟨Z2429,(R Z6504 u104 104),Z2429,Z2429⟩,⟨Z3208,(R Z7463 u104 104),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3263,Z7510,(R u65 Z25 65)⟩,⟨Z894,Z4444,Z894,Z894⟩,⟨Z1545,Z5325,Z1545,Z1545⟩,⟨Z2465,Z6593,Z2465,Z2465⟩⟩,⟨⟨(R Z323 u8 8),Z3434,(R Z7711 u104 104),(R Z323 u8 8)⟩,⟨Z1110,(R Z4763 u8 8),Z1110,Z1110⟩,⟨(R u34 Z1726 34),Z5606,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R u56 (R u52 Z2665 52) 56),Z6941,(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩⟩,⟨⟨Z618,Z3716,Z618,Z618⟩,⟨Z1233,(R Z4874 u8 8),Z1233,Z1233⟩,⟨(R u57 Z2074 57),Z6092,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u56 Z2868 56),(R Z7087 u104 104),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z752,Z4064,Z752,Z752⟩,⟨(R u91 Z1424 91),Z5116,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2316 101),Z6356,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3106 57),Z7367,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u56 Z3279 56),Z7552,(R u68 (R u65 Z116 65) 68)⟩,⟨Z925,Z4532,Z925,Z925⟩,⟨(R u27 Z1571 27),Z5385,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2529 121),(R Z6622 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u68 Z385 68),Z3495,Z7784,(R u68 Z385 68)⟩,⟨(R u85 Z1131 85),(R Z4786 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1817,Z5718,Z1817,Z1817⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6977,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R Z670 u69 69),Z3816,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4902 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2170,(R Z6140 u104 104),Z2170,Z2170⟩,⟨(R u121 Z2930 121),Z7122,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z774,Z4152,Z774,Z774⟩,⟨(R u85 Z1481 85),Z5141,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2355 u38 38),Z6452,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3173,Z7400,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),(R Z3312 u120 120),Z7642,(R u68 Z181 68)⟩,⟨(R u91 Z973 91),Z4620,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1621,Z5438,Z1621,Z1621⟩,⟨(R (R Z2591 u98 98) u116 116),Z6701,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩⟩,⟨⟨(R u10 Z462 10),Z3598,(R Z7815 u104 104),(R u10 Z462 10)⟩,⟨(R Z1170 u21 21),(R Z4807 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1894 101),Z5809,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2797,(R Z7010 u104 104),Z2797,Z2797⟩⟩,⟨⟨Z686,Z3868,Z686,Z686⟩,⟨(R u27 Z1363 27),Z5062,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2256 108),Z6257,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z2946,Z7161,Z2946,Z2946⟩⟩,⟨⟨(R Z803 u8 8),Z4228,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1510,Z5177,Z1510,Z1510⟩,⟨Z2382,Z6485,Z2382,Z2382⟩,⟨Z3196,Z7435,Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z247,Z3376,Z7679,Z247⟩,⟨(R u68 Z1032 68),Z4732,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨Z1646,Z5470,Z1646,Z1646⟩,⟨(R u52 Z2649 52),Z6918,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u91 Z548 91),Z3639,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1194,(R Z4844 u8 8),Z1194,Z1194⟩,⟨(R u37 Z1969 37),Z6038,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2850,Z7056,Z2850,Z2850⟩⟩,⟨⟨(R Z718 u74 74),(R Z3996 u8 8),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1390 91),Z5086,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2272 108),Z6308,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2981 121),(R Z7312 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z822,Z4324,Z822,Z822⟩,⟨Z1526,Z5219,Z1526,Z1526⟩,⟨Z2433,Z6513,Z2433,Z2433⟩,⟨Z3219,Z7474,Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3267,Z7519,(R u65 Z32 65)⟩,⟨(R Z904 u2 2),Z4464,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨Z1549,Z5345,Z1549,Z1549⟩,⟨(R u108 Z2473 108),Z6600,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z335,Z3445,Z7722,Z335⟩,⟨Z1114,(R Z4768 u8 8),Z1114,Z1114⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),Z5618,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨(R u37 Z2703 37),Z6947,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z642,Z3743,Z642,Z642⟩,⟨Z1241,(R Z4880 u8 8),Z1241,Z1241⟩,⟨(R u121 Z2100 121),Z6098,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u56 (R u52 Z2872 52) 56),Z7093,(R u56 (R u52 Z2872 52) 56),(R u56 (R u52 Z2872 52) 56)⟩⟩,⟨⟨Z757,Z4088,Z757,Z757⟩,⟨(R u91 Z1428 91),Z5121,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2325,Z6366,Z2325,Z2325⟩,⟨(R u57 Z3123 57),(R Z7375 u104 104),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u56 Z3284 56),Z7558,(R u65 Z126 65)⟩,⟨Z930,Z4552,Z930,Z930⟩,⟨(R u91 Z1585 91),Z5403,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u34 Z2547 34),(R Z6628 u104 104),(R u34 Z2547 34),(R u34 Z2547 34)⟩⟩,⟨⟨Z393,Z3540,Z7789,Z393⟩,⟨Z1135,(R Z4793 u8 8),Z1135,Z1135⟩,⟨(R u52 Z1824 52),Z5737,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u56 Z2755 56),(R Z6984 u104 104),(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨Z674,Z3835,Z674,Z674⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4910,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2198 108),Z6159,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2934 121),Z7127,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z778,Z4168,Z778,Z778⟩,⟨(R u85 Z1493 85),Z5150,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2362,(R Z6461 u104 104),Z2362,Z2362⟩,⟨Z3180,Z7406,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),(R Z3316 u120 120),Z7657,(R u68 Z185 68)⟩,⟨(R u91 Z982 91),Z4664,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1629,Z5447,Z1629,Z1629⟩,⟨(R u52 Z2600 52),Z6712,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R u10 Z478 10),Z3603,Z7835,(R u10 Z478 10)⟩,⟨(R u85 Z1178 85),(R Z4826 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1899 101),Z5841,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2802 u120 120),(R Z7015 u104 104),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u10 Z690 10),Z3876,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1377 27),Z5066,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2260 108),(R Z6264 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2951 57),Z7166,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z808,Z4248,Z808,Z808⟩,⟨Z1514,Z5185,Z1514,Z1514⟩,⟨Z2401,Z6491,Z2401,Z2401⟩,⟨Z3200,Z7442,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),Z3384,Z7686,(R (R Z272 u2 2) u38 38)⟩,⟨(R u85 Z1073 85),(R Z4749 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1650,Z5479,Z1650,Z1650⟩,⟨(R u56 (R u52 Z2653 52) 56),(R Z6924 u104 104),(R u56 (R u52 Z2653 52) 56),(R u56 (R u52 Z2653 52) 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3645,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u56 Z1205 56),(R Z4856 u8 8),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u37 Z1973 37),Z6048,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2855 u120 120),Z7065,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z722 u74 74),(R Z4012 u8 8),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1395 27),Z5091,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2276,(R Z6319 u104 104),Z2276,Z2276⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7334,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z826,Z4348,Z826,Z826⟩,⟨Z1530,Z5237,Z1530,Z1530⟩,⟨Z2438,Z6530,Z2438,Z2438⟩,⟨Z3240,Z7480,Z3240,Z3240⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3251,Z7488,(R u1 Z10 1)⟩,⟨(R u65 Z859 65),Z4388,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1536,Z5282,Z1536,Z1536⟩,⟨Z2449,Z6577,Z2449,Z2449⟩⟩,⟨⟨(R Z294 u69 69),Z3412,Z7702,(R Z294 u69 69)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4755 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1655,Z5507,Z1655,Z1655⟩,⟨(R u56 (R u52 Z2658 52) 56),Z6931,(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3670,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u56 Z1216 56),(R Z4863 u8 8),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u101 Z1998 101),Z6068,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 Z2861 56),(R Z7074 u104 104),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z729,(R Z4032 u8 8),Z729,Z729⟩,⟨(R u27 Z1401 27),Z5096,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2294 37),Z6332,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7341,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u56 Z3272 56),Z7537,(R u65 Z67 65)⟩,⟨Z911,Z4492,Z911,Z911⟩,⟨(R u27 Z1558 27),Z5367,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2488,(R Z6610 u104 104),Z2488,Z2488⟩⟩,⟨⟨(R Z349 u69 69),Z3469,Z7731,(R Z349 u69 69)⟩,⟨(R u85 Z1124 85),(R Z4774 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1791 u33 33),Z5656,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R Z2722 u21 21),Z6956,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z651,Z3750,Z651,Z651⟩,⟨(R Z1251 u120 120),(R Z4888 u8 8),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2117,Z6113,Z2117,Z2117⟩,⟨(R u56 (R u52 Z2877 52) 56),Z7112,(R u56 (R u52 Z2877 52) 56),(R u56 (R u52 Z2877 52) 56)⟩⟩,⟨⟨Z764,Z4120,Z764,Z764⟩,⟨(R Z1468 u21 21),Z5128,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2342,Z6378,Z2342,Z2342⟩,⟨(R u121 Z3142 121),Z7387,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3297,Z7566,(R u68 Z173 68)⟩,⟨Z935,Z4580,Z935,Z935⟩,⟨(R u91 Z1596 91),Z5416,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 (R u34 Z2557 34) 52),Z6665,(R u52 (R u34 Z2557 34) 52),(R u52 (R u34 Z2557 34) 52)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3575,(R Z7803 u104 104),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1140,(R Z4800 u8 8),Z1140,Z1140⟩,⟨(R u37 Z1881 37),Z5774,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u56 Z2766 56),Z6991,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨Z679,Z3859,Z679,Z679⟩,⟨Z1344,Z4981,Z1344,Z1344⟩,⟨Z2214,Z6233,Z2214,Z2214⟩,⟨(R u121 Z2939 121),(R Z7146 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z789,Z4188,Z789,Z789⟩,⟨Z1503,Z5159,Z1503,Z1503⟩,⟨Z2375,Z6470,Z2375,Z2375⟩,⟨Z3186,Z7425,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u68 Z190 68),Z3327,(R Z7664 u104 104),(R u68 Z190 68)⟩,⟨(R Z1010 u4 4),Z4684,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1635,Z5458,Z1635,Z1635⟩,⟨Z2639,(R Z6893 u104 104),Z2639,Z2639⟩⟩,⟨⟨(R u10 (R Z485 u2 2) 10),Z3616,Z7846,(R u10 (R Z485 u2 2) 10)⟩,⟨Z1184,(R Z4832 u8 8),Z1184,Z1184⟩,⟨(R u101 Z1941 101),Z5906,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 Z2808 56),Z7028,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z705,Z3883,Z705,Z705⟩,⟨(R u91 Z1382 91),Z5075,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2265 108),Z6285,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2974 121),Z7296,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z814,Z4276,Z814,Z814⟩,⟨Z1519,Z5198,Z1519,Z1519⟩,⟨Z2418,(R Z6501 u104 104),Z2418,Z2418⟩,⟨Z3205,Z7459,Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3259,Z7506,(R u65 Z21 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4428,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1540,Z5312,Z1540,Z1540⟩,⟨(R Z2458 u44 44),Z6582,(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨(R Z298 u69 69),Z3420,(R Z7707 u104 104),(R Z298 u69 69)⟩,⟨Z1107,(R Z4759 u8 8),Z1107,Z1107⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5591,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2662 52),Z6937,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z3692,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨Z1229,(R Z4869 u8 8),Z1229,Z1229⟩,⟨(R u56 Z2028 56),(R Z6072 u104 104),(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u56 (R u52 Z2865 52) 56),Z7080,(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩⟩,⟨⟨Z739,Z4052,Z739,Z739⟩,⟨(R u91 Z1421 91),Z5112,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2310 101),Z6348,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u108 Z3097 108),Z7350,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3276,(R Z7543 u104 104),(R u1 Z101 1)⟩,⟨Z920,Z4516,Z920,Z920⟩,⟨(R u27 Z1565 27),Z5380,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2519 121),(R Z6619 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z381,Z3488,(R Z7773 u104 104),Z381⟩,⟨(R u85 Z1128 85),(R Z4781 u8 8),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1813,Z5678,Z1813,Z1813⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6973,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z666 u69 69),Z3757,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4895 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2144 108),Z6125,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2918 57),Z7117,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z771,Z4140,Z771,Z771⟩,⟨(R u85 Z1475 85),Z5136,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2351 u38 38),Z6393,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3155,Z7396,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3306,Z7638,(R u68 Z178 68)⟩,⟨(R u91 Z964 91),Z4600,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1617,Z5432,Z1617,Z1617⟩,⟨Z2585,Z6684,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z447 65),Z3593,(R Z7809 u104 104),(R u65 Z447 65)⟩,⟨Z1154,(R Z4804 u8 8),Z1154,Z1154⟩,⟨(R u101 Z1890 101),Z5796,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2784,Z7006,Z2784,Z2784⟩⟩,⟨⟨(R u10 Z683 10),Z3863,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R Z1356 u74 74),Z5000,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2253 108),Z6245,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2943 121),(R Z7151 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4216,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1507,Z5165,Z1507,Z1507⟩,⟨Z2379,Z6481,Z2379,Z2379⟩,⟨Z3193,Z7431,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3372,Z7675,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1026,Z4708,Z1026,Z1026⟩,⟨Z1642,Z5463,Z1642,Z1642⟩,⟨(R Z2645 u116 116),Z6899,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u91 Z541 91),Z3633,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u85 Z1189 85),(R Z4840 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1960 37),Z5930,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2815 56),Z7035,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z712,(R Z3984 u8 8),Z712,Z712⟩,⟨(R u91 Z1387 91),Z5082,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2269 108),Z6301,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2978 121),Z7305,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z819,Z4304,Z819,Z819⟩,⟨Z1523,Z5211,Z1523,Z1523⟩,⟨Z2430,Z6509,Z2430,Z2430⟩,⟨Z3209,(R Z7465 u104 104),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3264,Z7511,(R u65 Z26 65)⟩,⟨Z896,Z4448,Z896,Z896⟩,⟨Z1546,Z5326,Z1546,Z1546⟩,⟨(R u108 Z2467 108),Z6594,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R Z324 u8 8),Z3437,Z7718,(R Z324 u8 8)⟩,⟨Z1111,(R Z4765 u8 8),Z1111,Z1111⟩,⟨(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38),Z5607,(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38)⟩,⟨(R u56 (R u52 Z2666 52) 56),Z6943,(R u56 (R u52 Z2666 52) 56),(R u56 (R u52 Z2666 52) 56)⟩⟩,⟨⟨Z621,Z3718,Z621,Z621⟩,⟨Z1235,(R Z4875 u8 8),Z1235,Z1235⟩,⟨(R Z2086 u33 33),Z6093,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u56 Z2869 56),Z7089,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z753,Z4072,Z753,Z753⟩,⟨(R u91 Z1425 91),Z5117,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2317 101),Z6357,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3112 57),(R Z7371 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u56 Z3281 56),Z7554,(R u68 (R u65 Z117 65) 68)⟩,⟨Z926,Z4536,Z926,Z926⟩,⟨(R u27 Z1572 27),Z5387,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2537,(R Z6624 u104 104),Z2537,Z2537⟩⟩,⟨⟨Z387,Z3512,Z7785,Z387⟩,⟨Z1132,(R Z4787 u8 8),Z1132,Z1132⟩,⟨Z1818,Z5723,Z1818,Z1818⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6979,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z671,Z3823,Z671,Z671⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4903 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2193 u44 44),Z6145,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2931 121),Z7123,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z775,Z4156,Z775,Z775⟩,⟨(R u85 Z1482 85),Z5143,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2356,Z6457,Z2356,Z2356⟩,⟨Z3174,Z7402,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3313,(R Z7652 u104 104),(R u68 Z182 68)⟩,⟨(R u91 Z977 91),Z4624,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1622,Z5441,Z1622,Z1622⟩,⟨(R Z2592 u98 98),Z6702,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u10 Z471 10),Z3599,(R Z7816 u104 104),(R u10 Z471 10)⟩,⟨(R u85 Z1175 85),(R Z4810 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1895 101),Z5814,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2798,(R Z7011 u104 104),Z2798,Z2798⟩⟩,⟨⟨Z687,Z3873,Z687,Z687⟩,⟨(R u27 Z1367 27),Z5063,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2257 108),Z6258,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2947 57),Z7162,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z805,Z4232,Z805,Z805⟩,⟨Z1511,Z5180,Z1511,Z1511⟩,⟨Z2388,Z6486,Z2388,Z2388⟩,⟨Z3197,(R Z7436 u104 104),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z3378,Z7680,(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R Z1037 u116 116),(R Z4733 u8 8),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1647,Z5471,Z1647,Z1647⟩,⟨(R u52 Z2650 52),Z6920,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R u91 Z550 91),Z3641,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1199,(R Z4846 u8 8),Z1199,Z1199⟩,⟨(R u37 Z1970 37),Z6040,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2852,Z7057,Z2852,Z2852⟩⟩,⟨⟨(R Z719 u74 74),(R Z4000 u8 8),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1391 91),Z5087,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2273 108),Z6313,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2982 121),Z7315,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z823,Z4328,Z823,Z823⟩,⟨Z1527,Z5233,Z1527,Z1527⟩,⟨Z2434,Z6522,Z2434,Z2434⟩,⟨Z3233,Z7476,Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3268,Z7521,(R u65 Z33 65)⟩,⟨(R Z906 u2 2),Z4468,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨Z1550,Z5353,Z1550,Z1550⟩,⟨(R u108 Z2474 108),(R Z6605 u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨Z336,Z3446,Z7724,Z336⟩,⟨Z1115,(R Z4769 u8 8),Z1115,Z1115⟩,⟨Z1765,Z5619,Z1765,Z1765⟩,⟨(R u37 Z2706 37),Z6948,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z643,Z3745,Z643,Z643⟩,⟨Z1244,(R Z4882 u8 8),Z1244,Z1244⟩,⟨(R u121 Z2102 121),Z6100,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 Z2873 56),Z7094,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z758,Z4096,Z758,Z758⟩,⟨(R u91 Z1429 91),Z5124,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2329,(R Z6369 u104 104),Z2329,Z2329⟩,⟨(R u121 Z3132 121),(R Z7376 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3291,Z7559,(R u65 Z127 65)⟩,⟨Z931,Z4556,Z931,Z931⟩,⟨(R u91 Z1586 91),Z5405,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u34 Z2551 34),Z6653,(R u34 Z2551 34),(R u34 Z2551 34)⟩⟩,⟨⟨(R u68 Z396 68),Z3550,Z7790,(R u68 Z396 68)⟩,⟨Z1136,(R Z4794 u8 8),Z1136,Z1136⟩,⟨(R u52 (R u34 Z1830 34) 52),Z5750,(R u52 (R u34 Z1830 34) 52),(R u52 (R u34 Z1830 34) 52)⟩,⟨Z2758,Z6986,Z2758,Z2758⟩⟩,⟨⟨Z675,Z3837,Z675,Z675⟩,⟨Z1307,Z4911,Z1307,Z1307⟩,⟨(R u108 Z2201 108),Z6160,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2935 121),(R Z7137 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z781,Z4172,Z781,Z781⟩,⟨Z1496,Z5151,Z1496,Z1496⟩,⟨Z2365,(R Z6462 u104 104),Z2365,Z2365⟩,⟨Z3181,Z7408,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3317,Z7658,(R u68 Z186 68)⟩,⟨Z985,Z4668,Z985,Z985⟩,⟨Z1630,Z5451,Z1630,Z1630⟩,⟨(R u52 Z2604 52),Z6886,(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z3604,Z7836,(R u10 (R Z480 u2 2) 10)⟩,⟨Z1180,(R Z4827 u8 8),Z1180,Z1180⟩,⟨(R u101 Z1901 101),Z5854,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2803 u120 120),Z7022,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z691,Z3879,Z691,Z691⟩,⟨(R u91 Z1378 91),Z5067,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2261 108),Z6269,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2952 57),Z7171,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z809,Z4252,Z809,Z809⟩,⟨Z1515,Z5190,Z1515,Z1515⟩,⟨Z2404,Z6492,Z2404,Z2404⟩,⟨Z3201,Z7443,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z284,Z3385,Z7687,Z284⟩,⟨(R u85 Z1077 85),(R Z4751 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1651,Z5492,Z1651,Z1651⟩,⟨(R u56 (R u52 Z2654 52) 56),Z6926,(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3661,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u56 Z1208 56),(R Z4857 u8 8),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u37 Z1974 37),Z6054,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2856 u120 120),Z7068,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R Z723 u74 74),(R Z4016 u8 8),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u27 Z1397 27),Z5092,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2278 37),(R Z6320 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7335 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z827,Z4360,Z827,Z827⟩,⟨Z1531,Z5241,Z1531,Z1531⟩,⟨Z2439,Z6532,Z2439,Z2439⟩,⟨Z3241,Z7481,Z3241,Z3241⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3252,Z7501,(R u1 Z15 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4400,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1537,Z5283,Z1537,Z1537⟩,⟨Z2450,Z6578,Z2450,Z2450⟩⟩,⟨⟨(R Z295 u69 69),Z3413,Z7703,(R Z295 u69 69)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4756 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1656,Z5556,Z1656,Z1656⟩,⟨(R u56 (R u52 Z2659 52) 56),Z6932,(R u56 (R u52 Z2659 52) 56),(R u56 (R u52 Z2659 52) 56)⟩⟩,⟨⟨(R u68 Z596 68),Z3689,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u56 Z1219 56),(R Z4865 u8 8),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u101 Z1999 101),(R Z6069 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u56 Z2862 56),Z7076,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z733,(R Z4040 u8 8),Z733,Z733⟩,⟨(R u27 Z1402 27),Z5099,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2296 37),Z6338,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3075 u44 44),Z7342,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩⟩,⟨⟨⟨Z88,(R u56 Z3273 56),Z7538,Z88⟩,⟨Z913,Z4504,Z913,Z913⟩,⟨(R u27 Z1559 27),Z5376,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u57 Z2497 57),(R Z6612 u104 104),(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R Z350 u69 69),Z3470,Z7732,(R Z350 u69 69)⟩,⟨(R u85 Z1125 85),(R Z4776 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1798,Z5661,Z1798,Z1798⟩,⟨(R u101 Z2729 101),Z6957,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z656,Z3752,Z656,Z656⟩,⟨(R Z1252 u120 120),(R Z4891 u8 8),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u34 (R u10 Z2126 10) 34),Z6114,(R u34 (R u10 Z2126 10) 34),(R u34 (R u10 Z2126 10) 34)⟩,⟨(R u56 (R u52 Z2878 52) 56),Z7113,(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩⟩,⟨⟨Z765,Z4124,Z765,Z765⟩,⟨(R Z1469 u21 21),Z5131,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2345,Z6384,Z2345,Z2345⟩,⟨(R u121 Z3143 121),Z7389,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3300,Z7634,(R u68 Z174 68)⟩,⟨Z936,Z4584,Z936,Z936⟩,⟨(R u91 Z1597 91),Z5417,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u34 Z2560 34),Z6669,(R u34 Z2560 34),(R u34 Z2560 34)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3579,(R Z7805 u104 104),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1141,(R Z4801 u8 8),Z1141,Z1141⟩,⟨(R u37 Z1885 37),Z5776,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 Z2768 56),(R Z7001 u104 104),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨Z680,Z3860,Z680,Z680⟩,⟨Z1351,Z4985,Z1351,Z1351⟩,⟨Z2222,Z6236,Z2222,Z2222⟩,⟨(R u121 Z2940 121),(R Z7147 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z790,Z4200,Z790,Z790⟩,⟨Z1504,Z5160,Z1504,Z1504⟩,⟨Z2376,Z6472,Z2376,Z2376⟩,⟨Z3187,(R Z7426 u104 104),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u68 Z191 68),Z3337,(R Z7665 u104 104),(R u68 Z191 68)⟩,⟨Z1016,Z4688,Z1016,Z1016⟩,⟨Z1636,Z5459,Z1636,Z1636⟩,⟨(R Z2641 u116 116),Z6895,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3619,Z7847,(R u27 Z518 27)⟩,⟨(R u85 Z1186 85),(R Z4835 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z1957 u98 98) u104 104),Z5907,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R u56 Z2810 56),Z7029,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z706,Z3886,Z706,Z706⟩,⟨(R u91 Z1383 91),Z5076,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2266 108),Z6289,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2975 121),(R Z7299 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z815,Z4280,Z815,Z815⟩,⟨Z1520,Z5199,Z1520,Z1520⟩,⟨Z2424,(R Z6502 u104 104),Z2424,Z2424⟩,⟨Z3206,Z7460,Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3260,Z7507,(R u65 Z22 65)⟩,⟨Z883,Z4432,Z883,Z883⟩,⟨Z1541,Z5315,Z1541,Z1541⟩,⟨(R u108 Z2462 108),Z6584,(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨Z300,Z3432,(R Z7709 u104 104),Z300⟩,⟨Z1108,(R Z4761 u8 8),Z1108,Z1108⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5598,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2663 52),(R Z6938 u104 104),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R u108 Z610 108),Z3696,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1230,(R Z4870 u8 8),Z1230,Z1230⟩,⟨(R (R Z2033 u8 8) u38 38),Z6080,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u56 (R u52 Z2866 52) 56),Z7081,(R u56 (R u52 Z2866 52) 56),(R u56 (R u52 Z2866 52) 56)⟩⟩,⟨⟨Z749,Z4056,Z749,Z749⟩,⟨(R u91 Z1422 91),Z5113,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2311 101),Z6353,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3100 u116 116),Z7352,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3277,(R Z7544 u104 104),(R u1 Z103 1)⟩,⟨Z922,Z4520,Z922,Z922⟩,⟨(R u27 Z1566 27),Z5381,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2523 121),(R Z6620 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z382,Z3489,(R Z7774 u104 104),Z382⟩,⟨(R u85 Z1129 85),(R Z4782 u8 8),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1814,Z5691,Z1814,Z1814⟩,⟨(R u101 Z2738 101),(R Z6974 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z668 u69 69),Z3758,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4896 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2155 108),(R Z6137 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2925 57),Z7119,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z772,Z4144,Z772,Z772⟩,⟨Z1476,Z5138,Z1476,Z1476⟩,⟨(R Z2353 u38 38),Z6449,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3158,Z7397,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3309,Z7640,(R u68 Z179 68)⟩,⟨(R u91 Z967 91),Z4612,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1618,Z5433,Z1618,Z1618⟩,⟨(R (R Z2588 u98 98) u116 116),Z6685,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3594,(R Z7810 u104 104),(R u65 Z450 65)⟩,⟨Z1156,(R Z4805 u8 8),Z1156,Z1156⟩,⟨(R u101 Z1891 101),Z5805,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2788,Z7007,Z2788,Z2788⟩⟩,⟨⟨(R u10 Z684 10),Z3864,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R Z1357 u74 74),Z5058,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2254 108),Z6246,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2944 121),Z7158,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4220,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1508,Z5171,Z1508,Z1508⟩,⟨Z2380,Z6482,Z2380,Z2380⟩,⟨Z3194,Z7432,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3373,Z7676,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u68 Z1027 68),Z4724,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1644,Z5467,Z1644,Z1644⟩,⟨Z2646,Z6900,Z2646,Z2646⟩⟩,⟨⟨(R u91 Z544 91),Z3635,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1190 85),(R Z4842 u8 8),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1961 37),Z5946,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2816 56),Z7036,(R u56 Z2816 56),(R u56 Z2816 56)⟩⟩,⟨⟨Z713,(R Z3988 u8 8),Z713,Z713⟩,⟨(R u91 Z1388 91),Z5083,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2270 108),Z6302,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2979 121),Z7308,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z820,Z4308,Z820,Z820⟩,⟨Z1524,Z5212,Z1524,Z1524⟩,⟨Z2431,Z6510,Z2431,Z2431⟩,⟨Z3210,(R Z7466 u104 104),Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3265,(R Z7514 u104 104),(R u65 Z27 65)⟩,⟨Z898,Z4452,Z898,Z898⟩,⟨Z1547,Z5331,Z1547,Z1547⟩,⟨(R u108 Z2468 108),Z6596,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨Z326,Z3441,Z7720,Z326⟩,⟨Z1112,(R Z4766 u8 8),Z1112,Z1112⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38),Z5611,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38)⟩,⟨(R u52 Z2667 52),Z6944,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z639,Z3724,Z639,Z639⟩,⟨Z1238,(R Z4876 u8 8),Z1238,Z1238⟩,⟨(R u121 Z2093 121),Z6094,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 (R u52 Z2870 52) 56),Z7090,(R u56 (R u52 Z2870 52) 56),(R u56 (R u52 Z2870 52) 56)⟩⟩,⟨⟨Z754,Z4080,Z754,Z754⟩,⟨(R u91 Z1426 91),Z5118,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2320 101),Z6358,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3116 57),(R Z7372 u104 104),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u56 Z3282 56),Z7555,(R u68 (R u65 Z118 65) 68)⟩,⟨Z927,Z4544,Z927,Z927⟩,⟨(R u91 Z1580 91),Z5388,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2541,(R Z6625 u104 104),Z2541,Z2541⟩⟩,⟨⟨(R u68 Z390 68),Z3531,Z7786,(R u68 Z390 68)⟩,⟨Z1133,(R Z4790 u8 8),Z1133,Z1133⟩,⟨(R u34 Z1819 34),Z5732,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6980,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u10 Z672 10),Z3830,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4906,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2194 u44 44),Z6157,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2932 121),Z7125,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z776,Z4160,Z776,Z776⟩,⟨Z1483,Z5146,Z1483,Z1483⟩,⟨Z2359,Z6458,Z2359,Z2359⟩,⟨Z3178,(R Z7403 u104 104),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),(R Z3314 u120 120),Z7654,(R u68 Z183 68)⟩,⟨(R u91 Z979 91),Z4648,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1626,Z5442,Z1626,Z1626⟩,⟨(R (R Z2593 u98 98) u116 116),Z6704,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩⟩,⟨⟨(R u10 Z472 10),Z3601,(R Z7817 u104 104),(R u10 Z472 10)⟩,⟨(R u85 Z1176 85),(R Z4811 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1896 101),Z5815,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2800 u120 120),(R Z7013 u104 104),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u10 Z688 10),Z3874,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1369 27),Z5064,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2258 108),(R Z6261 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2949 57),Z7164,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z806,Z4236,Z806,Z806⟩,⟨Z1512,Z5181,Z1512,Z1512⟩,⟨Z2389,Z6489,Z2389,Z2389⟩,⟨Z3198,Z7438,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z3380,Z7681,(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨(R u85 Z1070 85),(R Z4738 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1648,Z5474,Z1648,Z1648⟩,⟨(R u52 Z2651 52),Z6921,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R u91 Z554 91),Z3642,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1201,(R Z4847 u8 8),Z1201,Z1201⟩,⟨(R u37 Z1971 37),Z6044,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2853 u120 120),(R Z7060 u104 104),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R Z720 u74 74),(R Z4004 u8 8),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1392 91),Z5089,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2274 108),(R Z6317 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7317,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z824,Z4332,Z824,Z824⟩,⟨Z1528,Z5235,Z1528,Z1528⟩,⟨Z2435,Z6524,Z2435,Z2435⟩,⟨Z3234,Z7477,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u56 Z3269 56),(R Z7531 u104 104),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z907 u2 2),Z4472,(R Z907 u2 2),(R Z907 u2 2)⟩,⟨Z1551,Z5354,Z1551,Z1551⟩,⟨Z2477,(R Z6606 u104 104),Z2477,Z2477⟩⟩,⟨⟨Z346,Z3449,Z7725,Z346⟩,⟨(R Z1119 u21 21),(R Z4771 u8 8),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R Z1786 u33 33),Z5632,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u37 Z2708 37),(R Z6951 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z644,Z3746,Z644,Z644⟩,⟨Z1248,(R Z4883 u8 8),Z1248,Z1248⟩,⟨(R u121 Z2106 121),Z6109,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2874 56),Z7107,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z759,Z4100,Z759,Z759⟩,⟨(R u91 Z1430 91),Z5125,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2335,(R Z6370 u104 104),Z2335,Z2335⟩,⟨(R u121 Z3136 121),Z7383,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3293,Z7560,(R u65 Z129 65)⟩,⟨Z932,Z4564,Z932,Z932⟩,⟨(R u91 Z1590 91),Z5409,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 (R u34 Z2553 34) 52),Z6656,(R u52 (R u34 Z2553 34) 52),(R u52 (R u34 Z2553 34) 52)⟩⟩,⟨⟨(R Z403 u104 104),Z3563,Z7794,(R Z403 u104 104)⟩,⟨Z1137,(R Z4796 u8 8),Z1137,Z1137⟩,⟨(R u108 (R u68 Z1853 68) 108),Z5751,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨Z2760,Z6987,Z2760,Z2760⟩⟩,⟨⟨(R u10 Z676 10),Z3841,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u10 Z1324 10),Z4912,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 Z2203 108),Z6161,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2936 121),Z7142,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z783,Z4177,Z783,Z783⟩,⟨Z1500,Z5152,Z1500,Z1500⟩,⟨Z2368,(R Z6463 u104 104),Z2368,Z2368⟩,⟨Z3182,Z7409,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3319,Z7659,(R u68 Z187 68)⟩,⟨Z989,Z4669,Z989,Z989⟩,⟨Z1631,Z5452,Z1631,Z1631⟩,⟨Z2606,Z6887,Z2606,Z2606⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z3613,Z7840,(R u10 (R Z481 u2 2) 10)⟩,⟨Z1181,(R Z4828 u8 8),Z1181,Z1181⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5866,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2804,Z7024,Z2804,Z2804⟩⟩,⟨⟨Z699,Z3880,Z699,Z699⟩,⟨(R u91 Z1379 91),Z5072,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2262 108),Z6270,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2953 57),Z7172,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z811,Z4256,Z811,Z811⟩,⟨Z1516,Z5191,Z1516,Z1516⟩,⟨Z2406,Z6497,Z2406,Z2406⟩,⟨Z3202,(R Z7453 u104 104),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z287,Z3386,(R Z7697 u104 104),Z287⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4752 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1652,Z5497,Z1652,Z1652⟩,⟨(R u52 Z2655 52),Z6927,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z560,Z3663,Z560,Z560⟩,⟨(R u56 Z1210 56),(R Z4858 u8 8),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u101 Z1995 101),Z6056,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2857 u120 120),Z7070,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z724,(R Z4020 u8 8),Z724,Z724⟩,⟨(R u27 Z1398 27),Z5093,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2285 37),Z6325,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7337,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z828,Z4364,Z828,Z828⟩,⟨Z1532,Z5245,Z1532,Z1532⟩,⟨Z2443,(R Z6569 u104 104),Z2443,Z2443⟩,⟨Z3245,Z7482,Z3245,Z3245⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u33 33),Z3257,Z7503,(R (R (R u1 Z18 1) u2 2) u33 33)⟩,⟨(R u65 Z866 65),Z4412,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1538,Z5301,Z1538,Z1538⟩,⟨Z2451,Z6580,Z2451,Z2451⟩⟩,⟨⟨(R Z296 u69 69),Z3415,Z7704,(R Z296 u69 69)⟩,⟨Z1095,(R Z4757 u8 8),Z1095,Z1095⟩,⟨Z1657,Z5584,Z1657,Z1657⟩,⟨(R u56 (R u52 Z2660 52) 56),Z6934,(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3690,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R Z1222 u8 8),(R Z4866 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z2000 101),(R Z6070 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u56 Z2863 56),Z7077,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z734,(R Z4044 u8 8),Z734,Z734⟩,⟨(R u27 Z1403 27),Z5100,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2304 101),Z6340,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u108 Z3090 108),(R Z7345 u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3274,(R Z7540 u104 104),(R u1 Z99 1)⟩,⟨Z914,Z4508,Z914,Z914⟩,⟨(R u27 Z1560 27),Z5377,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2503 57),(R Z6617 u104 104),(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨(R Z352 u69 69),Z3472,(R Z7770 u104 104),(R Z352 u69 69)⟩,⟨(R u85 Z1126 85),(R Z4777 u8 8),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1799,Z5674,Z1799,Z1799⟩,⟨(R u101 Z2732 101),Z6958,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z660,Z3754,Z660,Z660⟩,⟨(R Z1253 u120 120),(R Z4892 u8 8),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u34 (R u10 Z2135 10) 34),Z6121,(R u34 (R u10 Z2135 10) 34),(R u34 (R u10 Z2135 10) 34)⟩,⟨(R u56 Z2879 56),Z7115,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z768,Z4128,Z768,Z768⟩,⟨Z1470,Z5133,Z1470,Z1470⟩,⟨Z2348,Z6390,Z2348,Z2348⟩,⟨(R u121 Z3144 121),Z7390,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3302,(R Z7635 u104 104),(R u68 Z175 68)⟩,⟨(R u27 Z941 27),Z4588,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1598 91),Z5428,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u34 Z2561 34),Z6678,(R u34 Z2561 34),(R u34 Z2561 34)⟩⟩,⟨⟨(R u1 Z417 1),Z3589,(R Z7806 u104 104),(R u1 Z417 1)⟩,⟨Z1147,(R Z4802 u8 8),Z1147,Z1147⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z5780,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2771,Z7003,Z2771,Z2771⟩⟩,⟨⟨Z681,Z3861,Z681,Z681⟩,⟨(R Z1354 u74 74),Z4988,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2250 108),Z6237,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2941 121),(R Z7149 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z793,Z4204,Z793,Z793⟩,⟨Z1505,Z5162,Z1505,Z1505⟩,⟨Z2377,Z6473,Z2377,Z2377⟩,⟨Z3188,Z7428,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u68 Z192 68),Z3339,(R Z7666 u104 104),(R u68 Z192 68)⟩,⟨(R u68 Z1018 68),Z4700,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1640,Z5461,Z1640,Z1640⟩,⟨(R Z2642 u116 116),Z6896,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u27 Z522 27),Z3620,Z7848,(R u27 Z522 27)⟩,⟨(R u85 Z1187 85),(R Z4836 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1958,Z5918,Z1958,Z1958⟩,⟨(R u56 Z2811 56),Z7030,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z707,(R Z3976 u8 8),Z707,Z707⟩,⟨(R u91 Z1384 91),Z5078,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2267 108),Z6293,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2976 121),Z7301,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z817,Z4292,Z817,Z817⟩,⟨Z1521,Z5205,Z1521,Z1521⟩,⟨Z2427,(R Z6503 u104 104),Z2427,Z2427⟩,⟨Z3207,(R Z7462 u104 104),Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3262,Z7509,(R u65 Z23 65)⟩,⟨Z888,Z4436,Z888,Z888⟩,⟨Z1542,Z5318,Z1542,Z1542⟩,⟨Z2464,Z6590,Z2464,Z2464⟩⟩,⟨⟨(R Z322 u8 8),Z3433,(R Z7710 u104 104),(R Z322 u8 8)⟩,⟨Z1109,(R Z4762 u8 8),Z1109,Z1109⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5601,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u56 (R u52 Z2664 52) 56),Z6940,(R u56 (R u52 Z2664 52) 56),(R u56 (R u52 Z2664 52) 56)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3697,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1232,(R Z4873 u8 8),Z1232,Z1232⟩,⟨(R u57 Z2067 57),Z6090,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2867 56),Z7083,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z751,Z4060,Z751,Z751⟩,⟨(R u91 Z1423 91),Z5115,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2313 101),Z6354,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3105,(R Z7362 u104 104),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u56 Z3278 56),(R Z7545 u104 104),(R u68 (R u65 Z115 65) 68)⟩,⟨Z924,Z4528,Z924,Z924⟩,⟨(R u27 Z1570 27),Z5383,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2525 121),(R Z6621 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u68 Z384 68),Z3491,(R Z7775 u104 104),(R u68 Z384 68)⟩,⟨(R u85 Z1130 85),(R Z4783 u8 8),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1815,Z5705,Z1815,Z1815⟩,⟨(R u101 Z2740 101),Z6976,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z669 u69 69),Z3805,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4901 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2168 u74 74) u98 98),(R Z6138 u104 104),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u57 Z2929 57),(R Z7120 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z773,Z4148,Z773,Z773⟩,⟨Z1477,Z5139,Z1477,Z1477⟩,⟨(R Z2354 u38 38),Z6450,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3172,Z7399,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),(R Z3311 u120 120),Z7641,(R u68 Z180 68)⟩,⟨(R u91 Z971 91),Z4616,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1620,Z5436,Z1620,Z1620⟩,⟨(R (R Z2590 u98 98) u116 116),Z6688,(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩⟩,⟨⟨(R Z455 u74 74),Z3596,(R Z7811 u104 104),(R Z455 u74 74)⟩,⟨Z1158,(R Z4806 u8 8),Z1158,Z1158⟩,⟨(R u101 Z1892 101),Z5808,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2796,Z7008,Z2796,Z2796⟩⟩,⟨⟨Z685,Z3866,Z685,Z685⟩,⟨(R Z1358 u74 74),Z5060,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2255 108),Z6249,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2945 121),Z7160,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4224,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1509,Z5172,Z1509,Z1509⟩,⟨Z2381,Z6483,Z2381,Z2381⟩,⟨Z3195,Z7433,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3375,Z7677,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u68 Z1029 68),Z4728,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1645,Z5468,Z1645,Z1645⟩,⟨(R u56 (R u52 Z2648 52) 56),Z6917,(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩⟩,⟨⟨(R u91 Z546 91),Z3637,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1193,(R Z4843 u8 8),Z1193,Z1193⟩,⟨(R u37 Z1962 37),Z6030,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2821,Z7054,Z2821,Z2821⟩⟩,⟨⟨Z717,(R Z3992 u8 8),Z717,Z717⟩,⟨(R u91 Z1389 91),Z5085,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2271 108),Z6305,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2980 121),Z7309,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z821,Z4320,Z821,Z821⟩,⟨Z1525,Z5216,Z1525,Z1525⟩,⟨Z2432,Z6512,Z2432,Z2432⟩,⟨Z3211,(R Z7467 u104 104),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u56 Z3266 56),Z7516,(R u65 Z31 65)⟩,⟨Z901,Z4460,Z901,Z901⟩,⟨Z1548,Z5338,Z1548,Z1548⟩,⟨Z2471,Z6598,Z2471,Z2471⟩⟩,⟨⟨Z334,Z3443,Z7721,Z334⟩,⟨Z1113,(R Z4767 u8 8),Z1113,Z1113⟩,⟨(R u34 (R (R Z1736 u2 2) u33 33) 34),Z5615,(R u34 (R (R Z1736 u2 2) u33 33) 34),(R u34 (R (R Z1736 u2 2) u33 33) 34)⟩,⟨Z2700,Z6945,Z2700,Z2700⟩⟩,⟨⟨Z640,Z3742,Z640,Z640⟩,⟨Z1239,(R Z4877 u8 8),Z1239,Z1239⟩,⟨(R u121 Z2096 121),Z6096,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 (R u52 Z2871 52) 56),Z7092,(R u56 (R u52 Z2871 52) 56),(R u56 (R u52 Z2871 52) 56)⟩⟩,⟨⟨Z755,Z4084,Z755,Z755⟩,⟨(R u91 Z1427 91),Z5120,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2322 101),Z6365,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3118 57),(R Z7374 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3283,Z7556,(R u65 Z125 65)⟩,⟨Z929,Z4548,Z929,Z929⟩,⟨(R u91 Z1584 91),Z5389,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 (R u34 Z2544 34) 52),(R Z6626 u104 104),(R u52 (R u34 Z2544 34) 52),(R u52 (R u34 Z2544 34) 52)⟩⟩,⟨⟨(R u68 Z391 68),Z3536,Z7788,(R u68 Z391 68)⟩,⟨Z1134,(R Z4791 u8 8),Z1134,Z1134⟩,⟨(R u52 (R u34 Z1821 34) 52),Z5736,(R u52 (R u34 Z1821 34) 52),(R u52 (R u34 Z1821 34) 52)⟩,⟨Z2753,Z6981,Z2753,Z2753⟩⟩,⟨⟨Z673,Z3833,Z673,Z673⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4908,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2197 108),Z6158,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2933 121),Z7126,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z777,Z4164,Z777,Z777⟩,⟨(R u85 Z1487 85),Z5148,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2361,Z6460,Z2361,Z2361⟩,⟨Z3179,Z7405,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),(R Z3315 u120 120),Z7655,(R u68 Z184 68)⟩,⟨(R u91 Z980 91),Z4652,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1628,Z5443,Z1628,Z1628⟩,⟨Z2594,Z6709,Z2594,Z2594⟩⟩,⟨⟨(R u10 Z475 10),Z3602,Z7834,(R u10 Z475 10)⟩,⟨(R u85 Z1177 85),(R Z4812 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1898 101),Z5816,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2801 u120 120),(R Z7014 u104 104),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u10 Z689 10),Z3875,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1372 27),Z5065,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2259 108),(R Z6262 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2950 57),Z7165,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z807,Z4244,Z807,Z807⟩,⟨Z1513,Z5184,Z1513,Z1513⟩,⟨Z2392,Z6490,Z2392,Z2392⟩,⟨Z3199,Z7441,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3382,Z7685,(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1072 85),(R Z4741 u8 8),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1649,Z5478,Z1649,Z1649⟩,⟨(R u56 (R u52 Z2652 52) 56),Z6923,(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3644,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1202,(R Z4852 u8 8),Z1202,Z1202⟩,⟨(R u37 Z1972 37),Z6046,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2854 u120 120),Z7062,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z721,(R Z4008 u8 8),Z721,Z721⟩,⟨(R u91 Z1393 91),Z5090,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2275 108),(R Z6318 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7332,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z825,Z4336,Z825,Z825⟩,⟨Z1529,Z5236,Z1529,Z1529⟩,⟨Z2437,Z6525,Z2437,Z2437⟩,⟨Z3239,Z7478,Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3270,Z7533,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z908 u2 2),Z4476,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨Z1552,Z5360,Z1552,Z1552⟩,⟨(R u108 Z2480 108),(R Z6608 u104 104),(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨(R Z347 u69 69),Z3460,Z7726,(R Z347 u69 69)⟩,⟨(R u85 Z1122 85),(R Z4772 u8 8),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1787 u33 33),Z5635,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u37 Z2712 37),Z6953,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z647,Z3747,Z647,Z647⟩,⟨(R Z1249 u120 120),(R Z4886 u8 8),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u121 Z2109 121),Z6110,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 Z2875 56),Z7109,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z760,Z4112,Z760,Z760⟩,⟨Z1446,Z5126,Z1446,Z1446⟩,⟨Z2339,(R Z6372 u104 104),Z2339,Z2339⟩,⟨(R u121 Z3137 121),Z7385,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3294,Z7564,(R u65 Z130 65)⟩,⟨Z933,Z4568,Z933,Z933⟩,⟨(R u91 Z1591 91),Z5410,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2554 52),Z6662,(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨Z406,Z3566,Z7795,Z406⟩,⟨Z1138,(R Z4797 u8 8),Z1138,Z1138⟩,⟨(R u37 Z1879 37),Z5752,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2762,Z6989,Z2762,Z2762⟩⟩,⟨⟨(R u10 Z677 10),Z3854,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u10 Z1327 10),Z4939,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u108 Z2205 108),Z6164,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2937 121),Z7143,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z784,Z4180,Z784,Z784⟩,⟨Z1501,Z5154,Z1501,Z1501⟩,⟨Z2371,(R Z6464 u104 104),Z2371,Z2371⟩,⟨Z3183,Z7410,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 Z188 68),Z3321,(R Z7661 u104 104),(R u68 Z188 68)⟩,⟨Z1000,Z4672,Z1000,Z1000⟩,⟨Z1632,Z5453,Z1632,Z1632⟩,⟨Z2632,Z6889,Z2632,Z2632⟩⟩,⟨⟨(R u10 (R Z483 u2 2) 10),Z3614,Z7841,(R u10 (R Z483 u2 2) 10)⟩,⟨Z1182,(R Z4829 u8 8),Z1182,Z1182⟩,⟨(R u101 Z1939 101),Z5872,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2805 u120 120),Z7025,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z700,Z3881,Z700,Z700⟩,⟨(R u91 Z1380 91),Z5073,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2263 108),Z6276,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z2956 57),Z7293,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z812,Z4264,Z812,Z812⟩,⟨Z1517,Z5192,Z1517,Z1517⟩,⟨Z2407,Z6498,Z2407,Z2407⟩,⟨Z3203,Z7455,Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z288,Z3388,Z7699,Z288⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4753 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1653,Z5500,Z1653,Z1653⟩,⟨(R u52 Z2656 52),Z6929,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z565,Z3665,Z565,Z565⟩,⟨Z1212,(R Z4861 u8 8),Z1212,Z1212⟩,⟨(R u101 Z1996 101),Z6060,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2858,Z7071,Z2858,Z2858⟩⟩,⟨⟨Z726,(R Z4024 u8 8),Z726,Z726⟩,⟨(R u27 Z1399 27),Z5094,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2290 37),Z6328,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7338,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z829,Z4380,Z829,Z829⟩,⟨Z1533,Z5270,Z1533,Z1533⟩,⟨Z2444,(R Z6570 u104 104),Z2444,Z2444⟩,⟨Z3246,Z7486,Z3246,Z3246⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44414 ok44414)
