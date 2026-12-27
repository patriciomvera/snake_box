import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s18200 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 891794094777696276) (lf 57349) (lf 57349)) (lf 68723839311901) (lf 16040943847) (lf 9298167905236374257692)) (node (node (lf 1286173) (lf 1044949469739221018) (lf 1286173) (lf 1286173)) (lf 1925339) (lf 2040055) (lf 9371954901322555981888)) (node (node (lf 15503515811) (lf 7305703376888051138596) (lf 15503515811) (lf 15503515811)) (lf 123709890978005) (lf 141303419248833) (lf 1112503468176310308)) (node (node (lf 16174686381) (lf 8560181066288524214332) (lf 16174686381) (lf 16174686381)) (lf 9076843046387410583718) (lf 3342673) (lf 846753699786391564))) (node (node (node (lf 13490266265) (lf 8560181044298291658772) (lf 13490266265) (lf 13490266265)) (lf 35738221944865) (lf 70926084186193) (lf 9150666016837537234984)) (node (node (lf 51131384602653) (lf 990882084149297184) (lf 51131384602653) (lf 51131384602653)) (lf 16107839688) (lf 16846250171) (lf 9150666047623862812768)) (node (node (lf 163834346438690) (lf 8781541981979301953572) (lf 163834346438690) (lf 163834346438690)) (lf 2089179) (lf 3227925) (lf 936852088599216188)) (node (node (lf 103916265447589) (lf 8781695117560772362300) (lf 103916265447589) (lf 103916265447589)) (lf 108807751488355205487591464) (lf 3162479) (lf 6936768482219049484300))) (node (node (node (lf 5436219405) (lf 96760244731930) (lf 5436219405) (lf 5436219405)) (lf 15302557896) (lf 141303419347153) (lf 9150539918246993887276)) (node (node (lf 53330676293657) (lf 103359999082528) (lf 53330676293657) (lf 53330676293657)) (lf 14832803989) (lf 139104127525053) (lf 846775145632071692)) (node (node (lf 26941055082509) (lf 8117414165925346115632) (lf 26941055082509) (lf 26941055082509)) (lf 140752589652176) (lf 3326245) (lf 1153035865829670992)) (node (node (lf 12416622761) (lf 9445795924111591833670) (lf 12416622761) (lf 12416622761)) (lf 1126030764565946594) (lf 7895981166252251250712) (lf 7674737324360576057356))) (node (node (node (lf 117110136283283) (lf 846773490995822618) (lf 117110136283283) (lf 117110136283283)) (lf 57730333810761) (lf 2023651) (lf 8855473082258443518004)) (node (node (lf 95119098552483) (lf 1062963868517138464) (lf 95119098552483) (lf 95119098552483)) (lf 103972048137830297449857048) (lf 70927023808625) (lf 1071955127537877012)) (node (node (lf 130304812884109) (lf 8781587024572645507120) (lf 130304812884109) (lf 130304812884109)) (lf 15369789605) (lf 3375425) (lf 8559955859918876213260)) (node (node (lf 16778748082) (lf 1153042459476590680) (lf 16778748082) (lf 16778748082)) (lf 139104396091565) (lf 9150359765465805717532) (lf 8560280119092047478796)))) (node (node (node (node (lf 286727) (lf 1062930883167911956) (lf 286727) (lf 286727)) (lf 68723570745373) (lf 62129856946281) (lf 8855473069064303984668)) (node (node (lf 51129505521691) (lf 130849266401306) (lf 51129505521691) (lf 51129505521691)) (lf 5436448781) (lf 70926621024345) (lf 9298239982621621616704)) (node (node (lf 11342766245) (lf 8707655926492527198244) (lf 11342766245) (lf 11342766245)) (lf 139103322218653) (lf 9482770504547611443392) (lf 846773494955343920)) (node (node (lf 1080969475564863656) (lf 8117504244514963456060) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 62129454243941) (lf 3277149) (lf 990868890009731084))) (node (node (node (lf 13423149208) (lf 8117504222524730900500) (lf 13423149208) (lf 13423149208)) (lf 96718788228421268288241712) (lf 70926084153393) (lf 9297969755648862617644)) (node (node (lf 51131384569869) (lf 1153011673150554144) (lf 51131384569869) (lf 51131384569869)) (lf 14295916691) (lf 70926889492573) (lf 9372063005305799114848)) (node (node (lf 1417261) (lf 8707800041680603316260) (lf 1417261) (lf 1417261)) (lf 70925010313305) (lf 3195163) (lf 1112510066856788028)) (node (node (lf 9002857885867424759972) (lf 9445804925813288452156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 136905372803273) (lf 3309935) (lf 8117360102938608271372))) (node (node (node (lf 14161191059) (lf 5905842202) (lf 14161191059) (lf 14161191059)) (lf 56630687948871) (lf 9445818464107210014896) (lf 9298276000423524368428)) (node (node (lf 303139) (lf 1071960072789655584) (lf 303139) (lf 303139)) (lf 1761367) (lf 9335178535360133824700) (lf 936847138179645452)) (node (node (lf 59926672416781) (lf 9445579739234849751088) (lf 59926672416781) (lf 59926672416781)) (lf 15369789603) (lf 3260715) (lf 1071986465699643500)) (node (node (lf 12953526425) (lf 1071971067906162768) (lf 12953526425) (lf 12953526425)) (lf 110016382146554406048989228) (lf 8412471988117571960860) (lf 8707754992490189996044))) (node (node (node (lf 810733705035423890) (lf 1062946276330831898) (lf 810733705035423890) (lf 810733705035423890)) (lf 1712329) (lf 1859795) (lf 8265006138411358617658)) (node (node (lf 125906229436579) (lf 127550328864800) (lf 125906229436579) (lf 125906229436579)) (lf 1810651) (lf 70927023743041) (lf 114361222430746)) (node (node (lf 1062952877965025420) (lf 1153018270220746800) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 16443613413) (lf 3227975) (lf 738667307118837772)) (node (node (lf 35738222026781) (lf 1071986461069115480) (lf 35738222026781) (lf 35738222026781)) (lf 1135039063399415980) (lf 8855247889082935050268) (lf 8781695091172493295628)))) (node (node (node (node (lf 9518817198302440767492) (lf 8781388850795878055956) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 103916399599773) (lf 62129856913489) (lf 9372062967922403770396)) (node (node (lf 33537051025421) (lf 1071984262045827098) (lf 33537051025421) (lf 33537051025421)) (lf 5436465223) (lf 1121531563521933496) (lf 9372081002112122585152)) (node (node (lf 11879653541) (lf 7674692301558441803812) (lf 11879653541) (lf 11879653541)) (lf 1135030266232520860) (lf 3178765) (lf 135801497911344)) (node (node (lf 1532083) (lf 9445669817824467091516) (lf 1532083) (lf 1532083)) (lf 62129454243881) (lf 3228003) (lf 1152998479010988044))) (node (node (node (lf 9887797121271134789636) (lf 9445669795834234535956) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 141300197695665) (lf 141303419363565) (lf 8265006130714777223212)) (node (node (lf 121508719730829) (lf 96762929217568) (lf 121508719730829) (lf 121508719730829)) (lf 1744981) (lf 114852675792889672658419772) (lf 9298276037806919712880)) (node (node (lf 7315267629) (lf 8560280132286187012132) (lf 7315267629) (lf 7315267629)) (lf 70925010313249) (lf 3326235) (lf 1153057306910392380)) (node (node (lf 93696104730989123072213014) (lf 8707800060372300988486) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 7449976939) (lf 3187075) (lf 9445525676248111906828))) (node (node (node (lf 46732801187861) (lf 130849265942554) (lf 46732801187861) (lf 46732801187861)) (lf 14362935495) (lf 9445818463007429755056) (lf 8486340042399976734772)) (node (node (lf 15235063971) (lf 990900775847247904) (lf 15235063971) (lf 15235063971)) (lf 53332287348821) (lf 17249067247) (lf 1112510063635562508)) (node (node (lf 97318390243469) (lf 8560181059691454447664) (lf 97318390243469) (lf 97318390243469)) (lf 1053968771944571042) (lf 3211569) (lf 666609712409772044)) (node (node (lf 16711622809) (lf 8781641085360360095824) (lf 16711622809) (lf 16711622809)) (lf 132507057873125) (lf 6641602571436743295004) (lf 8560226075896518934540))) (node (node (node (lf 48930482233365) (lf 990895278289027098) (lf 48930482233365) (lf 48930482233365)) (lf 745549) (lf 16712114389) (lf 9150485886046581620800)) (node (node (lf 125906229502117) (lf 1062970465587003424) (lf 125906229502117) (lf 125906229502117)) (lf 2056411) (lf 70926889590849) (lf 135802302988320)) (node (node (lf 1958055) (lf 9445723854422925869104) (lf 1958055) (lf 1958055)) (lf 9003074085041039229092) (lf 3260747) (lf 936825693675929612)) (node (lf 68723570860085) (lf 13503521126143666995278) (lf 8486340029205837201436) (lf 81366008152084)))) (node (node (node (node (lf 2483134469) (lf 7674692292762348781588) (lf 2483134469) (lf 2483134469)) (lf 7084401006900703232156) (lf 62129856716849) (lf 9150359772062875484200)) (node (node (lf 33537319477269) (lf 846766893925957664) (lf 33537319477269) (lf 33537319477269)) (lf 7583965263) (lf 16980599019) (lf 9150666041026793046100)) (node (node (lf 15637815465) (lf 9445579732637779984420) (lf 15637815465) (lf 15637815465)) (lf 1843419) (lf 3293453) (lf 1112519961656279088)) (node (node (lf 31339638464533) (lf 1153024867290513468) (lf 31339638464533) (lf 31339638464533)) (lf 66528037642281) (lf 3195245) (lf 738667310608580620))) (node (node (node (lf 11544002701) (lf 8781695095570539806740) (lf 11544002701) (lf 11544002701)) (lf 581699) (lf 132507192074449) (lf 9150449846254446313516)) (node (node (lf 120958896808076) (lf 1071953475719790624) (lf 120958896808076) (lf 120958896808076)) (lf 14832804051) (lf 141304224653533) (lf 135799081484300)) (node (node (lf 4094009357) (lf 8781713118765142343716) (lf 4094009357) (lf 4094009357)) (lf 70925010214945) (lf 3326241) (lf 1112516665268830288)) (node (node (lf 135252279705766) (lf 9445723866517553774662) (lf 135252279705766) (lf 135252279705766)) (lf 15906726115) (lf 3383707) (lf 8117414146134136815628))) (node (node (node (lf 83418980840616371656237060) (lf 936838887815544858) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 1646665) (lf 2007267) (lf 8855301945472603127860)) (node (node (lf 55528357437477) (lf 1153030364848504864) (lf 55528357437477) (lf 55528357437477)) (lf 53332287348761) (lf 70927023841401) (lf 1112518859728715788)) (node (node (lf 130304007577741) (lf 936845485422542896) (lf 130304007577741) (lf 130304007577741)) (lf 15638241507) (lf 3178813) (lf 6936642381429482881036)) (node (node (lf 8254873627) (lf 9445777915210640457808) (lf 8254873627) (lf 8254873627)) (lf 130307900350637) (lf 7822194192156302082076) (lf 1044912086343942156))) (node (node (node (lf 1270064574820999186) (lf 1044943972181000218) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 745539) (lf 16443547861) (lf 9298122889031309770816)) (node (node (lf 1026919682631073957) (lf 1071984262045827104) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 105181121531399715726983196) (lf 70926620958785) (lf 135805256138784)) (node (node (lf 7583834161) (lf 8781713125362212110384) (lf 7583834161) (lf 7583834161)) (lf 131407277777095) (lf 3211601) (lf 1071933684510310412)) (node (lf 35738221977629) (lf 140203907735787) (lf 8486367050803601473564) (lf 990873288056193044))))) (node (node (node (node (node (lf 155653) (lf 936830091722489876) (lf 155653) (lf 155653)) (lf 33538661785629) (lf 17114718443) (lf 9371954881531346681884)) (node (node (lf 18143888236565) (lf 1062963868517138458) (lf 18143888236565) (lf 18143888236565)) (lf 1917146) (lf 2089207) (lf 8855473088855513284672)) (node (node (lf 1892519) (lf 7674638258362913259556) (lf 1892519) (lf 1892519)) (lf 121510733455517) (lf 9482770506747171700960) (lf 1044933530847346724)) (node (node (lf 12953460905) (lf 8707755018878469062716) (lf 12953460905) (lf 12953460905)) (lf 9076870068535266164902) (lf 3227993) (lf 891789696731185164))) (node (node (node (lf 1376408) (lf 8707754996888236507156) (lf 1376408) (lf 1376408)) (lf 70922862567473) (lf 70926084186161) (lf 6862999537914772619308)) (node (node (lf 33537050976269) (lf 1044925280483049504) (lf 33537050976269) (lf 33537050976269)) (lf 16107962577) (lf 16846119099) (lf 9298240000213807661152)) (node (node (lf 163834346553388) (lf 936838888352776228) (lf 163834346553388) (lf 163834346553388)) (lf 139653010899158) (lf 3293461) (lf 936852084572684348)) (node (node (lf 101716973625493) (lf 9445777904215524180028) (lf 101716973625493) (lf 101716973625493)) (lf 128108608659657) (lf 3211631) (lf 7305703363693911605260))) (node (node (node (lf 5436219425) (lf 103358119804954) (lf 5436219425) (lf 5436219425)) (lf 1867988) (lf 141303419347121) (lf 9150548925446248644652)) (node (node (lf 6510092321) (lf 990895278289027104) (lf 6510092321) (lf 6510092321)) (lf 134705007206549) (lf 9445872513900345131196) (lf 1112492471449255948)) (node (node (lf 59926672416805) (lf 8560136023695180660784) (lf 59926672416805) (lf 59926672416805)) (lf 106993846205060452603936802) (lf 3162411) (lf 1153057308252569680)) (node (node (lf 12416622745) (lf 990906273405534288) (lf 12416622745) (lf 12416622745)) (lf 1941613) (lf 9150359763266782461976) (lf 891789697939456012))) (node (node (node (lf 99516339658901) (lf 936845484885409818) (lf 99516339658901) (lf 99516339658901)) (lf 15638012103) (lf 2023635) (lf 9150620987438333214772)) (node (node (lf 125905424130211) (lf 1071971067906097184) (lf 125905424130211) (lf 125905424130211)) (lf 1794139) (lf 70927023808609) (lf 12012748826)) (node (node (lf 846773498580074636) (lf 9445669811227397324848) (lf 846773498580074636) (lf 846773498580074636)) (lf 15906709733) (lf 3522881) (lf 8707529812508821061644)) (node (node (lf 1548349) (lf 1062977062656868440) (lf 1548349) (lf 1548349)) (lf 139104127590573) (lf 9297933718055750565916) (lf 8781641047976964751372)))) (node (node (node (node (lf 286739) (lf 1071938082556870676) (lf 286739) (lf 286739)) (lf 95507501207548606221221916) (lf 62129856946257) (lf 9150620974244193681436)) (node (node (lf 15944730714125) (lf 1062970465587003418) (lf 15944730714125) (lf 15944730714125)) (lf 7315628109) (lf 141303956185273) (lf 9372026958916594040896)) (node (node (lf 11879653543) (lf 8781442902787499622436) (lf 11879653543) (lf 11879653543)) (lf 139103053717661) (lf 3195139) (lf 1112492473865175088)) (node (node (lf 434227) (lf 8560226102284798001212) (lf 434227) (lf 434227)) (lf 66527500755045) (lf 3293533) (lf 1044912086343483404))) (node (node (node (lf 13423149208) (lf 8560226080294565445652) (lf 13423149208) (lf 13423149208)) (lf 96718788228421268288241696) (lf 62129454063665) (lf 7084387488397454164012)) (node (node (lf 103914386137229) (lf 846773490995822624) (lf 103914386137229) (lf 103914386137229)) (lf 14430134419) (lf 70926889492541) (lf 9372081019704308629600)) (node (node (lf 3288703013) (lf 8781587017975575740452) (lf 3288703013) (lf 3288703013)) (lf 53332555800609) (lf 3244315) (lf 1062952878165819452)) (node (node (lf 9002857885867424759956) (lf 936857580050448454) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9150666052579048063176) (lf 3342703) (lf 8560081960708442816524))) (node (node (node (lf 115460667506835) (lf 120952453333018) (lf 115460667506835) (lf 115460667506835)) (lf 98531217821735768226848834) (lf 8892402629997261095088) (lf 9372062976718496792620)) (node (node (lf 319523) (lf 1153024867290284064) (lf 319523) (lf 319523)) (lf 48934106488855) (lf 9445872510601273245884) (lf 936825696293617676)) (node (node (lf 59926403915789) (lf 7674737344151785357360) (lf 59926403915789) (lf 59926403915789)) (lf 15772475619) (lf 3309867) (lf 1112519965682810988)) (node (node (lf 16711688377) (lf 1153035862406791248) (lf 16711688377) (lf 16711688377)) (lf 110016824881924623630434348) (lf 8486258964412544385052) (lf 8781541968785162420236))) (node (node (node (lf 954862087250813074) (lf 1153018270220419098) (lf 954862087250813074) (lf 954862087250813074)) (lf 1908937) (lf 9224480056518695862450) (lf 8855301948771138011194)) (node (node (lf 99517413531813) (lf 129749620555808) (lf 99517413531813) (lf 99517413531813)) (lf 14832853203) (lf 70927023611969) (lf 135803645329434)) (node (node (lf 8707709976289488437388) (lf 8560280138883256778800) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 134706081079461) (lf 3293511) (lf 792710503452590092)) (node (node (lf 68723839311931) (lf 1153051255569743960) (lf 68723839311931) (lf 68723839311931)) (lf 1135037413930598572) (lf 9297969746852769595420) (lf 9445777877827245113356)))) (node (node (node (node (lf 1335443) (lf 6936768486617095995412) (lf 1335443) (lf 1335443)) (lf 106115557073053) (lf 62129856913457) (lf 9372080982320913285148)) (node (node (lf 51129237069837) (lf 1071986461069115418) (lf 51129237069837) (lf 51129237069837)) (lf 7449747535) (lf 1153058410315186360) (lf 8855473093253559795784)) (node (node (lf 12416524453) (lf 8560136017098110894116) (lf 12416524453) (lf 12416524453)) (lf 1135028616763703452) (lf 3195149) (lf 1112510066051481648)) (node (node (lf 1466531) (lf 990895278289256508) (lf 1466531) (lf 1466531)) (lf 66527500754985) (lf 3211625) (lf 6493992581253686394892))) (node (node (node (lf 11544002701) (lf 1071938082557329428) (lf 11544002701) (lf 11544002701)) (lf 106115490054320) (lf 132507192107217) (lf 8412580083304722071596)) (node (node (lf 103364630315148) (lf 990888681219162144) (lf 103364630315148) (lf 103364630315148)) (lf 48933972369429) (lf 141304224768221) (lf 9372063014101892137072)) (node (node (lf 4094009381) (lf 8707908128071660404772) (lf 4094009381) (lf 4094009381)) (lf 70925010280529) (lf 3178785) (lf 1112503470458011718)) (node (node (lf 1515687) (lf 8781587036667273412678) (lf 1515687) (lf 1515687)) (lf 893035) (lf 3219847) (lf 7305757406889440149516))) (node (node (node (lf 83417800140907063963435012) (lf 140746078552090) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 15436677319) (lf 111830139851395718072385586) (lf 8855274923874838855732)) (node (node (lf 1017911383462019235) (lf 1044943972181000224) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 66526426882133) (lf 17114816751) (lf 1044912086343639052)) (node (node (lf 130304007577765) (lf 8707755012281399296048) (lf 130304007577765) (lf 130304007577765)) (lf 1876069) (lf 3391797) (lf 666609712812425228)) (node (node (lf 1531963) (lf 9445723872015111913552) (lf 1531963) (lf 1531963)) (lf 139104396091627) (lf 6862963500321660567580) (lf 8707800028486463782924))) (node (node (node (lf 12416393365) (lf 1071960072789655578) (lf 12416393365) (lf 12416393365)) (lf 876621) (lf 16712114357) (lf 9298059838636526469184)) (node (node (lf 810742502202319010) (lf 1071977664975962144) (lf 810742502202319010) (lf 810742502202319010)) (lf 1810525) (lf 70926889525313) (lf 135802974158880)) (node (node (lf 15973351590) (lf 8707908134668730171440) (lf 15973351590) (lf 15973351590)) (lf 61029942616135) (lf 3293515) (lf 990868890009681932)) (node (lf 33539064438813) (lf 13503584177088541573198) (lf 9297996768450533867548) (lf 846758097832853524)))) (node (node (node (node (lf 2483200005) (lf 8117414150532183326740) (lf 2483200005) (lf 2483200005)) (lf 9298023808194401697964) (lf 70926084186217) (lf 8486511172588747358248)) (node (node (lf 51129505521685) (lf 891802890870751264) (lf 51129505521685) (lf 51129505521685)) (lf 101553901350691461298487368) (lf 16980599003) (lf 9150666042126304673878)) (node (node (lf 15637881001) (lf 7674737337554715590692) (lf 15637881001) (lf 15637881001)) (lf 1843415) (lf 3326221) (lf 1153019922709741616)) (node (node (lf 33538661720085) (lf 8781641074365243818044) (lf 33538661720085) (lf 33538661720085)) (lf 62129453998121) (lf 3260781) (lf 8560027917512914272268))) (node (node (node (lf 11544002701) (lf 8781713109969049321492) (lf 11544002701) (lf 11544002701)) (lf 15369674953) (lf 141303419363537) (lf 9298023798844391161900)) (node (node (lf 990895282651824268) (lf 1153018270220419104) (lf 990895282651824268) (lf 990895282651824268)) (lf 121510330785941) (lf 141304224653501) (lf 135799081533452)) (node (node (lf 7315365933) (lf 7305757426680649449520) (lf 7315365933) (lf 7315365933)) (lf 15101305041) (lf 3178789) (lf 1062963873282097232)) (node (node (lf 1515577) (lf 8707908146763358076998) (lf 1515577) (lf 1515577)) (lf 16846266603) (lf 6346382606463792283672) (lf 8560136003903971360780))) (node (node (node (lf 86321931657363) (lf 1044925280483049498) (lf 86321931657363) (lf 86321931657363)) (lf 48933703852103) (lf 2007251) (lf 9298023803242437673012)) (node (node (lf 88253503491431971867082756) (lf 114355115524128) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 66526426882073) (lf 70927023841393) (lf 1112519959240359948)) (node (node (lf 103915460010125) (lf 8117504237917893689392) (lf 103915460010125) (lf 103915460010125)) (lf 128108474425509) (lf 3277117) (lf 7305577262904345001996)) (node (node (lf 12617998514) (lf 8781713142954398154832) (lf 12617998514) (lf 12617998514)) (lf 139104127639725) (lf 7895981168451274506268) (lf 1062926485121859596))) (node (node (node (lf 1270064576834273307) (lf 1062958370958917658) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 876611) (lf 16443547829) (lf 8855446067257749012544)) (node (node (lf 1384615) (lf 1153049056546455584) (lf 1384615) (lf 1384615)) (lf 105181121531399715726917660) (lf 70926084087873) (lf 129754385448992)) (node (node (lf 11216124835161333661736) (lf 9445795912016963928112) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 131407143297191) (lf 3244369) (lf 1152998479010938892)) (node (lf 68723839311925) (lf 16175194347) (lf 8855301932278463594524) (lf 1071938082556821524))))) (node (node (node (node (node (lf 286725) (lf 990873288056242196) (lf 286725) (lf 286725)) (lf 68723570810925) (lf 1144046262788374758) (lf 8486529180390187106332)) (node (node (lf 18143888236557) (lf 1071971067906097178) (lf 18143888236557) (lf 18143888236557)) (lf 6241787981) (lf 2023655) (lf 9298194946625347829824)) (node (node (lf 1384489) (lf 792723700276658212) (lf 1384489) (lf 1384489)) (lf 139103053766813) (lf 9482770506747171700928) (lf 1112516662316040228)) (node (node (lf 16174686377) (lf 9445624781828193304636) (lf 16174686377) (lf 16174686377)) (lf 9076870067985174806694) (lf 3178845) (lf 936825693675978764))) (node (node (node (lf 1638552) (lf 8781541973183208931348) (lf 1638552) (lf 1638552)) (lf 70922862567457) (lf 62129722499121) (lf 7084360466799689891884)) (node (node (lf 51129237020685) (lf 1062939679260966944) (lf 51129237020685) (lf 51129237020685)) (lf 14430150867) (lf 9372081034554964132026) (lf 9372026976508780085344)) (node (node (lf 1342130966965354530) (lf 8117504231320823922724) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 1843297) (lf 3326229) (lf 1112503469786923068)) (node (node (lf 103915996881045) (lf 8781713131959281877052) (lf 103915996881045) (lf 103915996881045)) (lf 128108608659625) (lf 3244399) (lf 7674638245168773726220))) (node (node (node (lf 1204243) (lf 108856349032474) (lf 1204243) (lf 1204243)) (lf 1630279) (lf 132507057660081) (lf 9150593961442522431532)) (node (node (lf 10625756967207516209176) (lf 1044938474622779424) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 16443416725) (lf 9445872513900345000124) (lf 1112497969007476748)) (node (node (lf 33538393350157) (lf 8707709976285125509168) (lf 33538393350157) (lf 33538393350157)) (lf 15504023779) (lf 3195179) (lf 1153042462899437660)) (node (node (lf 16711622837) (lf 1044949469739286608) (lf 16711622837) (lf 16711622837)) (lf 110016824881924623630630988) (lf 8855473066865280729112) (lf 8117459182130410602508))) (node (node (node (lf 117108525703317) (lf 990888681219162138) (lf 117108525703317) (lf 117108525703317)) (lf 1646791) (lf 2056419) (lf 9298194940028278063156)) (node (node (lf 99517413499043) (lf 1153035862406725664) (lf 99517413499043) (lf 99517413499043)) (lf 6241869851) (lf 70927023808577) (lf 16576151578)) (node (node (lf 1062952877965025444) (lf 990888681219489840) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 130307766132901) (lf 3547567) (lf 8781316788803793485836)) (node (node (lf 35738222026805) (lf 1071984262045827160) (lf 35738222026805) (lf 35738222026805)) (lf 1135039063399416036) (lf 6862999529118679597084) (lf 9445723834631716569100)))) (node (node (node (node (lf 548883) (lf 7674584206371291693076) (lf 548883) (lf 548883)) (lf 95509714830349899919622172) (lf 62129856946225) (lf 9150666010240467468316)) (node (node (lf 33537051025429) (lf 1153042459476590618) (lf 33537051025429) (lf 33537051025429)) (lf 6241755149) (lf 1153058410315284712) (lf 9298276011418640646208)) (node (node (lf 15637749927) (lf 9445525689442251440164) (lf 15637749927) (lf 15637749927)) (lf 1135030266232520916) (lf 3227907) (lf 1112497971423395888)) (node (node (lf 483379) (lf 8707800054874742849596) (lf 483379) (lf 483379)) (lf 57731273498665) (lf 3342685) (lf 1062926485121400844))) (node (node (node (lf 1155085) (lf 8707800032884510294036) (lf 1155085) (lf 1155085)) (lf 106115557171377) (lf 70926083956785) (lf 8855274919476792344620)) (node (node (lf 121506572181645) (lf 891809487940616224) (lf 121506572181645) (lf 121506572181645)) (lf 14698569875) (lf 70926889361469) (lf 8855473108646722584676)) (node (node (lf 4094042157) (lf 9445669804630327558180) (lf 4094042157) (lf 4094042157)) (lf 70925010313297) (lf 3277083) (lf 1112518862949941308)) (node (node (lf 9002839869819446395028) (lf 8117504250012521594950) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9150666052578913616040) (lf 3391859) (lf 8707655913298387664908))) (node (node (node (lf 1220629) (lf 127550328406042) (lf 1220629) (lf 1220629)) (lf 98530627489893313900199942) (lf 9445818464107209818288) (lf 9372080991117006307372)) (node (node (lf 811043) (lf 936857579513495584) (lf 811043) (lf 811043)) (lf 14430134471) (lf 2089087) (lf 1112503466565697548)) (node (node (lf 59927477723149) (lf 891809489148756016) (lf 59927477723149) (lf 59927477723149)) (lf 15504007331) (lf 3326251) (lf 1153051258992459884)) (node (node (lf 12416524441) (lf 8560280156475442823248) (lf 12416524441) (lf 12416524441)) (lf 110016824868412175078228012) (lf 8855193845887406506012) (lf 936825694213242892))) (node (node (node (lf 954862087519248530) (lf 891816085010481178) (lf 954862087519248530) (lf 954862087519248530)) (lf 15638077641) (lf 16980582645) (lf 9150449853951027707962)) (node (node (lf 125905692598437) (lf 130849266401312) (lf 125905692598437) (lf 125905692598437)) (lf 16846135515) (lf 70926889590897) (lf 135800692178976)) (node (node (lf 1450151) (lf 8707854091473201627184) (lf 1450151) (lf 1450151)) (lf 15906676901) (lf 3162443) (lf 846753699786342412)) (node (node (lf 33539064504365) (lf 9445804943405474496604) (lf 33539064504365) (lf 33539064504365)) (lf 1135039063399366828) (lf 7084387479601361141788) (lf 8781713105571002810380)))) (node (node (node (node (lf 1327250) (lf 7674638249566820237332) (lf 1327250) (lf 1327250)) (lf 139101174472877) (lf 70926084202577) (lf 7084324435803647606824)) (node (node (lf 51131384569883) (lf 1153051255569743898) (lf 51131384569883) (lf 51131384569883)) (lf 7449731143) (lf 8523849851) (lf 8855446078252865290324)) (node (node (lf 15637749925) (lf 8707709969688055742500) (lf 15637749925) (lf 15637749925)) (lf 1135030266232471708) (lf 3244301) (lf 1112516663121346608)) (node (node (lf 1466515) (lf 1062952873400926268) (lf 1466515) (lf 1466515)) (lf 62129454227529) (lf 3228009) (lf 7305649320498383061004))) (node (node (node (lf 1278093) (lf 9445723839029763080212) (lf 1278093) (lf 1278093)) (lf 140750441906352) (lf 132507192107185) (lf 8486367059599694495788)) (node (node (lf 120956816359564) (lf 1044931877552914464) (lf 120956816359564) (lf 120956816359564)) (lf 51133264076821) (lf 139105067180221) (lf 9372081028500401651824)) (node (node (lf 3020201997) (lf 8781695104366632828964) (lf 3020201997) (lf 3020201997)) (lf 53332287299617) (lf 3211553) (lf 1153057307581481030)) (node (node (lf 2023609) (lf 9445669823322025230406) (lf 2023609) (lf 2023609)) (lf 909419) (lf 3416479) (lf 7674692288364302270476))) (node (node (node (lf 83418980732527781374738436) (lf 792723697592205338) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 126458200129735) (lf 2023669) (lf 9297996781644673400884)) (node (node (lf 1351717) (lf 1062958370958917664) (lf 1351717) (lf 1351717)) (lf 48934106603545) (lf 1153061709118619886) (lf 1044912087350706188)) (node (node (lf 103915728511117) (lf 8781541988576371720240) (lf 103915728511117) (lf 103915728511117)) (lf 59930430971941) (lf 3359031) (lf 6051198665889813790732)) (node (node (lf 4094124059) (lf 8707908152260916215888) (lf 4094124059) (lf 4094124059)) (lf 132507057873069) (lf 7084324429206577840156) (lf 8781587004781436207116))) (node (node (node (lf 12349284500) (lf 1153024867290284058) (lf 12349284500) (lf 12349284500)) (lf 745551) (lf 16980549861) (lf 8855392024062220468288)) (node (node (lf 1026919682362613922) (lf 1153042459476590624) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 105181121531399715726983244) (lf 70926621089889) (lf 135803645329440)) (node (node (lf 1450033) (lf 8781695110963702595632) (lf 1450033) (lf 1450033)) (lf 61029808365639) (lf 3342667) (lf 1044912086343434252)) (node (lf 68723570860077) (lf 13503584176538450182222) (lf 7896071240443822080028) (lf 891794094777647124)))) (node (node (node (node (lf 4764917767) (lf 9445579723841686962196) (lf 4764917767) (lf 4764917767)) (lf 9298023808193998979228) (lf 62129722695761) (lf 9150593959243499175976)) (node (node (lf 33537319477261) (lf 936838887815544864) (lf 33537319477261) (lf 33537319477261)) (lf 132506252353737) (lf 16980598971) (lf 9150612004428334268512)) (node (node (lf 8560118009301034123428) (lf 891802892078989348) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 2089185) (lf 3178773) (lf 1153057306105086000)) (node (node (lf 64324987297813) (lf 9445723861019995635772) (lf 64324987297813) (lf 64324987297813)) (lf 108807751488355205487820872) (lf 3309933) (lf 8707601870102859120652))) (node (node (node (lf 3288604685) (lf 9445795896623801139220) (lf 3288604685) (lf 3288604685)) (lf 1736904) (lf 141303419347177) (lf 9371810775139363586092)) (node (node (lf 990895282651824268) (lf 891816085010481184) (lf 990895282651824268) (lf 990895282651824268)) (lf 14295916693) (lf 141304224522429) (lf 1112479277309526028)) (node (node (lf 7315234829) (lf 7674692308155511570480) (lf 7315234829) (lf 7315234829)) (lf 17248821469) (lf 3227941) (lf 1112518864292118608)) (node (node (lf 4362543157) (lf 8781695123058330501190) (lf 4362543157) (lf 4362543157)) (lf 16040943843) (lf 6641602569237720039448) (lf 8781496932788888633356))) (node (node (node (lf 117108257235091) (lf 1062939679260966938) (lf 117108257235091) (lf 117108257235091)) (lf 57729796874311) (lf 2007219) (lf 8486511179185817124916)) (node (node (lf 88255274378863047984037892) (lf 990906273405468704) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 66526963769429) (lf 70927023841377) (lf 1153057303689166860)) (node (node (lf 130304812884133) (lf 8560226095687728234544) (lf 130304812884133) (lf 130304812884133)) (lf 15906676963) (lf 3309885) (lf 7674512144379207122956)) (node (node (lf 137451571470514) (lf 9445795929609149972560) (lf 137451571470514) (lf 137451571470514)) (lf 139104396091621) (lf 8264916049926136627228) (lf 1071933684510818316))) (node (node (node (lf 10404369013426366930962) (lf 114355115524122) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 876635) (lf 16443416757) (lf 9150593972437638709312)) (node (node (lf 15503532199) (lf 1071986461069115424) (lf 15503532199) (lf 15503532199)) (lf 105181121517887267174711324) (lf 141304224686305) (lf 135805524607008)) (node (node (lf 11879686313) (lf 7674737350748855124028) (lf 11879686313) (lf 11879686313)) (lf 9076870068535266394310) (lf 3260753) (lf 738667307118886924)) (node (lf 35738221912093) (lf 17114734831) (lf 9298023790048298139676) (lf 738671705165398036))))) (node (node (node (node (node (lf 155655) (lf 1044916484389994516) (lf 155655) (lf 155655)) (lf 68723570810909) (lf 1974385) (lf 9150611967044938924060)) (node (node (lf 33537319477275) (lf 1153035862406725658) (lf 33537319477275) (lf 33537319477275)) (lf 7315529805) (lf 2023639) (lf 9150666030031676768320)) (node (node (lf 57727649128485) (lf 8560081973902582349860) (lf 57727649128485) (lf 57727649128485)) (lf 123709890928797) (lf 9482770506746634698944) (lf 846775148047990832)) (node (node (lf 106114751766697) (lf 936852082492309564) (lf 106114751766697) (lf 106114751766697)) (lf 1908841) (lf 3195229) (lf 76971719786508))) (node (node (node (lf 1638568) (lf 936830092259754004) (lf 1638568) (lf 1638568)) (lf 70922862469153) (lf 70926084153425) (lf 8486313016404165951532)) (node (node (lf 51131384569877) (lf 1071946878649925664) (lf 51131384569877) (lf 51131384569877)) (lf 14698586323) (lf 2072701) (lf 9298276029010826690656)) (node (node (lf 163834346553378) (lf 8560226089090658467876) (lf 163834346553378) (lf 163834346553378)) (lf 53332555800657) (lf 3162395) (lf 990895284127760444)) (node (node (lf 6936804533563976614036) (lf 9445795918614033694780) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 132506789388457) (lf 3285391) (lf 792710506137124876))) (node (node (node (lf 1812111379) (lf 114354578259994) (lf 1812111379) (lf 1812111379)) (lf 47834058006599) (lf 9445818464107210014928) (lf 9150666019036560490540)) (node (node (lf 1335331) (lf 1062952873400696864) (lf 1335331) (lf 1335331)) (lf 1098999269653364884) (lf 9445872513899808129212) (lf 936825693676134412)) (node (node (lf 59927477755949) (lf 8781496952580097933360) (lf 59927477755949) (lf 59927477755949)) (lf 15772459235) (lf 3244331) (lf 1153057309057876060)) (node (node (lf 12953526441) (lf 1062963868517204048) (lf 12953526441) (lf 12953526441)) (lf 110016824881924623630630956) (lf 9150666008041444212760) (lf 8560181039900245147660))) (node (node (node (lf 117110136316053) (lf 1044931877552914458) (lf 117110136316053) (lf 117110136316053)) (lf 15638012103) (lf 2056403) (lf 9150666023434607001652)) (node (node (lf 125905692565667) (lf 120952453791776) (lf 125905692565667) (lf 125905692565667)) (lf 6107586587) (lf 70927023743073) (lf 135801497583642)) (node (node (lf 1062946280693858444) (lf 1044931877553242160) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 15638241445) (lf 3162439) (lf 76967961640972)) (node (node (lf 35738222026797) (lf 1153049056546455640) (lf 35738222026797) (lf 35738222026797)) (lf 1080994218402152620) (lf 7084360458003596869660) (lf 8707908114877520871436)))) (node (node (node (node (lf 548899) (lf 8560027921910960783380) (lf 548899) (lf 548899)) (lf 95509714830349899516968988) (lf 70926084202601) (lf 9298275991627431346204)) (node (node (lf 51129237069845) (lf 1062977062656868378) (lf 51129237069845) (lf 51129237069845)) (lf 7315496973) (lf 1153058410315284664) (lf 9372062987713613070400)) (node (node (lf 101716705222821) (lf 7305757420083579682852) (lf 101716705222821) (lf 101716705222821)) (lf 1008927827197329564) (lf 3318163) (lf 1112503468981616688)) (node (node (lf 1482931) (lf 8781587031169715273788) (lf 1482931) (lf 1482931)) (lf 66528037642343) (lf 3318163) (lf 1071933684510359564))) (node (node (node (lf 5167751181) (lf 8781587009179482718228) (lf 5167751181) (lf 5167751181)) (lf 141300197728433) (lf 132507192107241) (lf 9297996777246626889772)) (node (node (lf 121508719730837) (lf 936845484885409824) (lf 121508719730837) (lf 121508719730837)) (lf 981902380739747986) (lf 68726792364093) (lf 9150666050922397696102)) (node (node (lf 3288702989) (lf 1071946878650351652) (lf 3288702989) (lf 3288702989)) (lf 53332555735073) (lf 3293467) (lf 1153024870713393212)) (node (node (lf 9002857884217955877012) (lf 8560226107782356140102) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1925227) (lf 3252619) (lf 8781442889593360089100))) (node (node (node (lf 46732801155093) (lf 129749620097050) (lf 46732801155093) (lf 46732801155093)) (lf 98531217785703672605851654) (lf 9445818464106941382832) (lf 7084387492795500675124)) (node (node (lf 11208532131) (lf 108857557303328) (lf 11208532131) (lf 11208532131)) (lf 135254360342726) (lf 17249067259) (lf 135799081992204)) (node (node (lf 103915728511141) (lf 8117459201921619902512) (lf 103915728511141) (lf 103915728511141)) (lf 15772442787) (lf 3178801) (lf 1153057310131617900)) (node (node (lf 16711622825) (lf 8707854109065387671632) (lf 16711622825) (lf 16711622825)) (lf 110016824881924623227781164) (lf 9150341751067296202780) (lf 8117504218126684389388))) (node (node (node (lf 1253401) (lf 936852081955274778) (lf 1253401) (lf 1253401)) (lf 647245) (lf 16712114405) (lf 8855473085556978401338)) (node (node (lf 125906229469349) (lf 1044956066809085984) (lf 125906229469349) (lf 125906229469349)) (lf 1794259) (lf 70926889590881) (lf 135801497583648)) (node (node (lf 1958065) (lf 8781641067768174051376) (lf 1958065) (lf 1958065)) (lf 16443547813) (lf 3195211) (lf 891789696731136012)) (node (node (lf 33539064504349) (lf 8781713156148537688168) (lf 33539064504349) (lf 33539064504349)) (lf 1957999) (lf 8264979100320919928860) (lf 9445795892225754628108)))) (node (node (node (node (lf 1409392645) (lf 9445525680646158417940) (lf 1409392645) (lf 1409392645)) (lf 139100905906333) (lf 70926084202545) (lf 8855211866882985787432)) (node (node (lf 18143888187405) (lf 792723697592205344) (lf 18143888187405) (lf 18143888187405)) (lf 1712209) (lf 17114833147) (lf 8855473099850629562452)) (node (node (lf 12416589993) (lf 8781496945983028166692) (lf 12416589993) (lf 12416589993)) (lf 15101288663) (lf 3260685) (lf 1112518862144634928)) (node (node (lf 1482805) (lf 1071960072789884988) (lf 1482805) (lf 1482805)) (lf 66527500738601) (lf 3178861) (lf 7674584201973245181964))) (node (node (node (lf 1409165) (lf 8707908119275567382548) (lf 1409165) (lf 1409165)) (lf 140750441873584) (lf 141303419363561) (lf 8855301941074556616748)) (node (node (lf 120958896808084) (lf 1062946276330831904) (lf 120958896808084) (lf 120958896808084)) (lf 64327403610133) (lf 141304224719069) (lf 9372081032898448162936)) (node (node (lf 7315234853) (lf 9445777891021384646692) (lf 7315234853) (lf 7315234853)) (lf 70925010280481) (lf 3277089) (lf 135803645395024)) (node (node (lf 2023591) (lf 8707854103567829532742) (lf 2023591) (lf 2023591)) (lf 16040960235) (lf 3539325) (lf 846753701665669132))) (node (node (node (lf 83418980840616371656237074) (lf 891802890870751258) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 15436792007) (lf 2056437) (lf 8486367063997741006900)) (node (node (lf 29140078370853) (lf 1071965570347876384) (lf 29140078370853) (lf 29140078370853)) (lf 66526963769431) (lf 2105473) (lf 1112516660705427468)) (node (node (lf 130304812916909) (lf 9445624775231123537968) (lf 130304812916909) (lf 130304812916909)) (lf 64328477483045) (lf 3408183) (lf 6493920523659648335884)) (node (node (lf 4228341787) (lf 8781695128555888640080) (lf 4228341787) (lf 4228341787)) (lf 139104127639781) (lf 7379472334386467536924) (lf 9445669791436188024844))) (node (node (node (lf 1270046982634954770) (lf 936857579513495578) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 876623) (lf 16980549845) (lf 8855401031261475225664)) (node (node (lf 1026919682631049378) (lf 1062977062656868384) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 105180088500219139439820828) (lf 70926621089857) (lf 135804450734112)) (node (node (lf 4362477609) (lf 9445777897618454413360) (lf 4362477609) (lf 4362477609)) (lf 131407277777123) (lf 3178833) (lf 1062926485121351692)) (node (lf 35738221977645) (lf 132507192090855) (lf 8265006121918684200988) (lf 936830091722440724)))) (node (node (node (node (lf 4765048839) (lf 7674737328758622568468) (lf 4765048839) (lf 4765048839)) (lf 8523358271) (lf 62129722695729) (lf 9150620980841263448104)) (node (node (lf 51129505521677) (lf 90165859352608) (lf 51129505521677) (lf 51129505521677)) (lf 15034097864) (lf 17114816747) (lf 9150621011627589025888)) (node (node (lf 163831125213218) (lf 8707755005684329529380) (lf 163831125213218) (lf 163831125213218)) (lf 1794263) (lf 3195157) (lf 936852081955274803)) (node (node (lf 93091568025198314593337380) (lf 8707908141265799938108) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 108807456308923179341512744) (lf 3342701) (lf 8781388846397831544844))) (node (node (node (lf 5436088333) (lf 90162369658906) (lf 5436088333) (lf 5436088333)) (lf 1867976) (lf 132507057856721) (lf 7896161321232462676012)) (node (node (lf 4362346525) (lf 936852081955274784) (lf 4362346525) (lf 4362346525)) (lf 16443482325) (lf 139104664527037) (lf 1112485874379390988)) (node (node (lf 33538393350181) (lf 846773492874969136) (lf 33538393350181) (lf 33538393350181)) (lf 17248821457) (lf 3309861) (lf 1112519963803762768)) (node (node (lf 12953526453) (lf 8781713137456840015942) (lf 12953526453) (lf 12953526453)) (lf 16846282987) (lf 7822194189957278826520) (lf 9445579719443640451084))) (node (node (node (lf 117108525670547) (lf 1071946878649925658) (lf 117108525670547) (lf 117108525670547)) (lf 57730333745223) (lf 2056439) (lf 8855446060660679245876)) (node (node (lf 88255274414894044026257412) (lf 1044949469739221024) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 66526426865689) (lf 70927023841345) (lf 1112485874916261908)) (node (node (lf 130303739076749) (lf 8707800048277673082928) (lf 130303739076749) (lf 130303739076749)) (lf 130307497681061) (lf 3350935) (lf 8117234002149041668108)) (node (node (lf 137451571470514) (lf 9445804936808404729936) (lf 137451571470514) (lf 137451571470514)) (lf 132507057823917) (lf 8855211860285916020764) (lf 1152998479011446796))) (node (node (node (lf 1270064576834265106) (lf 990906273405468698) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 12175328519692063703106) (lf 1040503) (lf 9298167925027583557696)) (node (node (lf 1368227) (lf 1153051255569743904) (lf 1368227) (lf 1368227)) (lf 105181121531399715324264476) (lf 141304224555201) (lf 135805658841120)) (node (node (lf 12953460909) (lf 8117459208518689669180) (lf 12953460909) (lf 12953460909)) (lf 9076870068535266394278) (lf 3293521) (lf 792710503452639244)) (node (lf 68723839311917) (lf 140203773485287) (lf 9150593952646429409308) (lf 792714901499150356))))))
set_option maxRecDepth 524288 in
private def p18200 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ec4fd85588e770a4414a89db0e7a1cec54d459985d22a3c148827704de051c5518741079616642cd85b30b4e14d42a8855b15562ab65118aa895570884148820d03aa221c0bd8105004601bc062833710f91d0e14a8291110a29bc4174741852a0a4425384ab0e86277c3a08a9a9547051c547829104ee09bc47284ab0796165c2d88527108e288c5514aa788060a0a547c2910b3a2a3c550c03d0fa52a3e14889b784ee09bc0a389b70956297e1e585970b62149c54749b7807a1f5a2cec175046a09dc13788e111ca1e140a384ab044618dc1e584510b3a163c28c89b70122211a4dbc26f0062005c401826b148d21b60cb8295052226dc39e89db11c208844418087007a1f4c52f8a87105a129c53785270b621564096886c936f065c4db8aa104de09dc0a383cb0b36169c2ad85990b6615442cb85b10a4e0a5414882e9154a088455384d10646121c52f8aa9041a0754374817102f606e4082802303a2072453f85089553021c04c87f6954f288c417809914de2212552c29505221bd4471884714be2a8e401808d14dd2a860cb814704de09dc4db83cb0b2e16c4293829114f22a3e13a803d0ee2021c5364a798f0a211c048820e92ff0a54148897e936f26dc2538197028e0a5414882e9150e0c4404080ad105e2a3c44249b7832e129c14a8291150e25fe3ea803d11c5072e26881ca832f29e44db8983032e2a844bf84a9130a0cfc2db4aa1950229e2545c2f70a0f29842bc45038b3216cc2bc41cb8a0e140c0e5823294f326dc4be8043117926e619f8a40936f065c54589b714f22a844dc833f138126e653c819715162a844db84af067e26e228fc5b30a3d2a862db8a7895372a6c1864a9f857e0ae45414a9d81f605ca54dc2bf15330ae45444a9789a22a12290c5af0a412a460118075036605ca545ca7915030cec2db4a79832e129c53c8a8b13622a040a384ab15212a560708022952716c42994a91936a0ba419e8311010202b440f8877151f29bc546c52f0b1e152c52d4a8b832e2a2c02188d5095e2342545c293032e129c02188d511ae12ac54388d88a73157c29c42c3815a0c4c16182bb15132a0c1414a8785d20cf4268830d150b0c8c243856495070efc1de846a936f12ac25689b6950326c425789ac94f329cc02080430f0529560b485d48c6f05a431b486d83aa08320cbca5510da09bc13b8a551306065c01b81290796165c2d885430a4e00d4040827514b301e4005812094ab065c5388a55108a08840cb8a5914d229e443b4a7f87f60a0a53cc27704de21ec1e585990b6615440bd810514f129560cb8a6914aa29f61108a7494f707241194a7984d2009a53ac1d514cb296c10685430b62156252ac19714d2299452a4197832e1ecc01e88bc94cf09d4531ca5b0a96163c0ea852f00f5083e13a826f0b2e16742d8858f0a4e146403c80030061065e5318a6714ea16742c785190b36169c2ad85990b6615442cb85b10a8605d413b8a790f060884107817b02d2065c0828121018e0324079879494f309dc1378031000a048253bc073037129d613b826f0796295401e87c894e7233401e87c094e3020401a4a6f84ea28d2536c1d500f529ae466808710ed29a6094803694c7298c42280910f05299e0a381450f91146e2af851a94b329640218a55117a2114532c5970b62150c52d4a5f89a20ba4056833d061e297c19145378b4e14da531c09d010e1dba530c5b30b0d297e15d82ce94bb166c50b82fa94b709dc0ea812294b304b4098898294af028417d4a5584ee09bc46a88bd028e0f2a529c48709060c8a528c1d5119114b62d3852c949f09941294a4d9486162a525c195032600521bcc37904c6094a524ca49021a06e2524c11b00e600a2523c2c1047929160138025039a01d24fcc28f002e00c44fc83c89487163c2ce43f987f20a0a031c18f00c6070c0d54a4188760a8a51fc2bd08d528f63bf8093116515d62ba827e891f12042474a3b838e008a51cc5b30b31283e2408a0e946f07445074865813e219251ac04700f128ce03c89fb0a2116de134829e8acb0a9416745638ac615942db43dd88ea0f72518c0a70ee506be0c781ae87bb0f74261481b811e1d9a3f9c7f30126206a2dac3450701154e2da85528fe3027c3f84a2f8126021440241a9831e06a20d6c18f035928b609a81370f59132e484813d0f25069e0c781a6898f132c22b84c683b706440ed456188ee13222aac1b10aaa1582248c481092128ae2428101069a0dfa514c45708ce0b1a352c6810d4a13dc35446b18d0e1ac426f86b2944f019401a4231846206e2512c15f006d288e056803494431204249c1cf0925164e2cc85b30b25287e0a88036943b03f41c14a1b83a2124a248c1d1092111be237848c93eb009c01281cd13e928662d885428a2f145c50bc5a70b11143e287854a942b0edc141453f8b1e14fa509c2ef08d515162d9854494230ed40904a0f88da123a08cc119004d283601380251417073408e4a09839208da2d6c5b50b59159e2d88566940f10341e445b987660f222aac5b90aa9281608880269407150c2d885109403045401349ff88660a82222c445054127f61b683e693f716c429349f98b3a163c28c453d8b5e14f24fbc3550791016e02d801493eb121407e81b893e7072403a438987120e3431049f181fa0dfa070c0e10029) (ReplayFast.packedGroup 6 0x10e6470842311c90b3e24380810aca0c3a107c8cd14fa21da0cbc197136210b44e04197884610944da4145828a26c414989be828b103421289b280ff083c040814500fe065c14a8035010210e41fc82e906760c3c4dc831108ee0b3c26144398f7a2324042887287f30cfc3c0876d01121ee219fc33f010a027c438433f9186024c42142478b66144a107c07f032e051452e833f137205d411a84490872083c14e8247118e1cb44d3899f132a089c12f84890ce2286c249802a848f04c4224829d064a0cfc0ba89b9046a131c1fc8027004a05c40e684ab0966089c254824689671cbc39881b889571c9c39481b8889309a415043f984ee09d413783f8867f0a544cd89a502ea23242db833f046a26a4263822709520c6c2d343f991861a1446584a911850c5e25783ca83bf0d4c07a414580fe065c14a81450102077c19d831683bf077c0408317806a0a7e14f809d010e02843b9429f853e02a404a8766853f1e24048884a83bf02041748311061e11dc14f8a970986117c23384d303bd0b3e2698a84853f0a7c04e808701321de451187fa853f0a7c3c78a2310160234428429f812221420efc2cf06450516224807f028a0a7c0cb8175137208d4263820f06320c6c0ef82210b4e0fe418b84ad1116076c0ea8a7f0cd50c5e19281750e9a1d3c4f5889510da00dc0b8831710790fe625584af07f110ee13b827504de12bc34243f984420c9444689e110da20d401b87470e8a05d41fbc171062f06e44db816483bf26e42638175046a077c47f88f1044612b412341df9372131c0ba823504ee09bc0a385270796165c12385b10446150c0ef42478d1229fc14e83170ce6091c33c43dd8902286a107c5b700fd077e52d8852828b077c107829f00fe0514110812d00fe05d405c8589046a29520a2c17511e21e340a280b90b1208d426388ff044612b42fe41df825a05d403f829f041e077c374823504420cec17486370e960fe401e83f70fdd077e03f833b041e0a7c0ba878d028a213c0ef823511fe088c31b874b094e29d20efc84f0df62a1c21d84b303be05a40ea862c841f0a7c03f820f07ba08840a381750172162411a84c70bfa12ac257803d0fc90fde14183bf02d2130c318863d08da138c31c43dd80fe0cec174820f0442051c14f81750dd208d431b84390e9600f40b4863105060fe41df83f70c7a130c1ee863508da18cc31c84e307161faa3a5c2e906220c3405982bb07f21d262a583228dd30cec52041dd83220772107c147053e01fc0ba827704de112405c8589046a131c29385fd0796088c429820f0f21162621d81690bbd149e25584af11e9112614f807f06760ba453f82a2853f01fc0cb829502ea29742c485270e961d2401a80b704d20a7c1508027067e29242244527852a05d429382210b6e0a5418d833f046a131c4f685a78d1219e414e82470ce5149e0a3827704ea09bc47984af10a20f2c2cb85b10a4e294403d45898dd2051c52f814704ee09d413787e3095e0f2c2cd85a70b120bec01e832b0fb9297e13b826f0f1e23cc2578851041e0f2a52eca8100fd27b625584af13d91f8e01e87e28dd323f401e87ec8b3b29d4374454b890e0b3a161c2a508d501fe0cb829100fe2634098859d032e0a4403f88bf058629742a5898894bb0224437454b852222fc43780830a950b0e2ce819700fe0b0c1488295131e1c94390817502e206e4513c037006a059405b89b7822617ee0398022886f10dc2fd42c380fe065c148886f0b3a263413b826f0586129c1e585970b62149c537854b94462062161c59d032e0a4403f82e910de0a544c7898d0e4a1c840ba827704de0b0c40c8a6f0a4e14bc2d8858f0b2e152c1e48353006e05c40b281b90226048401180c7038603d2342ca5d079517ee24585048b3b065c148807f049322fc01e87b480ff065c148824900fe220c09688e1139e0284533455b8a5e14ce2c7854b02450926124807f032e16741488533010e028443f45338442051c148827704ea09bc2fd85330796166c2d3855b0b1208342fa82fb0656075443e45338442051c0ba8275094e12ac25789d310fe17d403d85270b62165c2a785330d0a273421b81cb064a03140378023020a05ea342c27704de0f241a98355124a090c01a8037016e289c02f8a948bf7051c14a829104ee09d413789d1095e0f2c2cd85a70b120bec19589c88bf3075444345f583aa21fa2cec14700fe065c148827704ea09bc46e84af0796165c2d88527108e02545364599952601f2124c197052201fc1248aa1032e0a4403f824904ee09bc0a38599095e297a2ccc03d0f9d092613b826f11c223740a384af14f20f2a03fc9b7032e16642ce8325052201fc1108249138e11340438882889b0a44511888310da20b2124c1970b3216744db807f05222ab40cb85990b3a26dc0ba823500fe088417482950522113418d86850bf617d4141824907ee17e2342c325052202b41848aa309561a2433c828304920fdc3424aa3939620c4436888680ff0a4413b827504de2384472814709560f2c2cb85b10a4e150c547884700fe2a4e0058124951f075442349b7867a1662436ca6f00e2149c54980c48b3b0cf4148859d15420a4419e89b70b3911364ef844d095617ec18486888b33065c43682910b322384110812d05220ba413a8883010e1cec25381d5041a)) (q (ReplayFast.packedGroup 6 0x1d14024801501fe034a0a5c7b5029622fa2ebc5fb0371052e0a588f4841f0ec4503414b8e7603243da873b003204d40188a0310790436086820e828b206443780b312fa21b439d87b50e421c943a7898902961d3411f898b0ce20f640a281350bad052e3da828d0e7600644c6814b00622234288474f808e1ed439d8019117e1c84392823f047a261c23c82b1057201c402a85210a2a1d3c14782e90ff62632436c0470f6a1cec00c88bf12fe261c4c4807110d925fe3da87210e4a25fc3a7828f131a1a141218995857e0ae43a286e88e9f1ed439d80190e9d25fe45f898700e209ac02387b50e76006406a87210e4a1454290805505620ba4121831305061a141a3847506e123d601e893c911727d4129473b92221ed445f87210e4a00f449e856911ea1ed445f803d0e7624f2157c2af08d506ae0e181aa8e77206443780470f6a22fc04b80170ad201bc4c3873b131221b614682e5056a0cac17b80550a4b14942c6473b8f6a22fc40c8097002e281439d898d051e222c436803091ff05c40dc48f580e609da44ac2ab0a9522364fd85a985ca16a2445c13d0f6921b6135898b07e61ed439087250a32290c287888b06ee0db41b0898d02360a0c1d7886d00920054063813d0241222e28a852110de261c1f988bf103202cc038804700aa0ac4174830f0626090c141833d09320db4261487385d20c32436c3af06da263414783530e421c94541898f081204f41e440e981d2005241ec16f1422263a2b6c2950ad920d60a980f88ff71d1414147e5856a1f923f7c04700a91f96038805489370db424d41d986da0dda0bcc1d703b205e23f1c15f00751d3e09a8030891f11cc247474d86c608fa3a5c1c103511d1e14a837304951d161dd83b908d51d0e23e81a88e8311ec0d7473b82a60db41f9811101f206ac0e180228e530ed4286472787ce0fac25c844e8df70edc374c2e90505123e0e2848e8d0b0d741b4823b02360c4c1eb82828cf3022c51a449b876e054c24d46738a1e148a338c23f047a0a0c1ae8369054e0bc42354637852a0ed412c826b1316104c1b9863387e2168c2d285450a4e2844127c009049d18c625c83e48c5b09942fcc36d047d17d60ac80368b6b101c1f245b386da090a24dc43507cd0e8624d8282873b0da41f58477048503661d080d9073916c623b84c48b5f0aa402545ad89a20c8a2d4c047011e01e22d3c4a303b9168606481208b3b08f42cac47906e11646090854d0ae90d4606883508b1f0b9403d4589814a005c018458786c20dbc235458384ea0fc22b8c9fb05ca15c403c457393f60b9403e8571801a13522b7c04700f915b61b9824e8ad7093c1f882750ad515a6088802286ef0b04121435b84c6291a1a8c35b06ee0d42085c10b022e06e22b2c0090241112600b84488abf04ac516455d811628ba125c2390495093e11c824e87130e2c1c4419f8316067a126c239049915362af854c8a83157c2a045318abe14c2292c55f0a4914362d9850c802316cc00845578b1e15721a1c5af0685124e2d784928a6b16bc2ca45298b5e160a293c5af0ad113562d884d48a2716c42d043438b220d0a13fc57104fd14362b7827e8a1715cc13f44d58ada09fa0d8c55703610046285801089271434008448d890228da245c4850b6911be240846e83c3121450e419183220782229c48309a90656240848c8097065402541ab831e06aa1c0c48507010e16242838486fb12141be444d890a27c21bfc48506fd0e0e242838281a7064c06944498116011c51980308873099401343f3857e0b3e1b7824282370bb408d429984ca009213bc16d037109d62c785a884930ecc09e89f883970ec41f9419786162a6a0a2c25d04be261a043c475098501fe043814500fe26342118991083e262c390897d052a263c0b887250372122c124840702ea289c4be8295131e134419e8509039228ea0bcc1b108a616b42ab414580fe0a44212898282370bac235408780fe046c0cb82910872051404e80870132028422487f71446144a0a2c07f0236065c148814508720884249414580fe046c0cb829108720a442938513044200f42248a23028a0c9422684231545051617484a70e821cea08dc179053212a403f8145053204b40bc81cb064a09dc1108275059e16740b8811a84eb09d4531887f095e220a0e5c07f080e051414c812d02f205d40e584a704ee0884167859d02e2046c195852882370884096827504de0bec2c585870b1e16cc2ae8535041a0314037802303aa220c375841f0372046c4404543949a0f32294ca7510f90b3e43f85f514c909de13a8a63108d051614c817900fe051414a89d111c6276c0508221028e12bc53a8884841f046c0dc417985d20cf429484d106460b3c19e82e90a521344191848702ea01fc20381cb094e0a64096820f02f209dc2ce803702e205940dc8113004607240e8850884ef09dc1108a8f0ab62a92259c50f0a5d05e62538179096600f453a87708a53083c14a829911c6276c2948087110914a614a8885028e25fc5118a8d0e85083e14c833d00fe101c0ba8145025a072c2538a6b041d0a6614c807e8a4f12b425789dc8a27273c21189d2896729d442344ab8b6614a2254c4a9012a028442344a991ba021c43f444d852211344e34493825a124c2118a751105124e44385f914c911263e984230fad) (ReplayFast.packedGroup 6 0x121c12b499185261054199829a930b0a4c14888d6929323bc052880692330a4c208829a8c4704d44934185830a03e2087c10f0c45232e08980228e0715342c04623834203e22c4c22d031108ae26f822a8ae702542b941e98c4607a21d2c2870e0504960078124869f0d3c1d2444d851a16221a8c3bd06a10e9625083c0868b0d141d2844c90eb0d9c120481d8ce6014a3f7c265047d1efe134823e8e63107c1e4472f82c200da0a8c72f0e6205444c8843584d203ea1d3c33b054505661d382a082a30544465411984d604620a8c151007e1efa0a8c43504d205140a88287134e232c2fa87ee82a305644ce843504d205141328985052209640a885790535056621a899904d2051419a88ca82a3267401b8129006a020421a8269028a09ac4d1887502b220740238a390956232c02189490bea054403c89a7123209f44fb499d886a09a40a2826b146505664cc887514462674172843504d209940a2898511960a1419382390522010c4a4816f02b226a2519c9a3085610744a485f5134d28be15a82f68fdf010c4a44159806e04a40ac89a7076a102c38185970aee0f2414d835304b208fa2b1c53d0a8d057e0af83ea8963020c3f7447188e20652180c2b906022a2224ac265047911ee12e856c886b1cbc39880fa8457125421a822a87f30a7c1fc447388fa019c0d544358ac612c21f4c46d0329071625e821a80fb28644fd8123023e09f4005807c835b10d41f440ef838211ec07781ac8353071423981a8944f04f450ec28f006103ee0128027148a01cc07d81b8821b04340134a1b88e212420e6c1cd0371281e0d0811301e527fe058803a93eb032450849f182b600da4f6c2e503aa266a01dc15b007527ae1da8122834f070c0d349e1876a032409a83f104f604822b9c1d5076a15ca283c50705f520f641e829a93a728ac12945ab838603e21bec3f104f715342d54279868a0df2092c279001a09ec4e981d50a5e143c09249d383aa025403e49c186d60d7c235443f887e0a8213fc3b30276075413f850b0a5a143c03e800b12fd00e60b0803893730b940448078933727ec03d498b8a060f224c3c26b047d1b86370898b105d209604f85b78b6e00c2370c291104a1b842fd497d89760fb249bc22d021e062240cc2e9067a2062499c03f10151866244861880d7004c0354913802603d2327c0b10075017602e80148c57161c121462383fa080c0f9864e83df188c0f485d103ca17520f4c62303d207bc31243e982a60fa2311c5d30c4607e4315462f827a04ec3d043cf879e18ec31481e50c5d0f3e1e7862b03e218921e7c1eb03f6188a1e3c3c704e60f3a483c52d0af9228e21883e890b70a0421883e48c130e4c304480f85021c16242848308091c0e1d8829309a916de28b82f6841b083445185b7120e010c4c589268b6f16dc381820d006e00d40aa80b68e07228c38287030f3600fc493826912f916de4078927126e16da407c8a3041a203c4c3803f00861e6c4838035006e17d405881291266216c48983b3131f011c0ea855b8ab601da49bc8a30676249c01f80430f36241c01a80370bea02c4499885b1226075419e81db126e06040bf8421044a19aa4c5c269148924c628d85aa8aaf09a44ff420d9146262c5118931130e263c49980350bea00dc05589070252244c42d804304420b9449381d500f614bc2878557024608341da84ad126a26e449b498f93160f0c38287030296263601b8035015605924c5c7050e061e6c451803d0296241a4c4c5110061261e4518a710f36021442d497f876604924bec10b004d126600a8a4b01fe06e21d0c499074108ae26f821f04550fa61db83e8927b129c1864315861e0c5417184a7122313542cb83ca91eb114c19148bf876e0f92446c33d0b59222e1628a3e8623129c188486f88d20f02436c3bb07720afc15c846a907b13542bb4835826e0a1c20e83b306aa0f2406e85418a82167a40cc4b906191ed61b6883481bb032406e474f85ca14323a6c03f02891cee1a2825282fb0cf4188414582fa02040a24109822604240dc47258b06142a0a2c035028905f60a2817d00691c861d985750a62153452c417d8e4a1c840be8145029624f40568989117e261c195873b037201cc012802304d6071c0e7898b0e9a26340b983b705060bc4177871f06320c8412182c500be11ac00a834d080a10c44c88227091219f23a6c725028a1c840be873b0372052c05683c3144d1cee07f80fb00b6008a394c2950e511c8e255854514b11c7e17882ef068519c61d981310792290c285463785e20a0a2aac3b30a19124e135874c88070ecc090417d828a05f41aec0b7006908a62aa822886870d741b4846a8567285c13f417d8e4217ec437898712fa20640be8a4504d6262c0a28037025200d449e89870e421c9417482830c6e263c1db817108060fec4c681650372107c1f981131506008c15c849113e6090c073801505560c8c184833d13221224358417d808e22fc0388239028a1c7c3918a1f006e244409481590036263406483b302de20f40be898f0a8e15240138521092614b4135805500a6007c00e807713160adc159819902f20d541b98342828b051439085fb84ca222a0a5c277021617ea0a2c7b5117e0514042886e828b1cec06a87b50e421c940a2814b051e0a344c6898906ee0da41ae811b0506))) (q (q (ReplayFast.packedGroup 6 0xdcc208825d007e229456883b5113e0fc413a810b0afe280c4c888a887370e5406e8311023224a4406889d012e249c1b9824502de05b45678383124609dc0858a030046162449681d109120cdc34f860b06820c64183828307a2090a1cac13501b908be24480d78cc6035c30f40ef8bf626ba06ec1190bf6037414980ef045e1e543cd825d08220dcc1da826f95c20fc2117c0ef01ba0c4408c85fb045e09bc3ad87830f860ed42d08261066a1524287852d0afe246413889a90edd09be2088293043d08be2fd87e70ec21e2c3e387d9076a16842a4852d045e09c44d48774845f0ed42d0850f0afe096c3c58335019208e4149859105361fac08587750ff20b943f040ef81ba03bc2fd8119041a2b9c144825d007e1ff400b81e1156220fa077c0dd062204640778019051217ec117803f1002235446789f504c2143c28c857f089a00c44c888d101022b5446c422f807e234a077c1190622037414980ef0453104410fc37306f90876224808b04fa24c2077c019051200fc47b880711d20ed42d0825b0a1e14642bf80311322020405188fb118a110c25d8157140625f411780ef0439037606e879702321f4418887d30f0a1d742fd87c106e60a541da85a10f9a151c2a2807104be148429385a30ada0fc4003840f15ba1f5c0a2810b1405037608c80dd124e17ec48d8373052a22744068097002e0c4449483b51246097c0f0844d00622494138810b10b21fe4391892d0b46103c1f841e1876a1464288850f0ace159206ec31101ba0e6a0ccc1e10706062e569802281bb17ec311826f04e209cc14680dd119a207c2d085490a5a05d64d4887681bb0dcc06e88e111ba16842a285a307e2103c1ca88e481bb0dcc00c85a10a8e15242a285210a7a149c29685370b460fc41fa840f01ba1d1c2b68007003e00740ba883110520e544164175803205d404b89a910fa11fc0388add00a601540c5819905a2031410f82288c4700643118803076a168428785190062022c423462380320ed42d0850f0a322aac018439b8232237c415801902de188c13882730b42152429689a911010df61da837d13e90e5608587f881bb0e541cd80dc862304641d885fb086a0c4409b8adf05260a1c205813d0f2a1df43cd825d06e61e642c1c9190b0615fa3ccc3350f312b7e09e8796862317ec08c8311041a2b7c572879506e6097420483b115c52ba6004856c95cb17ec572826104ba2472572cae515cf00fc44d4ae588120ec41b98ae395422b862d185a50a8a149c2b2c5650ad92b7e3cb889d101a246c1478017012e00c428c8ad984ea1c0e20483b1052a0dcc1f843118232042c013826506220d541d88ad9050e1c0c55b4ad986aa10241d88ad90f8227d414a837306f92b66147894987921c0e2cb8a190b410c46013826504b20f0c56c8293050e102c18887d90e061e2a188c40b050e0a4c1d88019007e234c11c80c913ea16442878a1905c614642bf859700620a6c55c808112920c941884ad98fa2006456c4931806224c41f84add8036026456e481d803627d404c819b008e2072381c33513ea1c0c14d4add8336014a563c19b01bd16260ab858890e304dc06e46c3896601da360c1330f6508c6221812914060624361823102661b02361c1330d851fe650184b902fb02cc0be47eb882210543f547f3935212cc2d040a9811621c2048c7f3012202a43fc41df818e077a501c1571405210e04580a310851bb601f86ec9407110c56346239056237c49389d70c46025c0188a0313e92b664ea882b11be249c04b8a27140629223facad9012e02143fa4adb813e20a2300c5f70c02137c3014ad9908a022c4004ad783f6178a56ac4b902f92b4e0d9807495a304e409a8898959f04e40a249e791d20ce44f3497d82ae25f2256c4ad05fd2b3626083ea9597074403a455d8aba0512564c09700612b1e1178188958b12f40594a6586a6043a005c1d512fe002c03b448388aa117c2418a649587129c10d410f829e043a560ca1705f92afe199842105352af60518030957712442844ab98762102c1e54ab78762102c1e4498983aa024403e898890e70cec4394ab583aa01f2559c0c702412ac60458030955f103420f89d6955b034400a4aab812e02143fb4aa582060e0a550c29315412a8e129810302e527ae0ea89ea95430ec41f843c7949a0f1a549c50305352a3e1728910951b0ed40648590951312bc04a82fa950b07542e9427f85ca09fa53fc22311c913561d8829509a929f61d882950a1927b604a89ec94f30cd4197896491cf239c25788c094eb066c06d4a71876604c41e5417d85d205f2269c33d0619129626984a494d70c8c192829a94cb1324282406980e601a21d2c2e5074926764ce829a94c7134419e850894bf15142014a5d831e064c07a4a5b8162059252cc373146d29563b189a90eed068e0e9812680d3068c034469384f21a4a528c0af061d29261d981370b412906172809504fd28fe20e840b12e925de20e842112ed27be20c842b13dd28de1da83f0946b004c07949b7936e06e2519c1430766269a18bc147062d16e609885b89353020c51a49a78a1e16824d1c2e5134524461d8840d1221268e04482f6933b0e942bb499980861e8a3f8c5130b2d157604e80a310050cfe2ae833f012e0294425433f8aba1fc43fc429f805a0a7c19f4257890a) (ReplayFast.packedGroup 6 0x53c5598a0682170d4c4fc40d9802e2b22008c16f0022036437f801101b205bc11686db021600fc39f40d9845a0464008825708c611840db81a30526072c35e86bb0d8a1b5c1b9841104ba1ae40698015076a0df4022804b07e204dc06c85a30b4a1b6436784ab0a4e0cd424489b904961b7436882d308860cf41608694845b0464008846308c211540db85f5006a0dc40698243002a017c02541cb8346004412b81cb007e1bca0e5c1a300221bb40d181cb08220dcc14989e08397068c08c8011007e1be20d1c10b0232004412b846108aa06dc38087330e72068c36685f5006a0dc439e80d30486005402f822c8347004408586f50e0211840db80190dd6034c0428015026a27d402285490a1e14b428c807904e200c2085c1190022118422a82690f7e11141b84011949600440b7810b0396068c08c85fb137a24843e585f5006e26fc0948231850e0ecc20e83551291072e0e5810b002205bc2fd803f11ad072e0858011034705bc0abc5fb086a26ca085c4350296042a0aac25d022f0a1c1ca410b84620464008816f0216204437088390eca20bc405825d0bea00dc41d812910660a1c0e5410b846200440b7810b04e209cc0aa8375050e09dc1378117004607240e181570bea00dc47e81290fe5055e3c787ed135203241e8852f02ae143c0d1839a82ab24ac3cf82870bea24e2085c231023200440b7810b12561e7c49a88a7125e0a442fa8035006e097419a8939010204a40aa885f083a245c14d81d5045f01f42bb410b86ea0c4408c816f0fba22244f285f5006e09dc4f481550216076c20e89970302008c0cd81d5045d0c46148811902de096c1ee85f5006a00dc040812902aa0fd413788fd134a011c18843f58192006c1d983f508fe23e44648355083a066c06f8541079111fe02380c9066a01c41ca89a103aa2b74339897e87eb214444881cb866a072a1eec11902de1fa43c78779066a020c0238277022e008c0e481c3072a1fb41e881570b120e6c20381d30536241c03b43d18ef21e3c04187bd0166076c0cd81d50bc90e5609b81ca86eb05bc3ea88e3110a00dc0238083025205544e48145062301c40ea8add00fa1472137c7790bea224a118c01102de08c4495803f114d08c6008816f046200640b7831111c60a24428808b04dd0c460b7831104e209cc1448885026a1fca188c097007e00640b7888504df04d401884490a3209f44d34231926620ba0e5c3b306aa10744c5829a8023292c00841a7806a0094032823c8023052c0084175896615ba077c5fb0eb503762fd881e802310d406e80110bea04640b780ef02ea24a420880370bf6055448f891506e621740ed819903020754337417581de102406e8011006a00dc2fd8081025205540ba83d1113624744878293050e098419a829b0af212ac2a2800b10ad05d60088037025203bc20483b1052a0dcc522825904dd03be06e81190419037621a81190022037407785f502ea00dc2fd81551362208c4c184110336072c43d41758232004406e80ef081200dc2fd812902aa042c0ed81810046069c0ba8801117a21140cd81d50ca505d61aa8409076229242a48a190a5a165c1e48271050e05d440f40ef8bea03bc2fd89ba81df03bc20580370bf605544108981033609dc43c810b03b606040ea8023045f070c32940dd802217d408c816f048a0a5401b812902aa03741b9822d0216076c0cc8023034e0df4208882d028a220c0cd81d50ca108b61b9803702aa00d412285f502de10241aa80b70332060417482830d5a0d1c1e0845706e10376008803702aa04a42fa811901ba23dc41b899f13c601c440e888e81bb004401b81550232037446f8807118a102c0cd884d0397042c0ed818103aa008c0d3865281bb004401b8155052a046413b8a45021606040bf8259004601bc0e881cb081620ac524867301b9072e52485470a1e1514290857f0b46072c266822d01ba20aa116c28705360c9419a850913cd03760a28881008e2b72008c43502320e5400887970eaa1df43cd85fb0f2a0dcc12e879908220a4c1da83f10b4609d4255857f053609c44d4876880230e5400880dd0bf61e0a06ec395002203741888277021617ec11640d987e2036429a85a4845b04a43e486c10eb61dbc11683b50192011c041802303860e6c0e986c3024d06762fd87c081af17ec3e3401182320c4406e839502da08bc008825d08220dcc14a80d70f1a1e1c1da83f10b4a14d406c84890f22042c11840d7848a05bc0b68383045e004412e841106e60a54094819d04ee042c118802307ba01bc0e181c901ae0ed4064813307e2168c2d2851f0a8a149c09387470ada074c003839b00021d641ba87b68737086c10c84c101690dd624482d30ef6020c02a419d84ba10441b982950fb61d8c1da833507e2168c13a84ab0afe0a6c3bb82711351004611787e70f161b543698761025205b41da80c902661f643dd833504b601c413b810b04621dd40dd822d00461fac04181c3002209c414289a90fc214bc260850f0346086a008c04701920ed400d829504720a6c2bc857f0a3e12ac394801104ea014c03b82e7003e00741f8819d06ea05e2117c7d30fa20dcc122816f02da0e0c3e68277021608c401187d703a2070c1174395872a0e6c1e885fb15cd0f462fd891a87370e5406e831107360a2414a8119041a)) (q (ReplayFast.packedGroup 6 0x72087c263140103e6233886e81e70d2c1bf40ef864e0a6a06ec8c504fe213206cc0af148e1a141bb40c387e6090c1a98361078a046c49e406f897a0ba4269402f814e007625782fe802300bc00e816f00222814134873f143e1b6c01f86fe805f00740088a0502de00bc0378265143e235c01f87ca80df00bc00e816f1496055a017c01d002204442b4816f005e292c50f806f045a1fb2037c06f0022292c017801d0ad204440b7827703861ed401f88fc80df00bc00e8011022215a40b78a4b086a08b44ed402f803a00440b78a4b143e01bc017814b0ec900be0178291050e00740b781190022287c03787e9083a281412c878f0fba0cd414d85790a8a12ac51c83b3149615a408882770ef207240e18047010601dc0ea87bd029e030a037c011149604640178287003a05bc09e8277029600fc47c880b10a2107400b808b1312092453288c8805f0074008816f149610d450f88e30faa0ecc1478277029622144178aab01b1007600e8257002228141348a1f005e1b14379803f0e6500be0088569022200740da8a0500ea054c50f8269005e1cf437e803f0db100be14a801d0022281450f8269023209640378287081600bc35d86cf0dae0cd406bc373053615fc13a8aa0805f00445028259003a04641348a1f00de102c01f86f906e600ba037c7390d9a0dcc204802f827a007e1d8829507e2168c2d285450a4e093c201401d802204442b4802f1496287c00f801d045a1e3200ec02f0022287c00f83b5003a04643c58411140a09943c18373149604442b4828704ee07240e18aa10b4628e42a281a3025204ec0618780803f004450f8a051496099401781110ad2007c037822d0f9101be525814b003a01bc2088373003e004450f8a4b052600bc088856901ae09c413983f10b4612ac13b81c30f6a295206bc01d08220dcc00f8011143e28145258293005e0964088856904ee070c3da87db076a0cd42c1406f803e004450f8a4b023200bc0888569045a1f9a00fca4b029605bc0088569140a0964017801d0232099450f801f1496035c3e180ef00de0a1c19a89190af2151451c840b0762044413b81c90386068c061813b0f65030e07980f9018e0d4c09383c503a62b0a037c287066a24642bd85290af228e403781110252053c55c8ab70f6612bc1a980990f8a090c158847305c203d41c583971456186c18385ca803f292c0a5802f003a04640088a0504ca287c00f80c306e608e4143840b07620f0c525829304b204442b4816f1542169413a85270afe1d1c14d82c9064a0ce419a872504ee1f7c171832303860a0c26780f301a20f02061c373050e102c0088a0504b205bc0b6818102fe2a841c1868304ea030c2bf8918803f08e400e828708160f0c0088a1f140a292c08c8293052e00bc2b48259022205bc3ec8761066a0a6c2bc85770956007c13b87750392070c0238083074a01dc0c487e103a6075422381c50f75007e1498287081600445028259053615e451c8119143e15a40888129029e2ae43dd84af0fc20fcc0d581a2803b00bc008801d149610d450f8784803b00bc00881110ad200745258435143e08b43e9401d805e00445258435143e0674525814b023200bc52584350022287c3e884090f9a0ec43ae8373052a1b2c36380110ad201bc502825901aa09dc3b881bb008e020c1f885a30b4a147c255852700ee15b40eb81d50002007c00e81b100aa014c2a982b7033d00be00881110ad22814087826514960374017822d11a900be525814b00222814132810f01ba04f4017811911a610445258289052604442b48801002e09dc42287f50386074410e824907120d4c0c08184834728e42a28ab703be100a087c02f05120a4c008856900de281412c81111496043c06e81a306e6104413b81c30f6a213c47583b507e2168c2d282750a3e149c2bf87471232052c404804701160b4400b80548347292c08c8011022215a411688f6826f1d14566410f9496052c06e802f08160ec40088a0514960464144829304b204f413b810f100e0dcc1f885a30b4a15142938ae90805043e00885690386072409e83b10786046411c8a0504b205bc00b810f06e607843928a2705c602044218283029e281c1a78218821f005c09e884d011626241248a651189037601f802f802204442b48a05005e0994525843501ba08b44d840dd80222814132802f149610d41da828f04ee052c43b87f501ba036600b8136805f00bc525814a805f0364147810f0022281452584350ad20964088827703861ed4147827304e220b444186790a5e14ac28785270ada00240178120821f292c21a8119002204442b4822d13a9036600881110ad2292c21a80d9076a09dc0a588470386200c0458017026e1ed447040d98346292c0e5810f029603620a9c5b302a60db403380f8821f072c1da81a306e600445028a4b086a046414a823902de04a409c814504ee043c49b836d0476101c223872511060b8c17289cf097a134a06cca4b086a00445028259022215a413b81c303c203643da882c845b09dc0a9836d0b55072e0d18a4b027a052c20483b106e6292c21a82950022281412c81cb04ee1fdc555813707e2001452f85a28397078406c41a3949610d408c8011022215a446f83b504ee052c44081c310562aac00b81370f6a275209bc13d144e262428c81450a1e) (ReplayFast.packedGroup 6 0xd401b818d108a01fc12e83f50486007c4288171032e062405b80e10bad007e1b9801e87eb213412e823900222104215835301da039c33885b90046005417185971486016c0bf85130afe212414d83250666214c2d6870310a10e5e37286e3050e0a144278397109509ee13d8a1087e311dc15382c687a70f4c3b383d784d60f5c52243dd8022010442043d3802221041818041108d0c0e37286e30869065e1838303032d0f461938848879f289441f43c190da2b32180c2bf06010e660208766830b061415e8494872f1f8c1b685b310da0c2c0af4393856207da1c8c03714b600d21c7c3b5052a15d2120c21d04821a420fac35503e90bde12d829a83c30da40f042cb85ee0b2a19fc33f071e1dcc3af80830f110bde17b86ef00821bd21c7c38f10361d4a1c7c09b01121d421c6c131079d0e2e45a895d007e1eaa1c4c0110f510bde01e803f0e1d0b9e09783ce85971aec35f80430d990ade56d8802849b00f401f895a818b06f40628606837b06f42e4838b0b9506f61c983970c09063e27784dd0c2105e6068846a815304e44c4409189c6184a046c08d02f2024405280a882f302340c740cd819a05e42e5838f0b9905e61cc8608819b173c30683910c150236066808d0ea202543af408d811a28c2066c0a30121032e196833313250316305838d0b9d0156143899c808b01144554053874a165c1c44045927e01140c6893a808b0114385870704b610d40a24045808a1e8417b874c808b01144a08a81028a063449d8037008a2504511870b0e0e0ba41418a45075e09ac029828705c221b41e84053852208e419a80451282288c409803510c2011c03880370252020438483c10af215dc2c0851f0a8a14342b3807d0a72048417380c5000a002406580cd00aa014c12682b7037a0b2c0bc43c1928601144a083c105361bec20e82e086730efc1414045808a051417bc70b067101163858707050a0cbc01f87a1031a00d401b893b010204a411c829107a6218402282f70562090c1a7872105c101160c6893b07e209ac01f87a1006a02041fa886107ba0a4419782850e161c1c2c28a1713f615c42be89b9075e0f0414d8045050605c42038015064226dc100840487eb0bcc01f835d0f410fc6179803f0f4200d40d380b687bb063449d825b127d0f5e13581a687a70b9443041f9832a11bc23683e4839b05c401281cd004d002e2558545001501ee06481d503f201ea1a4c34901a50f1e134823c869b2b042cd42a185c20754427420182020d340694039815600e20fac8710a8216e20f0c71f0ff50136100804d102e1c6c38e80ad12c622ec0f0897112d20cac0fa87bf04d200dc4bd8353047a0a840ef812905160ac42038151003a12bc1e342fb82da1632056c201015a013440b8a23006a077c4b888bb10d602040a882e5065e0f4c4bd84af05f627b42c243d38402013440b88bb144625c419781df02a221ac056871b0e3a07541728037006a02044cd858505ee0ac41e8c243069f1c7c1ec828284130f4c14141f584d21efc11e84790e3e0af43fd41e1809a205c45d81f505d20ddc16081e110e6080e141847507420f5c26140ad809a205c38d871d015907d64b18203009a07d2056c287050a25ec4b88a4706ee02b4342404d809a08063d888bb0e361c7401f843512c50136026871b0e3a10d2026c963006a01340c68957041225c443580b7040227c44864209806a020401b8129016221ac0a8804703aa01dc374852f075e14ca103c26b1489081654186e8840700fc3d8420185ca0a141488239117600fc19787b1006a08044bd8203102e0ecc2ba85310b51080e1798297034e02ac1a0826b02a2131c228834f095e1a8a100c8bb011200dc094872f02a207f606481d50b1e07e6259811e83eb288c40b41f383e607d410482030cb507d60f9863b040e18920f9c1fd040207e431441ed83e607b410282030be507ce0f985e5041219520f9c1f503e617aa1e7ca2d0995086610e86b104321a2a1e0c9431232251a1cdc26500510876266821c841713941054389850e2ada1c1c425155d0dfe21289ee86eb109451f434f884a25da1a5c12b13e90ce65258434831b292c2fd4179831a05e218bc49f05050b8617081450e5a1cac21a4311850a0c9c51742e18022251402188c6859308e426a42ab84d6280213fc165006d09de234837084df089c0a842578a1e100a127c46908b20b1a125c46f08e2090a120c2190d6208b610c822c843b090435882190439090627084e909b61a32116c4f30d6d086627b84e50431087627084d90d11086627886b484171364271867e81e7100408180f2838b1fbc132873b038907de1a9824283df058432741e984a60d1401341e1867629420efc0ab0069075e1d8828b081a0c5a0e5ca9f0dd1072625d88a2838b1fbc2ca84948387075403e8559041506c6080834d070106ae0958a8c833f07bc0f4819f0bca079c2f3419f83ee07b42f6419d833a067c33e84e90d51068e09f83ce833f139c27d868e833b13dc27a84e10d0103de0d280f6831f1ee43ac808f0ed9062602f85ae830b0d0c3f7418185d22a5a0bfc2ab009505b6298854d0b31055e1b183e482a704642f3412782ba049a0a7c1f112fd052e064801b158d049e0c9818f06da03da08cc5fd03e217b2088c28b0b2e16141e482f706a60ac4120401d8142)))) (q (q (q (ReplayFast.packedGroup 6 0x1df203bc12d076a18ca029c0e107f202e40ea81db0ba500ee070829f01722a12007c287083a27da006c011149600ec01b8035025202040298a230df602c40708a450722096403b83b3001a01144c787fe801b0a1c070808102520a5c03f807b023e1c8445e800f001a0754361897e80f7292c1718aa700f6090c0cb830714a501ee212828706a6039c2dc8015148605fc2bf8a6a80ef0fcc07080b101021bf41508809032e011c121807706c214bc08d850f05060ebc0914053806a020401b812900a6077c39789f10906038403e807b116501f6172807d023e200444d85a90966292208fc23905221c8203ec8090b5223ac4fd8585088d01ee52586f7114223c44028097003623bc083883480a700ec01b803502e2292c07080b700a6120c0b289b70de61bdc37e86f104720a44520405381c200d4040803702520f0c02988b3008a07f40a54053806a038401d8081006e04a4029829114ce22f2029c037025200d404080e1144a2854171807b016e069c135825900a607544f6858f0aee14bc287811f0192083444f842b01dd014e50a82e3006a02dc0d3826b04b2020452582970de22304462840900a501ee461807b1141014e21582ad056202ac121403b806a020403e8985007622b446b805311a2288c058880101c208bc45e4053806e0384094828700a622f40ef815b1002226c1a58549142e111c4674053824a290201dc035010200dc09483c3149600ec511839101620384155837500a60e6445888b504b6007a1ccc229118a201c117c3a903aa011c36140538dfe0424548403b847200dc01d88b91166038409482871482014c022835302b6261c44b8355116900ee01a8037045e109411c812901c200ec0ef8399074a014c2bb8353047e261c12c80ef045223a21ccc207079500ee070823902520a1c1e18165016e0aac1e583a505ca00ec2bb89110732239a1e5c425045223ba117c425047200dc14388f3045e0382170c259022108be52082e5119219c40ad8353114e261c1aa88f8845304c412e801e80fb261401a807d11aa22dc1e588fd04520e4405884cd01c108a611c88b711e2120c265848311e200d40408037025227c425e82e080fb00dc0948985092601f445688b9029608a445a407d8e5e28942498035010200dc0948985045e288c070849f083212d42a385450a7a168c51b807d06e622f444d88010192041c00d8a7480fb0834462807d100d127e24f88c900fa202a117c72f144a00dc0948985045e12fc45e889b11a20a1416181ab024a038225fc4190e5e28942498035010200dc09484c7113212fc450422f8e5e124c01a8081006e04a44c288d711e6232447c842b04ba03840ea88ed045e03be14280ee80fb006c0cd807c899b0b8415583a911ee15141b985a3146d132e45282c30355131e10f88ef118a12fe14284bd8952038225ac34b07522262256c3f3047e08f41b083d089530ed417281d502da0e3a24fc8a7144a23f20a5c8b7144a225a06ec133029500ee040803b01b91276268810289170ba44464483850a0a1c47843cb884a106447e414f895e0a1c1e5843b1525037e1e6814f01bd11fe2d480e085870b9407040598b3a08fa02bc4790585000e02c800300ad0406080801488e7005c045803088df11b4042886488db28f407042bb895205120a3c1470575118e1bf895d070627521bfc37f06ea25ca230c28111e90ea609689ea87330a141cc438f84720e3a116c4e90459037614580dc845b101c116409b81361f920c0c33d03010076145801c871312042414385847229f214ec29d0681070e1d484708307071c0c140fd81fa0e120bbc011009a010c020879081b711f40d7407d83aa03240e1817701b601f429d433985e20ce2072c0e5002907ee3e781e58f12010c1c44119823207940fd85f288b3174456b85d4888f0b940478310815b109c05641038206122c202444585de2702221c2950ad50c2e18585b0886b12742644409828a0c9c4614403916622c419388ae88031d5c04d87a887eb04c43bf43ed8022259a1d1c3a304f10f7613582650701060e0c1823680ab0a4c02a42118422076a0c3c1c7030e08ca081c103080906c60d88014871b0cc425642e7871a0b9c2af879c879f07c42e843c5879e0f12189c3b70e0a046c50a417982ba0fb209bc15d026d01b61bb806d0b0d043617683a1062503de25a84bf0b660db415e817901ed025e135810c8117025c04580e087a71aa435584f10d010f4608d8a98879f0f3c31d84d90c710f3e27284df0c910f16326863d09e2192a1ccc261064e2462055c71f142900ee055803a872f09141b982790d5d03de0ae80f6872b09f41e2437d82560df215dc12f14d21e32036c049015e069415d806c86070c0c30884eb0bfd0c0e27284f90c0503860708011108204bc098812b0ece0f3c42740e181c20c0c423437b891218820f0c37b04a503861e9884d01c209740c6884481c30e5c0708011006e00d40f0839507a2296c425439583c2213c14380e1107e0f4c426818d108a0a441ca41e1872e0044420818d108a0a4401a808101c220fc1e9884d08561b94371821f10a205c450a82e3109207841a482430562065c4258327055b0a14545829a83c300540c482ad03c2090a1cbc3dd0ecd03860088841073228941cb83d3109a0044420842b052e1b94371884f13e2) (ReplayFast.packedGroup 6 0x21fa090c9ed0242221c139838c815725744318959009a0754244866c80771bec0b782cb1496124c0558243056223fc1db828305c607340bb803b024a060c21881c3053a06ec48187a5026a06520ddc03d0f2e1f440fd87cd0fae041c1958227091218740e3867c832b240c3d2895912b60064195828d1049060e1f383e5042e085425d834103f20c840c1803d0fa207ec18287d683070d043d2895912b60134237832b053d04960b182d8807705bc1658a4b092623fc0dd81cd02ee0edc44e88df11ba22bc46d81070076078c17a843111ca0d041928489024a0e740ca8302824b10c420383c30666090c0e181250306187217ac1e311b6237424988df076e0f0c19483e707ca085425d88e5068207e421483250912049201dc1770f0a05bc457889d02820edc141814502c6169c01d4177802209140078043092605dc37d8035006e1cbc0c5822b942a05c4199824314f2062403280150362008c069811d039e071c2328321063209d4026830b00fa0f4c105867c82ef1bec122800f002200fc0218a4b05961e9c19a849307160974148823903f605dc1428407053608ac2bc4177848a003c008803f00861e9c19a83b705060b8c249838b04ba0a440fd8329050a090c1f383e50562058c25382f50976285c0bb857d06590c0e1a088dd0f0a239446d8135064a0c0a0d7c1af08fa0da4121432d865a109c14d415782ae0d0a049c28d05ca024c2db431394da03820a5c14b08620d7c1b5831282af055c2d983a11115010619c804086870a0c0ab83f10b650b661db839d07ce0fac21882d886670f7c194433182ba05e2068c3b70e0a28541b685b307ca0a9c525847701a20b1a194c3b7142a292c382871e864b0ca419888da862b012c24c42a1854216c42d94311806e077c1fb42eb85d60512182c227066210a433d430389121912175c07d14fe22ba16cc3a109890b5e50a833908890b46127824282f316cc1db839d02f107060e0897285430edc0ae89fc821b0db4086407b8b660b1415e874506da01ea068c5b306da0e8444580d1155a042403080f4853f0c0c2fb4179858e0a9c50a410d898205e2036c2c1021a01b2144c15d159909d61db8431080909be4dc876a829710c40a5424784ba096c3ec423185ca2a22117c3bb0c6d08ae3b58a610e9e268c1d782b105061c7c121422988fa0b1a0e9c1d312fd040608083dc801704ec041800b0af108361748a5303950726058803483831074208897883470cbc007418b8e5e0d7204ac095095100760c583930039062e257839501ed0606008839082970edc318407d80fa013411280448247288c08dc173153a062a085c4af047a08fc15883530a86007207bc4af14ad03be4078a5280fb088413740418e0a284c141400f80220036006800f0f060104456400f8022003a03dc15d01ee0faa007c07d001e0a440068a4b02461bbc458825b00f622d40b880ef029622dc20e83b3027a046c4db87ff07e6081415c808b0216090a08dc3b31162096c144829104720a5c201811b1165052e0b88a15076e16cc1b686fb054e0ac417186ef14960a5c20188b3136e1ffc16380a508ee16d415640ef8dde292c0b888b50512225c09a8231116e285417180ef05d60bb41a180e106ee11243ff40ef85c622cc07787ff014a113428b831081df22cc44b8019116a096c37782911496175c08e81c7039e052c0778407084e013418c83210a11052e1448579048e11b4018407b82461bbc03d41238082003a03ec00f05120034525829700fa0f0c16580411172102c458825b012e0e2c2258373154a1c0c2d282750a4e15fc3a3891905ae0b4416c86af0d2e286c2e2407d801e0a440068297008222dc45c849307160dcc2088a9d02e6278401181b301fe225c03a805d0b65014e04980e0801f003c006877f00a6109414386bb052208e45258171039a096413583f50f161e1c1d982310efa048c3c4807d0af22afc14d8791064a26dc0c08a87158a0c52091c29104720c9c08dc2c3107901f651c85550b7229c41718353094e090c1808a9a801f003c029800d0f1e1dfc21282ab04521e2a007c00d0efe014c3c7877d001e01f43c5400f82860ec4212825d06e6003c1aa81070b260e7a03ec00d0d7601ee525809680a700343bf86bb0522292c3c684930f160974215807b02e22854091877d020e04ac02981e3023604740dd81cf038e01f410687870f1a1e44199848906320496350867d07be0f841fe869d0d4e0f4c1ab822a80fb07243c387910666122418c864480a71df43bf812b0f16041c3c081630b4e01f408e81c1038e067c0d1830500a5048e1b685b3076e124c35d8a4b142a0a9c091815d073a2b341f580f7058d048e2d98a1505c61e1c158836d076e1dfc3c5842b024610c43188789064e0fe415641238f021e1c3c5877f0d76292c14b8791046a11c411183330912048c33e411b801a0edc24986bb1496046c092814b041b12ec055885a82971e1c3c5879103f20dea092c7870f161aec525829708620f7c3c8824306661224238861d02470c041a0411b8f0e0edc3c5839d0c2e10c43c881950c3101f63c0877f0c2e10c43c882350446185203dc00d0efe124c3c5842b04ba1aec1488a4b0f1e0dcc03d85b306da1e1c51b807704ea1e042bf815d01de0f043c4407b801a124c3c5878f06e61dfc215829106fa)) (q (ReplayFast.packedGroup 6 0x15dc255856708f6001c137401d831a00440078043022e00741eb80f6803b015408b818d001e010c0d18011008a0a4c142815f04b20a6c2bc857714c228e400e857310d1045e0c68011001e042c01f804303461eb42058225022d042e0c68011001e04740858125802203fa085c18d0022003c08e818d0022054c02a81a3050a003c01b803502520204021804512a60ec408540558526063414b801103460a1400781250472010c01f805509261cbc1c5825d123215e400883b5043f1d3c3b5405984d6057202ac18d0022003c092803f008608e40d1805900aa0aac10f89f1022f08e41498285052e00441c587ad04ba0ec441e82e50ed5015600889090f2600dc01a81290102015442a4059831a00440078125007e010c11c829303460354114822b03be016412c821f05260a1414d8579076a1d3c433811710d108ae14b838b02aa1eb2114c3d7044b09ac14b81f18022292c0ae4125831a003c01f812482a71064205815312a504960c681f10022003c11489f1024907c60f8872f031a08a20f8c18d002208ac10f82930022068c142822502be096414d85790a8a0d2c0f88952845700441eb822484530044112c999001d054e20c841102a5087e208837e8223292c14b815c821f2864088403384ca09441668a4f047e08f423c8345058e00a4032805d0066039c100404b821e012a0d3c0f3050503ae1d980ea8097098c1ad823d04a60ae4100804b002906760a6819c8313066c2de4179890e069a085c10b029d03ae04482e5027603aa069c03502e227c40698015009606240bc40d381a60d2416840558762102c17283a505c20152085c2590215087612e8918831712840c542178a0607b2075c21701d508664d185250961085e0ea82fa8317128c1414187830e29ec01140ff806a062c0b98a9d004603fc02d4107820e0d5400d85a10ac621c210ac4af064e07d2105c109004507f600a846901a505d6138817483f3114401d844e82ff05fc12387c283eb0a1c0a7843b04fa141c14d41f1822e25420f6c29105ed07a60b3864683cf041c0fa41e18d2608fa08cc25113a604620e1c11500510706209846282f7099424a87ef06d205ec16341418032050401841ad920a045c4b341a7890a09520cec0171579063e130825d129905fe12382610f8d05ee152825080b308f4127805882f3090c22d827681570a3c14587ce80d312543f78037087202ac034415f834e2912055c0ed0155057616580fa82af0ecc519850a81fb0eac07e83ac80af098c525823f047a09441ac8a2900ad007e12f801e82a30e842648561059d049e3f780690929048611281508207040c090812712b904ae0ce817b025613e427586b2825705ec0ce868b09c61a1a093c41713ad0486207842912c1040e21680ad082a25d201dc03b085e04841a883b714961c1437d815681ef0dd40e040f588262962075c28b01ed039637d8180803f04c400f409182560242068c28b046101ee093807a80af121c02b40cb877e03d2062c3ef072d02ee52589b6803f103400f40918826087a02ac40b00a9023601d872680d308ec0f4403b9496048401d8069086212e4068406982422894525803b0242126c2d983390df60a842d883e102f20b2c03d403b82fe0edc034803b02420edc0d6808d07d6057411a408d824206b401d82d7036a08da01dc17f076e00ec034c43109a2040c1f2403b82420edc0c7815f03861bec1a0803b14420fac19c819102ba03ac1fe80b907f201a201dc6fb068204840e183b7031e057c0bf803b07d60ce450a819102ba0bbc1fe80b907f216cc23881dd011a024439a408d81ca2ab40d8888b011a02ec06580c51301077648980610451073600788cc838f2ab415741c3831e22fa0ddc2590bf106860d081b8832b08cc53d88ca831f0db4090417f8c5a04820a8c66b0cb207c43444069819601a208cc17f002902460488600819704642f285eb03d6179a048c18f0122183a034c14502a2032c03440f585e21292034c3d304161a9c26f867c8027297407a8013019e01a40dc418383da178c1e785d282f7067435286a109ca19ea0bbc5ef0bba079c2fb416f843a090410c822d09da1a3a035ca7700d5052e01f800e824300ec090814b0df600d401b812902c205140b7818d123505be040818d10ee07f44d6414b831a048401d801114e6252a092c0431201048601d8121024a010c008814b031a054e249895082970e1c0c680110df600d401b8161031608ac092c18d001d04860c6803b00220036090800c823b010c08e41218086004408ec03f0f4504163e887cd09121f5a055c379015502b621580ac8157099414c843903c2282a01dc6fb01560edc141803b0b660a9c51280110596292c0b880d1136e10c4198808d017a28a416382eb0b6208d40a285a708fa054a055c3b7050600ec1b685b3144a00441658a4b048a003c021803f0f4e0cd4055814b05da0c0414481dd0ed608d403e866903aa0112055c245001e004401d8a25008600fc3d3833505220edc14182e30b660ac41658a4b01f609640b880d1136e07ec2038331011a0ab201dc03b142a0b8c0bb872f028a00dc0948035042202040b786fb0316124c0b88245076e0ccc12182b10312019400a81b10046031c082811d039e071c1908275080a0bac20380ab02f615442a78a61095615141898121156a) (ReplayFast.packedGroup 6 0x2c411c8295022e0b9415980d0841f0a340a2803d031a08740f0820f039a165c16182c8841f08740eb81e0812b0a340a2820f038a06340588139012a045a107c145007a08740c68493039a03fc0d5c41304be01de1b9807682b7085403c80dd05ca08e414a81aa8283050428c850f0695050e00880c384ee087c0918277043e09f40e381af02b606640a182ab031a27c408580c3028a03d43f881d6828709f40e3828b035e056c0568143069628642cb820f06a60d544c3810a84fb09dc10f8a2502b609dc10f81af015a06341eb80c30122042a13cc26b10e909de0d78275807a04ca139c03b038d09c62c58a4314e109be1b283e30e82067a131c073039e008a083c131020d098652689a284bb03fc00f81cc84b70bcc04f840083830fbc0e040898112027c10a425985e60a34005822484270a2c0eb84af0699061e1098186807f292c01f400d851600320f9c1f308b103d614a80f4849f117412742558aae00ea0c9c433007501ae0c9806a80ef0a5403b41dd85520772127c45508b6115c162862a833b0bfc13882f883130a3c0ce414d829a2872048c295012102ae03881888017002c055424780160baa082c00b020909160058aa88483002c15d423f80160ada118c00b0ab908b600589da828b002c0a2422b80161b22114c00b0fa9089600587d2843f002c3e6421d8016238a10bc00b0f09085600587708423002c3eb41ff801620aa0fac00b0e6d07be00586f483db002c4ea41e5801627720f0c00b11c10766005882c83a3002c4af41c78016271a0e2c00b12c106be0058958835b002c4ad41a380161c3a0d0c00b139d066600589c2832f002c4e6418f80161d720bfc00b100505e6005881482bf002c413415b801627220aac00b13a1054e00589de829f002c472414b80162372099c00b11b5048600589ca823f002c3fb411d8016216208bc00b10c50446005895c8217002c4e240ff8016237a07bc00b13b1037600587c081af002c4d640c3801626aa058c00b129502be00589b4815b002c49140998016240a04bc00b1259021e005889c80fb002c406407980161e5a036c00b1255018e00587a480ab002c3e8404580161b32021c27100f100be00588ae801f14fc06e400d856a00ba005c055008a0bcc00582970022292c006803b031a003c02187170f5a0c4401a83d700b3034c05b404580aa011400582970022292c006803b00861c5c3d6896d0dd200dc01a83d702e2039419c819102b6061c0dc83fb12e6082c02c81d114c602b2022c00b052e292c006803b001e00fc478400b831a002a01fc26502f20de425681c480170154005401d815e01b2005c00f0086002c008894d003a002c008800f052200dc01a812901020f5c01f83ed065e0ecc20e818f029e06b40ad8044807f00d401b800d04220a5c0088a4b00761c444b283ed01ca02c420e81950dd20ce41fd8058803b002c007804300221e9a005c00f0086002c20e801d001a0044210804d09a210742038287149600dc01a812901020f5c4a8871510ce047c172896b01ca27fc1f9833d0416061c55d401d80221eac13581108017007414b80111496003401d8037006a04a4040803f13e20114005815f04b208543898311016d002e008803f13e2011401b82ab006a0a5c0078335050e292c006803b1446061c0ed86e906720fec02c870d0dbe002c373405987e601140cb820b048612440318a63010e0484026403f806e004414b800d007600fc1eb898d01a6059201fc0e50019007614b8011001e0cd41438a4b001a00ec3d186bf04720a440f6815d0af209ac0b8822b0f260ecc2aa82e3003a087c0f2401d850e0044007833503da15e451c8a4b001a0fcc14183bf077a0f4412180c306a6042418d801d038e04a431781a11469007614382170791002e00581ec801b049c007803f00220074006818d001e010c09187ae80ab06340a5400d803a0a5c02a8a4b002200340f782cb01b2046a006c00d048a0a5c008800f007e010c02a8493003a016451281d907160dcc0228757013209143b580b3033207540ed85f080b3003412282970022003c0218045007e01545258493003a0164511837705820b2c1c5879304f20dcc40c834f026608d403e863480b3004400e8123003a003402a8011048a0a5c0078043008a06bc01f8a4b09260b2c1c587a702fe1e4c3ab841106e60cd40cd809900b2113c25c8163012e09e431386650cba07fc2808656812f090c43683ea80b30784330865f0bd20e8c183824280ab003400e80110246091414b800f007e010c52587ad0f4e015402c838a80ab0914007833504b6102c149828701ad0036008801d02460044093800c803b0634008800f003a0154021896e80ab063400e82970022003c02a824d01fe07ea02ac01d031a0a5c008800f00aa093402181fb12da0a1c1eb896b04ba29e448c8ad90afd015600e818d0022003c021894e803b0634008800f003a0154021803f01fe1eba02ac01d031a00440078a4b008625e438c8055012e0dd202ac01d002206340078055008625e407b8045095e00fc3d78035010200dc09481a307ae07d412e897481ef015400e8011031a003c021803f0f5e25e414881a313e2242c114815512e9015600e818d0022003c0218954803b0634008810b003a03fc24982970022003c01f804303460a141c5821d0af2))) (q (q (ReplayFast.packedGroup 6 0x5e4436819b00e202340018353001e148a02dc1e301aa036c0b1803d009901260ec81d10092071a020c09d00810136019818f00c6087c024c19b015608844f986248083004400c814d0a32290c29f850f00820d4c1aa8987007a0442020c28f003202c201cc09d014207ea019c135027e018a011caad002a11ac06381d30195007601e821c800f00740268007006a090c01b89f101ce03b4011805b016d001e02682790022001c08880ff007a0152003c1f7000d00860d781790066045a003c01d0022001c0268073149607c40108041080e01342d9825900e6007401c8077067e01240428217031e085419585b9056a0982042c249007a05fa024c21f01b2057a020c18d00e6013413c804100921274121404980e601340f8818d04f200741de8049010a01cc0268a4b00430294008802102e20b2c2eb4085815a00845698381010902b652580a580220b2c1054039802200e40e8406b80c604c41124049809a09e4121836f14961204248820a808300740f88341031a01cc02682790b66292c077810900820ebc1df8243049618ac0528049002a03a4067806b010b02d419f80cc8093004402480b5067e0212052c3bd05020ffc080889506450106525804d00e6090c1b78361008100e601c81e0812f029411f4077802200bc0e8806302f2096c1244073803a000202cc011153a009a026c23d0022007413580010076016403b82e702ce09945258171009a025c05680af037201cc05f85c10c860b7c31f40bf817e16fc16d8640817f0b5416985c2815f004416540ad8902098c0dc4097810602d42ed85d905aa0b4c2dd8acb0bc101660088035131a0162045c053013101de000803b035e066413980ad043e042c12c806f80320342026c89503fa152a00ec23d04d6090c008801d009a135c0fc824b009e004426b8235048e1a1c33a806f025619ec19082dd061a030c23a84970076130a037c01109ae08d418e82e9040605ba026c01d009a08f413584950486292c00882e9067a206403b8283061a0c3c5298347096e0dc4235806f00922254059848b024501be00a80e9019e039c03580370165014653d8a3b04650136008804d047a09ac07b8495015e048412581f9003a091c11a805103ca107c33a868705a60b7433b831b0cf5014601d85b302a6024404b401d803a0724008806f0422013401e814e803b072411e826b0022135c12580d3009e00740288111091206ba028c23d04d60144244827480a300f407f404f820600ec04581ed0846044200ec495047a09ac0e484d70496034c00881f90486292c34c8051017e030c0d781f504e6089c0a486870c8e007411b89f3037e013c0af4051849600440fc81c906a6292c0f7802f039a03fc09780c50c8e087401d81e101be007407883b302fe199c02889f8817f004426b81f9066e1a8418d831d0d360ba416a82830b8e0084504816f0d0e00f40798309017e033408840d38022135c0fc8105042e018c02a821f066e034c21486a10d0e1a6418d8a090d360b542e340df85ce07a206cc24904e5022e214841b03a1013e2e38667009e1a62042c0cd01b203da041c083042e022c0bf4083810a0854041818e810b022c042811e81b3033402a81ed022207fc0a4842313f1035e15c82bf0582292c00882050235034e03182270421007606c801d02cd034620f81e681630ecc06480de813f00ec000409b84e2067204ac26b01a60002044c12f04f603d203dc26d0f7e0564013406985061184034832280ef119c178874900d30bc418b400180220002019c2b500e2005c19582188003050c0008155035a001c03483d7006e035c0cb825f006605140b0801f034100ce0d68155032e00362098076800f052c0d6803d03f500060a18001000e00bc0e8832b001a05e415a807b022e0a2c0e282e5134616141648033016101ee0178071056a0a2c1958063002e086408b400d80020744006811703be0b941458a4b038a063405883850b46057413587030221001e0a1811b001a001c0ef807b007a08a203dc001001a001c0ef82590656022401c803d00f6063415580dd003e015203dc21505ca04c420683b102b601e4132810f0695014e01e8078807300f411240078002003410e81e10516077c10b805303be085c0a08087031a0aac12e4001823600040d1802f14960714006803900c60a3404f807b0132006409a80310a3608bc08b818505ca0e3c0584001801a025406880eb0e5e05ec249818f0452037402a83730826097c1da80f50886168c00080070a3e026a075c03d01a30034068872f042d034604a817f025e1134053c51113f611fa04ac00d0072124c04a8229008a015403d80790122049c06e4095807a003424980ff03de01ec0438a4b043a08bc0c28091039900360068125005e0cac0a281d1005e01fe0758116801b049404a814500fe029c195835d044a08a40c781d7149a0032053c21d03c205fc15a80a70586084a03fc125012a051403f832b044203444c6824f006a0f5c01b844b030e06ac0a3867a83570f5c525834107120544105831d092214120a3c1c1070608b2068c2250452075c2cd8a1701a2085203fc145043a07840a3828b095e063403f81cd01c208e45474125812a06ac0928062835704940a280950452124c0c680550356037204ac095051a051410781c5005e074419583b1031a) (ReplayFast.packedGroup 6 0x97c00440158006018c0068193002a003e220800e802b00bc002821d028a038400c8058801f00340c98037001a0c6c174854b054a003a009c2670089003601f800d03c6004c028802f002a00f402c4015801a078c009803b00a200bc00e802f001a078c0098051007a00bc00681e3002601440978015010e0d2c2a4850f0a5a146402e80e108e6011c0214015821a003602983a70016000c01d802f001a00a410b8049043a03fc02d86e908260f6405985de801b0054006803f003500a601f801506c6003400dc02f0006051410b8059043a00640704015897200a425c80330076005401a801b141e073c246826b005500d60a1814507d200840178223009e19ec3438337091203fa019c2a3002b0c2425c833b0dd200a40268003028a0f6c00a806300b6175200dc26b087e006c25c800b000605f200dc26b0dd20ee4014822f028a002c001803b08a601140ed80b3004205bc03080fc800300fc029800100b2021c00d8065005e002c01a805f0102052c14580e101a20b9407f803300960732019c087047201640178a3302ae14bc537400180a600fc019800103de002c37480f9002206cc18a403380ca014c01f805901c201a40a5808f0066019a034ca4b03de072c003406793e20512032c053007e0782031c03f00a101860f1826e80af0bcc04b404b8096015a02fc00303010126024802e80bb002c041405b801608c2027c4d7009d0166005817e80ab00140f0402f807e00bc029c03f000901460028216809304bc10b4033827600ca005c0050092085c0f78007058200040a5800b01fe014404381710175014601d81e1051a01bc017400b949609ac005404983de292c511800300920002008c01102e500560088014809f0044027404d8022091a024c011062101160088aa2805f0044017403385ca00ca01fc269004e01ec01f4041802206cc11b403f8022292c07d87bf078e06d40db8025141a038c02e807480730944129831f034d00de19d82e900d100ce257828b076607540b6859f0b1a0f341c982fc8053004411a402383160642004c413076a0dcc0044021800a053a00cc1d50146005c1d481750151003e104830c8013022400484428007004c0078003001e00ec0008019149607bc4ca4019801e001a009c72f028a003e12a826900b100360c988be800b0034002800f007a00ec5258011000e068c0e8828f0042072c0d6400f800a00f40088001000e068c06b4005800605140028001039208ac00282290022018c0228001000e000c0a282b9057e003c13582650476015406e803f026e024403c400f8456002e008815c800b00340018145000a002c0c78079007608940088063008a292c07d826b0766041c02a400b807600441eb80e502e202545064005800605144f8803b044a087c006818f00e2004403580451496001c0e581fb00160cac10a80070562268c10c858b000a095a006c0070562004400181450032004c011803b03be0b0415e82c5043e0114031822503f6002c1958029034a08544d1858b1486143c0068055022a09ac1b3800f038500361d98a4b083e1cc45388353001900a600c8003028a008c0ef821f000e0b040fd832b002601e4064803b000605140ef8225000e0b0400581fb056208544d182570b15004e0038013002200ec0ef806a8033004400380190582000401d812f027a074200cc0190022001c01e81af06560b040d64019805a001c1588011059600f401181710582093408b80930176006404c4023800e004e1608000801f0194009400d894e008c08481dc8007000c003800f0052292c0198037001a0aac1608039007a011406e81cb007f089402a821f003e08a201cc03f04ca0462006c029037600dc019803d0c5a0aac01d822900aa003406e4037806e00440d18a4b132a001a01bc0330022018c00382b103a20b040d78179002e01c40c485150a4212c408b40338022001c511811b006a0c1c525820c805300440f18099025a00a4511807d023a091401b81d5008e059401d806d076a156a014c0110115003e001800f0052004404c80530022027c4c64029801e001c0148035006e017c0328a948053027c1558007056200e4014803303f60154112821f04b212bc20f832b013500ce04f803d005300440d681d1035e0cac03f400f8006003c01481e3006600e405e801103c6027c0b4801103c606540a881db0baa178c0f585d28067078c1ae4029802204a401b8015827204b4031400f802202640f18001007600f413f80788007000c000803b002203540f1800f131a0d72007c00100820d04268803b0022001c06a81e3007205ac024800f08ee13f42b0843514520efc20280b90402067c0308014801f00ec06a801103c605ac019803909a2001c00782c5017207cc2ea806703521d0c3a580610442178421b8029073606c4088823b0379012600881e3046613fc0df81db0172060a020c01103c60144000803b1496004400380d503c6012423b8561086a117c5148311048200cc0b580b902ee1754020819e809300ec008800701aa003c4c681e304820354019816b017207cc2ea85dd0083019c06085ba801f004400380d503c6036c1ae80bd006605ac0f9400381aa078c0088003006e048c01d81648007001c16080110066078c06a800701b6058c0268041009200ec13e809d0562292c249805b0346)) (q (ReplayFast.packedGroup 2 0x16400b802f00aa0a3c07f80d1010e0fcc0f78a4b04ca07340998007003e0ae4102821c801300340c9800900260024132803880130034007800300c600340c9802f000a050c10e81cd002210f40044011801a064c017800300c604bc00a84c100421ba411784530022008c1ea80410436123c1e2400981fe) (q (ReplayFast.packedGroup 1 0x85c0018000800f00fc00582070012000401f8051000a016400b8055051e00bc00580ff01a2021c0038027004a044c03a4007807e0024002800100a2) (ReplayFast.packedGroup 0 0xfc0028001000e002c016800502960164024828d00ae005c05380308003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18200 : (runProg 6 (evenMask 217) (s18200,get4 s18200 0) p18200).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h68 h71 h85 h98 h102 h103 h108 h111
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u79 := (R (R (R u71 (R (R Z348 u67 67) u69 69) 71) u72 72) u103 103)
  have u87 := (R (R (R u71 (R (R Z349 u67 67) u69 69) 71) u72 72) u103 103)
  have u15 := (R u79 Z724 79)
  have u80 := (R u111 (R u79 (R u71 Z759 71) 79) 111)
  have u77 := (R u111 (R u79 (R u71 Z765 71) 79) 111)
  have u75 := (R u111 (R u79 (R u71 Z768 71) 79) 111)
  have u95 := (R u111 (R u79 (R u71 Z770 71) 79) 111)
  have u23 := (R u87 Z1148 87)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s18200 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7193 u80 80),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1516,(R u87 Z2845 87),Z5176⟩,⟨⟨Z671,(R Z7373 u77 77),Z671,Z671⟩,(R u101 Z1901 101),(R u121 (R u91 Z3029 91) 121),Z5737⟩,⟨⟨(R u91 Z977 91),Z7503,(R u91 Z977 91),(R u91 Z977 91)⟩,Z2356,Z3310,Z6372⟩,⟨⟨(R u87 Z1231 87),Z7701,(R u87 Z1231 87),(R u87 Z1231 87)⟩,Z2644,Z3696,(R Z6935 u80 80)⟩⟩,⟨⟨⟨(R u68 Z187 68),Z7261,(R u68 Z187 68),(R u68 Z187 68)⟩,Z1620,Z2873,Z5412⟩,⟨⟨Z687,(R Z7405 u80 80),Z687,Z687⟩,(R (R (R Z2060 u72 72) u102 102) u103 103),(R u121 Z3149 121),Z5847⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u23 23),Z7537,(R (R u21 (R Z1065 u5 5) 21) u23 23),(R (R u21 (R Z1065 u5 5) 21) u23 23)⟩,(R u111 (R u79 Z2424 79) 111),Z3415,Z6502⟩,⟨⟨Z1344,Z7728,Z1344,Z1344⟩,Z2672,Z3818,Z6971⟩⟩,⟨⟨⟨(R u8 Z369 8),(R (R Z7295 u77 77) u80 80),(R u8 Z369 8),(R u8 Z369 8)⟩,(R u98 (R (R Z1762 u66 66) u97 97) 98),Z2899,Z5478⟩,⟨⟨Z796,(R (R Z7437 u80 80) u108 108),Z796,Z796⟩,(R u98 Z2161 98),Z3204,Z6058⟩,⟨⟨Z1107,Z7637,Z1107,Z1107⟩,(R (R Z2487 u80 80) u108 108),Z3496,Z6626⟩,⟨⟨(R u91 Z1422 91),Z7795,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R Z2748 u85 85),Z4958,Z7001⟩⟩,⟨⟨⟨Z495,(R Z7332 u77 77),Z495,Z495⟩,Z1835,(R u121 Z2936 121),Z5643⟩,⟨⟨Z910,(R Z7465 u80 80),Z910,Z910⟩,Z2249,Z3269,Z6226⟩,⟨⟨Z1141,Z7665,Z1141,Z1141⟩,(R u98 Z2577 98),Z3614,Z6913⟩,⟨⟨(R (R (R Z1499 u77 77) u85 85) u95 95),(R Z7822 u108 108),(R (R (R Z1499 u77 77) u85 85) u95 95),(R (R (R Z1499 u77 77) u85 85) u95 95)⟩,Z2794,Z5099,Z7023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z7199 u80 80),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1520,Z2860,Z5183⟩,⟨⟨Z675,(R (R Z7381 u77 77) u108 108),Z675,Z675⟩,(R u37 Z1909 37),Z3069,Z5748⟩,⟨⟨(R u68 Z1018 68),Z7509,(R u68 Z1018 68),(R u68 Z1018 68)⟩,Z2371,Z3315,Z6451⟩,⟨⟨(R Z1253 u72 72),Z7706,(R Z1253 u72 72),(R Z1253 u72 72)⟩,Z2648,Z3746,(R Z6940 u80 80)⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z7266,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,Z1628,Z2877,Z5441⟩,⟨⟨Z691,(R Z7410 u80 80),Z691,Z691⟩,(R u121 Z2100 121),Z3172,Z5851⟩,⟨⟨Z1095,Z7543,Z1095,Z1095⟩,Z2447,Z3443,Z6512⟩,⟨⟨Z1355,Z7732,Z1355,Z1355⟩,Z2690,Z3824,Z6976⟩⟩,⟨⟨⟨(R u65 Z441 65),(R (R (R Z7300 u77 77) u80 80) u108 108),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1782,Z2907,Z5506⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z7442 u80 80),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z2170,Z3209,Z6070⟩,⟨⟨Z1111,Z7642,Z1111,Z1111⟩,(R u121 Z2523 121),Z3522,Z6702⟩,⟨⟨(R u91 Z1426 91),(R Z7801 u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2776,Z5082,Z7006⟩⟩,⟨⟨⟨(R Z506 u66 66),(R Z7340 u77 77),(R Z506 u66 66),(R Z506 u66 66)⟩,(R u98 (R u68 Z1857 68) 98),(R u121 Z2942 121),Z5656⟩,⟨⟨Z918,(R (R Z7470 u80 80) u108 108),Z918,Z918⟩,(R u111 (R u101 Z2304 101) 111),Z3273,(R Z6262 u77 77)⟩,⟨⟨(R Z1145 u85 85),(R Z7672 u108 108),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u98 Z2584 98),Z3645,(R Z6918 u77 77)⟩,⟨⟨Z1503,(R Z7830 u108 108),Z1503,Z1503⟩,(R Z2803 u102 102),Z5123,Z7032⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z7213,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1534,Z2865,Z5191⟩,⟨⟨Z679,(R Z7393 u77 77),Z679,Z679⟩,(R u37 Z1959 37),(R Z3102 u108 108),Z5752⟩,⟨⟨(R u68 Z1027 68),Z7514,(R u68 Z1027 68),(R u68 Z1027 68)⟩,(R Z2379 u102 102),Z3372,(R Z6468 u108 108)⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),Z7711,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2654,Z3769,(R Z6945 u80 80)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z7271,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1650,Z2887,Z5457⟩,⟨⟨Z717,(R (R Z7427 u80 80) u108 108),Z717,Z717⟩,Z2117,Z3180,Z5869⟩,⟨⟨(R u21 Z1099 21),Z7553,(R u21 Z1099 21),(R u21 Z1099 21)⟩,Z2451,Z3449,Z6532⟩,⟨⟨(R u27 Z1377 27),Z7773,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u37 Z2703 37),Z3866,Z6981⟩⟩,⟨⟨⟨Z478,(R (R Z7305 u77 77) u80 80),Z478,Z478⟩,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2911,Z5593⟩,⟨⟨(R u65 Z866 65),(R Z7455 u80 80),(R u65 Z866 65),(R u65 Z866 65)⟩,Z2224,(R u111 Z3245 111),Z6080⟩,⟨⟨Z1133,Z7656,Z1133,Z1133⟩,(R Z2537 u97 97),Z3546,(R Z6901 u77 77)⟩,⟨⟨(R u91 Z1430 91),Z7806,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2780,Z5089,Z7012⟩⟩,⟨⟨⟨Z578,(R Z7347 u77 77),Z578,Z578⟩,(R u37 Z1875 37),(R u121 Z2975 121),Z5714⟩,⟨⟨Z927,(R Z7476 u80 80),Z927,Z927⟩,(R u111 (R u101 Z2316 101) 111),Z3277,(R Z6308 u80 80)⟩,⟨⟨(R u87 (R u71 Z1193 71) 87),Z7677,(R u87 (R u71 Z1193 71) 87),(R u87 (R u71 Z1193 71) 87)⟩,Z2589,Z3666,(R Z6924 u77 77)⟩,⟨Z1507,(R Z2829 u23 23),Z5133,(R (R Z7173 u77 77) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z7240,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1547,Z2869,Z5324⟩,⟨⟨Z683,(R Z7400 u80 80),Z683,Z683⟩,(R u8 Z2021 8),(R u121 Z3136 121),Z5811⟩,⟨⟨(R u68 Z1034 68),Z7521,(R u68 Z1034 68),(R u68 Z1034 68)⟩,(R u111 (R u79 Z2412 79) 111),Z3378,Z6488⟩,⟨⟨Z1321,(R Z7717 u108 108),Z1321,Z1321⟩,Z2665,Z3811,(R Z6952 u108 108)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z7288,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,(R u37 (R u1 Z1672 1) 37),Z2891,Z5461⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R Z7432 u80 80),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,(R u98 Z2148 98),Z3198,(R Z6040 u77 77)⟩,⟨⟨(R u21 Z1103 21),Z7564,(R u21 Z1103 21),(R u21 Z1103 21)⟩,Z2455,Z3475,Z6616⟩,⟨⟨(R (R u91 (R Z1393 u75 75) 91) u95 95),Z7786,(R (R u91 (R Z1393 u75 75) 91) u95 95),(R (R u91 (R Z1393 u75 75) 91) u95 95)⟩,(R u101 Z2732 101),Z3881,Z6986⟩⟩,⟨⟨⟨Z485,(R Z7312 u77 77),Z485,Z485⟩,Z1818,(R u121 Z2932 121),Z5604⟩,⟨⟨Z896,(R Z7460 u80 80),Z896,Z896⟩,Z2230,Z3265,Z6092⟩,⟨⟨Z1137,(R Z7660 u108 108),Z1137,Z1137⟩,(R u98 Z2570 98),Z3598,Z6906⟩,⟨⟨(R u21 Z1467 21),Z7814,(R u21 Z1467 21),(R u21 Z1467 21)⟩,Z2786,Z5093,(R Z7018 u108 108)⟩⟩,⟨⟨⟨(R (R Z640 u5 5) u15 15),(R Z7366 u77 77),(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,(R u37 Z1882 37),(R u121 Z2980 121),Z5730⟩,⟨⟨(R Z935 u66 66),(R Z7484 u80 80),(R Z935 u66 66),(R Z935 u66 66)⟩,Z2352,Z3283,(R Z6336 u80 80)⟩,⟨⟨(R u8 Z1221 8),Z7685,(R u8 Z1221 8),(R u8 Z1221 8)⟩,Z2626,Z3690,(R Z6930 u77 77)⟩,⟨Z1512,Z2834,Z5143,(R Z7182 u77 77)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7194 u80 80),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1517,(R u87 Z2847 87),Z5177⟩,⟨⟨Z672,(R Z7374 u77 77),Z672,Z672⟩,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R u121 (R u91 Z3038 91) 121),Z5743⟩,⟨⟨(R u91 (R u87 Z980 87) 91),Z7504,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,Z2362,Z3311,Z6386⟩,⟨⟨(R u87 Z1232 87),Z7702,(R u87 Z1232 87),(R u87 Z1232 87)⟩,Z2645,Z3727,(R Z6937 u80 80)⟩⟩,⟨⟨⟨(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72),Z7262,(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72)⟩,Z1621,Z2874,Z5431⟩,⟨⟨Z688,(R Z7407 u80 80),Z688,Z688⟩,(R (R (R Z2061 u72 72) u102 102) u103 103),(R u121 Z3150 121),Z5848⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u23 23),(R Z7539 u108 108),(R (R u21 (R Z1066 u5 5) 21) u23 23),(R (R u21 (R Z1066 u5 5) 21) u23 23)⟩,(R u111 (R Z2429 u103 103) 111),Z3418,Z6503⟩,⟨⟨Z1347,Z7729,Z1347,Z1347⟩,Z2676,Z3820,Z6973⟩⟩,⟨⟨⟨(R u8 Z373 8),(R (R Z7296 u77 77) u80 80),(R u8 Z373 8),(R u8 Z373 8)⟩,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),Z2900,Z5485⟩,⟨⟨(R u8 Z797 8),(R Z7438 u80 80),(R u8 Z797 8),(R u8 Z797 8)⟩,Z2162,Z3206,Z6060⟩,⟨⟨Z1108,Z7639,Z1108,Z1108⟩,Z2511,Z3517,Z6628⟩,⟨⟨(R u91 Z1423 91),(R Z7797 u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2753,Z4963,(R Z7002 u108 108)⟩⟩,⟨⟨⟨Z497,(R Z7335 u77 77),Z497,Z497⟩,(R u98 Z1847 98),(R u121 Z2937 121),Z5644⟩,⟨⟨Z913,(R Z7466 u80 80),Z913,Z913⟩,Z2276,Z3270,(R (R Z6234 u77 77) u80 80)⟩,⟨⟨(R Z1142 u85 85),Z7666,(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u98 Z2579 98),Z3619,Z6914⟩,⟨⟨Z1500,(R Z7827 u108 108),Z1500,Z1500⟩,Z2797,Z5100,Z7025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z7200 u80 80),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1521,Z2862,Z5184⟩,⟨⟨Z676,(R Z7385 u77 77),Z676,Z676⟩,(R u37 Z1913 37),Z3096,Z5749⟩,⟨⟨(R u68 Z1021 68),Z7510,(R u68 Z1021 68),(R u68 Z1021 68)⟩,Z2374,Z3319,Z6452⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),Z7708,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2649,Z3747,(R Z6942 u80 80)⟩⟩,⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u72 72),Z7268,(R (R u68 (R Z192 u67 67) 68) u72 72),(R (R u68 (R Z192 u67 67) 68) u72 72)⟩,Z1629,Z2878,Z5443⟩,⟨⟨Z714,(R Z7423 u80 80),Z714,Z714⟩,(R u121 Z2106 121),Z3173,Z5852⟩,⟨⟨(R u21 Z1096 21),Z7544,(R u21 Z1096 21),(R u21 Z1096 21)⟩,Z2448,Z3445,Z6522⟩,⟨⟨Z1356,(R Z7769 u108 108),Z1356,Z1356⟩,Z2694,Z3825,Z6978⟩⟩,⟨⟨⟨(R (R Z455 u75 75) u77 77),(R (R Z7301 u77 77) u80 80),(R (R Z455 u75 75) u77 77),(R (R Z455 u75 75) u77 77)⟩,Z1786,Z2908,Z5507⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z7443 u80 80),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z2179,Z3210,Z6071⟩,⟨⟨Z1114,Z7652,Z1114,Z1114⟩,(R u121 Z2525 121),Z3524,Z6704⟩,⟨⟨(R u91 Z1427 91),(R Z7802 u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2777,Z5083,Z7007⟩⟩,⟨⟨⟨(R Z509 u66 66),(R Z7342 u77 77),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u98 (R u68 Z1860 68) 98),(R u121 Z2945 121),Z5659⟩,⟨⟨Z920,(R (R Z7471 u80 80) u108 108),Z920,Z920⟩,(R u101 Z2307 101),Z3274,(R Z6264 u77 77)⟩,⟨⟨Z1147,Z7674,Z1147,Z1147⟩,Z2585,Z3649,(R Z6920 u77 77)⟩,⟨⟨Z1504,(R Z7831 u108 108),Z1504,Z1504⟩,(R Z2804 u102 102),Z5125,Z7033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7227,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1540,Z2866,Z5192⟩,⟨⟨Z680,(R Z7395 u77 77),Z680,Z680⟩,(R u37 Z1961 37),(R Z3103 u108 108),Z5779⟩,⟨⟨(R u68 Z1029 68),Z7518,(R u68 Z1029 68),(R u68 Z1029 68)⟩,(R Z2380 u102 102),Z3373,Z6472⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z7712 u108 108),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2656,Z3794,Z6947⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),(R Z7276 u108 108),(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,(R (R Z1653 u80 80) u95 95),Z2888,Z5458⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R Z7428 u80 80),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,Z2121,Z3187,Z5870⟩,⟨⟨(R u21 Z1100 21),Z7561,(R u21 Z1100 21),(R u21 Z1100 21)⟩,Z2452,Z3469,Z6572⟩,⟨⟨(R u91 Z1380 91),Z7774,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u37 (R u21 Z2710 21) 37),Z3868,Z6983⟩⟩,⟨⟨⟨Z480,(R (R Z7306 u77 77) u80 80),Z480,Z480⟩,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z2929 57),Z5594⟩,⟨⟨(R Z878 u85 85),(R Z7457 u80 80),(R Z878 u85 85),(R Z878 u85 85)⟩,Z2226,(R u111 Z3251 111),Z6085⟩,⟨⟨Z1134,Z7657,Z1134,Z1134⟩,Z2541,Z3564,(R Z6902 u80 80)⟩,⟨⟨Z1447,Z7807,Z1447,Z1447⟩,Z2781,Z5090,Z7013⟩⟩,⟨⟨⟨(R u68 Z605 68),(R Z7351 u77 77),(R u68 Z605 68),(R u68 Z605 68)⟩,(R u37 Z1876 37),(R u121 Z2976 121),Z5715⟩,⟨⟨(R Z930 u66 66),(R Z7477 u80 80),(R Z930 u66 66),(R Z930 u66 66)⟩,Z2329,Z3279,(R Z6316 u80 80)⟩,⟨⟨(R (R u87 (R Z1196 u85 85) 87) u95 95),Z7682,(R (R u87 (R Z1196 u85 85) 87) u95 95),(R (R u87 (R Z1196 u85 85) 87) u95 95)⟩,Z2600,Z3668,(R Z6926 u77 77)⟩,⟨Z1508,(R Z2830 u23 23),Z5136,(R Z7177 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z7242,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1548,Z2870,Z5398⟩,⟨⟨Z684,(R Z7402 u80 80),Z684,Z684⟩,Z2032,(R u121 Z3137 121),Z5832⟩,⟨⟨(R u68 Z1035 68),Z7531,(R u68 Z1035 68),(R u68 Z1035 68)⟩,(R u111 (R u79 Z2415 79) 111),Z3380,Z6490⟩,⟨⟨Z1324,Z7721,Z1324,Z1324⟩,Z2666,Z3814,Z6955⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z7290,(R (R (R Z298 u66 66) u69 69) u102 102),(R (R (R Z298 u66 66) u69 69) u102 102)⟩,(R u98 Z1752 98),Z2893,Z5462⟩,⟨⟨(R Z722 u77 77),(R Z7433 u80 80),(R Z722 u77 77),(R Z722 u77 77)⟩,Z2150,Z3199,(R Z6044 u80 80)⟩,⟨⟨(R u21 Z1104 21),Z7634,(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u111 Z2463 111),Z3488,Z6618⟩,⟨⟨Z1394,Z7791,Z1394,Z1394⟩,(R u101 Z2734 101),Z4906,Z6988⟩⟩,⟨⟨⟨Z486,(R Z7316 u77 77),Z486,Z486⟩,Z1823,(R u121 Z2933 121),Z5606⟩,⟨⟨Z904,(R (R Z7461 u80 80) u108 108),Z904,Z904⟩,Z2233,Z3266,Z6096⟩,⟨⟨Z1138,Z7661,Z1138,Z1138⟩,Z2571,Z3602,Z6908⟩,⟨⟨(R (R (R Z1494 u77 77) u85 85) u95 95),Z7815,(R (R (R Z1494 u77 77) u85 85) u95 95),(R (R (R Z1494 u77 77) u85 85) u95 95)⟩,Z2788,Z5094,(R Z7019 u108 108)⟩⟩,⟨⟨⟨(R (R Z642 u5 5) u15 15),(R Z7367 u77 77),(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,(R u37 Z1883 37),(R u121 Z2981 121),Z5734⟩,⟨⟨(R u91 (R u87 Z967 87) 91),(R Z7485 u80 80),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,Z2353,Z3284,(R Z6338 u80 80)⟩,⟨⟨(R Z1223 u23 23),Z7686,(R Z1223 u23 23),(R Z1223 u23 23)⟩,Z2639,Z3691,(R Z6931 u77 77)⟩,⟨Z1513,(R u87 Z2836 87),Z5144,(R Z7186 u77 77)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z7196 u80 80),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1518,(R Z2853 u103 103),Z5178⟩,⟨⟨Z673,(R Z7375 u77 77),Z673,Z673⟩,(R u37 Z1907 37),(R u121 (R u91 Z3040 91) 121),Z5745⟩,⟨⟨Z989,(R Z7505 u108 108),Z989,Z989⟩,Z2365,Z3312,Z6388⟩,⟨⟨(R u87 Z1234 87),Z7704,(R u87 Z1234 87),(R u87 Z1234 87)⟩,Z2646,Z3742,(R Z6938 u80 80)⟩⟩,⟨⟨⟨(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72),Z7263,(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72)⟩,Z1622,Z2875,Z5432⟩,⟨⟨Z689,(R Z7408 u80 80),Z689,Z689⟩,(R u121 Z2093 121),Z3155,Z5849⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z7540,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,Z2435,Z3420,Z6504⟩,⟨⟨Z1350,Z7730,Z1350,Z1350⟩,Z2677,Z3821,Z6974⟩⟩,⟨⟨⟨Z406,(R (R Z7298 u77 77) u80 80),Z406,Z406⟩,Z1765,Z2901,Z5491⟩,⟨⟨(R Z800 u15 15),(R Z7440 u80 80),(R Z800 u15 15),(R Z800 u15 15)⟩,(R u98 Z2163 98),Z3207,Z6068⟩,⟨⟨Z1109,Z7640,Z1109,Z1109⟩,(R u121 Z2516 121),Z3519,Z6670⟩,⟨⟨(R u91 Z1424 91),(R Z7799 u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2774,Z5047,Z7003⟩⟩,⟨⟨⟨Z498,(R Z7337 u77 77),Z498,Z498⟩,(R u98 (R u68 Z1848 68) 98),(R u121 Z2939 121),Z5645⟩,⟨⟨Z914,(R Z7467 u80 80),Z914,Z914⟩,(R u37 Z2285 37),Z3271,(R (R Z6236 u77 77) u80 80)⟩,⟨⟨(R Z1143 u85 85),(R Z7667 u108 108),(R Z1143 u85 85),(R Z1143 u85 85)⟩,Z2580,Z3620,Z6915⟩,⟨⟨Z1501,(R Z7828 u108 108),Z1501,Z1501⟩,(R Z2800 u102 102),Z5115,Z7026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z7207,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1524,Z2863,Z5187⟩,⟨⟨Z677,(R Z7387 u77 77),Z677,Z677⟩,(R u37 Z1914 37),(R Z3099 u108 108),Z5750⟩,⟨⟨(R u68 Z1025 68),Z7511,(R u68 Z1025 68),(R u68 Z1025 68)⟩,(R Z2376 u102 102),Z3321,Z6460⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z7709,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2651,Z3749,(R Z6943 u80 80)⟩⟩,⟨⟨⟨Z247,Z7269,Z247,Z247⟩,Z1643,Z2879,Z5450⟩,⟨⟨Z715,(R Z7425 u80 80),Z715,Z715⟩,(R u121 Z2109 121),Z3174,Z5853⟩,⟨⟨(R u21 Z1097 21),Z7545,(R u21 Z1097 21),(R u21 Z1097 21)⟩,Z2449,Z3446,Z6524⟩,⟨⟨Z1357,Z7770,Z1357,Z1357⟩,Z2699,Z3835,Z6979⟩⟩,⟨⟨⟨Z459,(R (R Z7303 u77 77) u80 80),Z459,Z459⟩,Z1787,Z2909,Z5508⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z7453 u80 80),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u111 Z2207 111),Z3211,Z6072⟩,⟨⟨Z1115,(R Z7653 u108 108),Z1115,Z1115⟩,(R u121 Z2529 121),Z3525,Z6706⟩,⟨⟨(R u91 Z1428 91),Z7804,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2778,Z5084,(R Z7009 u108 108)⟩⟩,⟨⟨⟨(R Z510 u66 66),(R Z7344 u77 77),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u68 Z1863 68),(R u121 Z2973 121),Z5660⟩,⟨⟨Z922,(R (R Z7472 u80 80) u108 108),Z922,Z922⟩,(R u101 Z2310 101),Z3275,(R Z6296 u80 80)⟩,⟨⟨(R u87 (R u71 Z1180 71) 87),Z7675,(R u87 (R u71 Z1180 71) 87),(R u87 (R u71 Z1180 71) 87)⟩,(R u98 Z2586 98),Z3661,(R Z6921 u77 77)⟩,⟨⟨Z1505,Z7842,Z1505,Z1505⟩,(R Z2805 u102 102),Z5127,Z7034⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z7230,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,Z1541,Z2867,Z5316⟩,⟨⟨Z681,(R Z7396 u77 77),Z681,Z681⟩,(R u37 Z1970 37),(R u57 Z3106 57),Z5798⟩,⟨⟨(R u68 Z1031 68),Z7519,(R u68 Z1031 68),(R u68 Z1031 68)⟩,(R Z2381 u102 102),Z3375,Z6480⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R Z7715 u108 108),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2659,Z3795,Z6950⟩⟩,⟨⟨⟨(R (R (R (R Z295 u66 66) u69 69) u72 72) u102 102),Z7282,(R (R (R (R Z295 u66 66) u69 69) u72 72) u102 102),(R (R (R (R Z295 u66 66) u69 69) u72 72) u102 102)⟩,(R (R Z1656 u80 80) u95 95),Z2889,Z5459⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z7430 u80 80),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,Z2130,Z3193,Z5871⟩,⟨⟨(R u21 Z1101 21),Z7562,(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2453,Z3470,Z6600⟩,⟨⟨(R u91 Z1382 91),Z7775,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u37 (R u21 Z2716 21) 37),Z3875,Z6984⟩⟩,⟨⟨⟨Z481,(R Z7308 u77 77),Z481,Z481⟩,(R (R Z1815 u67 67) u97 97),(R u121 Z2930 121),Z5596⟩,⟨⟨Z883,(R Z7458 u80 80),Z883,Z883⟩,Z2227,(R Z3259 u95 95),Z6087⟩,⟨⟨Z1135,Z7658,Z1135,Z1135⟩,Z2554,Z3572,Z6903⟩,⟨⟨(R u21 Z1455 21),Z7812,(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2783,Z5091,Z7014⟩⟩,⟨⟨⟨(R (R (R Z614 u75 75) u80 80) u108 108),(R Z7352 u77 77),(R (R (R Z614 u75 75) u80 80) u108 108),(R (R (R Z614 u75 75) u80 80) u108 108)⟩,(R u37 Z1879 37),(R u121 Z2977 121),Z5721⟩,⟨⟨(R Z933 u66 66),(R Z7478 u80 80),(R Z933 u66 66),(R Z933 u66 66)⟩,Z2350,Z3281,(R Z6320 u80 80)⟩,⟨⟨Z1201,Z7683,Z1201,Z1201⟩,Z2606,Z3670,(R Z6928 u77 77)⟩,⟨Z1509,(R Z2832 u23 23),Z5140,(R Z7179 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z7247,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1552,Z2871,Z5400⟩,⟨⟨Z685,(R Z7403 u80 80),Z685,Z685⟩,Z2054,(R u121 Z3138 121),Z5840⟩,⟨⟨Z1037,(R Z7532 u108 108),Z1037,Z1037⟩,(R u111 (R u79 Z2418 79) 111),Z3412,Z6492⟩,⟨⟨Z1327,Z7722,Z1327,Z1327⟩,Z2668,Z3816,Z6956⟩⟩,⟨⟨⟨(R u8 Z367 8),Z7291,(R u8 Z367 8),(R u8 Z367 8)⟩,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),Z2896,Z5463⟩,⟨⟨(R Z723 u80 80),(R Z7435 u80 80),(R Z723 u80 80),(R Z723 u80 80)⟩,(R u98 Z2152 98),Z3200,Z6048⟩,⟨⟨(R u21 Z1105 21),Z7635,(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u111 Z2464 111),Z3491,Z6620⟩,⟨⟨(R u27 Z1395 27),Z7792,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u101 Z2738 101),Z4953,Z6990⟩⟩,⟨⟨⟨Z489,(R Z7317 u77 77),Z489,Z489⟩,Z1824,(R u121 Z2934 121),Z5633⟩,⟨⟨Z906,(R Z7462 u80 80),Z906,Z906⟩,Z2235,Z3267,Z6100⟩,⟨⟨Z1139,Z7663,Z1139,Z1139⟩,(R u98 Z2573 98),Z3603,Z6909⟩,⟨⟨(R (R Z1495 u85 85) u95 95),Z7816,(R (R Z1495 u85 85) u95 95),(R (R Z1495 u85 85) u95 95)⟩,Z2790,Z5095,(R Z7020 u108 108)⟩⟩,⟨⟨⟨(R Z643 u5 5),(R (R Z7370 u77 77) u108 108),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u37 Z1885 37),(R u121 Z2982 121),Z5735⟩,⟨⟨(R u91 Z971 91),(R Z7486 u80 80),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2354,Z3304,(R Z6340 u80 80)⟩,⟨⟨(R u87 Z1228 87),Z7697,(R u87 Z1228 87),(R u87 Z1228 87)⟩,Z2641,Z3692,(R Z6932 u80 80)⟩,⟨Z1514,(R u87 Z2841 87),Z5146,(R Z7188 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z7198 u80 80),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1519,Z2859,Z5180⟩,⟨⟨Z674,(R Z7376 u77 77),Z674,Z674⟩,(R u37 Z1908 37),(R u121 (R u91 Z3041 91) 121),Z5747⟩,⟨⟨Z1002,Z7508,Z1002,Z1002⟩,Z2368,Z3314,Z6450⟩,⟨⟨Z1238,(R Z7705 u108 108),Z1238,Z1238⟩,Z2647,Z3743,(R (R Z6939 u80 80) u108 108)⟩⟩,⟨⟨⟨(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72),(R Z7265 u108 108),(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72)⟩,Z1626,Z2876,Z5438⟩,⟨⟨Z690,(R Z7409 u80 80),Z690,Z690⟩,(R u121 Z2096 121),Z3158,Z5850⟩,⟨⟨(R (R u21 (R Z1068 u5 5) 21) u23 23),Z7542,(R (R u21 (R Z1068 u5 5) 21) u23 23),(R (R u21 (R Z1068 u5 5) 21) u23 23)⟩,Z2446,Z3441,Z6510⟩,⟨⟨Z1354,Z7731,Z1354,Z1354⟩,Z2686,Z3823,(R Z6975 u108 108)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R Z7299 u77 77) u80 80),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1770,Z2906,Z5503⟩,⟨⟨Z830,(R Z7441 u80 80),Z830,Z830⟩,(R Z2166 u108 108),Z3208,Z6069⟩,⟨⟨Z1110,Z7641,Z1110,Z1110⟩,(R u121 Z2519 121),Z3521,Z6672⟩,⟨⟨(R u91 Z1425 91),(R Z7800 u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2775,Z5051,Z7005⟩⟩,⟨⟨⟨Z501,(R Z7339 u77 77),Z501,Z501⟩,(R u68 Z1854 68),(R u121 Z2940 121),Z5647⟩,⟨⟨Z916,(R (R Z7468 u80 80) u108 108),Z916,Z916⟩,(R u37 Z2294 37),Z3272,(R Z6248 u77 77)⟩,⟨⟨(R Z1144 u85 85),(R Z7669 u108 108),(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u98 Z2583 98),Z3642,(R (R Z6917 u77 77) u80 80)⟩,⟨⟨Z1502,(R Z7829 u108 108),Z1502,Z1502⟩,(R Z2802 u102 102),Z5116,Z7031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z7211,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1526,Z2864,Z5190⟩,⟨⟨Z678,(R Z7392 u77 77),Z678,Z678⟩,(R u37 Z1915 37),(R Z3101 u108 108),Z5751⟩,⟨⟨Z1026,Z7513,Z1026,Z1026⟩,(R Z2377 u102 102),Z3326,Z6464⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),Z7710,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2652,Z3756,(R Z6944 u80 80)⟩⟩,⟨⟨⟨(R u8 Z263 8),Z7270,(R u8 Z263 8),(R u8 Z263 8)⟩,Z1647,Z2886,Z5452⟩,⟨⟨Z716,(R Z7426 u80 80),Z716,Z716⟩,(R Z2112 u97 97),Z3178,Z5863⟩,⟨⟨(R u21 Z1098 21),(R Z7550 u108 108),(R u21 Z1098 21),(R u21 Z1098 21)⟩,Z2450,Z3447,Z6530⟩,⟨⟨Z1358,Z7772,Z1358,Z1358⟩,Z2700,Z3854,Z6980⟩⟩,⟨⟨⟨Z475,(R (R Z7304 u77 77) u80 80),Z475,Z475⟩,Z1788,Z2910,Z5587⟩,⟨⟨(R u65 Z859 65),(R (R Z7454 u80 80) u108 108),(R u65 Z859 65),(R u65 Z859 65)⟩,(R (R Z2220 u75 75) u108 108),(R u111 Z3240 111),(R Z6076 u108 108)⟩,⟨⟨Z1132,Z7654,Z1132,Z1132⟩,(R u121 Z2532 121),Z3545,Z6708⟩,⟨⟨(R u91 Z1429 91),Z7805,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2779,Z5085,Z7010⟩⟩,⟨⟨⟨Z565,(R Z7345 u77 77),Z565,Z565⟩,(R u37 Z1873 37),(R u121 Z2974 121),Z5698⟩,⟨⟨Z924,(R Z7475 u80 80),Z924,Z924⟩,(R u111 (R u101 Z2313 101) 111),Z3276,(R Z6304 u80 80)⟩,⟨⟨(R u87 (R u71 Z1184 71) 87),Z7676,(R u87 (R u71 Z1184 71) 87),(R u87 (R u71 Z1184 71) 87)⟩,(R u98 Z2587 98),Z3663,(R Z6923 u77 77)⟩,⟨⟨Z1506,Z7849,Z1506,Z1506⟩,Z2806,Z5131,Z7035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z7237,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1546,Z2868,Z5323⟩,⟨⟨Z682,(R Z7399 u80 80),Z682,Z682⟩,Z2011,(R u121 Z3132 121),Z5807⟩,⟨⟨(R u68 Z1032 68),Z7520,(R u68 Z1032 68),(R u68 Z1032 68)⟩,(R u111 Z2409 111),Z3376,Z6484⟩,⟨⟨Z1307,(R Z7716 u108 108),Z1307,Z1307⟩,Z2662,Z3810,Z6951⟩⟩,⟨⟨⟨(R (R (R (R Z296 u66 66) u69 69) u72 72) u102 102),Z7287,(R (R (R (R Z296 u66 66) u69 69) u72 72) u102 102),(R (R (R (R Z296 u66 66) u69 69) u72 72) u102 102)⟩,(R (R Z1657 u80 80) u95 95),Z2890,Z5460⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z7431 u80 80),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,Z2133,Z3196,Z5872⟩,⟨⟨(R u21 Z1102 21),Z7563,(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2454,Z3472,(R Z6604 u108 108)⟩,⟨⟨(R u91 Z1391 91),Z7784,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u101 Z2729 101),Z3879,(R Z6985 u108 108)⟩⟩,⟨⟨⟨Z482,(R Z7311 u77 77),Z482,Z482⟩,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z2931 121),Z5603⟩,⟨⟨Z894,(R Z7459 u80 80),Z894,Z894⟩,Z2229,Z3264,Z6088⟩,⟨⟨Z1136,Z7659,Z1136,Z1136⟩,Z2556,Z3574,Z6905⟩,⟨⟨(R u21 Z1461 21),Z7813,(R u21 Z1461 21),(R u21 Z1461 21)⟩,Z2784,Z5092,Z7015⟩⟩,⟨⟨⟨(R (R Z639 u5 5) u15 15),(R Z7362 u77 77),(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,(R u37 Z1880 37),(R u121 Z2978 121),Z5728⟩,⟨⟨(R Z934 u66 66),(R Z7483 u80 80),(R Z934 u66 66),(R Z934 u66 66)⟩,Z2351,Z3282,(R Z6328 u80 80)⟩,⟨⟨(R u8 Z1218 8),Z7684,(R u8 Z1218 8),(R u8 Z1218 8)⟩,Z2621,Z3689,(R Z6929 u77 77)⟩,⟨Z1511,Z2833,Z5141,(R Z7180 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z7257,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u27 Z1560 27),Z2872,Z5409⟩,⟨⟨Z686,(R (R Z7404 u80 80) u108 108),Z686,Z686⟩,(R (R (R Z2059 u72 72) u102 102) u103 103),(R u121 Z3142 121),Z5844⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u23 23),Z7536,(R (R u21 (R Z1063 u5 5) 21) u23 23),(R (R u21 (R Z1063 u5 5) 21) u23 23)⟩,(R u111 (R u79 Z2421 79) 111),Z3413,Z6501⟩,⟨⟨Z1329,Z7727,Z1329,Z1329⟩,Z2670,Z3817,Z6957⟩⟩,⟨⟨⟨(R u8 Z368 8),(R (R Z7293 u77 77) u80 80),(R u8 Z368 8),(R u8 Z368 8)⟩,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),Z2897,Z5473⟩,⟨⟨(R u8 Z791 8),(R Z7436 u80 80),(R u8 Z791 8),(R u8 Z791 8)⟩,(R u98 Z2160 98),Z3202,Z6056⟩,⟨⟨Z1106,(R Z7636 u108 108),Z1106,Z1106⟩,(R u111 Z2469 111),Z3495,Z6624⟩,⟨⟨(R u91 Z1421 91),Z7794,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u101 Z2740 101),Z4957,Z6991⟩⟩,⟨⟨⟨Z492,(R Z7318 u77 77),Z492,Z492⟩,Z1826,(R u121 Z2935 121),Z5634⟩,⟨⟨Z908,(R Z7464 u80 80),Z908,Z908⟩,Z2239,Z3268,Z6188⟩,⟨⟨Z1140,Z7664,Z1140,Z1140⟩,Z2574,Z3613,Z6911⟩,⟨⟨(R (R Z1496 u77 77) u95 95),Z7817,(R (R Z1496 u77 77) u95 95),(R (R Z1496 u77 77) u95 95)⟩,Z2792,Z5098,(R Z7021 u108 108)⟩⟩,⟨⟨⟨(R (R Z644 u5 5) u15 15),(R Z7371 u77 77),(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,(R u37 (R Z1888 u5 5) 37),(R u57 (R u27 Z3012 27) 57),Z5736⟩,⟨⟨(R u91 (R u87 Z973 87) 91),(R Z7487 u80 80),(R u91 (R u87 Z973 87) 91),(R u91 (R u87 Z973 87) 91)⟩,Z2355,Z3306,(R Z6344 u80 80)⟩,⟨⟨(R u87 Z1229 87),Z7699,(R u87 Z1229 87),(R u87 Z1229 87)⟩,Z2642,Z3694,(R Z6934 u80 80)⟩,⟨Z1515,Z2843,Z5175,(R Z7190 u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18200 ok18200)
