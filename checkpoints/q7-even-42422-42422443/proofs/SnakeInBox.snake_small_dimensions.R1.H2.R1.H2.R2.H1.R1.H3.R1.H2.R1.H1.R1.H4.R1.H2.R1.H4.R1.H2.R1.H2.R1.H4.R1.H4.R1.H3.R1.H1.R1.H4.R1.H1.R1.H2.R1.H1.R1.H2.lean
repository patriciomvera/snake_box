import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s36881 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3440943) (lf 846758097832984596) (lf 155655)) (node (lf 57727649128485) (lf 1035923581135798318) (lf 57727649128485) (lf 57727649128485)) (node (lf 1026937276495052932) (lf 9298059819944828796958) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500509225) (lf 9395585036) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5436219425) (lf 3211631) (lf 7231916398394055458848) (lf 5436219425)) (node (lf 35737416622121) (lf 1144019867797536832) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544308438262509879316) (lf 900825490133680192) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 111830139851395718072385586) (lf 103365099356196) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 981871590588432522) (lf 86870746972188) (lf 9445723861019995635772) (lf 981871590588432522)) (node (lf 3825639465) (lf 1135033559263707238) (lf 3825639465) (lf 3825639465)) (node (lf 14967070875) (lf 9298167921729048674362) (lf 14967070875) (lf 14967070875)) (node (lf 17114816747) (lf 6051198665889813790732) (lf 17114816747) (lf 17114816747))) (node (node (lf 2214830105) (lf 878300894658461736) (lf 2214830105) (lf 2214830105)) (node (lf 1135012671898730668) (lf 864793387331960860) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 57731139264581) (lf 1112496869495832588) (lf 57731139264581) (lf 57731139264581)) (node (lf 70926620958785) (lf 6936642382528994508814) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1597603) (lf 3391803) (lf 999880487445594132) (lf 1597603)) (node (lf 1044931881915957412) (lf 963869285632622644) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 57729259987013) (lf 1026915284315570216) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846266603) (lf 9529802766) (lf 16846266603) (lf 16846266603))) (node (node (lf 99516071190675) (lf 3473785) (lf 990879885126402080) (lf 99516071190675)) (node (lf 434227) (lf 1144024265844047944) (lf 434227) (lf 434227)) (node (lf 134705007206549) (lf 1035944474071318612) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131093) (lf 120958090969136) (lf 8121131093) (lf 8121131093))) (node (node (lf 51129505521685) (lf 116557561364508) (lf 1153030364848586822) (lf 51129505521685)) (node (lf 12416524441) (lf 900806791724777500) (lf 12416524441) (lf 12416524441)) (node (lf 138553499295956) (lf 9371972920119112007752) (lf 138553499295956) (lf 138553499295956)) (node (lf 114852675792889672658288700) (lf 9445426597056309575692) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1008911880453079192) (lf 1035935127954047016) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953575583) (lf 1035937872303685660) (lf 12953575583) (lf 12953575583)) (node (lf 128108474425541) (lf 1062947928283119636) (lf 128108474425541) (lf 128108474425541)) (node (lf 17249018081) (lf 8707601871202370748430) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 10134610055) (lf 3457353) (lf 8560009910810986151962) (lf 10134610055)) (node (lf 130303739076749) (lf 900822189384204346) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794187) (lf 8486403086197690269736) (lf 1794187) (lf 1794187)) (node (lf 201219084509286) (lf 96766955749396) (lf 201219084509286) (lf 201219084509286))) (node (node (lf 14429659287) (lf 3473791) (lf 891802891542118436) (lf 14429659287)) (node (lf 134702591025317) (lf 1008923973604081750) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101255893) (lf 1144039661221429348) (lf 15101255893) (lf 15101255893)) (node (lf 16443547829) (lf 127556503011396) (lf 16443547829) (lf 16443547829))) (node (node (lf 52228882915351) (lf 756691608145297438) (lf 52228882915351) (lf 52228882915351)) (node (lf 855787295844221082) (lf 1026913080728420380) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918371161194654) (lf 9372081021903331885156) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445872513900345131228) (lf 1044912086343565324) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 99517413499043) (lf 109964250415176) (lf 99517413499043) (lf 99517413499043)) (node (lf 96718788228421268288176160) (lf 1135030259721961500) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 9003056068993060733092) (lf 1071944679626792992) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227927) (lf 8781532962685419290638) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1215997190170861574) (lf 3342687) (lf 8117450182627737239578) (lf 1215997190170861574)) (node (lf 61026049810447) (lf 900825487919087680) (lf 61026049810447) (lf 61026049810447)) (node (lf 16040845519) (lf 1026916384095633454) (lf 16040845519) (lf 16040845519)) (node (lf 17248936113) (lf 122056126218266) (lf 17248936113) (lf 17248936113))) (node (node (lf 10268893333) (lf 900827138058944536) (lf 8191201142220318539824) (lf 10268893333)) (node (lf 93696104730989123072213014) (lf 1117015862219309152) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711950537) (lf 9298059832039456702516) (lf 16711950537) (lf 16711950537)) (node (lf 13872496543863466164280) (lf 122060555403356) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8191075032088930599054) (lf 1008893187278503966) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11658630518499585720348) (lf 138550008840220) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 15101321437) (lf 655411) (lf 15101321437) (lf 15101321437)) (node (lf 140203773386943) (lf 8117459182130410602508) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1368103) (lf 139651064365182) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545776) (lf 954857689606422558) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407143297191) (lf 1112516664463523908) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440927) (lf 8559982885914686996500) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 8117360107336654782484) (lf 1204357)) (node (lf 10920940892388331929636) (lf 1135002772938129454) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1468229558448218118) (lf 9298113863140357341214) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 15638257865) (lf 108861046964236) (lf 15638257865) (lf 15638257865))) (node (node (lf 10403094675) (lf 3309935) (lf 8117414157129253093408) (lf 10403094675)) (node (lf 1369129474381430824) (lf 963880280748900424) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14295916741) (lf 1144019870012129344) (lf 14295916741) (lf 14295916741)) (node (lf 2007251) (lf 120957285662756) (lf 2007251) (lf 2007251))) (node (node (lf 18143888236565) (lf 11543863324) (lf 8707755023276515573828) (lf 18143888236565)) (node (lf 4362543129) (lf 1135043454868357240) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 9298059838636526469184) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 8117234002149041668108) (lf 16846119099) (lf 16846119099))) (node (node (lf 6509830173) (lf 878307491728326696) (lf 6509830173) (lf 6509830173)) (node (lf 4362592315) (lf 1026922976333217820) (lf 4362592315) (lf 4362592315)) (node (lf 59930430971973) (lf 1112516660705427468) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304359002305) (lf 6936669404126758780942) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 2483200005) (lf 3178813) (lf 8191345242015231868948) (lf 2483200005)) (node (lf 1342104577880973346) (lf 1026919680415924276) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 13490512069) (lf 1144008874627416104) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 108861181181966) (lf 1941613) (lf 1941613))) (node (node (lf 954846693886673028) (lf 3219847) (lf 8560280130087163756576) (lf 954846693886673028)) (node (lf 1466531) (lf 1008922874092453972) (lf 1466531) (lf 1466531)) (node (lf 52232641372183) (lf 1008923975818674262) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566517) (lf 107764756545596) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537050976269) (lf 123154631229468) (lf 9445795937305731367006) (lf 33537050976269)) (node (lf 1531963) (lf 1026907583170199580) (lf 1531963) (lf 1531963)) (node (lf 69825498701855) (lf 9372062992111659581512) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105067180253) (lf 7305631306099873546252) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 2885984291) (lf 1135014319756378152) (lf 2885984291) (lf 2885984291)) (node (lf 17114325179) (lf 1008922871206674460) (lf 17114325179) (lf 17114325179)) (node (lf 134706081112293) (lf 1112496870435356698) (lf 134706081112293) (lf 134706081112293)) (node (lf 9482770506747171569856) (lf 8117360104038119899150) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 13356032135) (lf 3490133) (lf 7231916395095520575514) (lf 13356032135)) (node (lf 1062946280693858444) (lf 963872584167505978) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 761937) (lf 8265096200508301541416) (lf 761937) (lf 761937)) (node (lf 17114718439) (lf 9932767252) (lf 17114718439) (lf 17114718439))) (node (node (lf 14429708439) (lf 711652313336627224) (lf 8560280132286187012132) (lf 14429708439)) (node (lf 134702322458773) (lf 1035945571368353878) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101255881) (lf 1144050656337707128) (lf 15101255881) (lf 15101255881)) (node (lf 1040503) (lf 13288210502) (lf 1040503) (lf 1040503))) (node (node (lf 86441664369572614550765582) (lf 783713205909569566) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1126004372998078618) (lf 1144006672784883740) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843297) (lf 16577101844) (lf 1843297) (lf 1843297)) (node (lf 9335178535360133824700) (lf 8117360102938608271372) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125905692598437) (lf 117660831809622) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197744829) (lf 1135032458745249820) (lf 141300197744829) (lf 141300197744829)) (node (lf 57731273482279) (lf 882803945067020336) (lf 57731273482279) (lf 57731273482279)) (node (lf 3473689) (lf 8191345238716696985614) (lf 3473689) (lf 3473689)))) (node (node (node (lf 927837190347636870) (lf 3514795) (lf 990876586591518746) (lf 927837190347636870)) (node (lf 131403519221927) (lf 963875882702389312) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728595) (lf 837768498280611892) (lf 1728595) (lf 1728595)) (node (lf 17248886961) (lf 96767761055776) (lf 17248886961) (lf 17248886961))) (node (node (lf 12416393365) (lf 1008889888743620632) (lf 8707746005082144538672) (lf 12416393365)) (node (lf 1515671) (lf 1144037459983581280) (lf 1515671) (lf 1515671)) (node (lf 1117015867253227720) (lf 9371846811632964010042) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16712114361) (lf 140752387571806) (lf 16712114361) (lf 16712114361))) (node (node (lf 8191210140077751713934) (lf 1035914785042776094) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557187757) (lf 963865983540641820) (lf 106115557187757) (lf 106115557187757)) (node (lf 17248821469) (lf 16577691740) (lf 17248821469) (lf 17248821469)) (node (lf 9445881518900173848766) (lf 1062926485121794060) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 11342766243) (lf 878304193596047406) (lf 11342766243) (lf 11342766243)) (node (lf 9445602263833815416992) (lf 1035922482899238942) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076870068535266164902) (lf 1112518863621029958) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227941) (lf 7231844334202947633172) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 8560136008302017871892) (lf 1204359)) (node (lf 97318121824421) (lf 837768496066019380) (lf 97318121824421) (lf 97318121824421)) (node (lf 127007083520135) (lf 9372080983420424912926) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638241449) (lf 127552744914956) (lf 15638241449) (lf 15638241449))) (node (node (lf 1220629) (lf 3391859) (lf 9445579730438756728864) (lf 1220629)) (node (lf 11879702697) (lf 1026930675532202056) (lf 11879702697) (lf 11879702697)) (node (lf 14832804037) (lf 1026930677746794568) (lf 14832804037) (lf 14832804037)) (node (lf 2056419) (lf 13153894442) (lf 2056419) (lf 2056419))) (node (node (lf 15944730714125) (lf 98965375057948) (lf 1071964470836330564) (lf 15944730714125)) (node (lf 8120639513) (lf 1144052853146370172) (lf 8120639513) (lf 8120639513)) (node (lf 8389369941) (lf 9298113886230101524552) (lf 8389369941) (lf 8389369941)) (node (lf 70926889607261) (lf 5903651734897633214476) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 53330676293657) (lf 954870334661230632) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228341807) (lf 1144016568389681180) (lf 4228341807) (lf 4228341807)) (node (lf 59930162274341) (lf 135799216144398) (lf 59930162274341) (lf 59930162274341)) (node (lf 17249067233) (lf 6936696425724523053070) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 8707908119275567382548) (lf 13221601413)) (node (lf 103915728511141) (lf 1116991672963498036) (lf 103915728511141) (lf 103915728511141)) (node (lf 127556839325892) (lf 7822257249148155150376) (lf 127556839325892) (lf 127556839325892)) (node (lf 139104127639781) (lf 127552879132686) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 954862087250813060) (lf 3441021) (lf 7231916400593078714404) (lf 954862087250813060)) (node (lf 64324987297813) (lf 1035944471856726100) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422856248573974) (lf 1026943871886327904) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980582645) (lf 122058407919676) (lf 16980582645) (lf 16980582645))) (node (node (lf 85835946946058649289785356) (lf 126453166161948) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 34638576050203) (lf 1144001175226662940) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195679) (lf 9298167936022699835476) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224719037) (lf 8560009903114404757516) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1351717) (lf 107214062059566) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 1135023662652096540) (lf 1581121) (lf 1581121)) (node (lf 128108474179749) (lf 1112485875721568288) (lf 128108474179749) (lf 128108474179749)) (node (lf 3482023) (lf 8117414147233648443406) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1269899) (lf 3424599) (lf 8781442897289941483546) (lf 1269899)) (node (lf 1433647) (lf 1026927929907249210) (lf 1433647) (lf 1433647)) (node (lf 892997) (lf 9150593959243499175976) (lf 892997) (lf 892997)) (node (lf 17114718383) (lf 87971265249306) (lf 17114718383) (lf 17114718383))) (node (node (lf 31338296188949) (lf 107213927677976) (lf 891820483057057834) (lf 31338296188949)) (node (lf 9002839869819446395028) (lf 1135024763170685014) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430052505) (lf 9371846805035894243374) (lf 14430052505) (lf 14430052505)) (node (lf 2089207) (lf 130855172161606) (lf 2089207) (lf 2089207))) (node (node (lf 88521357582479) (lf 878304192522305566) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311931) (lf 105564659515420) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332689952801) (lf 16577232932) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023726655) (lf 9445579719443640451084) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 125906229502117) (lf 125357413204068) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557171361) (lf 1144050653250650140) (lf 106115557171361) (lf 106115557171361)) (node (lf 108203214782563847118569510) (lf 1112496872717058108) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3195163) (lf 5903651739295679725588) (lf 3195163) (lf 3195163)))) (node (node (node (lf 3288457229) (lf 3539301) (lf 9445795899922336022554) (lf 3288457229)) (node (lf 131404458745999) (lf 1026926277485690944) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916691) (lf 864793394579767354) (lf 14295916691) (lf 14295916691)) (node (lf 140753462198448) (lf 10738073632) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 32437673631771) (lf 1035911486507892760) (lf 990888681219424304) (lf 32437673631771)) (node (lf 1564823) (lf 1117018061242564708) (lf 1564823) (lf 1564823)) (node (lf 1117015867253129368) (lf 9150539925943575281722) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2056315) (lf 639588115719241740) (lf 2056315) (lf 2056315))) (node (node (lf 35736342749213) (lf 1135014319085289502) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100906021037) (lf 1135002771930857500) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153045214564941984) (lf 16577822828) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023841377) (lf 9445723834631716569100) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 11745419427) (lf 900827139535339566) (lf 11745419427) (lf 11745419427)) (node (lf 1859779) (lf 7084387480700872769566) (lf 1859779) (lf 1859779)) (node (lf 57731273498697) (lf 1112518865902731368) (lf 57731273498697) (lf 57731273498697)) (node (lf 3506473) (lf 8191075026037589147668) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1335435) (lf 3473719) (lf 8560172037099036901396) (lf 1335435)) (node (lf 128104984289445) (lf 900818890849321012) (lf 128104984289445) (lf 128104984289445)) (node (lf 8486430125394151096454) (lf 900814494748966952) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638012073) (lf 81373390077966) (lf 15638012073) (lf 15638012073))) (node (node (lf 46732801187861) (lf 3375481) (lf 8191237162221244547104) (lf 46732801187861)) (node (lf 12953460909) (lf 1117002668079775816) (lf 12953460909) (lf 12953460909)) (node (lf 14295802005) (lf 1144024268058640456) (lf 14295802005) (lf 14295802005)) (node (lf 9224480056518695862450) (lf 103365904662576) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51129237069837) (lf 105562444922908) (lf 9445732872617296904260) (lf 51129237069837)) (node (lf 16711622837) (lf 756691601501437980) (lf 16711622837) (lf 16711622837)) (node (lf 1135030266232520916) (lf 9150593976835685220424) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70926889361469) (lf 693631313797922828) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 123708011454623) (lf 1008913530189774888) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341871) (lf 1135012667535654940) (lf 8523341871) (lf 8523341871)) (node (lf 107598678058756990325784612) (lf 846758101792555028) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 141304224751809) (lf 8191075022739054264334) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 882795696851353733) (lf 3522881) (lf 7305631313796454940698) (lf 882795696851353733)) (node (lf 130304812916909) (lf 1144013270727770164) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695883) (lf 7379562412976084877352) (lf 1695883) (lf 1695883)) (node (lf 139104127590573) (lf 84672327663636) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5838725143) (lf 3359103) (lf 882795692287361060) (lf 5838725143)) (node (lf 93091568007182266614972436) (lf 1135023663659057236) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967038103) (lf 1144037462198173792) (lf 14967038103) (lf 14967038103)) (node (lf 16980549861) (lf 108864805060676) (lf 16980549861) (lf 16980549861))) (node (node (lf 18144022454287) (lf 138547794247708) (lf 18144022454287) (lf 18144022454287)) (node (lf 94905178124557991190806554) (lf 864783491727163420) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140202699612319) (lf 9150621006130030886998) (lf 140202699612319) (lf 140202699612319)) (node (lf 139104664527069) (lf 7231862344203410636812) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10773348927598900822020) (lf 107214867365946) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 70922862469153) (lf 1144031961552699420) (lf 70922862469153) (lf 70922862469153)) (node (lf 134705543946405) (lf 1112510064977739808) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211535) (lf 882783597659455502) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11543879818) (lf 3211615) (lf 8560136011600552755226) (lf 11543879818)) (node (lf 61026184060943) (lf 1135009370007896122) (lf 61026184060943) (lf 61026184060943)) (node (lf 892941) (lf 9150611973642008690728) (lf 892941) (lf 892941)) (node (lf 17248936173) (lf 107762474844186) (lf 17248936173) (lf 17248936173))) (node (node (lf 1261038683667218452) (lf 837753102903230488) (lf 1044942872669356074) (lf 1261038683667218452)) (node (lf 417815) (lf 1026943869671735392) (lf 417815) (lf 417815)) (node (lf 15101239449) (lf 9150449850652492824628) (lf 15101239449) (lf 15101239449)) (node (lf 70926621024313) (lf 15570108496) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 122608365609119) (lf 900827138461597726) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738221977629) (lf 123156845821980) (lf 35738221977629) (lf 35738221977629)) (node (lf 12986944728738600452128) (lf 13154803780) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 115457138711704186634616894) (lf 8191237151226128269324) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8412490009117514285188) (lf 136352529481848) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197695665) (lf 7379454321087469649950) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407277777095) (lf 1112516663926652988) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326235) (lf 7231817312605183361044) (lf 3326235) (lf 3326235)))) (node (node (node (lf 5436219407) (lf 3457383) (lf 990879885126090784) (lf 5436219407)) (node (lf 1071961176731410574) (lf 1116998270033264704) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8043744303020015894674) (lf 1026922981165400122) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 958547) (lf 129753110380576) (lf 958547) (lf 958547))) (node (node (lf 1270046982634954770) (lf 1134990678310223896) (lf 8117450201319434911804) (lf 1270046982634954770)) (node (lf 2023575) (lf 1144039659006836836) (lf 2023575) (lf 2023575)) (node (lf 16846135515) (lf 9371909862027747311674) (lf 16846135515) (lf 16846135515)) (node (lf 17114833147) (lf 8117206980551277395980) (lf 17114833147) (lf 17114833147))) (node (node (lf 53328528793625) (lf 107213927809064) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100905971885) (lf 900818886352863260) (lf 139100905971885) (lf 139100905971885)) (node (lf 15504007331) (lf 1112477078286237708) (lf 15504007331) (lf 15504007331)) (node (lf 70927023611969) (lf 8707908114877520871436) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 15503515783) (lf 1008901983371526190) (lf 15503515783) (lf 15503515783)) (node (lf 1026937276696404162) (lf 8264979101420431556638) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 57731273269289) (lf 81373255860236) (lf 57731273269289) (lf 57731273269289)) (node (lf 3244331) (lf 7231862348601457147924) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 286739) (lf 3457327) (lf 81369229508628) (lf 286739)) (node (lf 57728185999397) (lf 1035935128356700206) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630279) (lf 9371846796239801221150) (lf 1630279) (lf 1630279)) (node (lf 15638257893) (lf 96766418878476) (lf 15638257893) (lf 15638257893))) (node (node (lf 1543675923) (lf 3244399) (lf 792721500716531744) (lf 1543675923)) (node (lf 3288719401) (lf 1144021520621748288) (lf 3288719401) (lf 3288719401)) (node (lf 12544308434414017740820) (lf 1035933478955040832) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023669) (lf 107763145932836) (lf 2023669) (lf 2023669))) (node (node (lf 981886983952621706) (lf 107212987154460) (lf 891820483728162884) (lf 981886983952621706)) (node (lf 3825639449) (lf 1135033563021803622) (lf 3825639449) (lf 3825639449)) (node (lf 14698569883) (lf 9371954898024021098554) (lf 14698569883) (lf 14698569883)) (node (lf 17114816731) (lf 6936642381429482881036) (lf 17114816731) (lf 17114816731))) (node (node (lf 35736342732825) (lf 837761898996252712) (lf 35736342732825) (lf 35736342732825)) (node (lf 1135011022429913260) (lf 900822184887795740) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 57731139264549) (lf 135799081926668) (lf 57731139264549) (lf 57731139264549)) (node (lf 141304359002361) (lf 7231790287708884205582) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 1044916484390387732) (lf 7158066364012550996100)) (node (lf 1044936279962468516) (lf 963877534721294388) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729796874311) (lf 1035922483570327592) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943843) (lf 96766553096206) (lf 16040943843) (lf 16040943843))) (node (node (lf 99516071190661) (lf 3506553) (lf 1044923081460154400) (lf 99516071190661)) (node (lf 483379) (lf 1144024269602144328) (lf 483379) (lf 483379)) (node (lf 9003002017000365523092) (lf 1117009267364134996) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121131061) (lf 127555160834096) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537319477261) (lf 116561319460892) (lf 9445777909713082318918) (lf 33537319477261)) (node (lf 16711622825) (lf 954849988058529820) (lf 16711622825) (lf 16711622825)) (node (lf 1826911) (lf 9150620998433449492552) (lf 1826911) (lf 1826911)) (node (lf 114852565098911132447113276) (lf 720652909012058124) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 123158188531870) (lf 1116985075893731368) (lf 123158188531870) (lf 123158188531870)) (node (lf 17114341567) (lf 1117002666804314140) (lf 17114341567) (lf 17114341567)) (node (lf 130307497681093) (lf 1112518860265586708) (lf 130307497681093) (lf 130307497681093)) (node (lf 17249018049) (lf 882783596853936142) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11208351879) (lf 3375445) (lf 6936714446720102334490) (lf 11208351879)) (node (lf 130304812884109) (lf 900827140340645946) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925259) (lf 9150485872852442087464) (lf 1925259) (lf 1925259)) (node (lf 201218077802542) (lf 103364025614356) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 10671546515) (lf 3506559) (lf 8560181053094384680996) (lf 10671546515)) (node (lf 103915996881045) (lf 1008923977362178134) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430150857) (lf 1117019162968784998) (lf 14430150857) (lf 14430150857)) (node (lf 16443416757) (lf 129755526299716) (lf 16443416757) (lf 16443416757))) (node (node (lf 52228882915343) (lf 878294296917508126) (lf 52228882915343) (lf 52228882915343)) (node (lf 1126004373065261234) (lf 1035920280117379100) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371954918371161129118) (lf 12013633548) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445872513900345131196) (lf 7231916387398939181068) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 125906229436579) (lf 116559776407636) (lf 125906229436579) (lf 125906229436579)) (node (lf 96718788228421268019740704) (lf 1144037459110920220) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9003074083391570215076) (lf 1112496871106445348) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375385) (lf 891790796914212878) (lf 3375385) (lf 3375385)))) (node (node (node (lf 96217938911367) (lf 3375457) (lf 8191237158922709663770) (lf 96217938911367)) (node (lf 61026049777679) (lf 900827140743299136) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966972559) (lf 1116988376643207214) (lf 14966972559) (lf 14966972559)) (node (lf 17248919785) (lf 127553684439066) (lf 17248919785) (lf 17248919785))) (node (node (lf 10805780631) (lf 954846693215076376) (lf 7305793455477668479024) (lf 10805780631)) (node (lf 1515699) (lf 1117015865977405536) (lf 1515699) (lf 1515699)) (node (lf 15101141145) (lf 9371846808334429126708) (lf 15101141145) (lf 15101141145)) (node (lf 13872528070710259417144) (lf 127558113624156) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 8191210140627843104918) (lf 1008913529518686238) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11658900736126696767516) (lf 139649520484380) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 123710025212065) (lf 1466448) (lf 123710025212065) (lf 123710025212065)) (node (lf 9445881521099734106334) (lf 9445624755439914237964) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3154452519) (lf 810743599766863918) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933595545760) (lf 963864888861179934) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076870068535266394310) (lf 1112519962998456388) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490079) (lf 8707556838504631844884) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 7231970434992514236436) (lf 1335429)) (node (lf 10920940896786378440740) (lf 1135014320159031342) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 113812943986823) (lf 9298122870339612098590) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638257833) (lf 9395896332) (lf 15638257833) (lf 15638257833))) (node (node (lf 14161191059) (lf 3342703) (lf 8191201133424225517600) (lf 14161191059)) (node (lf 106114751783085) (lf 963880284506996808) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916693) (lf 954873083708735560) (lf 14295916693) (lf 14295916693)) (node (lf 2007219) (lf 127554355527716) (lf 2007219) (lf 2007219))) (node (node (lf 18143888236557) (lf 13087637532) (lf 8781541999571487998020) (lf 18143888236557)) (node (lf 8120705081) (lf 1135043458626453624) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057749) (lf 9371846814931498893376) (lf 68725987057749) (lf 68725987057749)) (node (lf 9372081034554964132026) (lf 8559955859918876213260) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 53330676293661) (lf 900812293779554344) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592303) (lf 1035930175722176540) (lf 4362592303) (lf 4362592303)) (node (lf 59930430971941) (lf 720654009127665678) (lf 59930430971941) (lf 59930430971941)) (node (lf 17249067257) (lf 8117261024846317568014) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 4630814725) (lf 3244349) (lf 8560280123490093989908) (lf 4630814725)) (node (lf 163830319898658) (lf 1026927929504596020) (lf 163830319898658) (lf 163830319898658)) (node (lf 128106595147973) (lf 7379481348182792060968) (lf 128106595147973) (lf 128106595147973)) (node (lf 200119438647396) (lf 9530114062) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 954862087250813074) (lf 3375485) (lf 8781641058972081029152) (lf 954862087250813074)) (node (lf 1466515) (lf 1008922877850550356) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672326) (lf 1117010366875762774) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7852564565) (lf 108864268189756) (lf 7852564565) (lf 7852564565))) (node (node (lf 51129237020685) (lf 123158389325852) (lf 51129237020685) (lf 51129237020685)) (node (lf 34638710399019) (lf 1035914782559158300) (lf 34638710399019) (lf 34638710399019)) (node (lf 69825364418591) (lf 9372081006510169096264) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105067180221) (lf 720652911562194956) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 11208532131) (lf 1144006673658003496) (lf 11208532131) (lf 11208532131)) (node (lf 12819226783) (lf 1026937269984591900) (lf 12819226783) (lf 12819226783)) (node (lf 130307766132933) (lf 1112511164086730778) (lf 130307766132933) (lf 130307766132933)) (node (lf 3318163) (lf 8560081961807954444302) (lf 3318163) (lf 3318163)))) (node (node (node (lf 891803995751956615) (lf 3539285) (lf 792718202181648410) (lf 891803995751956615)) (node (lf 1062952877965025420) (lf 1008908580441292858) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 893009) (lf 9298113868637915480104) (lf 893009) (lf 893009)) (node (lf 16040911055) (lf 120956211920916) (lf 16040911055) (lf 16040911055))) (node (node (lf 7895918115861830975622) (lf 756688309610414104) (lf 882802288551657514) (lf 7895918115861830975622)) (node (lf 6936804533563976614036) (lf 1035945575126450262) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711950551) (lf 1144052855360962684) (lf 16711950551) (lf 16711950551)) (node (lf 974951) (lf 120959567364166) (lf 974951) (lf 974951))) (node (node (lf 88521357615247) (lf 810734803673841694) (lf 88521357615247) (lf 88521357615247)) (node (lf 1548349) (lf 95669054717980) (lf 1548349) (lf 1548349)) (node (lf 53332690051153) (lf 10737836064) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445872510601273245884) (lf 7231970430594467725324) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 99517145063557) (lf 123156846174304) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115691323553) (lf 1144039658134208540) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029942616135) (lf 1112496871911751728) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490073) (lf 9445723835731228196878) (lf 3490073) (lf 3490073)))) (node (node (node (lf 927837191354310794) (lf 3375461) (lf 8191345245313766752282) (lf 927837191354310794)) (node (lf 105015240155279) (lf 963877535526600768) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167571) (lf 864790096044884020) (lf 5839167571) (lf 5839167571)) (node (lf 140753462198504) (lf 103364830920736) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 12416458905) (lf 1008913529116033048) (lf 8781532981377116962864) (lf 12416458905)) (node (lf 2023609) (lf 1144037463741677664) (lf 2023609) (lf 2023609)) (node (lf 1008923978503880856) (lf 8265096210403906191418) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 17249018089) (lf 5460875833932270125068) (lf 17249018089) (lf 17249018089))) (node (node (lf 1318945) (lf 1116979578335592478) (lf 1318945) (lf 1318945)) (node (lf 139101174472891) (lf 1008901980485435420) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101304993) (lf 16577708126) (lf 15101304993) (lf 15101304993)) (node (lf 9408965512754617893054) (lf 1071933684510752780) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11745435815) (lf 864786795295408174) (lf 11745435815) (lf 11745435815)) (node (lf 1614019) (lf 1116987276192055326) (lf 1614019) (lf 1614019)) (node (lf 9076870067985174806694) (lf 135805256138832) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375401) (lf 7305631310497920057364) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 9445579723841686962196) (lf 1335431)) (node (lf 128104447402149) (lf 878304193998700596) (lf 128104447402149) (lf 128104447402149)) (node (lf 127008023044231) (lf 783720904437121064) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835899561) (lf 129751768203276) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 29139004497941) (lf 3424627) (lf 7305793446681575456800) (lf 29139004497941)) (node (lf 12953460911) (lf 1026930679290298440) (lf 12953460911) (lf 12953460911)) (node (lf 16443482325) (lf 1035937877001551944) (lf 16443482325) (lf 16443482325)) (node (lf 2056403) (lf 13288128554) (lf 2056403) (lf 2056403))) (node (node (lf 33537051025429) (lf 107214463729692) (lf 8560280149878373056580) (lf 33537051025429)) (node (lf 12953526453) (lf 1144052856904466556) (lf 12953526453) (lf 12953526453)) (node (lf 68725718556701) (lf 9371900862525073948744) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889558109) (lf 6936669403027247153164) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 6510092321) (lf 963862688562855976) (lf 6510092321) (lf 6510092321)) (node (lf 4228341791) (lf 900825483422728220) (lf 4228341791) (lf 4228341791)) (node (lf 107598678076773038304280644) (lf 1112511163281424398) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 17249067201) (lf 7231844330904412749838) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 11074183301) (lf 3375425) (lf 6493974574551758274586) (lf 11074183301)) (node (lf 97318390243469) (lf 1116999922052169780) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695939) (lf 8264979106917989695528) (lf 1695939) (lf 1695939)) (node (lf 16980484325) (lf 129751902421006) (lf 16980484325) (lf 16980484325))) (node (node (lf 1237015) (lf 3473789) (lf 792723699739787300) (lf 1237015)) (node (lf 93089501971846011145191444) (lf 1035944475614822484) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14967038163) (lf 1035951071141085280) (lf 14967038163) (lf 14967038163)) (node (lf 16712114405) (lf 127555966140476) (lf 16712114405) (lf 16712114405))) (node (node (lf 85837127663781805736280084) (lf 126456924258332) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 67623924883483) (lf 94569274605596) (lf 67623924883483) (lf 67623924883483)) (node (lf 140202833862871) (lf 9298185950421209350228) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224653533) (lf 8781370831999322030092) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 55528894308389) (lf 98967590363188) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738221944865) (lf 1144030862041055260) (lf 35738221944865) (lf 35738221944865)) (node (lf 134706081079493) (lf 1112492472791433248) (lf 134706081079493) (lf 134706081079493)) (node (lf 3514795) (lf 8560136005003482988558) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155085) (lf 3473751) (lf 7231970438291049119770) (lf 1155085)) (node (lf 26941189349391) (lf 1035930178205564986) (lf 26941189349391) (lf 26941189349391)) (node (lf 565261) (lf 9298167911833444024360) (lf 565261) (lf 565261)) (node (lf 140203773452463) (lf 90170288537626) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10330428900450345598996) (lf 783709907374686232) (lf 107757508788266) (lf 10330428900450345598996)) (node (lf 9002857884217955877012) (lf 1135024766928781398) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711868569) (lf 7379535397975390371892) (lf 16711868569) (lf 16711868569)) (node (lf 2023655) (lf 140750776959046) (lf 2023655) (lf 2023655))) (node (node (lf 122606352326807) (lf 864777999202385950) (lf 122606352326807) (lf 122606352326807)) (node (lf 33539064504349) (lf 109962706092060) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010329633) (lf 12013928496) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023595583) (lf 7305793435686459179020) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 125906229436549) (lf 126455381057638) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557105825) (lf 1144052852273938460) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407277777123) (lf 990895284127760444) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244315) (lf 6051225691885624573972) (lf 3244315) (lf 3244315)))) (node (node (node (lf 5435940877) (lf 3359079) (lf 6936714450018637217824) (lf 5435940877)) (node (lf 855780697969049742) (lf 1026927930309902400) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14698602707) (lf 900822191598796858) (lf 14698602707) (lf 14698602707)) (node (lf 140753462165680) (lf 120957017227296) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 10404224882845128286226) (lf 1035935126880305176) (lf 1044931877553176624) (lf 10404224882845128286226)) (node (lf 2023615) (lf 1117018065000661092) (lf 2023615) (lf 2023615)) (node (lf 1117015867118911640) (lf 9298113878533520130106) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8523849851) (lf 6493893502061884063756) (lf 8523849851) (lf 8523849851))) (node (node (lf 53328528793629) (lf 1144001176099864606) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557138605) (lf 1144009971319816220) (lf 106115557138605) (lf 106115557138605)) (node (lf 1859683) (lf 1112467182681440268) (lf 1859683) (lf 1859683)) (node (lf 70927023841345) (lf 8560289126291302236172) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15503515811) (lf 954858787842981934) (lf 15503515811) (lf 15503515811)) (node (lf 1613893) (lf 7379535385880762466334) (lf 1613893) (lf 1613893)) (node (lf 57731273498665) (lf 1071986465699643500) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522857) (lf 8560009907512451268628) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1597579) (lf 3506487) (lf 8117459186528457113620) (lf 1597579)) (node (lf 128105521225897) (lf 900827139937992756) (lf 128105521225897) (lf 128105521225897)) (node (lf 8486466157489704943750) (lf 954857690277511208) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150634525732254580904) (lf 84671925010446) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 83417800140907063963435012) (lf 3408249) (lf 8560172043696106668064) (lf 83417800140907063963435012)) (node (lf 12953460905) (lf 1117002671837872200) (lf 12953460905) (lf 12953460905)) (node (lf 16443416725) (lf 963886880033259604) (lf 16443416725) (lf 16443416725)) (node (lf 2007157) (lf 107763951239216) (lf 2007157) (lf 2007157))) (node (node (lf 51131384569883) (lf 107215269134364) (lf 8707908145663846449220) (lf 51131384569883)) (node (lf 12953526441) (lf 94568603435036) (lf 12953526441) (lf 12953526441)) (node (lf 123160135155924) (lf 9371954905720602493000) (lf 123160135155924) (lf 123160135155924)) (node (lf 68726792364093) (lf 8117261023746805940236) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 123708011454617) (lf 1026913083346157608) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341855) (lf 1144019866924613660) (lf 8523341855) (lf 8523341855)) (node (lf 107598678076771388835266596) (lf 882803943187972116) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 17249050849) (lf 8560009904213916385294) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1105927) (lf 3547567) (lf 720660608143589402) (lf 1105927)) (node (lf 130304007577741) (lf 1144021519816441908) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794243) (lf 8265006128515753967656) (lf 1794243) (lf 1794243)) (node (lf 1135037413930598572) (lf 87970862596116) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 84023517438318590189256710) (lf 3383707) (lf 8117450188125295378468) (lf 84023517438318590189256710)) (node (lf 103916265447589) (lf 1135023667417153620) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430036119) (lf 1035953270164340836) (lf 14430036119) (lf 14430036119)) (node (lf 16980549845) (lf 13153992772) (lf 16980549845) (lf 16980549845))) (node (node (lf 52229017165851) (lf 138551552344092) (lf 52229017165851) (lf 52229017165851)) (node (lf 105016045559963) (lf 900812289282998300) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699579551) (lf 9298185957018279116896) (lf 140202699579551) (lf 140202699579551)) (node (lf 139104664527037) (lf 8707601870102859120652) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10773348927599102173188) (lf 105564660129856) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 96716463925156082222497824) (lf 1026943867054456860) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 9003074085041039229124) (lf 1112511164489383968) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178773) (lf 8117450176030667472910) (lf 3178773) (lf 3178773)))) (node (node (node (lf 94567463469188) (lf 3277151) (lf 8707709964190497603610) (lf 94567463469188)) (node (lf 25841409253391) (lf 1135014320964337722) (lf 25841409253391) (lf 25841409253391)) (node (lf 14966972615) (lf 9150620980841263448104) (lf 14966972615) (lf 14966972615)) (node (lf 16040960177) (lf 108861986488346) (lf 16040960177) (lf 16040960177))) (node (node (lf 1261038684137005078) (lf 864774700667502616) (lf 1071964470836232234) (lf 1261038684137005078)) (node (lf 516119) (lf 1026943873429831776) (lf 516119) (lf 516119)) (node (lf 16711852233) (lf 9298023803242437673012) (lf 16711852233) (lf 16711852233)) (node (lf 13872528070710259515496) (lf 15838576720) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 105014032031887) (lf 954849991749959710) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311925) (lf 125355869110300) (lf 68723839311925) (lf 68723839311925)) (node (lf 12987084341976450695200) (lf 16577495108) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 115457138711701987074490430) (lf 8560172032700990390284) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8412526037914533249156) (lf 138550008963196) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197695649) (lf 7822176178857304195102) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407277777063) (lf 107764152664132) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490077) (lf 7305604288900155785236) (lf 3490077) (lf 3490077)))) (node (node (node (lf 3288604685) (lf 3539303) (lf 999887084515049504) (lf 3288604685)) (node (lf 8781505959783715618958) (lf 1116999922857476160) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1744981) (lf 1116994973712973882) (lf 1744981) (lf 1744981)) (node (lf 958515) (lf 130852622024736) (lf 958515) (lf 958515))) (node (node (lf 102815008776339) (lf 1135014318682636312) (lf 8560172059089269456956) (lf 102815008776339)) (node (lf 9076653869361316282518) (lf 1144039662764933220) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832853147) (lf 8412724206189379584058) (lf 14832853147) (lf 14832853147)) (node (lf 16980599019) (lf 8559928838321111941132) (lf 16980599019) (lf 16980599019))) (node (node (lf 4362346527) (lf 783718703467708456) (lf 4362346527) (lf 4362346527)) (node (lf 864795044787683500) (lf 1008905279020367900) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 15772442787) (lf 1112479277309526028) (lf 15772442787) (lf 15772442787)) (node (lf 70926889590881) (lf 8781695091172493295628) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 8486285992611741450374) (lf 1008913530592428078) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 954873085387358340) (lf 9150422816960100646942) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66527500738633) (lf 84671790792716) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260715) (lf 738671708118220820) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 1106053) (lf 3178801) (lf 7231916391796985692180) (lf 1106053)) (node (lf 10920724719606218145828) (lf 1116988374428614702) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 56630687899719) (lf 8265096195010743402526) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835916005) (lf 103363488743436) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1812111379) (lf 3260783) (lf 8560081971703559094304) (lf 1812111379)) (node (lf 4362477615) (lf 954873081494143048) (lf 4362477615) (lf 4362477615)) (node (lf 12544308438262509764628) (lf 1116998272247857216) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2056437) (lf 108862657576996) (lf 2056437) (lf 2056437))) (node (node (lf 981886983751221386) (lf 92368305192988) (lf 8117459212916736180292) (lf 981886983751221386)) (node (lf 8120639541) (lf 1144040758518464614) (lf 8120639541) (lf 8120639541)) (node (lf 16846119067) (lf 9298276008120105762874) (lf 16846119067) (lf 16846119067)) (node (lf 17114816699) (lf 7231790286609372577804) (lf 17114816699) (lf 17114816699))) (node (node (lf 53328528777241) (lf 878304193193394216) (lf 53328528777241) (lf 53328528777241)) (node (lf 1135012671898681516) (lf 954865381221548060) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 59930162520133) (lf 1112510063635562508) (lf 59930162520133) (lf 59930162520133)) (node (lf 17249067261) (lf 8117234003248553295886) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1089541) (lf 3506491) (lf 1071938082557263892) (lf 1089541)) (node (lf 1044936280432255142) (lf 1008905281906409524) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 57729796874309) (lf 1116987276863143976) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846282987) (lf 103363622961166) (lf 16846282987) (lf 16846282987))) (node (node (lf 117110136316053) (lf 3539321) (lf 1153009474127659040) (lf 117110136316053)) (node (lf 1482931) (lf 963886877818667092) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 1135023665873649748) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 130853695766576) (lf 8389566565) (lf 8389566565))) (node (node (lf 51129505521677) (lf 117657073008668) (lf 1044956066809086032) (lf 51129505521677)) (node (lf 16711622809) (lf 963857187447488540) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701911) (lf 9371981927318366765128) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224768221) (lf 6936696424625011425292) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1008911880453079192) (lf 1116999921246863400) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819325103) (lf 1135017065582231580) (lf 12819325103) (lf 12819325103)) (node (lf 130307497681061) (lf 806232304564568090) (lf 130307497681061) (lf 130307497681061)) (node (lf 141303956119745) (lf 7231916388498450808846) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 13355835527) (lf 3391829) (lf 738675006653104154) (lf 13355835527)) (node (lf 846773498580074636) (lf 954865384912748602) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1053962173398139018) (lf 9298059825442386935848) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 201219084509230) (lf 107762072190996) (lf 201219084509230) (lf 201219084509230))) (node (node (lf 14429642899) (lf 83572212072472) (lf 1044925280483409956) (lf 14429642899)) (node (lf 134702859460773) (lf 1026938372113596502) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711868629) (lf 1135033561478299750) (lf 16711868629) (lf 16711868629)) (node (lf 9298276040562678857908) (lf 130855037943876) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 86440483642843358226989070) (lf 94568604327966) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 9224227824150620029082) (lf 1116985074618007580) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371954918370892693662) (lf 16577036300) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445872513900345000124) (lf 7305703363693911605260) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 99517413531813) (lf 116561320181844) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115691421873) (lf 1035953265466703900) (lf 106115691421873) (lf 106115691421873)) (node (lf 9003074085041038983332) (lf 107764152565802) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408153) (lf 9445624756539425865742) (lf 3408153) (lf 3408153)))) (node (node (node (lf 783713206178758790) (lf 3440993) (lf 8560172040397571784730) (lf 783713206178758790)) (node (lf 91277957943850287122137102) (lf 954868683447631936) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040714383) (lf 1135002775152721966) (lf 16040714383) (lf 16040714383)) (node (lf 15906709681) (lf 140747824168986) (lf 15906709681) (lf 15906709681))) (node (node (lf 101715631349909) (lf 954870333587488792) (lf 882802289357127728) (lf 101715631349909)) (node (lf 1564857) (lf 1135030260728823904) (lf 1564857) (lf 1564857)) (node (lf 16711950489) (lf 9298023806540972556346) (lf 16711950489) (lf 16711950489)) (node (lf 17249018101) (lf 140752253354076) (lf 17249018101) (lf 17249018101))) (node (node (lf 8191210140627843104910) (lf 1026907585788018718) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11658900736126696718364) (lf 837765192095219740) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 17248821471) (lf 974928) (lf 17248821471) (lf 17248821471)) (node (lf 9445881521099734106302) (lf 990868890010124300) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6912548903) (lf 878300895061114926) (lf 6912548903) (lf 6912548903)) (node (lf 9445602264933595480224) (lf 1008900885134966814) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870068535266394278) (lf 108863664291910) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178789) (lf 6493974571253223391252) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3473717) (lf 7305757411287486660628) (lf 1597573)) (node (lf 10920940896786848227366) (lf 1144009972192886830) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 127008023060679) (lf 9298185920734395400222) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712016101) (lf 120955675049996) (lf 16712016101) (lf 16712016101))) (node (node (lf 14161240211) (lf 3482023) (lf 8560136014899087638560) (lf 14161240211)) (node (lf 11879702701) (lf 1008916277022687304) (lf 11879702701) (lf 11879702701)) (node (lf 121510330785989) (lf 963880282963492936) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056439) (lf 140748495257636) (lf 2056439) (lf 2056439))) (node (node (lf 33537319477275) (lf 95666840125468) (lf 990899676335702084) (lf 33537319477275)) (node (lf 3825541145) (lf 1144050654123114616) (lf 3825541145) (lf 3825541145)) (node (lf 53332555767837) (lf 9372081002112122585152) (lf 53332555767837) (lf 53332555767837)) (node (lf 2072701) (lf 8707529812508821061644) (lf 2072701) (lf 2072701))) (node (node (lf 4362346521) (lf 900827139132686376) (lf 4362346521) (lf 4362346521)) (node (lf 4362592287) (lf 1116994970222805020) (lf 4362592287) (lf 4362592287)) (node (lf 64328477483045) (lf 1112485874513608718) (lf 64328477483045) (lf 64328477483045)) (node (lf 141304358969569) (lf 8781343811501069385742) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 10000375941) (lf 3277117) (lf 8707854076080038838292) (lf 10000375941)) (node (lf 163831125229611) (lf 1035926879670681652) (lf 163831125229611) (lf 163831125229611)) (node (lf 15638012103) (lf 7084360464600666636328) (lf 15638012103) (lf 15638012103)) (node (lf 15906726117) (lf 120955809267726) (lf 15906726117) (lf 15906726117))) (node (node (lf 7822230218758660702340) (lf 3391869) (lf 882795691481841700) (lf 7822230218758660702340)) (node (lf 1482805) (lf 1026937272601968724) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672278) (lf 1135024765385277526) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852564533) (lf 12617121852) (lf 7852564533) (lf 7852564533))) (node (node (lf 51131384569877) (lf 125353654517788) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064422427) (lf 1116979577059786780) (lf 33539064422427) (lf 33539064422427)) (node (lf 1576312652513853470) (lf 8412724220483030745172) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 139105067049149) (lf 8117288045344570212364) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15235063971) (lf 1144021519011135528) (lf 15235063971) (lf 15235063971)) (node (lf 17114325167) (lf 1035944469373550620) (lf 17114325167) (lf 17114325167)) (node (lf 130307766132901) (lf 87964353118240) (lf 130307766132901) (lf 130307766132901)) (node (lf 3416479) (lf 7231970431693979353102) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155211) (lf 3359063) (lf 8117360110635189665818) (lf 1155211)) (node (lf 1062952877763625100) (lf 1008913531397734458) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 663565) (lf 8412724196293774934056) (lf 663565) (lf 663565)) (node (lf 16040911023) (lf 122055723565076) (lf 16040911023) (lf 16040911023))) (node (node (lf 1253401) (lf 878294296514854936) (lf 990888681219162154) (lf 1253401)) (node (lf 9002857885867424759972) (lf 1117010364661170262) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101255833) (lf 8264979110216524578862) (lf 15101255833) (lf 15101255833)) (node (lf 974935) (lf 122059079008326) (lf 974935) (lf 974935))) (node (node (lf 105014166282395) (lf 878300893987373086) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738222026805) (lf 98967589650460) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010329693) (lf 12013797408) (lf 70925010329693) (lf 70925010329693)) (node (lf 2089087) (lf 8117414146134136815628) (lf 2089087) (lf 2089087))) (node (node (lf 125906229469349) (lf 123158389948512) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197744817) (lf 1117019159478976540) (lf 141300197744817) (lf 141300197744817)) (node (lf 108203214782563847118798886) (lf 135801497845808) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522841) (lf 8560289127390813863950) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7600842271574514024582) (lf 3391845) (lf 8707854079378573721626) (lf 7600842271574514024582)) (node (lf 131403519221903) (lf 1008911878976176192) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430150867) (lf 1035926881885274164) (lf 14430150867) (lf 14430150867)) (node (lf 1153052362330144944) (lf 107762877497376) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 828750302635278484) (lf 1026904287253135384) (lf 891809488611885104) (lf 828750302635278484)) (node (lf 1564851) (lf 1035953267949748324) (lf 1564851) (lf 1564851)) (node (lf 1117015867253227672) (lf 8412670162993851039802) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17249018041) (lf 5682236762817187397644) (lf 17249018041) (lf 17249018041))) (node (node (lf 18144022470681) (lf 1116999920575774750) (lf 18144022470681) (lf 18144022470681)) (node (lf 103916399665325) (lf 1026916379263352860) (lf 103916399665325) (lf 103916399665325)) (node (lf 141302345474209) (lf 15570722920) (lf 141302345474209) (lf 141302345474209)) (node (lf 2105473) (lf 8191345237617185357836) (lf 2105473) (lf 2105473))) (node (node (lf 11342766215) (lf 878307492130979886) (lf 11342766215) (lf 11342766215)) (node (lf 1630403) (lf 1135001674701570078) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 1112516666074136668) (lf 1908841) (lf 1908841)) (node (lf 3424553) (lf 720657309608706068) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 882786896194338836) (lf 1597575)) (node (lf 128104984289447) (lf 864790093830291508) (lf 128104984289447) (lf 128104984289447)) (node (lf 8486466157489772093634) (lf 810742502201393192) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16712016073) (lf 130851279847436) (lf 16712016073) (lf 16712016073))) (node (node (lf 46731190542357) (lf 3539315) (lf 882793493264105504) (lf 46731190542357)) (node (lf 106114751766697) (lf 1035937874786959432) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832803989) (lf 1117002670294368328) (lf 14832803989) (lf 14832803989)) (node (lf 2056371) (lf 655402) (lf 2056371) (lf 2056371))) (node (node (lf 51129237069845) (lf 102263909990428) (lf 8707854102468317904964) (lf 51129237069845)) (node (lf 12416622761) (lf 9298023787849274884120) (lf 12416622761) (lf 12416622761)) (node (lf 123709890978005) (lf 9371909869724328706120) (lf 123709890978005) (lf 123709890978005)) (node (lf 70926889492573) (lf 7231817308207136849932) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 106113677910169) (lf 963877533915988008) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523341883) (lf 1008911876090232860) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280612) (lf 806234503185203220) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304358772929) (lf 720654011073822734) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13221666949) (lf 3408193) (lf 6936696432321592819738) (lf 13221666949)) (node (lf 130304007577765) (lf 1135006071473012788) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794255) (lf 9297996775047603634216) (lf 1794255) (lf 1794255)) (node (lf 15906676909) (lf 130851414065166) (lf 15906676909) (lf 15906676909))) (node (node (lf 2080579607) (lf 3506557) (lf 7231970443788607258660) (lf 2080579607)) (node (lf 93091568025198314593337380) (lf 1117009265149542484) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134471) (lf 1117015864433901664) (lf 14430134471) (lf 14430134471)) (node (lf 16712114389) (lf 129754989428796) (lf 16712114389) (lf 16712114389))) (node (node (lf 85837127663781805736280076) (lf 136348770959388) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 94905178124558541550665770) (lf 783718697226534940) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123710025162911) (lf 9298276022413756923988) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224653501) (lf 9445453618654073847820) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10773132748219717271556) (lf 107214464712756) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 70922862567473) (lf 1008923970718318620) (lf 70922862567473) (lf 70922862567473)) (node (lf 134706081079461) (lf 1112496870838009888) (lf 134706081079461) (lf 134706081079461)) (node (lf 3547567) (lf 9445579720543152078862) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463480452) (lf 3490135) (lf 8117414153830718210074) (lf 9463480452)) (node (lf 61026184060971) (lf 1116994971498381370) (lf 61026184060971) (lf 61026184060971)) (node (lf 893021) (lf 9371954888128416448552) (lf 893021) (lf 893021)) (node (lf 9372022478413690945710) (lf 96767358402586) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1261025489527685140) (lf 810731505138958360) (lf 990899676335603754) (lf 1261025489527685140)) (node (lf 466983) (lf 1144031962425442390) (lf 466983) (lf 466983)) (node (lf 15101239497) (lf 7379562419573154644020) (lf 15101239497) (lf 15101239497)) (node (lf 2023639) (lf 14764703824) (lf 2023639) (lf 2023639))) (node (node (lf 105014166282383) (lf 878307491057238046) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860085) (lf 116559775957020) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010313297) (lf 16577331248) (lf 70925010313297) (lf 70925010313297)) (node (lf 115457138711704186634747998) (lf 882782498147827724) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 6641602578041397330052) (lf 126456924831846) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197728417) (lf 774711505487986718) (lf 141300197728417) (lf 141300197728417)) (node (lf 128108608643271) (lf 1112510066856788028) (lf 128108608643271) (lf 128108608643271)) (node (lf 3277083) (lf 6493947549655459119124) (lf 3277083) (lf 3277083)))) (node (node (node (lf 3288604687) (lf 3408231) (lf 7231862355198526914592) (lf 3288604687)) (node (lf 1071961176731410598) (lf 1035933476740448320) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430134419) (lf 954865387127341114) (lf 14430134419) (lf 14430134419)) (node (lf 140753327947952) (lf 122056528871456) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 1270031589472165906) (lf 1116976279800709144) (lf 8191345257408394657840) (lf 1270031589472165906)) (node (lf 1368215) (lf 1135032459752079460) (lf 1368215) (lf 1368215)) (node (lf 14967087323) (lf 9371900854828492554298) (lf 14967087323) (lf 14967087323)) (node (lf 8389615675) (lf 7231763265011608305676) (lf 8389615675) (lf 8389615675))) (node (node (lf 2214846489) (lf 1144021518340046878) (lf 2214846489) (lf 2214846489)) (node (lf 139101174472885) (lf 837768490630152220) (lf 139101174472885) (lf 139101174472885)) (node (lf 6913040483) (lf 806229005090111500) (lf 6913040483) (lf 6913040483)) (node (lf 70927023808609) (lf 8707863078881247084556) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 11745419399) (lf 954870335063883822) (lf 11745419399) (lf 11745419399)) (node (lf 55531042054213) (lf 7822257243650597011486) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755017) (lf 1112519965682810988) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162411) (lf 9445453623052120358932) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335443) (lf 3522871) (lf 8560181044298291658772) (lf 1335443)) (node (lf 828759099802173604) (lf 954862086377865268) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1646665) (lf 963864889532268584) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 87970459942926) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980840616371454885892) (lf 3424633) (lf 8707745996286051516448) (lf 83418980840616371454885892)) (node (lf 864788446912544936) (lf 1135017066589290568) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 134705007206597) (lf 1008922876307046484) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389599349) (lf 108863462883376) (lf 8389599349) (lf 8389599349))) (node (node (lf 18143888187405) (lf 109960491499548) (lf 9445777908613570691140) (lf 18143888187405)) (node (lf 12953526425) (lf 783713199668314140) (lf 12953526425) (lf 12953526425)) (node (lf 138553499295962) (lf 8486529204579442917448) (lf 138553499295962) (lf 138553499295962)) (node (lf 114852675792889672658419804) (lf 8191048000041778364428) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 105563922088088) (lf 1026927928699289640) (lf 105563922088088) (lf 105563922088088)) (node (lf 12953575611) (lf 1008916274136809500) (lf 12953575611) (lf 12953575611)) (node (lf 107598678076773038304034852) (lf 1112496870032703508) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 17249050817) (lf 7231862345302922264590) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4764852231) (lf 3227975) (lf 8117288053041151606810) (lf 4764852231)) (node (lf 103915460010125) (lf 864793392365174842) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925315) (lf 8265042157312772997160) (lf 1925315) (lf 1925315)) (node (lf 1957999) (lf 90169885884436) (lf 1957999) (lf 1957999))) (node (node (lf 10268893331) (lf 3408255) (lf 8560172045895129923620) (lf 10268893331)) (node (lf 103916265447573) (lf 1144030862913814612) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976631495) (lf 1117018063457157220) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549813) (lf 120959433146436) (lf 16980549813) (lf 16980549813))) (node (node (lf 52229017165847) (lf 139647305891868) (lf 52229017165847) (lf 52229017165847)) (node (lf 138001528627387) (lf 954855485616750620) (lf 138001528627387) (lf 138001528627387)) (node (lf 9371954918371161194702) (lf 9298276029010826690656) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139104664395965) (lf 9445471633052583362572) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 95119098552483) (lf 107215270019136) (lf 95119098552483) (lf 95119098552483)) (node (lf 96718788228421268288241712) (lf 1035951066443415580) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9003074085041039229092) (lf 1112516662047604768) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195157) (lf 8560172033800502018062) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1171471) (lf 3293535) (lf 9445579727140221845530) (lf 1171471)) (node (lf 61026049810471) (lf 1144016569262653498) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040714439) (lf 9298275998224501112872) (lf 16040714439) (lf 16040714439)) (node (lf 17248936169) (lf 10335420442) (lf 17248936169) (lf 17248936169))) (node (node (lf 1261038684137005076) (lf 878307490654584856) (lf 1153049056546455594) (lf 1261038684137005076)) (node (lf 319511) (lf 1035951068926492768) (lf 319511) (lf 319511)) (node (lf 14295834777) (lf 9371810779537410097204) (lf 14295834777) (lf 14295834777)) (node (lf 113643749955258445950943288) (lf 15972810832) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 122606218076303) (lf 954870333990141982) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723839311901) (lf 126455380754460) (lf 68723839311901) (lf 68723839311901)) (node (lf 12987084341976450596896) (lf 13288128563) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 140204578824415) (lf 8781532961585907662860) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 8412526040113556504708) (lf 138551552737404) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197630113) (lf 9297915704756752678942) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143526599) (lf 135802840023108) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359007) (lf 693635711844433940) (lf 3359007) (lf 3359007)))) (node (node (node (lf 5436088333) (lf 3309933) (lf 1044923081459843104) (lf 5436088333)) (node (lf 1071961176664227982) (lf 1135012668542779456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995510293) (lf 1135009372222488634) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007699) (lf 11006197796) (lf 1007699) (lf 1007699))) (node (node (lf 120409073901723) (lf 1143997877564981272) (lf 9445615774628938547260) (lf 120409073901723)) (node (lf 1515577) (lf 1117019160754192486) (lf 1515577) (lf 1515577)) (node (lf 14967070931) (lf 8486511182484352008250) (lf 14967070931) (lf 14967070931)) (node (lf 16980599003) (lf 5682263784414951669772) (lf 16980599003) (lf 16980599003))) (node (node (lf 6509830175) (lf 878297596123529256) (lf 6509830175) (lf 6509830175)) (node (lf 9298023808194401697964) (lf 1116991671687872540) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8634112179769926238370) (lf 1112485874379390988) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889590849) (lf 5682263785514463297550) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1384489) (lf 1026916381881040942) (lf 1384489) (lf 1384489)) (node (lf 1026930679425286276) (lf 9297996769550045495326) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500738601) (lf 87970325725196) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309867) (lf 8117306064141126238228) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 1138821) (lf 3375413) (lf 792714903646765076) (lf 1138821)) (node (lf 89464347826477860678582308) (lf 1116999921649516590) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1468229559387750471) (lf 9150539910550412492830) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 16712016103) (lf 107761535320076) (lf 16712016103) (lf 16712016103))) (node (node (lf 5570207763) (lf 3285391) (lf 7231970441589584003104) (lf 5570207763)) (node (lf 4362477609) (lf 954873085252239432) (lf 4362477609) (lf 4362477609)) (node (lf 14832804051) (lf 1135012670757371968) (lf 14832804051) (lf 14832804051)) (node (lf 2007267) (lf 11006509092) (lf 2007267) (lf 2007267))) (node (node (lf 8043618172539877081226) (lf 107213658325020) (lf 8560181070686570725444) (lf 8043618172539877081226)) (node (lf 4362543145) (lf 1144040762276560998) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956933029675162) (lf 9372062984415078187066) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 666609716033650700) (lf 16846250171) (lf 16846250171))) (node (node (lf 4362346525) (lf 864783496760524840) (lf 4362346525) (lf 4362346525)) (node (lf 1564735) (lf 1008908577555300380) (lf 1564735) (lf 1564735)) (node (lf 55531981545509) (lf 1112511163147206668) (lf 55531981545509) (lf 55531981545509)) (node (lf 141304359002337) (lf 6493947546356924235790) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 1153002877057892372) (lf 2483134469)) (node (lf 1044936280432255140) (lf 1008913530995081268) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1477237857281687620) (lf 1135001675372658728) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1126030764565946594) (lf 107761669537806) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 810731505810817156) (lf 3187075) (lf 8191345248612301635616) (lf 810731505810817156)) (node (lf 1532083) (lf 963886881576763476) (lf 1532083) (lf 1532083)) (node (lf 52232641470535) (lf 1144030865128407124) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389566549) (lf 140749300564016) (lf 8389566549) (lf 8389566549))) (node (node (lf 51131384602653) (lf 117660831105052) (lf 9445732885811436437596) (lf 51131384602653)) (node (lf 9150449853405299277976) (lf 1008893184392282140) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332690001951) (lf 9298276015816687157320) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224768189) (lf 7231844329804901122060) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 123158188531864) (lf 1134999474403246120) (lf 123158188531864) (lf 123158188531864)) (node (lf 12819325087) (lf 1144024264971190300) (lf 12819325087) (lf 12819325087)) (node (lf 125909316706469) (lf 882803943590625306) (lf 125909316706469) (lf 125909316706469)) (node (lf 17248821441) (lf 7305703364793423233038) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355901063) (lf 3424597) (lf 1071941381091835930) (lf 13355901063)) (node (lf 1062952877965025444) (lf 954870335869190202) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 663621) (lf 9371846801737359360040) (lf 663621) (lf 663621)) (node (lf 16040943847) (lf 108861583835156) (lf 16040943847) (lf 16040943847))) (node (node (lf 10671546503) (lf 107212584484888) (lf 1071946878650286116) (lf 10671546503)) (node (lf 134702859460757) (lf 1026938375871692886) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430150809) (lf 1135043457082949752) (lf 14430150809) (lf 14430150809)) (node (lf 991351) (lf 140750642741316) (lf 991351) (lf 991351))) (node (node (lf 86441664369572614550798358) (lf 107213927727134) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1126003273486450842) (lf 1134999473395925020) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371950412022486253726) (lf 9933086740) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445872513899808129212) (lf 792710505600253964) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 95119098552453) (lf 117659288035414) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115691421857) (lf 1117018059967332380) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892455) (lf 135804584968234) (lf 1892455) (lf 1892455)) (node (lf 3424537) (lf 1044913185855504398) (lf 3424537) (lf 3424537)))) (node (node (node (lf 927828394254614662) (lf 3490145) (lf 8117459189826991996954) (lf 927828394254614662)) (node (lf 97318524477583) (lf 954870336271843392) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510223433) (lf 1144009974407479342) (lf 6510223433) (lf 6510223433)) (node (lf 17248919729) (lf 90170691190816) (lf 17248919729) (lf 17248919729))) (node (node (lf 10805780629) (lf 963853892469833752) (lf 8117450194722365145136) (lf 10805780629)) (node (lf 1515687) (lf 1135030264486920288) (lf 1515687) (lf 1515687)) (node (lf 16711753881) (lf 9298059835337991585850) (lf 16711753881) (lf 16711753881)) (node (lf 16712114409) (lf 127558247841886) (lf 16712114409) (lf 16712114409))) (node (node (lf 8191210140627843072142) (lf 1026927928028200990) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557187765) (lf 954858784151683100) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101321377) (lf 2023504) (lf 15101321377) (lf 15101321377)) (node (lf 9445881521099733975230) (lf 1044912086343876620) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6912598055) (lf 837765197531136046) (lf 6912598055) (lf 6912598055)) (node (lf 9445602264933327044768) (lf 1026915283644481566) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076843046387410583718) (lf 1112511167039520838) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195173) (lf 6936696429023057936404) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3506485) (lf 8117414150532183326740) (lf 1138823)) (node (lf 10920940896786848227364) (lf 1144021519413788718) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 118210990497927) (lf 9298275992726942973982) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241481) (lf 122055186694156) (lf 15638241481) (lf 15638241481))) (node (node (lf 7748434236364146507923) (lf 3359091) (lf 8781496943784004911136) (lf 7748434236364146507923)) (node (lf 106114751783081) (lf 1008916280780783688) (lf 106114751783081) (lf 106114751783081)) (node (lf 121510330785941) (lf 1008916279237279816) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023651) (lf 11811553322) (lf 2023651) (lf 2023651))) (node (node (lf 51129505521691) (lf 107214061027356) (lf 1044942872669454404) (lf 51129505521691)) (node (lf 8120639529) (lf 1144050657881211000) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057693) (lf 9150539933640156676168) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889607277) (lf 9445399575458545303564) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 6509830169) (lf 954855489308098600) (lf 6509830169) (lf 6509830169)) (node (lf 8523358271) (lf 1135009369000722460) (lf 8523358271) (lf 8523358271)) (node (lf 57731139018789) (lf 882803942785318926) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304358969537) (lf 9445426598155821203470) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 11074117765) (lf 3309885) (lf 9445723839029763080212) (lf 11074117765)) (node (lf 163831125205026) (lf 1035935128759353396) (lf 163831125205026) (lf 163831125205026)) (node (lf 15638012101) (lf 7379535391378320605224) (lf 15638012101) (lf 15638012101)) (node (lf 16980484331) (lf 122055320911886) (lf 16980484331) (lf 16980484331))) (node (node (lf 954862087049461892) (lf 3416479) (lf 90165322530852) (lf 954862087049461892)) (node (lf 33538661720085) (lf 1026937276360065108) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104419007622332438) (lf 1144031964640034902) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7852433461) (lf 120958896275516) (lf 7852433461) (lf 7852433461))) (node (node (lf 51131384569869) (lf 125357412614172) (lf 51131384569869) (lf 51131384569869)) (node (lf 67624059232299) (lf 1134993975837704220) (lf 67624059232299) (lf 67624059232299)) (node (lf 1576329145255452702) (lf 9150593983432754987092) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 141304224719069) (lf 8191075021639542636556) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1017911383462019235) (lf 95669055479854) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17114325151) (lf 1117009263874179100) (lf 17114325151) (lf 17114325151)) (node (lf 134705812644037) (lf 792721498770374688) (lf 134705812644037) (lf 134705812644037)) (node (lf 3449251) (lf 7305757407988951777294) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1171595) (lf 3408215) (lf 8191147086930162090010) (lf 1171595)) (node (lf 8707709976289488437388) (lf 1026922978950807610) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 761925) (lf 8486511172588747358248) (lf 761925) (lf 761925)) (node (lf 17114718415) (lf 127553281785876) (lf 17114718415) (lf 17114718415))) (node (node (lf 18143619768341) (lf 94568201674776) (lf 999895880608120874) (lf 18143619768341)) (node (lf 9002857885867424759956) (lf 1117010368419266646) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711868617) (lf 9150422825756193669166) (lf 16711868617) (lf 16711868617)) (node (lf 2040055) (lf 127556637229126) (lf 2040055) (lf 2040055))) (node (node (lf 122606352326811) (lf 837756401438113822) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738222026781) (lf 102266124582940) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010329681) (lf 16577200160) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023726687) (lf 8560136003903971360780) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 99517413499013) (lf 125355869429860) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744801) (lf 1135043453861691420) (lf 141300197744801) (lf 141300197744801)) (node (lf 108203214755541699262988326) (lf 1112516663121346608) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3162395) (lf 8707908115977032499214) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2214715405) (lf 3457381) (lf 9445777885523826507802) (lf 2214715405)) (node (lf 131403384938639) (lf 1008913531800387648) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698586323) (lf 1135006073687605300) (lf 14698586323) (lf 14698586323)) (node (lf 130857723297968) (lf 108862389141536) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 1269787) (lf 1026927927625547800) (lf 8560181059691454447664) (lf 1269787)) (node (lf 1564839) (lf 1035953271707844708) (lf 1564839) (lf 1564839)) (node (lf 1117010369560772760) (lf 8486457139288823463994) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 9445854497302812360888) (lf 5903597691702104670220) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2214846493) (lf 1134993976845107230) (lf 2214846493) (lf 2214846493)) (node (lf 139100906021045) (lf 1116988373152940060) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248821409) (lf 15839158380) (lf 17248821409) (lf 17248821409)) (node (lf 70927023841401) (lf 8560280119092047478796) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 15503532199) (lf 900815592314437678) (lf 15503532199) (lf 15503532199)) (node (lf 1728707) (lf 1144008873956327454) (lf 1728707) (lf 1728707)) (node (lf 66527500755045) (lf 1112519964609069148) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457321) (lf 8117288049742616723476) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 8117450179329202356244) (lf 1204363)) (node (lf 101716705222821) (lf 878307492533633076) (lf 101716705222821) (lf 101716705222821)) (node (lf 7896134315035445444742) (lf 837764099965665320) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16712016041) (lf 140746884644876) (lf 16712016041) (lf 16712016041))) (node (node (lf 46732801155093) (lf 3252619) (lf 8117450185926272122912) (lf 46732801155093)) (node (lf 11879686313) (lf 1035937878545055816) (lf 11879686313) (lf 11879686313)) (node (lf 16443416773) (lf 1135017068803883080) (lf 16443416773) (lf 16443416773)) (node (lf 1859795) (lf 17180917802) (lf 1859795) (lf 1859795))) (node (node (lf 33537051025421) (lf 107214866432028) (lf 8560289157077627813956) (lf 33537051025421)) (node (lf 12416622745) (lf 9371846792941266337816) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218709) (lf 8412724213885960978504) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889492541) (lf 7305604284502109274124) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 123705863954585) (lf 1008898684836642856) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228243487) (lf 1116998268757737500) (lf 4228243487) (lf 4228243487)) (node (lf 107598382910851810972958756) (lf 1112479277846396948) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 17249050873) (lf 8117288046444081840142) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13221798021) (lf 3440961) (lf 7231844337501482516506) (lf 13221798021)) (node (lf 103915728511117) (lf 1135014320561684532) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925327) (lf 9371783751342576058408) (lf 1925327) (lf 1925327)) (node (lf 16980484269) (lf 140747018862606) (lf 16980484269) (lf 16980484269))) (node (node (lf 5838675991) (lf 3539325) (lf 8117414159328276348964) (lf 5838675991)) (node (lf 93091568025198314593337364) (lf 1117009268907638868) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967038151) (lf 1135030262943416416) (lf 14967038151) (lf 14967038151)) (node (lf 16712114357) (lf 140750105870396) (lf 16712114357) (lf 16712114357))) (node (node (lf 1302559) (lf 136352529055772) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665754) (lf 837761893560287260) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862815) (lf 9372081013107238862932) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224522429) (lf 6936714439023520940044) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10773348921001831055364) (lf 102266125246522) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 70922862567457) (lf 1117010363385823260) (lf 70922862567457) (lf 70922862567457)) (node (lf 130307497435301) (lf 135800424103968) (lf 130307497435301) (lf 130307497435301)) (node (lf 3383707) (lf 7305793436785970806798) (lf 3383707) (lf 3383707)))) (node (node (node (lf 94567463469188) (lf 3539287) (lf 8191201130125690634266) (lf 94567463469188)) (node (lf 26941189316623) (lf 1116999922454822970) (lf 26941189316623) (lf 26941189316623)) (node (lf 761869) (lf 8486529186987256873000) (lf 761869) (lf 761869)) (node (lf 16040960233) (lf 103364428267546) (lf 16040960233) (lf 16040960233))) (node (node (lf 10330428900450345598996) (lf 878300893584719896) (lf 999906875724562474) (lf 10330428900450345598996)) (node (lf 466967) (lf 1144031966183538774) (lf 466967) (lf 466967)) (node (lf 16711950549) (lf 8486367063997741006900) (lf 16711950549) (lf 16711950549)) (node (lf 2039929) (lf 14898937936) (lf 2039929) (lf 2039929))) (node (node (lf 122606352326799) (lf 900806796221415454) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723570860061) (lf 117659287601180) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010313249) (lf 16577429564) (lf 70925010313249) (lf 70925010313249)) (node (lf 115457138711704186634747966) (lf 8117450174931155845132) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8412526040113757855906) (lf 136350985707640) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115288670369) (lf 6862945487022662680606) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108608643239) (lf 1112511166368432188) (lf 128108608643239) (lf 128108608643239)) (node (lf 3293467) (lf 6936669407425293664276) (lf 3293467) (lf 3293467)))) (node (node (node (lf 5436088335) (lf 3424615) (lf 8707601881097975398432) (lf 5436088335)) (node (lf 1071953480082833550) (lf 1035935129564659776) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14698569875) (lf 1008908582655885370) (lf 14698569875) (lf 14698569875)) (node (lf 958563) (lf 127554087092256) (lf 958563) (lf 958563))) (node (node (lf 1270046982769180699) (lf 1116999920173121560) (lf 7305793462074738245692) (lf 1270046982769180699)) (node (lf 2023591) (lf 1135032463510175844) (lf 2023591) (lf 2023591)) (node (lf 14832853203) (lf 8265105217603160948794) (lf 14832853203) (lf 14832853203)) (node (lf 8523833403) (lf 7305550241306580729868) (lf 8523833403) (lf 8523833403))) (node (node (lf 35736342749209) (lf 94569275416616) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472877) (lf 864790088797028380) (lf 139101174472877) (lf 139101174472877)) (node (lf 15504023779) (lf 1112473779751305228) (lf 15504023779) (lf 15504023779)) (node (lf 70927023808577) (lf 9445732841830971326476) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 15503581351) (lf 963865987097739310) (lf 15503581351) (lf 15503581351)) (node (lf 125908377215173) (lf 7896044219945569435678) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500754985) (lf 78074720927756) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195179) (lf 6936714443421567451156) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597587) (lf 3359035) (lf 990873288056635412) (lf 1597587)) (node (lf 8560118009301034123428) (lf 954870335466537012) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535120453701) (lf 1008900885806055464) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726115) (lf 90169483231246) (lf 15906726115) (lf 15906726115))) (node (node (lf 83418980840616371656237060) (lf 3449251) (lf 8117459193125526880288) (lf 83418980840616371656237060)) (node (lf 1466419) (lf 1135017070347386952) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 1026937274816561236) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121131109) (lf 11811815472) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537319477269) (lf 109964249595932) (lf 1044943972181082182) (lf 33537319477269)) (node (lf 16711688377) (lf 837756396002066460) (lf 16711688377) (lf 16711688377)) (node (lf 138553297944788) (lf 9150611991234194735176) (lf 138553297944788) (lf 138553297944788)) (node (lf 114852675792889672658419772) (lf 8559982881516640485388) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 123156108132504) (lf 1035920282600914984) (lf 123156108132504) (lf 123156108132504)) (node (lf 12953575599) (lf 1026930672914726940) (lf 12953575599) (lf 12953575599)) (node (lf 130307766132963) (lf 1112511163684077588) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304224555201) (lf 8560027918612425900046) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4764917767) (lf 3293511) (lf 8191075029336124031002) (lf 4764917767)) (node (lf 130304812884133) (lf 878307492936286266) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925339) (lf 8412616109902717845544) (lf 1925339) (lf 1925339)) (node (lf 69826438291503) (lf 9932455956) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671562903) (lf 3441023) (lf 8781532974780047196196) (lf 10671562903)) (node (lf 101716973625493) (lf 1144030866671910996) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 1135032461966671972) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547861) (lf 122058944790596) (lf 16443547861) (lf 16443547861))) (node (node (lf 52229017165839) (lf 139651063988252) (lf 52229017165839) (lf 52229017165839)) (node (lf 138001394393243) (lf 1008898681950502940) (lf 138001394393243) (lf 138001394393243)) (node (lf 8265145767599913156766) (lf 9150621013826612281444) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139104127525053) (lf 882782497342308364) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 99517145063587) (lf 109962706640968) (lf 99517145063587) (lf 99517145063587)) (node (lf 96718788228421268288241696) (lf 1117015860944044060) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8707908163813707907236) (lf 1112518861070893088) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227925) (lf 8707745986390446866446) (lf 3227925) (lf 3227925)))) (node (node (node (lf 3154370575) (lf 3318163) (lf 882790194729222170) (lf 3154370575)) (node (lf 61027123585067) (lf 1144021520219095098) (lf 61027123585067) (lf 61027123585067)) (node (lf 13893165199) (lf 9372080988917983051816) (lf 13893165199) (lf 13893165199)) (node (lf 16040927409) (lf 120956614574106) (lf 16040927409) (lf 16040927409))) (node (node (lf 88520954929301) (lf 900803497686532120) (lf 7231970450385677025328) (lf 88520954929301)) (node (lf 974871) (lf 1035951072684589152) (lf 974871) (lf 974871)) (node (lf 16711852185) (lf 8486403092794760036404) (lf 16711852185) (lf 16711852185)) (node (lf 13872528070710259515448) (lf 17180917840) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7010483411371519295630) (lf 963857191004717086) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570810909) (lf 136350985551900) (lf 68723570810909) (lf 68723570810909)) (node (lf 12987084341976316379168) (lf 16577511494) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 140204578824383) (lf 891789697402585100) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8412526040113757855876) (lf 139649520590974) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7121298999747529801888) (lf 900814494077878302) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407143526567) (lf 1044942877702815812) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408159) (lf 8117261028144852451348) (lf 3408159) (lf 3408159)))) (node (node (node (lf 5436219405) (lf 3162479) (lf 1071944679626719264) (lf 5436219405)) (node (lf 1450033) (lf 1135014321366990912) (lf 1450033) (lf 1450033)) (node (lf 12544308438262509879364) (lf 1144016571477246010) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 811091) (lf 96768029491236) (lf 811091) (lf 811091))) (node (node (lf 837756402512576650) (lf 1144021517937393688) (lf 8707854098070271393852) (lf 837756402512576650)) (node (lf 4362543157) (lf 1117019164512288870) (lf 4362543157) (lf 4362543157)) (node (lf 16846151899) (lf 9150593969139103825978) (lf 16846151899) (lf 16846151899)) (node (lf 16980598971) (lf 5903624713299868942348) (lf 16980598971) (lf 16980598971))) (node (node (lf 53330676293663) (lf 810740301231980584) (lf 53330676293663) (lf 53330676293663)) (node (lf 1135012671898730676) (lf 1135006070465789980) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1876069) (lf 1112492471449255948) (lf 1876069) (lf 1876069)) (node (lf 70926889394241) (lf 5903624714399380570126) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 57727112241189) (lf 1026927929101942830) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670170696942895236) (lf 9371783745845017919518) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731139051561) (lf 90169349013516) (lf 57731139051561) (lf 57731139051561)) (node (lf 3326251) (lf 8560027921910960783380) (lf 3326251) (lf 3326251)))))))
set_option maxRecDepth 524288 in
private def p36881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6c00b800709ca135c27088cb131e0fec4c591dd130e0c7c37786b30d6e266c4bf80ad07ea025c72251dd8d9e132c21c800f0036138420b898b13261b3427288cb016e135c4c7846b000e063418480db0f861edc42684af080a267c8ed897b071644ec29187c70f5e20dc1fd8051009e462c13f91ad0776196c324834b13561dcc29589a712821ac43a586ef0ad60b940b251db83ee19342f451d98d621bba8ebcec908423b628eac3a30df2474e8e48766a3a304947e84e7b9cf601f470a46958d2a0bea8e7c30d041a036c8e6c7ef111a1f220a9d12d0f6a21ea065c017001e12e40a980caa3972b0456e840515194726220843900a2013c00d8019001e001c29f80bd032a057a8e3c6c1234147160398e1c9ceb014402788f512d605d473a8e1d02863942726c051009e386472681431c7109a636883ad0ece1da434a826905f5470e003801b07fa2aa456c8a25151a0fd40d98e82a383013c0268e711c5601bc70551bf9d3e3a7420f8e9aa37b032c17d51bb83f60bea8dccfd1024a3bf28dbd1831dfe043c78451838232042c7f74e3b80a2013471c91831c7546c6084811d1bf5467e20285d0a307042c6fc4e2fa31638bc8c1865f233d46ae3d987caa3133a1c20f8e82a30710e400d800f000e281430686070c2a0ff44fe8419140227bc027804d04f2462420289f7098a132c4f9918313f1467e8c585ed2356467c54c860f0c1246c457e51b5961245e452a51b18d962bc44d181e304fe014402789d7053229e418391a911ea063410687eb0fde1edc3d888730f9244b406d863f016602d405b8b0d12d62b341d791af8a7605a28d4c4d109c6469e5708441087229e4460877f0da246a28cfc439001e10748d383f3233e180c20c91aca33f469c1f98af107ea467c55a51a996121be43b18765075e14fa8cfc41d0872006c007919f235a119c20b84c115c1469e20e84390036003c00391a70832180c8d751a7883a006c00391b10c062bf48d383fb2352467a8d9c2a70da21c1434c51a988ce46a4570840509822b328d8c41d0036001c8d7c3fd234d46b68cf91a7083e46a28d5c615000e006c30683fd233e111c8d351a9809e38a474982611da1469e0278e911c4e098476250d1809e29d45388a6921a22992885c2ed0d31434620283f522163edc13090d0a34b273c0d989b2a3470a9416651a1854a0b4283cc04f1f2e41e413090aaa33f013c76e8e2b04c23a528cec9a7130e1dfc4cb519b91d223e43bf88daa1d343a438a90e6a32f2b141fa8aa4866b0a8c19a51938efe2c228c8c24906e6076a8c5c04f009a465c8c5807f2339462e027804d1c4646160398e029c5f461431e91930cae193432884410872013c026918b161a46448cd84d109c6465c566853d15c214947175191934623d41868afd0d9607942f6804f009a465c8cd860f15e244b443987b70fd64644106919d80f237da8cdc439009a003c54c84190c36466c2d8824913ad462e21c801b001e001c306861507fa10648ce919b23154646106807f232d462e02686150c1a17b48c58aa11522262c54a88df04921b242ba81e5061a06c42e691910415467600784390832001c00d83fd0882013c02684d309ca14f48cd8aa115122a3429291971c5f383c0398e2ea337013c0268279232e4624039807f083e3e928ccc4051d71465e027804d1c56465670580711d3d464e32f9184a32321cc45d87eaa30b013c13b9191230a0a3430389d6a323013c13b828d13ae462e30a89bea30b013c13b918b2309463e45d884ca31b1be43b2518b851a18344eb51899d92461e0398e28a30b107413f85ed0c360a3414989d312ee1b2c20e800700360ff40f289cf137615d4183820d0fd61edc43985cf080a271c26284cb1386272c8c1c3f508ce3aea13cce0b1c0e107c704427784ee0bbc13c51818ad6039c0d3517f835607ea8bec4fb020145ee15383430d1a0bea165c2a505951d2e3a586850e8d45e615386ff068d30b61858305185945de34885bca2eb0a9c1a0517387160f0c1709171a27e20ca2dfc6d303e615e42f243e98b7e1a1c2e243e587d20b941f2516f85ca0bbc111516d893e146a8b5c03100a945a635f85ba8f2b1e541d18766a2cf0c84112515b809a456a1ecc3d9079a0bea8b2c4b7082d458e0268241005e015a8b0c31b044a457e17783e0a2bb1b34258515b805a0152400c03107f9099613282e11002227c40b441987da10628acc04d0062015a460cb0d15c21de453c480386360c840d242338466015a3adc6c907321d6c13288c1111a200a8abc1ef0bd1088611082e7044d02f605f80bd0a7e11040115155809e01a28a9c5f50c02267a8a8c1f70aee17928a7c98b0bee2a528a6c9d30bee25da8a5c8a70fe91ff618983e28f571eac3fe51498c3a11123fbc8a90fed1ee63dc87f6a28f140422241b784aa08aa015c02b0402163c0db51458d02213c8a1c8af112145061708807227f22ec4094787875e1be43c347cf914e1f3a3dcc8a90f711fa644b87e8a27b142c353872090cf21a4433513b88d612b289cc50d0312156a3c3c6d10a6e1e1c3b351378da607bc17d513587520d22899c3a90e0a0d12898c46500d944be1c6817f0785194e3688653043707dc2f542158436085417d4d398d961b3469c4ccf87120e2c667512d8aea1732895c1bd038e008a36dc6c70db5) (ReplayFast.packedGroup 6 0x57c2b3816885bf001c00d83fb094a10e4007841705ca0c0415086cd016e0b7c5328aa5233a036c3e187b710260b841c78389071a2af4522895b0a6e470e3828766a33b0ba41728051009e05ac0bb815f12b52a960f281e31562476c4f942df894a10e4007801b082e0c0404b91e505bd17163db881305c10b7e05b82e905ca1b34028804f01b2386471c87c30f6e213489d8523028605a44ab42d98d9e38bc21c801b002e003c00391c30dde0c9418c82d909ae132c27080ad07f62a9451088e7082e2a2416dc09723c90b6671786cf23861bbc2e282db05b20c64192831f05fa0b9425882df09b6133c5528a2114d2239c56086af012e47ac3bf877903220d345688ad5056e1be440487650f5a194441a919c85bf38bc36791c30dde171416e82db06320c9418f82fd05ca12c416f84c5144229a44738ac1151247ac3bf877903220d345688ad50df21d94328864913ee2b2414085f9077608344d1c8370fdb227c3f642df8d9e1bbc18c832505d20b94028804f0036005c00380ad09d60fec16f8a25155223a45468097016a393c72289a312c10b7e36786ef064a13ac18c831f05d20b94028804f23ee0b7c50a88d50ef202d451c91af12950b7e003801b07f6005c36786ef06320c94056831f05d20b94028804f05be299446d8a61012e02d48ff8952934747f40b442df800e006c1fd80170d9e1bbc18c8325015a0b7c16e82db05d20b94028804f0ef247bc05a89a312b646bc55e51ef8ef20c9417e82e505c61b3c02891ef11be23f42fc86f906921d943b388d90c7a1944259853b11a61a64464834d050215cc0bf83bb0b9a20cc900c8bb10e5268e028804f016a025c4d18aa112e647fe0b48e4f1c8a47f625b91e293471be43b287670a76255c4d1864912d147de00b8007015a1104028804f2336146405a91dd23ea025c8fb8a7d12de1de40b4853b162147d655c877f14c9477651a877f1429470e2588e2f08821acc35886b50d6e470c50e8a21145228d426784cb1432289428c85ff0a163b8a8e1c0190d6e001c35981db0d6a1ac42588e2f0882005c8ee84cf0996134c28c80ad238647d48fdcaad150a47e60d985ff1d1547d68fa81b311da2bd404b91f78a16392a8fad14511da23e446f850b0bfe43228f9c8fd0ee223e28f8c019001e1d943b386510c9212e48dd51dd80321adc00386b303b61ad435886850d9e12c47178441154a2b1456881b323ba2b0428c877f0ee2142c5348ad521920e8c2f987650c922b228eec6b3158a06cc35a8aa500321adc00381db002e139405688e7228b025c71e45c58d9e12c417282fd063e0c948a285c5098a135c53488e723d62b041c4834d0efe1de40c88ad115aa036c37c87c70eca1ebc3288837233b46744fb45c589624514192831f05fa0b9417186cf00a217144718aa514ca132c554877f0ef2064455c8abd01b61be43e383490eca1ebc5228651106e0e241a689f3233b0a041dd514586320c9418f82fd05ca0b8c367805111aa285451084cb144a1dfc3bc8191146a28e406d86f90f860d243b287b714221944324881305460e244f18a2d03c6351e36582e08b8b005c0038319064a02b42e286cb23de025c6a345c5863e0b9c17284b11c5e013c8ee914514d247ac2e281e323e627da8a2ce2f096247748a291ef012e005c0038319064a02b4374831f0036006426783fb233a298472785ff14e215dc8f4c5c10b7618d40ea519d800e003c19284cf099638bc25891dd228a47bc04b86af002e0c6405682fd05d20b9c17286cf08720144027801b233a1a442f385e522ca05a48f8864923d147c67268960a3d31dfc3bc91f10dfe2c428eed145002e001c18c8325015a0ba41728051009e47740b491e8a33b0b9417180510692132c71784b1228a47bc04b86af05fa0b9c027919d23e2292c2e281e313f247ce326827ca3e30a843bc819114ba035c1a687cb056e1ecc407519d85ca1b3c8ce51ef864a0c7c17286cf11b623c447384cb23db23a48cd877911fa1be48cec6490ec9451600b800706320c94056831f05ca0b8c02881e5228a17148ce91eb85ca0b8c0288a4906921c1437f8ad50ee62b428f4c8f112d2479e04b8e4ca3bb005c0038319064a02b400d91dd11e22b2404b84cf096e0fec54a91e59c9e39148f1c4211c8d477600b800706320c94056831f05ca0b8c02881e5228a17148ee919d8996467446c919b0dfe0d228cec0972339477617482e505c6110421c8051009e29241a487050a7a151c2b3815ea33b0b941718051099e132c4d18a8d14821de41a4870515414516192831f14d2236c267809714c2268e2fc8e4e8b8b1abc15083250dd20c7c17e801b000e0e241a682e110261edc40382b7056a025c0d881b311ce233c47684cf09960fec8cd86390b8912c6717805113461b3c8ee8997228a261c8ce87790d6226ac37786f905c60b9417e832506321d9c3b28349119625fc29186510c92260c0c882a112f6267c1c486cb03ce12c44c984c50a76263c4a08097016a478606b91df85c244fc3e144b18d9602dc170881b0f66215489d84b1131e101426d898aa28b47744cb86cf00a20064007831f0dde1a14345869b0d661ac435a86b71336269c4c7897f0ee20a844d583a30ece1d941a485230ca219244c1899f03f61bd4365857505f602cc25c899308d6451489d51dd8d9e)) (q (ReplayFast.packedGroup 6 0xc4c46a8b090ee22c341d191f10e0a295446f896b016a05e406d87c30f6e204c25c87690c92194457e8a050d961c4225cc70514aa237c4b5839305461a4436a84b709721d742f182fb15fa07846a348df80a2013c06491ae91ab0c4c36182a50032001c46f432581962b84152844108720144252832505e61a3436883490a7a2c344608a550ee214945848dc71b560dd41968dd6864b032c57086c3054a12c47178019000e0c9418988d5161a1dc458488df86ea0b3416784950e9618cc31b81d891ab1b3425286c3009e0e8c46a88f5016e237c3b2870514aa1c44502829304ed1c46151830d06260a940f1839105c2204c3db87c30e220f8c167816b0122035a46fc4f10872006c007864908361c4418986c3054a0b3c24c843091ab0c4c36182a5014a0b3c388c37313ad0c962528ae10d860a9453c88c1234e1dfc324865116122bf450286f903ca0e2c192871111ea0294167885386f2275a388c651140a0e2c3248afd03ca1be418386cd15c2014405b819101b61f0c3db8813226a0b841518a54864b0c1c3668ae1054a01441728317069223d452a80b703220a8c16cc2e110261edc3e180da819712c471784390036003c36782d9094a032c0a9832509b61ad426b841714321bbc51282e7063e47bc50a8a2d0ef217a43248a38864b38bc0a980cb05b21b3c2588711144a0c9435986ef063e28548ee8779147218cc37c8aa50e810c960a98a25143a129400d8017088211e43678443003228a419284e711aa02dc42986ef05c60b9418f8a1523ba1de451c86f90d321d94324857c90a71b3436786850d62477451a877114720e8c3b287670c7a19242918a2d227607942f9912d10a621e64468878864b054c514801b000e10045128a1d0d9e11042758a19064a17fc1fa86ef0d6228d428c850b22251c460a98a1d094a10e400d800f000e138420b83fb143247bc51682df05b628a216fc6cf0d66482c17386ee85b717fc1fa8ec082a71b3c35b83190ddd032e16c84a50d9e12c471784390036006400b800f000e0ab416f86ef0d661ad420081db0196139427080ad082e47ec0a988ed05b62a420a9c1b3217a451446f40cb80320ab40038e2f0d9e0b7c37786b303b61ad4358869b0d161a14258830105420b64366805123361c440658ab9155a1dc40d98abd07460d243b28a450c7a19241aa8ab1056a07942f981531021032e71784b105b21b3c16f86ef0d361acc35886b500320ab400381db0e22466c22085190036100434586850602129400b800f1ff22bd43b88af907461d943b386490ca247240fd80ad11da0bec54680cb234a0a641f34ff98882146425286cf036642f47fc84e7153a1dc455083a323a53fe60d98301055a005c00380ad151a23e48f9850b07461d9486485f30c9223c2546c2a10d9a02dc04b82b91ffa201c2a687b723391c4622085190036001c2008301055a0a84366801715522b64572846b036642f454684e7015a23a404b82b91ffa3ffc7fc88070e221604447519b8036001c20083010542479c8fa8aa915b22b940d9835b056a20243d687c5217a2a34273919b016e025c06c51f5a3ce006c003840106021dfc8fa8af50366481c8cd84e7153a42f62ff83f52179481e15080b7012e064415c9203a3fe035a8f6c8af0f89479e22085190036001c20082ad002e29945368a7114fa06cc28590bb07ea298427380ad2336025c7fe488f8f6e223c340519d909a44ea552c4410a350b7e16c84a50036005c22082df09b611e427083250dd20c7c17184b106021b3c71784430872006400791e7083647b4552919b11d21de447e86f90d3215f4319851b0e812a9617282e306020a843668051016e480c5548aa5233a47d43bc80db157a1f0c37c87b70692204c522838905c1480e05b82a10d9a014423586af012e03643e187c50f6e1eb44268809108a44ec15b848106960d342a69175149547b63668a6514da236c23586af012e02dc06c87c30f8a1edc3d6884d108a44ec2a68480a3cf0b7c26d84e1064a1ba418f82e709620ab416c86cf1c5e47b48f351ffa3ee1f128f6c019000e482c2bb842923d1479e2528017000e0ab405682e905ca00640ed91ff23da479c32482e705ca1d9434885e4a3cf110421c8051009e14f40b492030ef22aa48f38960a4072af48f38972a3ff005c00382ad015a299446d8a71012e06cc71e42df864a0c7c17382e505c60ab416c86cd094a1b3c2588e2f0872006c00c800f000e105c16f84d723fe02dc90191ef240e29d490581db23f229c2903c439001e006c20b82e905ce0b942208051009e481c29e81692412482c56e87791609482e2bb85e6a4130ab400c800703b648242ff8af90ef22b62904c051009e38c47318ee71d16050c0d98964a40f0b9c17282e306020a84028920515ba06443bf80db16021f0c37c87b706921d944098a530ca20e2450081e305c1481632485e8a4070c04150805114c22a343bf877903222a7455086f906921d9452086490ca20e241a68a9513de0794140917185c245c41dd51ff894a10e4007801b082e236c8cd88e911be1de447e86f90eca192447891ef8bf2101476742df85b212940038325063e12c415686cf1c5e005c05684eb05be238c8f591ef119147f641a91f7915e20228f7d1ef1c9a026446251ef8ace231404c8e3aa3d70ba41728051009e) (q (ReplayFast.packedGroup 6 0x1f0c3e287b70f5a204c40482e103fe0aca6e3cb0908820b6c6d581650ad6146c2498491019612c471784dd15322bf454c8ae108ce3b626d5c017000e12540574165819624d458482db146238bc028804f1b5605942488dc715c206140b9818b11ea25ac53c80bf1cc70e840af4dc78872006c00784d909aa130447a8a99082e024c8f24165926a1104028804f0a3615840b0816f12d505860b082f102c936ae065893516120b6c5188e2f009e01346d58eff1efe01cc7f64afd8bf217fc57e8af10aee40fa6d5c43900a2013400d800f0132024c55a88f50922131c26e8417153236ac0888f291e6210847934daba08240dc21090389613032c16d8a3100a201346d58dc7161224d4388809311ea13645708e63211711b4095907b822a3c42731c051009a155c8cd471180a201347318710961312c406582db1b56371c83d8b09146238bc220843900a2013c00d8017001e001c49a80a709b2131c0708ae1159a105c87790bd235214f4586917902c2149452a896b06a605cc84550ef898e2b3426c8a79234e230432886490df2281457e828121dd46a61bb89d6a17b1b448ea4b09802e001c58480a709b2131c0748ae10ee21dfc5868a790da20e8c1f191c907ce1d9c14c8705070541ee6e382db002e001c73ac4dd014d371e6d580cb05b6371c5188ab51cea005c00380ae9ceb24d404c8e750e21371e06582db1b56371c5848ab51462005c0038935015e02642898710a07f006400391e89c6339dc718806f1c21371e71784b101960b6c55a8a99000e006c1fd90bd1b5628c400b86b91b8e02bc028804d126a02648db8fe09b570b6c06584b11c5e006c003903f01ce41ec26384d1156a2a641fd90bd1b56432635c86330b761a443a050bd946200640038af103b606cc85e507ba07e032c71784b105b641ec57084390036003c0038acd219229e446091a70efe2c2432486510df22bf420d8a05050243bc27491af0e821ae48d451af8036001c31991a9880210c2877c4dd0d762a643a084050bf2196c87750c9959a039c57084410872065449a896b0a7e432429391a8a07f032c71784b105b641ec81f8934a353155476b503f91ea05ac5188301012640fc8bbd177101246763d687c501b9237e1d788dea2ef0d2c18082a1056e1aa44eb8b0906ee069a83dc16b14620c04150893520f623d4049903f069603743e287ad10120acc15b81b103661a6c35489d715e22c2431c91770e8140fe49a8a3100a240fc1af8353236941ee2b384d9032e039c55a896b0132393281fc935146201440268017000e23d405380931e063fe67eb8119201d0b6e06582db12693c1e81f832d20f5375e35e8744864b1ed441c42db81960b6c54c8325156a1104028804d002e001c6eb80a901ce138c570851b0a1a3bae72f8e0d021639ca6ebc0cb05b62a641928ab50882013c0268dd70a36147c2b584e311ea02547fc919d1e0e3bfc03b8eeaa33b042c08b88531fcd3fe6028804d1fa23bf40c1812314f20dd47eb4dd781960b6c54c8325156a01440268ff91bad466e08e81091e351c46028804d0e2139d6028804d1ce93fe606582db15320c9455a804f009a3fe42868ae109c623d404a8e191bf244d60398e489ff3032c16d8a99064a2ad41528019001e3fe447a84e3062e134407190c9032a46a446086d1075e192432891baa1932b34570844108720144026896b0a7e149c814906b02223db27fcc0951c95375e6eb8e758a1a2b8427188f5012a398e8db91b89baf0144026846d03122b8427188f5012a1c468db8fde88db01440268f2d1fde044481e42db819638bc258832508da23d4003801b083a0fec55a82db15e21b043888007003610741fd8ab505b62bc4028804d126a36ac6e38e631c2204447274dc78bf22bf431985770b7536ae49a8ab5088201440268b090a3e144c72f8e0d0222392a388c007003610741fd8ab505b62bc436080e7126a1c442fc8afd0aee17040e889d68e2301440268e631c22042c73b446d883a033427784f308da1c4454689348e23033420e84ef09e611b4003801b07f62ad416d8af10d8217e457e85770b7618cc5848711126a02542898e4a9a8f227c3e3446d80a2013c2b5846c8e23033425cc017000e02a2236c5611cea03240b04325854a032c2588e2f0872014400d800f0d860c9426c84d5098223d454c8417159a02dc36691ef15fa11b41898711059e125449a8a8d09722954552c39d06812a36028804d1cc6384408c8ee28e231b0c028804d06ce24d452a84b91cc6384408881191c9e125477144b98da617fc57891db24162814177871088db032c71784b1064a130456684d5153210e4007801b082e136447a91ef15fa1b4c36680b70d8629e42368b0d0ee60e3c58491db0a2e28140f182810972214c3a244b98da60c3434886ff0bce295417382a305c2204c3db87c30fd60364102809103624682236c0cb1c5e12c42608acd09aa2a6421c800f0036105c8f78afd0da611b432487650d22178a236c6d305de4812192c6c3054a032c2588ae1064a2b3436a84c3098e11b454c88f5097229e4460877f03222c2437c8699151a0eb41d78a0512d6078c14080b5239e17e42ff8afd0aee2bc2546c6d511be1d944b586490ca202d457e8a0503ca17e414091ce897312c40658325159a131c47a830d0daa2b8436182a51c5e) (ReplayFast.packedGroup 6 0x1af414081770e82196c6d7499f930e260c4bd8941133e0a8c1c4817703ce0b8440b87af0fc2017c0a4429fa43e1be438686d10f2a15847d992210da21e5429991f30746481429187650c9226dc7eb83110c7a280414f82a1237a0c4c4f14a018d8e28b45008a531592078c1c882e11026206c3db87b311322154370913b0c022ac426a914e945b1b1c2fb81e50dc222643db8813109a21cc17085cd0cfe12b4524839312bd278e36389e3145a28440f183910bee0a8c90bc2e10dc2204c8f3c8bb11313ece34d869f0d461d143a083750c6628a24dbc6c71196232446988f111b2239c18781e3072217dc15180b905c2204c40d87b70f66226442a86e10cf212b23e3c9b701961f1c7d94a09809e07840f281e3160228248ddc649075a09f252cc30f0d8e46ea3e3c0cb0d8e45043e3877d0d3a261c4f5830f03c60a0c52c91baa29b22343f74a598bda17dc2fe8a7514e2192431a866a8f8f1b1c4d388f9242e29f4504830f031a0a1c06d87c30f8e1edc3d78813106e29628a0c04f051a410a52cc0510716078c1dd82e106960a7c151913314b13ece4dd877d13b526de3a380cb2282233c4ed91f3135e013c4db921f23ce25124dbd1f3135e0e8c90289b70da2013c2b3819912121da48c5894506ae192432f83d300be45347d95223812a1c4290fc051009e14dc0b051bd8da2005c00787650ece47c48f485372379481602891f5854e1c141a448cf919e450614c918a9fff024c3884fd7816e02d44af4ae5809a0a64572824a9b3305ac06d4ae5809a006400382990c6a076c12247478196013400c80071fae3ffc4cb88e913960c3c81f92050e8e2b341d191f3053227e40f18ae5049609141f086350626076a572cae50d3a2b34363834b06e60da46cc892914960a84049839122820ada3a3c9cb207e23a44cb8019002e001c37c86370e8e1d0480086b9144a24a405381db15b2024c0d98f00a07f47ec574921f23913ffe7eb80cb0ef61dd481f92211ffe47548fa89df06ee46e2910c9a712ee487e1bb92198c6e1d2a7ffd03f0746032c3bd86c700a20c3c7ff89db11f247cc50481e3242e486490f87c30f6e204c170839114b20a9c1b48340a43f036c0c28938a433014414f82a10546366452c83730681485e05b80b515a2237c4b74fffa07e0e8c36886f90eca3f5c06586d70032005c0038649242e13b435d88d50e8a1d041bb86330cae029c48488cf229a07544d991a501263ffa90bd03f07461b4437c87650c923f5c06588df2432485c35d921d8e82486e32d918aa4330e8c36882a5062647c290bc019002e001c05692170e9618dc3198657138624248a681d51366469404c8ffea42f01441b58377138624244db89451366485604c850d01e23f7a81fc0cb0f021dd47eb86d7002e001c56689bb130e2a0431b830f0df21d1c3a090010d76029c276903f11be0682909ca810f022ba2908c837241f227c44e520d8da217b42fb85fd14ea29c4904c6490aee17941778764a40f0ebc259853ea40b02dc05a8ac111be25828fdd1f515d21dbc57251f58ef61dd458851f3809e0a4c82151e98032003c324865103f53f4e494877512793c06028804d1ffa3f4c08c8f009faf11047eb851aa3cf05d48eec05f1c3947563ba829913bd474e02f8264a33705e44a95177a356228a169c2a505a53f5e06584950922124c7eb91771b8e1cb48cd81a6a3931dd43bb8a6ca3370d2c06586c706ea0ddc1e389091366233c4e5809305420c143518775056e277c40486d10f5a1d9444d8649229a1b82821c65104ed2a9602882a715493fde028804d1fee410c0888f36a2ef45dc4e581a7009a006400391a90532466a8ddc20d0dc246763f7888d114145de22080510ef61dd447a91a9233a14748bc91bb22ee0a648d7d1af012626dc1a98e42a37701448bc8019000e46e437c8743237625dc46789b71366075404983530c6646947fb51bb809a006400382450c72076a8dcc04d236e277a8ced1b5233946a61528313059d23d68d488f4a33b01348ce8909236f18dc125519d809a006400389db2337091412590ef8c6a076a7ebc44100a243bc28e9179233a3f5c8d483e522ee46bc8cd91b5853224228d7c299119d45de14c89b29faf01440268a2511d224a4525809306a645dc781810b1fad46760289179009e0a9416782e505d20c4c0af91a911d224a45258a6d12c2060c1a7919ca3531dd43c08a8113761be431b8742a34f18cc3a1519d81e240d28cdc185012645de028804d1dfe3f4408b8fe6a1df371c87789970f02261c1bb8976a1df0d2c187900121de289447489cb12520a84351809306ee0adc536880903064672877c30f009a1dd43c0903f06ee242446789b3030a024c77f84531fd140fe1a58051009e28544dd8a8111b6246415086a306e2024c0c28a3d056e3f4440480f10f5a254c3e283af02be02cc06b500186ea0de4717c9bb0f02272a6e3c4410a3936ae4cb877b134d3666512877b14692c2637082b515fb47dc44d4acd91ea2b943be8a6c91eb1dec3c08a7c8963272c3bd89da866301f48e242db875e057a159c29907c905961aa8e4281972c2425880cb05b628c41808e2f088224d46d5816502d615ac28d851d0922124c6e388f5012645dc518809306020a84028917914aa0d4c8088d9920023f5c57e83311532130c56680b701ae)))) (q (q (ReplayFast.packedGroup 6 0x144c3888fdf1f0a159c0cc9029028625ca33cc0cb04b60a7c3ca8747002e001c048867913562c4434e80a911f30c4436384d509822a8456a8601016e1b84467d17701b119e6065825b053e1e543a3876f002e001c05489a701220c4436384d50982125454e8ad11272180405b8a8d01b21f0c3e587b70f66213445186e10cf21a7c2578af5080a180c580479591f21dbc47e429f8f2a0a7c46748d981321f1e0b788ca853f032c18887950e8e005c003829f0f8e236404880a7015203641ba831309820f8c1d08fd691b31d1c3ca80cb06220a7c3e38051009e234c46c80d9016602d471d8e63120123663a3879501960c4414f87c700a2013c02688d923d605841d0856102be0f8c059837701b62424473c11d0212048478d48d98622236448080b502ea036a46cc093129602d40b680da8f8f05ac0cc80dd01b6024405a88d31202024c4a5429f81961e543a38017000e1f143d688090f8e11ec14f8567033202a4469918b07a62a9446c8095012e244246cc0511c86393471c8e3f065a253a14fc6a108f60c4400b80070152234c23d8017000e02a4028804f053e15840b088e7122223644a548e788f6005c00380a90542025c15b834b154a0f9457291af23690a7e23d829f05423ffc04b82b7069646d41f247c78f2a239c3e38017000e02a449088d3143a024c71d48d3854a0dd418986bd059d1f1e47388d301961e5412d87470a2e0c4448a893d0f8e23547ff8a38922b235426a87cb0f66228c18886c7122a244448e86a313c7180437049158982135428b87cb0f66228c3e187b7109a0c443638051009e005c00388d5014e3ffc5108a19016e18043708679122a12b4291816091a71e543a38017000e263c28b88d511a5239e3ca870d0e8e15ac91087470f2a096c06580070332159c2b587cb0f66228c3e187b7109a0c44363801711ce278c37086010bfa279c26a88d51432255c48e80a7012639324f3caad231618cc1e9874a93c706643638017000e19e434d86a3122a02a450e83752351245626088d51fae252c510852b0959239e55e891511aa1a8c51c479584b61d1c06586c70f2a05ac2b588e70eee0c2c4d588fd13c62af426a84c115422b5430080b701b61f0c48a87b70cf21a7c42684af15f210145828603151a24f24f1c30b0ad605ac350891501ba26de04a893c922b1b1c3e487cb0f621ecc3f788a30dc217b430085f70bfa2a845828af90da615dc35c8633219216f433a8429036209fc90581e10409239e3a387950ad605ac12d80cb1502236c4c3891514ca267c35083110d8e239c06e8a710f9617f43d988a30dc1239e35083110d7218cc3a5874106961bfc51e82a3133e03743e287ad10120adc4738a14933f025448c491586221b1c21c801b001e1354260841714c229a430080b701b61f0c3e587b70f66204c42688a30dc219e433d869f095a12bc5388753080a0b8453a81e10da6180c90547c781221b1c26a84c10932267a3cac25b0e8e032c36387c70f2a024425c84d50982126448a8777061626ac47e899f95422b5430080b701b21f0c3e587b70f66213445186e10cf21a7c2578af9080a43243018b04922b2a0446d898706221b1c028804f09aa13045308a690c0202dc06c87c30f961edc3d9884d11461b8433c84ad0a4614ac0b089528f2b1f1c168891911b63ffc3ca8a1512a60a9435e91eb059e239e1bc89ba85a30134028877711fa24f40c182d08f8f01440278017000e158428b816101521f1c3bb88fd127a2af447389728f8f005c00380a900a2013c0b0891914ca236c46c895284b71d1c065825b0f8d23660b688d891cf05dc46cc0951195234e482897f014e3ffa3cac051009a24640b682d1a1161c4214fca1d2446244212dc6f90da2096c2b387950ece0ebc0ce42638c661d2a12dc6f900a2487c14f825b0d361a7c35086a304c61d143a0863314e225944768a2902ee0dbc4968a4f01e23942131c6f90da2005c00385610a2e1d9c0548aad143a0b9417682d103a2270a12dc29f243e1be43688051002e001c12d85610a2e1d9c3b180a9070e0ea41d6864904c6239c46d88c911a6236446288f1050203c40b885f72066197c82048e791ce254c4a4896912b6240414085f7030602547f2865f1fe5239e473817702da2462473c0b511962454151899f11ce02545324915922a0254522499f816a014415188e7069e03c404a8093206a28741bc89c291cf0c3c363890d1262078c2fb9216919701440278f7f1fe2050c7e84263802e001c05480511196261c4c18941120a263c0bb80f1012a3f4212dc29f243e1be436886c7133e0e1c1d483ad0ec21d8c291853311ce232c4c3898312f625041888fd7054605dc12d87b71132278c370425b8fba204c0a482e104b6098c83f48e78df21b444cf87610ec614cc1d683a9070e0a7c90f86c7061e26dc4f386e111321edc4098a011192234c47381e301720b82500c6f90da21d8c299921f1fae28023b0c7610ae1280618783ad070e487c36389e70dc2226445187b70f66204c3e582e103c627ac4a4817701b5279e1d689e38bda19cc3358637053926de02782a1054628f446c89e7129e284414081770d7a36bc6d68d8b0e82098432d8dc0933f0a7c90f86f90da21b1c90287650ece18f432486510a4614cc4db83111fae267c50082a10546278c51e89e7129e) (ReplayFast.packedGroup 6 0xfea465c9290ef624e2388c46d0e21204e368844108721a14345876723e214fa408c0e91b8d1ed634e86a115711d1e1d49204856f1ed4408429f85420ada09fc27f14b103a612d84cd09c6136406586c701d22414490891d124a0c3c35086010dc222643db884d027e148c2b3913b13b602e4480413f91960a7c12d84d901d22484266892508d6032c3508905061e1b1c271891d0c021b8444c87b7109a04fc07389e7122a24e43a384050ede24c449e86d30c920e8c3b4413f899a249426c8921027e204a465c0cb01d22414187825b09b2248435086c709c6247430086e111321edc42684cd124a03ac18e89e70e8d04fe05980e3017e44ec480813f1195204e0768e4d032e2402074c29f04b603a4073894a81d30a7c12d84cd09c613640658017000e03a440988e7015e1af44b7897712f5262e36886f90ec525ee003801b07f610e40078417009e01342b8850902de25ec54491c1238a23e24bdc00700360fec36380b912f61b4437c87670ec60e1c1d483ad0c7a269c4a7898b148229844c989ee934f1b1c4c78a65148a27cc4c9c30f050e0a8c0f191d2929f02e43638051009e1a84235848110861edc42684af129e26dc81b841f207525ee05c86c714121a842358481108621143db87ad109a226c89d852b13562a8418789e292ef04dc35e801b0872003c20b84410a4615842a386f90e8a0de44e38977000e006c1fd89bf1326270a4b7c25b0196136427184cd000e006c1fd896f0ac227dc4bd85371412269c534877715a9282655e877714c927de4a089870a6e1ddc4d549a78a4610e4007801b082e25ec29b899315421ddc5304993861e11ac35086c700a2013430086e11132226c3db87ad109a21142558483083e09e472e810b1ce125ee22084390a8e255c37c860123161d043328a8c92df1b1c028804f02c225044ad895712be254c18786a10c021ddc370897311321b4437c87b70ece1d8c43983ad0c7a19244a4896903c6467a473c6c700a2013c4734813853e096c26684e309b2032c3638051009e204c473c7110a1215840b088e7061e1f1c4ad89570d421804370889b115e257c2358845090104fe028804f027e04ec7be48e780a2013c388856102c21f1c4a0481384b60c7407484d9000e133421c844100a2005c0578375154a0f8c1d183a10a8e204c4c9898313562504078852b1cc1204e00b800704b6136405782a5063a1af41ba82cd03620f8c1cf83a107460f9413f829f0036138c1fd84cd0872003c20b80cb0032204c284829903b218cc3a186910b7617b432f88e7150a46b44f948e7861e1b1c35086e1113622843d687b1108a1fbc240820708d6078c4fb4813888210e42a3857081d30a7c12d84cd0872003c00d84e3082e13640658441002e001c28f871101c203a405782a511ce204c55c877d0d3a1dbc5328abd0da20e8c8f982fb12f60f9a409c0cb04b6136438880e101d20a94473830f099a138c36386a1134e204c3be851314c2286453448138d420c3c3638a9d15a229f430087770dc2287444c921f14121edc4b78813017205c41c68d4b05c1269e06586a104b6136438880e101d20a94473830f099a138c36389a7143a1dbc54e8ad10c0211ac370889911361edc3d6884d10e6211424183f515ea2a343018b0103ca10142e8874f09552876350830f0d8e2c445508ad50a262866300846b0dc21204508c89b140322bc42249a78196096c26c80e101d20a94473801b09c6133421c800f082e1b441d182fb07ce1a841d1829312f709fc0f086d10032003c0fd86490eca1a442f185ed14b1239e4c789a70efa1dbc289898713560e8c8f986d1243e0bec4bd894123d205bc83c429f84b60a7c4738904853f096c26684e309b2032c363830f053e239c490891d124a1a8430086e111321edc42689e70ace066c07580e312321ddc143918b127a296413481e31219279e23586c7122a101449886d313b6240405c913b0a4614ac49e86f90c921d8a4edc051009e058405f853702be24f41d08777123126de05c81432275253e7ca841f1f252456028804f095e12ac05c852302c2240247ccf291e4e107c79548e789b2001c00d84e307f6133421c800f082e0144027804d11ce11b42b0816111f204240888eef1e523c9c7978f2b0286245247cc05111ce013c236856102c21364003801b09c60fec2668439001e105c02688f91e223c747768f171e323c5409f8915883e255a47cc8e700a2047472848e78ad6014402687951c1a04546fd47958256044472f429f84b6138c26c80cb0882147c14f819b0e8e1e5455c8a9d14fa1a843008777050e2c445048a588f2b0144026877d14ca144c72f81111c191d1e49c877d12310a7e220851f000e006c1fd829f0efa1a743b7846d127a246448e831d07460f9c8f9860104fe243433cc1e314b111b60488051009a422c028804d11cd0a7e220851f00a2013455c893911ce0244028846d08fa045481b425b81961d1c12d829f0f2a19e447c87770ede29f449c89151296024c51a82a506261b0c167837313b5252e028804d1c7638e46fc856b0232392a48ac93908822ae428f80950e22159c0cc8e4d12dd23e63ca83110d8e26ac588877d0d3a2a0448a84d5098223e45508ad50c0202dc37088a30f661f2c06d893d00a201348d84915957a26dc55e8b1108820144027851f127a)) (q (ReplayFast.packedGroup 6 0x265c3c08a710bde29d24cbcad90bde2b72404c6f90da20a9435e8809131f1a64319857c90131be436882a50d7a1a643a0857d0a3612440e683e884d30b3406584b100a2013c4c788c110121d1c494826912d60ebc0af82e905ea275c4c9c297044909a606584b115c2263c53c817f1012230437c86d1059a03a42218051009a006c00c89d70c6e0de414b82490cda09a449a81c90c921aec078857d0e823694429c4870d31202606584b101d2214c0b580cb0962263c53c804f118209f4502838b01d20d2c0268a3105420bfc0d183af240a0dec31b8297049206c40e48af10d5a0ad440487ad106a0a141dd498f92f6032a46fc1eb04e50b36065897b019612c416686bb0d7a09a4460861909d2237c0d14987940a46b454c425b84b625fe363830516110b3606584b1059a1b444bf42cd819612c4166897f918225ee14d918a92ef11044bb42cd8036110c00c80cb0c22182c2be897b0df21d94166910a92f7197c8c54977890e146a166c6f9088210e44c592070ec909f61d6865103d609f2074c0cb01d20b344a0c61702a50b3606580e9054a0c5435e82cf08820b3437c87451273125428d492994aa28f43c08a4a859b03a406582a5062a1af416681c513be275c3ba89ca81d3032c07484b18d9e0c8c35884b081d3032c074813f23160a5c71789d6922b1ae48d348f5809a46da134c441002e001c28d80af0e2224a448c8781126904fe18d83a305360f82074c13f0196230402891790882146c13480e90e95230649c88c08fdf0f842acc2ef043904fe35d805122f2032c09f85590df21d0c3f7863713ad1fbe36887ee8ab3032c2ac88c110271b3c3f7c32309611566065831b04d21b3c258c6170ddd09a618d8441087201445708a55146224d4586835305360f841d0896b0a8614a40789056827f1aec09f80cb04d21d143a586f901d109a606586bb027e013413486f90e5212c414d824b139512c602687750536092c4ef42698d7604fc065874304d203a60748775053646e2134c0cb06361b441d187650cb60f8212dca250f02285209fc9390df21d0c47a80e98c6e272a065c0510196096c07484b10ab21e0413489390df204fc8bc8a3d0fde204c35d88f49027299450a8441002e001c48c851b015e0d4c2868099201d1fbe22082a50d7a0c5c16787450f5f029428d413f8962032c07482690ab21e044c387ef027e400450a413f86960c3c49c86c7009a0a8435186e11376226c8a086370f5a27ac40481e3056a06c409f824884d3032c2ac8269096203a412d88130eea1ebc1bb89de91ab1b1c350913b0dc2232e8f3884c8fdf032c2ac87810eea09a425880e904b6110421c8051009e17b43f78813135618042fb85fd15422c1457c84d10da615dc35c86330a7a2b542dd8161085225cc8ed8527141a05f402f8f9890270c7422086d1217a0e8c37c84c711be1d941f388130a36227632d87408fdf24e44c386f924191ebe18e83e507c60e8c8ea4559896203a42ac87af01d2032c12d84b104d215643f7831d0882006400382a50d7a23541ba83e5059a146c48a826384c607623d7c7af15ca272a3f7c31d07460f8c3d7c3771395156606580e9132e0c3c258825b0d8e24e453686d10df215644bd897f11961b8444e88a10f5e1ec441b87ef040e250451281b313962b648a086370d7227e43a1834b1252061c4b7c38b077525060d882a50d7a0c5c80082cc91970c3c36386770d361a7c35086a315b22aa45128633098e13741528317014a25bc3a081b1090e081c34c87eb0aee1edc56e91cb10e6173a134c4b101d2032c465893904d2265c536894112ed260e170913f0fd525de37c897b12ed25fe14089f92282272a4bdc6d10bda17dc2fe8add24122b624bbc2870ab229624b7c6bd2341250613480e90196232c25889390df21a6c34f86a315b2289431990010e85156602781e103ca078c56e91bb13f109a625880cb01d2232c49c86f904b6039c0b586c700a2013c3c08987061e483413484c709a2237c4738a6514c2254c35086e1113a1ebc43284671cba392475d8e2b08fa050c2ac42698df2261c90686d101c603ac8c58269075e1d948f4865f1ada0bea134ca69088210e402789530a7e149c4c582690cbe27ac02f8fcc9273472490948cb92ee096c0ca80eb096203a4065844111963f4c85e83a30df2131c409851b0e89232e552825b032a12c407388d301d2032c2208939217a232c28d84dd0872110429f8941149625845608a2515d20d4c2958eb092831dd451c8a5d15420d4c2338eac91971d2c4a088cb135525063ba88cb132d24e6552825b032a12c407388d301d21104263851b127201444cb898f12fe250490a8982927312c412d80e90882131c28d874b01ce234c4654915a3aa40fa465c051009a006400386330c6e076c8d28ff71e02204608981290f6b04b478d44b181d2096c0658acd23f60c7436883a31022232c48a89390f6a0bec152897715ca12c23dac0e9019647ec12d8acd063a0e8c49c81951026039c8f986d11b560c3c36384410872006400781e103f647a43b487650a7e1a4426384b70f6a178c2f686030dc222843d887ef12de25dc1f08ae504fe4694103497787a6462a4b7c019000e46a48d0837303b124e612d80cb01d22b348fd83a3063a0f9c14c84b0922b038c070871091cf006c00384c709a2) (q (ReplayFast.packedGroup 6 0x252484c4427930e001c00d841d07f6032c258846d084e2ad457883f5000e006c20e83fb009e013475d8e0700e6389a36cc1191fb111a600b800707ca1c441ba80ae884f032c4c38007003610741fd846d01d2005c21382fd06221b64185830508d21d8414d83e506ea02bc38889108ec3001c00d841d07f610e4027804d001e236c53284cd082e29a453883f50ec2182c53a840521263d4c0378fb68ec3013c026909b1eb601bc7de446d8c224322234c007003610741fd844308720144007897b11b6299450a84cd01ce065c35e89692342105c48c8953138e28f48c58a7101e208644d54427819625ec074846d099a1b544c3842709721c4448c82d10df214cc3b387611315109e3db846d130e001c00d841d07f603a40658439009e0134007816b0ace109c53284690832182c8648a710bf60fd43d6cf5b1f7a01cc88744698d421b5436384430872238c53885fb07ea1b8444d88a30f5a1ecc42287cb133e035c24180b308d212fa213c0e90ace11b436a8987000e006c20e83fb0196110c21c8777109a282450c889b11421eb43d8886d1082109c43988df15f2238e35c89c691bf1a8425884430872013c2fd83f511c623c458285750b2618a44fb867111be1952478c60b13dd238e2b986870d22164c314874090e7107421c8051009e003c20c84bb0c1605a4864897315f217ec4cb44278eee107421c800f10e6100c20c860b21922be42fd83f5084d21ce17886d5097e1a2434987410c6e277a426c5670daa107421c800f0df21d9c4c582e505de0bc43248419097e1a243a0889d0cae08923dbc0e908da133436a8987000e006c20e83fb0196110c21c800f11c61a844bd88db0eee23f437c85330ece262c1788649083223c44f984bf143a1a2444d8741138e1eb431488ed10da0fd42ba859288db10744c380cb096203a400b800709de11b40b588730f6e276c14d89088f6f107421c800f0036105c00b844108f2001c368874d0df227e450e8899131e1edc057884d0e2224844f38924931f110c00d8019054a1af44c7874093b726bc48c8777127926be0b7818712a525a6028836f22f121ce06580e9130e12c420e84ef02d610e4007801b082e001c1fd844300a2013c00b8787017e057c4ed83a107561c4450480af030e1af44f58873138e1954868494980a2013c7c98143206d11b606589870962107427780e9002e001c236829b033624261f2837506ee02bc388890888db107421c800f0036105c4c380cb096213bc363800707f603a42368a6912322994350887313e629d4370840511461ecc42a846b00a2013c25784ab12a6148c0cb816090e7014402686d30c1607bc9058a0d14e111b620e8439001e006c20b8987019612c4277800707f603a4028804d0eee287444c889b0f6e1eb44398845140a252455e8ad5127a25cc350846b032e11b424088f912bf04647284949883a10e4007801b082e005c22084790d8e001c1fd804f0df209f43c389f9129224044af89f3135e25a43a0840503ce1ae42e7857512c92816426841d0872003c00d84170d8e28144908925127a12bc4fc8405126128763638007003610741fd8a190df227e44f986e10d361a7c35087410c662ab24f9c5ed219227ca50cc6c7000e006c20e83fb157a1a8437085ed0bf6432457c4a058d8e001c00d841d07f60144026884d140a2af456a84af080a2c1430590c915f228362fd83f52226419408c8f5a940b21cc20e8439001e006c20b8017088211e402786f904fa1d1c4fc89af0e821d2c35e837b13a70a5c8c549af8df21b4436380070036110c00c80170c6618dc2be89f3135e262c8c6856705da1c4434c86bd015d26be31e89d3139e26bc2ba81e70b9927e6368860b0c92455a4c3c987231527ce2fa85fb15d9261e07480cb0d76145c4c3856709620a6c14b89bb113b1be444e898a930f03a428b857101d2130421c800f0036135420b85170d76032c22189c713e6261c37c87452316013c13e86d10c6e001c00d83fd0032199432d918d22de07741618711123a46b4486498781961aec074851709aa13044f98007003610e4221800f082e271c1fe84b123160a6c148865b13f2261c3bb8aa1235a28324fcca61235a27aa4f9c01b0872110c00784170962110402787410d1a1a4437c854713e6182c4fb86710caa0eac46f49f785360a5c4ddc9df13761ddc4eb49f38cea19ac148865513df07bc2f349c78c6618443a086750cd61a3437c8291138e19524f1c8350775272e00b800701ce02a22acc39f0ab1271e0f7920a91b301440278161156a28c446c896a937f0f8c17880ec936f3fa4782810b1fb1167e2cf8698895f02e423584ae93570fd483249a795fa0a7a4c9c6cf132525de2b08567097225da4cbc3f520ca3ef40a1911693270c8c8ec49778e2224d2494c6d10a661d9c17884be9013024c309d203053d15660f5828f04e50b3636786130ddd096e2ac83e6844f1b3c8ec40e981d2096c1ba837701960a6c18d82cd0032001c404863303ba089a404c25b01960a6c166867484d3227c3f0425b84d20b3406584b101d223043a3825b05ca0bbc800899306f5096e06584b111821be43688269059a03a42218441003600643b2864904b61af440489772439096e25888c10e8e24a4151834b009a0dec31b8297049206c40e4899704b61a7c3518a28932f) (ReplayFast.packedGroup 6 0x2956028917c94a70c3c6164a498da64542081c051020503fe02880fe820b0144082410780a2041a20dc3ed083510561f6841480cb013c0324a41809e44c2036c04f00d91d8e368876286930a9c1a44347854e0d1a3b5c6d10ed51d96368876482030144080447987de11e202cc04d00b11bbe36786ee87f70fac1fd47698da21da2047c2ab011d0b3e15282ce8bcf1b4c2f3421b8da6086a2f5c6d30bd5178e36985e28bcb1b4c2f245e98da617a220bc3ed082d15f61f8857c87f30fac1fc440187d610021ffc3eb07fd0ff61f583fc835f0aa40d74067809e019a02bc04d00ad12fe36a84be946b0fac51a406988ca01a2484c3eb121112c63cb84b081d31db407440cb8eda032a51ec6c71a7120061f58800910f14bc442885b910e216a51cc2fb01ca0afc0534a35806e12742dc8400946315ac4024a2d88ba1112506c4f91419289621a851a9113099c17d45af90be22222d0c5a10b5e1a62510c3eb0922100250ec03303b10156026805484df09bc7024a19809a45aa137c0731d59077e1f58491006e0fea0ebc2e10d02450c40a400b83be002c0eb4069809e010c1378068942b0c4c18e80a6941b13dc34c496b941a048c4b54a0d9e56045c81d4a098f561f5a40ec2e1107620723e8c8a90fa125ce027850102ba25ca502c9f71e4a27e6789810f1e9927de4fb810b024a41524fbd089023240d24f9cdd31baa0bea0e4c1c9044127ae1f7844493cf0fac01b83fc93bf43e438a90fc93b7276c08d812d1ef9276e7c281131f15274e1539132938f29bc541877514f525ce4b981009387270c7b6811b1e39270e08b812f20d526ee381876693673174629877518bd26be818847d22350d1615383a7068926ae4d58123021a049c78d49ab935604bc08d8f1093573cb408b903c933f0a9c1a24343854e0d0a4cbc3b506c521de44f8876931f068c0cf831d07c122464488680930f3a541968e5c92ef004c0ec49738022019a3f1c8690fc525ae0868f188ebb1d7434c47bd91521ef23dfc8970f7d25a6907886490a3227c4284961888a256e31286230d3101ae027806a917313d445c4845a3da21124abcf5f00e23f0a4a9c01f0889253e37f8342929711144a4c3f10d3120b6443882c900b124428d47f58fea229c402493d809e24f40028066928b13d42a1493d809e0152492c6d50da214f23eac8870fa91c9e39387310d3124661e783db05f5244615582a90045016e00b800900b5242601a849f07f524060a8815505f523f60f2912c90fb217c43e4545806e0ffa2a0c545086a1502474c6d10752470a3b3c6d10ecd238e191822491bf01441a0c2a70681236e22084950a3d1ede3db8acd23262b8246cc56b0a392326028804f118b0ba417281689173158c28e4341874e0d0244ed0e1209e0cb4867487387460f82426c04f0ab112e68f388b885a3014402784b884d30b44536826911d10b4642682d111b521360c8919a90831ad4409483987461e4c1f34337854603c419b481f85460cda405c051009e0ba4172815e8f9720cc3e3c8bb11711ede5668a788f631b3c19186ee8287050c07a476185e20f9a388c0b722e512e61d5827305ea057a236c839107622da05ec16b00a2006c00c8007001e10e4027846d02c214ec1d7815f017a06340c988e888db05ec0c9896088d3227c4054427812e0a7a1bdc8bb103d0b460bf88c884d305dc0c8896081d3032c074898706f609a44bd85670ad612c400d8019000e109c1fd8a99231629842368777052e2a8436886f9131622743b3865f0d7a0b42213c0cb01d2261c134897b0ace15ac25884410036005c264861908f2462c14b89bb052e006400386d10df2262c324889d0ece263c35c82d183ba45ba134c37b130e032c25880e9084e09a41688051009e05843e542d185a204dc3e544278886110421c831b05360f9c3db83a3074215c4234854709922472134c0cb06f6261c25880e90872006c0078007084e148c2b082d104d20fec5308a99150a4594236877706162a44550853313f22a2454a80b90bde2352134c1370ac2148c2208439009e138c26484b912ee151c38886c704fa248448c88c5124a24341c680b500be44ec0a4826910a10b463b084e305a11d865308a9912ae1ddc3c38aa085a3158425c89770e222464480878705a1109e02780cb06f601440b0842712ae18644a28637052e19d2213c7c7009e47148e0437b930e03a4065844308720144027804d0036001c20e83fb084e15ac2b081610f6e1f2c1bd8f271f2601cc84a437b81d2109c028856b009e15840b080cb0872110c3db87cb0962261c3b08509000e006c20e83fb0f62248448c83f50eee24b449e86330c221be43a3867507d2245414b81cd06f51f2e4d7891902f624023dbc31b05360f9c1f283a3073e1cfc33a86710c1619523d8c051009e0584003801b083a0fec00b87b712b60fd44b287b1055a0264057894a8f6f1edc1fa89d313851f1e028804f009a3cbc78881431ddd1ede003801b083a0fec3db8aad0c6618441f481c913851ede2588761000e006c20e83fb002e1edc04880a9015e253c26682ad0f62465a3dbc7c7012a02643d888ed14520c8435e91a10f6707144e747b18c6618441f481c9039a26ca3b0c051009e0584003801b083a0fec00b8ab5126a25ac0b7876107ea2bc4319861107d2073405788d88ec3))))) (q (q (q (ReplayFast.packedGroup 6 0x26fe18e89bea32b00740ed51938e7e1cf42dd4fcf8d421b7a7dfc5170d761d027d0c5371f3f0ebc3b44f9d9f7e3e747cf85891f413efe7df858f0b223f3a7dfcfbf0b163ef28c6c6c7062202d440a4c6b8b7231a601b840096a331a46358b4d069a2d42635cc69069e0d4c6354c69969e31a41ac8c7098df46346438c6f069a31f28c6d18d18e20d54635518d86a20d6c63451858a4e36b28b9c0bf02d13646052917284cb079c1324d739b2235cc03c8d829b2301c403f8d9095030a941558a80a2a3454475d51839eaa01e477a514f8daa1b3c27650cfa19e453c8ca517d8da61b4432a51738d8646828b7ce2700f23a6a8b5d16b1ece111c7ad516b88a611348875165892628328abc2b70d01454e292886890c71f1c4315151884a108c75c4ce786be0d4c673514f80f246127dcc0711f713db63518f6ca28f0dec45551438066029a8a0c4bf081a13ca89fc4fb00aa14740048fff820a3ffc080513b846e0162899c00900a905360a68100a26307942f9820aa25b07540ec860d02a5446e34f86daa21719340fb85e4a1fb180452c45018a02040a488c023122207c417d49a393460f0a37dc6fb0dfa111224cc035093143861cc8756a1a317bc44650cf9bee388c03f8e2aa193001400981dca17b09c40aa806aa12b095411650938d461b82845c6f7103d41fe35385130e412ac60228ab0a0f31bcc3ab506b8d4e0c241ad8426a0af1e141d6865106453fc63b9838f077d348e32487689a3f0e341df4d1d8d421ddc7f886de9887025c06b4c419a3a310c62085ef187d347668f85fd0bee347268fcd230be6347a827c77d06161b7c90883bea07f1be43b3503b89ea11842225035941a1ca428c4a21806e28827d9d0351f653f0e2b48fc2a06b111c7565031a29a2032800c101020a147c7ffc3a7108d3fde0ab81a49fa710fc28d4fb39fa63eca7f8d21107793f9627d81049faf03ac07182fa95cb14045724fd3885e3aa27e8c46302ae019a7e6c48d0d313ece7d98a1908613f0e3998518944316dc5104fb39c0a11347564ac99592256a7ccc44b1d5928c627d8a309f2714040b34e3b9c761112780c6c11e013dfe27f84fd1e2d3df625d84169e0307448d1449989323c027b6c3050db9176628e851b0d761bec34c442d885a176207ac08501e93d7e38283a90ec93cae11d80569e3314142818f178b4616cc34c4f1189223c0621483fa9ddf158428c4e6389ea158428d851d0926121c4a5c72915da252a444c06711124552730c4790d31393618b82ce91130eac4444e3f8112041271dc1050e0e0d0a717c1c30045374e0d582fa81eb04ec07a4dc78ad214626e0c46500cd0106020804305f536be01b85050a0616e42004dad88d612b42408a01109d36ae1d487050685369601a849907f5362e00981da961b0fb45864d6d80920bea6a5c4b308f134e639c84a10a3d06ee30e80510375317e564869898bb16dc4b94c2d83d609d22ecc45d0bb12c462d58800961b18745164b0984760162582c0a70d8602a21a2c6ff06892c0624a80aa95fb15b428e494f88ca253a203c5cb080d2bb6310861f0d312ba605380a90d86468a572c14f02012b860ea81d90b6a0b3a53ac1a914e92b7650686990c42111256ac5fb16892b461f58444959b12d423c4ac9811611e250ec01d03b1279e2db89e68163287416740ab816200240554ac189f213ec4cf4abd81d6069a55cc7290d3118c60a5806c87ef168c2d983f7141a147c3188444956b140c34c49eb8e721ca450689eb0d312ac622f915495530c5436182ce954308ec8ac45a9806e16dc200459f8b52167a54ec5770bc92a66033804105f52a5624c8400952319942e04a8d8912125c34c4a898b6618ec35d8400950b1aec3a24a81805a02ba119c02f04652366042811501e91ee63848344818f030c0638022829b0534082884711b1018603087b9045529f6016805694f306a411541bb88c2451a04ec029037602742bf847b080129d6130822a94db06ac0114605806a10022dcc5a70b721a622dec6b30c0a15dc2de4a39806628e207cc08501f110262e5840894d3102432185af107d25fe044810092e700d424f8400929f09b48aa40e581be039417d48fd88ba105a45dc26d115f119403548ad88be011403648a9811202a22ecc5d90831229e22f804500cd227e351897e895f1b3425748978d9623f244ac1112305224e22d9164846701341194891a2a6453a446c6cb2259173e36585ce8ba31b2c2e845cd8d96173219cc2a3067112ae36684aa895b1b3425648698d9a44ea36fc6c70dbd1b8e36386e28dbb1b1c36e46e18d8e1b823acc6c90eb11d5636487548eaf1b243ab42b585420ad215cc2a10571211e153894e9077118c4b948279076209a3f9c83b0fe51f3641d87cc9033227c40c4815913e2052418c89f108d1ffe41887fe8fb320c43ec47e791521f9a42ac86910a9212643488488fb721a43ed486f911a21ba43fc8af112121b645788ac90bf22bc4364821915e20823eec8bb0fb920be42f882e8177225c05d483d912e20f240dc8a710fd1a0644a86809033224c34042e190360b8240bc81905c1205640b82e08f83205417040bb8f8202ea532c051009e05824f7c6d313dd23c636988f086471b448c642cd86460b322a2c3eb0a89298636991da85bf181416f4a5d8da6482a09fc793027d) (ReplayFast.packedGroup 6 0x1f1c02880bd15ea45e452783890196491c2b48ad9077a1e1457c43c1892a0b3a1dec0cb0eda48b4291852914ca2592192c0cb017a1e7457a418b87120c9456c80bd15ea032c3b6818b077e0c2c3cb8af0866702f457a82d7a462273a0c5c18b12590b4602880bd15ea45e452780cb0eda0e241de83070616266c2588af082ff0e5491440bd819605fc05e879314e102f60bf80cb0f1602f2158c0b701b502f6158817f0e8e293c1c4835115e202f482742b182fe1d1c527835101961db43c68711064a2bc441b869d04d3483c36f417f8eaa29c416b89fd02fe0d2c1a8833282ff0b5c4fe875514e21c3406583c10f521bb4375817f05fe0c1c514899b03d60a44158417f878219ec56c82d713fa1d545388af904d23fc413f816b02fe0b421e0c2d713fa2be43aa8a71071e1bcc065876d009e15bc2b2871114ca259419288330f8e1d5c91a863d0a5609dc562827f0982132c5568d1d15e10c9606585650ade29944b287110eda05ec68f42d795f21d5453880cb064a0f0416b856f0aca29944b287110f6605ec7f847b381961db441b920f0f422bc434e86de8e230c2c1848af109ca23b21e0c3c1139d0b5e06587550e1a1ea456c8a7115f21bcc3b6871105ae0c2447684df09a62ab4562913d22a6463c45547118eaa29c414282688cf7032c3aa870d0f522b6457c8a71071e20cc33d87c7155a48d4262852515890f061a5835b244628a2134c0cb0eaa1c343d48ad915f229c41c786f30eda09a4556867b077a44bc1e0467b95f21d54538838f0de6032c3b68833106a1f1c4369235227a14a41e0c34b06a2259446f8a4e84d32b6457c8a71071e032c3b684410872131426f8ac50a7a09a429283c30f961d62192c75514e22be436480cb0eda110421c899b0502078c18383250cf61a743538af1155a131426f84d7158a14f447682690e210c964cd892d0eaa29c41408307064a2bc457c838f0de6032c3b6835d077a20d443687210a1e1e8456c432595f21d54538838f01961db436f88a5064a0f041de47558eaa1ecc4fe475595f21bcc065876d00a2013c426839f13361e8c1498af104ee09cc34e830f0c7a0bd436f88990f8e1d5c3aa839b0a46452a3d9caf907321bcc065876d00a2013c3d387a315b22bc434e897b13360c3c36f88990f8e1d6429185290a4a259456283a1019205a2158c7b3043d032e15880cb23160a5c4e74333a43a293a158c04f1c6e0ac4753807124990ac619989cf056208c47da4333939e0ac49278333149e48c490f8af514e20f061ae892c86673a5c19680511cc90ac674b89cf00a20ac41a5833314e248f451483c1149e0cb473243c180a24882199c299139d0ac64e782b1053229c2158c2b107120e3c92142b1925a3cf41588a291d2e273c220804d078220dc41a8d4710da0ccc7a8810b023204448489101202615ac49c433386f20db457a8a4f066603c44b2907f155a1b0c405904f15e20c6426f84c5234223b4562809106124942405c16b0306202c92543c184fe061c1e04f3d856228a413f89cf00a20134027905d1e423e3c1bc836d15ea293c37a881f104201bc41a83c08563273c028804d05624174790823908b241c2158c27f05fe0ef441b920f08d201349298f3d125a0ac414f91c30132024c5788aad09be23b2158c2ad009a001c00b86a30d5e0ac45788aad1e1e495626f80a6a4a709fc17f83bd106e351c234892d0216044414f86a30d5e2bc455684df098a23b45629251816e035a927c019000e28a40ed923d052a29c2926c04d1c2d0b461688964a47b0d3491e524b9b2223b2924c6a9053d491e028804d125a0d3c502524586161a741a886f5077e11b6236871ea487293c3a38af89f6b3ed47565241862648fe35e91a29f6b01340278fb500e63d4291ec35b149e48c457a523b8f9641e290ec051243948e637a881ea46f0eb43b452358ee648ce3798758a3fb0eec8fe82b4a46301441b89178a29705a44b2422da29608b2917c6df0e4221b444d49318bee24c2827c69d209d48b637b8758a4570c5436081cd234148a637b85290eb109a60b58a6504d1268e18389a3040d489e18c82cea44b0c6435b91a2a44701340e28297048948868ba834705ca1a148d1521f86ce2a9290ec3a522e921ce18f878f10e5485626988dc836f06a40db52138e7a1a62906c045004508f6017823ca41710f432a423d847a015a1b1c3b506c5482622f8045114e105c09b84a50a5924f623181571279481e18b82ca845706a432187ff045505de079817706c1481621e8022a40709b45584977800a25da445c0130b7e10623ffc7ff111547ee2bb85e286c71c641b151f387a6069a3d5c7d70f5608ba8f8c23700ad47b62da85a50d3147ae18282b8a3d30c3410251e785460e4c40e51db83ca173a51cc1ab1471173e2ba85ce92a70144282833f12a5476630e903b137611128eac24300b1474e217849107f1472e21f862f0a3d47260ab88a6a38b0fb4214889298870c0c6214485817221a206ec50b0d4e121206ac0dd05ae03528e1c3050dbd35b60238d6ca3831d3c32051bd914a1b828ddc4f508b614f28dcc031080146de10391b5a33a1b828d8c5fb0dc146be2358480a35b40c415c51a78bfa2962516c3ed14594696022845f082d467e18e83e2a3371b8442f889aa32f06cc1b2495392a604126c5c0051b15)) (q (ReplayFast.packedGroup 6 0x1efc3ea882d02ee026a862cebb1907114c7054be9865a4302504c4511d75056e027805509f6056a443c30f040d218635e82d28fcf113422b91248fb347042d787d681f3282407c45838aa21d3c443422f8fb22182000c0010811075e146829317d205ec641403f855e06a444088830fce1fdc41e803f037206d453c822f080e16342c1820303fe097c19784a703ad430e4da81b313a1026e014811f055e026a860c1a9045d35de089832d03521eac07c4d75855e06e2212c425218a10848604425883e109486148599aee35d417d47d18fa221642974887910e1902933c68f035d498e7a7810d1e6132ee65d8c210bee32f26fac11120a937ce6f98df505f5484e0a5819c9ff33fe408b812f1fbd41b639f892d09aa41b287fc4951f8537ae0d985fd113d36f66de807d1bd541b639f897a8e5b1cb4909505b8d9e1b4c341868f24c540e61b581049fd73fac08e810b1fb52e565ca8bc10ee62f0a7f5d03902223faa34ac68d0d29123e247808b0151257e4af81250216397a71cce391cae04447214f939f26045c097906c9f27416c08c90fe975b3e4c0824217967a2eb42fb8bae8423085c10882fa9dd30d6c5bc4ee19dd23b842a78ee49a7301cc9334c5f9a72147c3948c5ea4eb1f3406b5273887e147a938c73f0c75257e4af8e72a4df1cfc7da526d80fa01cc7c8524d85564932562cac500cd49061529240a4d71f1c3ac52699c56499e0378e709da73b7c20f8ed2a4cb141c22243d7871e268a135cd9104d6159c0ab92351fa2010c23183d6a36f0c3c8db43d79fae2a641eb8ff693c747dc4f14e3580e638d2931c5c30c3549863608e4ca4bf16442c48e8aa4bb113c76a525b834e02fc0d1445b896e116c29f48538926214a92cc32d0459495e2b584950a41494e03d8e70a49f0fc40d68022a49b0a94056524b8e3a21b43e046438b5e190a923c75910c7218c2ad52458ad61482921c07d1cd1490618982fa91db011422f8419156207dc47648339066015291ec46302ae01b2419c0050012052c41952358daa1b442a0523180d2293c23282a506262a62916c86f0b2948a61968b4ea447114470952218f120c8a90fc205059e487635e8520a3d707ac10f51db873e0f82849c447212542961da90a4a3af1e9c1f251d38ad214721b2c82d06c928a61d187688917122c51451d189661a628e5c5e1083503de086832d01ed28a60458a28a387479c42b51b1835a15f28bcc1db003a02ba8b2c8791141454e43f8875112d452e1738274a25f467410547d3854a0aa40ed44a989c6137428c40bb8fa61efc04d403f810600fc06784a90175422605f82fa8187030c84443a5874a09d2880c01d03a942f613888ac9fcf117c7f3504fa09e39da854c0811a99424e2288edaa12300bc02a45db8bb645fa847c8210f81422e27d81028bb3176422248ed914e23b45585089874e03ec0b15071a3ae109420f8ecea0bb00bc02b504f81023a8a39ed0130a361cf450650138a3a45942904ff389f638fa44ac8951fe60474095903c9fe722548e88fde9c5f074c7174a1d801228724fbc053135627da7f8c011020d151e36886d502ae151a444c04311113f9e36986d5008a106a7dad1cb0c753d467a8812f02563f9a7a8d08902523fba79ed08f025e42aa71cc117025238e2774c54b0aaa3ba2779d0a902563fca777c6d308353a5e7248e5d01ea3b5a07bc13b01ed399606180bf22852ad62828ab49c6f10fc31d4d9188c6055c0354d4b801a00840ea4d1f8576002a21bc4370c75347636091a295f31a1434885c095eb2b6420d4a9992022a62578c4870a3d2b6636a80c905f52b1605f888888db1dcc236425d8d5e0972556c77d24892a5634f91b0913f0a8444f46ed87421bb2538c395245929b62f991da94cb1a8c8f54a55860a424a529c3952115293e23290bc945313f46a548978be6225a502c375248127f601883fa939f0c5c6c842cd8d660b32058c0b10015266e27d8a2c92f713ec28e49658d8216ea4b0c0e5014d224e1f68892929313e478b493989ea3bba496c4fb0a3d23d6121805691db0eac13a48df8b5a0762426d20f104520ce080843500cd202e3f487f88f970284011442d808a10b23dcc4450f670fbc4a4415b8012003452a815b1c7503d608480f48f1b090431d451587d6123428a89608eaf01148e247558a6e1d9a01ac03515291c462d591d281fb03f43dc46ed832a467a33dc08901fd12161f6804914d911b6379846d1fe10ef637a872086671ab414f432580a2013416bc9ab14090b46293848484bb026428691ae840b1b0c0528e4c83171a7c2fe80cb861e1b7205ec0bd15ea032c0c5879d14e1062e02880bd15ea062c1a59179149e0d3c496418b817a2bd40c582d7149d062e065876d064a29c4102818b106e483c12e80bd15ea273c3cb829706f22bc45148a530d461b7a12ec0bd15ea032c1028737064a29c43b6804d009e0ccc5278389031620cc1bd87c70cf62be437b908b066a1d5c31e827713fa098412a8ef31f5204644964205817a2bd410288f5139d08161928a7100a202f457a9179149e0e24065876d009a013c13f82d1106e20cc3f6837b0f8e0ef42b78ad90cf62be437b922d066a1d5c29185290a4a259456280c902d20eac4fe825d139e1e5c31b8297049a2bc44cd81b10616081233dc0bd15ea1e1406543bd9066) (q (ReplayFast.packedGroup 6 0x1eaa86cd08d0b1641ca869c58b1d01427686c832d20c941de7618ec10b163a0a34bc6970d22141a2bdc31124a106be01081af0d2e1a442bd9264a0eb02fc29b8162a0df41bc83b858f213941be2c4858b20e938ee75b906f065a43722bcc1f30af206ba46cc1b31d1502268ba83430112141471d47b985de0b9410e462f8e5218bc39c87b88a5b18742308ad087ef10d41fb422f91b208bc2964a4184e22902860c24314f942a68a3881ea0cf078c141820ca0770c5491f4ad983d62b621e0c31907813db6303910a99730a9418a82fa995f1e2c6d24ca997d633242958caa934f1a8c4d38f6c97c72f8c6548be50a5632e25f1ccaf17c614945f74caf8a4e14a4657503187d6168c56e4ff19d6608047404abd824a0474807456f8ade2af201dc16b00753f0e03f92528bb701fc92142138426176a4cdc05113352ab61c48aac8c3f169430f4b11863e2c42540c6af15010cd61ca83348b1b11342c64f83800a01522a3c4630a8d38ee0288e3a87ef0fac1fb4f3b8e021112798c5271d613c4e2328f0b80d2293c54c4abd87b62af22d5c0310b55187e0d685dd0c3d3bce31a88009cf30ee475b4e638d0a1d9a480c2a5062a24026edc0711f05369632883ad0ec92b661d58ad89aeb0a3c18d91da9adf0fd488e4d659ea600f477a48c5918a3b0c2c58f38918b16242c78f3a900723144014d61852247aa297c5050a5d2bf63998afc9ab31ccc8e94d4da30220f450292568c7346e48ac86390a3d337e2bb841899af47140028f1098db0cb4116882906c1317e0f985790bcd2e0605a91e723792c463d1860d0ddd2c0615a903104152a061818097057129e6365857522a5282686f8f4b00e23eb24fec0711c35252e7a68f03022a3c4a30fc61f0af925268aa83ab00cd22164428ef31e6122164428f6f023a40aa442c121024a3c2a19ac6f7066911d62db803703b1031623a80c5011d190e3218dda91070e8c42ec39d0e15216e2199154905b20b42238d58907f011422f8418907b039c580482d889a28646a142ab8e7e1482153c23f054d0aa602782a905560fb4906481b8c3a40ea2d5c5ab08560ff2153c2a7054a1cfc1c147fb90f220323ecc5e70ca91f5639f89388fa318e42e14643a152190a3e7c49f15011eee3f481b48c87354c321844b161235ba321cd4d00fa350a320c1a9005235d2217c42f162116be5cc83551701163622b845322191546085906683af00040eb452f81120cfc0824409865a434a194c001224a075c1948045238a4494194804508be10a420c85c700fa383c2a88ab124120944321885c880f1474260851e86570ebc45643298b1a4492101c44b2249075e03e8e08805b04847ab4001800200ec0eb802d1e5639c42258e7883af00ec6fe844d1ce100ee01d8a19007600040168f2b0faa112c2238ec2807700043dd803b083a369201dc7bb000200ec0eb807d013638444b9849f0b96350c6a2844b1c26168c2d98203141a383c87f8e17065220fc20384a518bd0ca62d791c083af01f4194809a80771eec0008e0b0656021c76c85cb1ac6359c201863d093e25cc8fd84591db6168c2d98203141a3b5c7e18edf0aa61d3c3208883110a20f442d84090a5e00ec09b81d700c90cae705808306561eea3dec4471c0d1eee3ea84471059163603e84511c0d160e75484531c09080e027846304050d963868dc6865f10d428f40358b6e00d2195c001065310bc484425f805a47c2101c4f50ac2249427a8495091624e439c894a83ff28647614001800207fc223844b1432016411d8ec283ff000450c87d481a3124421789fc800303440008e0a83730c5c90f400181a200040dc84531d7506e622b8ed51442116476d40d1888e00042268e0701a205d62d484910135000600083f30faa111c000c0011d0e399c03e8dfe81eb13dc4a4402782761f4407a4001804e00040ba844d1bf905d603e809b88923832000ca09004e027c0dc8dfd092200fc70885cb00021cfc49689391bf6383c09d86670b06385a000c491007e38146a18df91bfa351402780011c1e118c73140019c22108c2e586671c2e1d3c2c1864102ea220444187bd107a000404d41b9889a009a04fc0d108b2027a068c44b1c25033e3a78b62813f01f473c40279412382c8928027010f382c041c4571da900fe21785ab07f1009e76d8e491ce21f6424880270e7e19944968ed91cba172c49c8ed701ea1f5c2d7866718d9009e2488edb1c92047475682af14f210bc74a80271dae13d42b08fc30652146476f87fb0e1a0edc1b240279c9204747568ed90b963b6c01380831c92034406785cb055e142476d811d004e35846b281a90f9e1f9441481b9036a05d40c6858d03fe00fc8cb836123820cac197924a81073b647568e951c920abc2848d611aca06a43e787bb0fca027c04d81b9036a1aac043808303fe080c23f822b1086097c2e247cf8a461f3c40d8e9709f63f0c636d1c11dbd29e6201863d07f216ac2d991fb1db20b4c2e58cde8653118c8608a7906520cb41288e5d02ba3fc23ecce711c92358c6b384030c7a107424883f90b5616cc2d191fb1db228342e58fc31dbe31b439f892d0a32158474b87d91dad31b675682d3055e0edc636829919ad449622c8e0a9fe33fc40364a099d7639b4416c07d1c0d1f5650490c516123b6a0bbc2af010a0cb486087f90ff6) (ReplayFast.packedGroup 6 0xf643ce852117711ed636883a324811d6e14c82230536287406189d70a9e0c5c16788d30d0a2f644e1857901da066c1e583dd046603fc0dc8b5b187a1d6c62d86490ec91d6e75b875b0f6a3c3a62dc7750ef6350261ecc4d0c02345a5ecc19521fd270e18b82cf0d0a1a0c14c8223053628744bb80c30526153c2f682a501da138c1e583dd1fae134411980ff037206ac8bf81d9006e2d6c21889c30bc21d924e1c54113862f625e6c77b224d2cc6050924f0f960fb42f345e98822012c45785e893af0a4c4eb49f3873e1b4c0fb924093af030c14c8c7b062e030c111854f053232f436082cf014208cc10289d716be328c63189d91c5e2f342718c3d196a143462b89f300862cc40ca8c5992fe057a598cb5f0cf62fac078805f1f1527ce36082cf16be315c920869513e62ee459883dd1229315e1d083cb0cf60b5a5e6c9d916be0a6c61289d7062e1b0416785ed018632542fc8cc30da615dc2b28a9d2482196c1d083cb0b7619ec48482d697472e8c5a285f9179930f62908a250f3a1bec48a49f98d06219607382ce8a9f0a6c2a7458b82fa3c1a2a7c2050afe088c63482990a9e088c2c5803321fd162e4fc84e3044615fc0ec81ab13f2153c2c580c3187a1bb48cf82f3074615fc4bb8a1d249e076410282a5046603fc62b8865243a316262bc5ed0b7e134432d854118ae32845f18c5a994315042298be31d62048c84c4c578a822c947588c5b08a6446486b8c5720c5316e7ac85891ee931664328a0d0a35219616b886498af0cb45084c419e4601dc7784c3d8a9e088c10282a507b21b4c3ce82330a422ee443249f9853227e464a8c218bfa30624d9c75b0f6a3bf408d8f088f6b044c3da475b82523fe22a7c22304660f740ca83cb033615fc13f80c3040a0c5c6348299052625dc50e80ff01ce0b3c46981b90d061a243428687248245fc4fc875b09a217b421885e10eca150461085fd18463adc7568eb11366153c3b78c5498472ccc2a089c397c6270a610cb3117b315045f18eb08eb71d6c27449f98bfe17ec612475b83c227dc3ad85e10eca27e42fe8c3d188a2eb63bd850f1dc927e66878d191a4e34a428687711dc91d6e2f685e3097e18f43248523192a17f461e8c4517b230ac623877b00be1d6a4fbcb3b0bfa2e8a2bcc579188123161678689011d162e2bf8223000e006414c81d8864b17842184223840a281411192070882147c18b8d1d017a489414d858b01ce0c922c5c9350bfa2412111c31723461a0c061858b044649022bcc5790be217fc2fd8c5a8af315e42fa85f918b115e662b86011a7d088e18b85ed0446481c05083a101fe0f2c1cf831723461a1c0518a05244a34742f6820513ee179c2f288ad07da028c14c865b00ae15e43e5841107fe231465e8c210c023242462c5ed118a41bc0378f9c93ef0f2c14c805719762eb443290d31d6a3ed44fb89f91dc521965af85ef16b9162e18b91a30d0e481c05080a3140a489468e80c3040a0bbc43281e90aca0a6402b8cbb0532162c5d6cb310bde17f46114b31998e2d7c1ab8c7a8b17039c14c85ed233e1e9c33385211d6a162c86c90b71e6e049488e4aa5979a17cc5a24a11970e2e343ba8b9092ff2eb407f456583e61592432c29b00420054432829303f521961f682ef0bda178c330884781ce467a061c317073a030c8a991a28d1b144c2878aaa8acb07e43e540fba0e23b02061c39d154a0c5c15290dd1662467c1ef897f108e36ac1a1868d0d0a1a443788695042236ec07d8015008607e406186610aca19a41198e308e371c6c2c148439ede114c8894565840a15942908523062e0b3c048876d0bda1e8c14c8667046602c42dd83f3042e308c613886516922cf459f8843166921966148c1f1826306c28681890c7e42aa10bcdef198a219410b8bcd177a1a9c18780dd14221b7a432ccb3194244e406e883110c937be29085f7198e37bc5d78bd1177e2dbc421c0dd073249ac4214def996a33246318ca30a1a062431f8f3d1e5937b66f68def0bf217dc64a4def992618046614ded984a308c2fa8c1881f736ec5528317073a0d0c34a8b3107be25fc8ba80fb0d0a0b3c0518485054a1a34108919f21ba07ec6eac2990cd219848fd80b09b7f221c8ce86da9b770c5c1ce8b3105260f7a6dccded1be235fc6ec4d938652364a6d9cdb91afe36fa6c9cd7f1bdd25fe18b839d068645d4342897f059d35fe38d8b6097732ee46bc8d85024e35fa5dccbb91baa048c6dc4bb9824a04bc6d94bb59b76361c0378d929663039c8bd497f92fe10d421d8088964b2c945988bb50a562f0a598c5290a4e2ee2592cb27164a149459842678086099c032517b862e0e7416791538d0a0d0a77ccf4900f23be28a4d1491f73460c03f8fb8a2933d0c87280731f494496021806488ab115422c8f56a23b2d645b0850b16a943fe18b80ec81870e7486e819502ce030c0218023006603b286ec1ab22f53d3e7178d1c8f97028c3e541e983da07a2771c0e71e490cd637b837b0f8e0cd412a90e0845f129411748938ca209d2312c625088920ae2298f4e8f77071481d41e983d2008a380c35301260cca1b0c1a9065a31b41b082830f7620aa25bc7010ec509ee0f5827a88b7013c232914885b701e471240478ac213d425b889308b646ec02382da8f573a2477182011d4103de19680f70352)))) (q (q (ReplayFast.packedGroup 6 0x24d448280f71219160e0288215008e00ec0618205062e160c050867b1fe60414376819502be10d421d85030a0a13441ec8669054a10c430286c11a3a3c0463585b70e9236e21ecc2a51fce01141ec841a8b070c5c0768317059e1b04341920701860a941e5819504220a644bf4215808e00ec0618317054a0a6410a85b90bca160c90382cf17b226ac44286830d820f2c108897e8b0716e4061867b1fe606542c145e5853225aa2dcc29912d6085401d85b90336039c2a2c1b90d1d085614c80470186085430786690dda25ac4bf894b1356039c14c896b01860854023860f0cd21bb44bf894b135625cc3328293040a467c1d185450a42289435e874300d613e42a184d1194217945f18f1d021a3cba4d9c123022e40da4d5c4e3037125fe33d80ff143a481a4b5c23300ae028c903494b8cca252c4b58f991d6925ae706811b1bf5252e7c98f99025e045c72f48e78876146a10ac299008e030c1028317054a086481d92072346138c05186830a42015c62b8214908f039c347c9b30d1e3fe40958df48d1f26cc4a5464b8466456c9034583862e03b40618317054a02848ad8c571772085c92043d98aca0f622a2c4e3008d0b260f191b681ef078c443830f0d4246d2023c0f7062e011c16780a301860a6414991a304660a6c01d827f040a1514347822305921bb433d858285930a6c149829904fe1984333864b0592048c73b468f85360a4c14c86690cca197c376867b0466192c3478331866249a2347c2330c9609fc5588065002644b4347896b05911a3e03e8e7b000239ba325c5b11562192c3478e7b0652384a347c5b11db60ca47b5464b9e66000479445b19bee382c03b8dfc8b0716e416441399df63c7c09c8f408a8b0c5c023886485932d545af86a10cf103de07b8317008e468c119803b0b0616c475940f7862e011c14c8293234608cc14d803b054a02c44bb81ab01ee0f6492086ed079601942f240f78d9e1b4c30d8dd8808f1a0c34d86b70d82011c07b80a30532015c050829b052600ec0618317054a0b2462b92410a8a085e33d8105032a085c0af45458d361adc360804701ee00ec051829905260a6c02b82c901ce0b5a07bc29b05260a6401d80c3040a481c5ec85450466287407f80f7059309fc33c40f7936603dc229894a81ef43e47a5812b2015011e18b864b0d8208141fc86b70d7a1a1c34d829b05260a6401d827f01860b247f9915b1f6a14840cd87a7233e0bbc33c85b90cbe186c34785eb1562011c07b8e051cae042c73540f7866237fc62092231e4e3c5407b8f588cf32d7c5a5867916651a3e4b58eac8c9706e40cd80ec8bcb3ab49368e048b7316e49318f1e8b7316e482c8123208116e608b810b2119153e83290fb022e3d6a245c48b13be3ad2245c7190e2e4452242c44507e2270a21cd04120fa48a48464139865a04e458f43cda1f642745a7403b8bda00ec111c7a302a5085e21a888882bf0e8462c403b8536088c0618205062e275c14982990a9e1b0416782330872121401d86ed0cf6057c2f283cd0c66196c073919f05ae0e8c10b84d10b720f7210bc67b05ae3adc2688541164a085c2298f76879b08142a786c10872121401d85e513ae057c376822304660c5c16780c305320a6c1e687b509151796290891509f2146a245c67b0e96122c75b80e709a20b5c2a08b25224e35fc894448b8cf6122c2dcc67b01ce134416b8541164a308c50885f71e0e2ef40be8b2a8917039c26882d707bb15045928eb0879b0bbc423415f8d820c5c16785ed01ce15dc8cf82ef0bca179c32d815e80771214111854f03861b0414d85ed062e199c01d85771baa057e21485ba8077088c2a786c1090a10e43ce87930cce19841ee83cd0eda0c5c14c829313ae0a6c2f680c3054a00ec2dd84310d1e35b48bf92408077134418b86c1059e0814290823301420a942148fb3007626ac5dc8daf020900ee36082cf012208cc1f9864b07d61484152821702be0144082897f1e9e00ec6d7415f87d61b0416782a502be058c027848b1e9e16e401dc0431b66364c6f9803b1bd1085e29080910cf6308c59285f7042e331437a8b8a8c971484378869522fe010c4bf82d702be2c9410b8c22890b0a6414d84851bd918b631685f50c022d0a242c439062e153c36082cf0446074c0e185ed040a15dc5d0848505de17942f38b310cb6192c4738416890b088c10285ed0872153c36983170d820b3c05081d303860a6c920857701ce13a48cf8dd50cce1214473c8e70b752e860fc85e7082613a2316cb3b0bee2e8221cc2230a9e1b0418b82cf0142074c061829313ae0a6c2f68205054a066c3d3919f0dda0bcc17783a30872138c26683fb0c5a15dc2d28be70cd61174232804a8c5b16ec31686330cb617944e1843517cf01ac20a804a938711e4385869888731e9c0cd919f07460bbc17983170d820b3c050822303a617b406182a509c6133421c924f1c5e10ec21e87b30e1622461f5875b8c6616ea21cc5ed0872224420b8a5c8b7f10e422186548a9f030c11182930532275c14d854f040a0a944bb875b0146076411981ab0f6a33044e184e30bda15e462f85bf08ba133420b49c3853232c463c87750bda1bdc4e18b4116da2eac18785f70d421b7c5e288990b7e1f1c31e90e093870a644e186ed00ca19ec6308be701e2017c7c749c387ba) (ReplayFast.packedGroup 6 0x160c1d087b50186081409e80dd14222c7459783d9177d037610286310422037409ec69f0d562eba06ec205018600ec3da8583070e0e84318894b13ee0cd425c85b9062e3c044eb82110c162d641f280dd038a087c331824e81bb081406e813d067205045964339840a1c745c2833917611c760a08b8d179e05fc28588c310ce05f42ad41418db61e9444c8b8f0f8e48ca09ecbd117662e445e986db0a161bd444d886d0e3a18a412540dd840a14845958b2509a22d8c0f180dd0a522f445d98b910d8e1b6c187850b054622642e2813d028240f206ec20516462cb4590850b0db60fd4450889b10de280406e847f012219fc90381b10b312d8e5a4852916312d6610280c300761ed42c18387074218c44a58335097216e418b8f0113ae0844305815f079e039c7539207059e073c0e081c50d122d945ac8b6296cb0a0c59b4b59964a2d6426882830c360fec59d8d6f16792d8e1418b490f4a2d125acc523164a12fc14183ed08262414011460b862e2ea45df8bc117861aac36d889911421f1c8a690790c7e2ef43058b3f061e419a305c1c50c16087a19ccbaf06722cf258ecbd316562f043d28bce842312e418b86310b060e843da803b0d6e0b3c1088bb893af2d9c58e8b6516e62dc45b68b6b0d5614a43b892330f4a22fc5b7885105a2134c5b444b98076243219cc6f505461b1c0f1830f019622641bd87c70b8a48cc83c813d028240cc12a8338866b252c31885b90f6a00ec0618335097224341028b550a422d645b0850b209a2d3c19690cc8f4b1dd44eb44b98f4a0814318803b0f6a16e45aa86ab0b060e841c38b1b176e2d7c25c890d16b112e65b08b630ede14a425c4335840a3a645e68b6116aa2d8c5a78b4b16be1bd43b78eb7066a22ac89e8ba2979b0c5c35b82cf0f462ee607383e4976f0c5c5a582831666185c11247a58c620c5c5ad86c1059e039c318858307421ed401d83e5176e1e94108c6eb09a615041084bb780760f94102863116aa160c1d083870f6a2e843b684b916362d8c2948ba38f4e2d625d0c6a10d4e2f3a25ccb6116c62d7c91984b90db52e7e8ce8b8b861e078c10549f7a2b627da598c30f1f9d2cbe3bd877117a12cae5e08b2f0a522f4a56ac9f9135518b63168ba2943b2cb402f8b6e93f327e42ff8ad493f32f1c3008b4093ef424490349db93b627dc03a8079214527de7e380811f3524ce7568e99010224ca4edd0851f5601dc87949d78db612e453849ab93ee2e7a4bfcbbf177617f459f494b8186160c1d080ff0b72040c21a801100da002401d8055219d18c601d8631121b066c8eb46318b060e8401d80c3040a18c41f2890d0cf6252c16b879d0a4125ae4b5850d0a1e34ca4b5cd2d0a2634ea4a5d15b121924ce74c8ead00f23e42486c63121fd221644285019df23d920dcc1b9240e14040af868f00ae070401184330876150a318c583074216e401d80c301ce481c8488630905720ac462893313b6243403c901e92673ec403c8eac921b276c089807920d1231674c900902264132415c82b118a01e474c812d02363f52462c9db1f0204547c4482b9d5a04b408d8fdc8c6306e42a280ff0206004421a86311055221644280711d3204a480448859f0a04a47d8482b90563a8470680711c5920ae415812f0256390a415cdf9025a3812325ce99201204a47a446059c5a01e476a45e59cba01e470d42db9d320b6c7564583862e00ec2c145b980760c5c1cf858387be27e492043cd84e6370413a4215832a0e840b14211964a3b9a0afc3170142231209cc689059d011e0ca815e8077011c27185e505260a6418b81390422081468e8605140a4894050864b0b060854023803b0186134407385b90f2610c4558815f164a15041e684531ee5179614c8139140a48941088215008e081433484e30b73148437684d101ce467c1d18b5516c22d642a08b2516be142c5e6458b8eea2f4a21ccbbf17820f663b78bc28433012422e91ca827306c410a8047007609fc102858b02720fb41f585e5043210c209cc1390dda084407383a10b06058c06180a102be118c023804f10561344102831707b23d3c3028669086104e6415821101ce162c36b81b10c96160c10a803b04fe030c10281390bca0a4c2dc87cb0382221209cc28f052a073410c80650c0a10e409c83cc90570a6c48641399056114c09c490d921a0a644bb490d85262432490d235164a35aa486c20504fe00ec10a81b10b160c5c78088848bcb241c49185e50d4227cc8db81e5126522165998b5501ee2d2a2f2c90f120e03dc491458b8422160c10a80470186081427184d101ce139c5d785e50f6a22143538bcf0b161e748cf458b977e2edc5e88525171a0e8459683dd0a82162a442c215008e139c2718bbf09a22edc2f287b517a214940618b8d040a2ebc07380910b0622141d08b2d07ba150405c82d11e0e36b442a8557118629c2442c2150186011c2738b8d0bca1ed45e884e3177e13445db8525040a2ebc0738091233e1db453888bd140246bc285879d179d179610a80c3008e139c5c68937126a08145d784d1176e138c5df80e70142024417781ab233e1f2c3b6804302be2cb405c82d10a4e21544618a7117a21e245e786a70a1636b2108c215007609fc18b82a5240e0b3c0d886830d361adc07683cb1fae08440f0829916be46dc59945b99242)) (q (ReplayFast.packedGroup 6 0x11c021813880cb10dc03241f5a3aa10dc076819500cb019486741f19e12407c03f900883db07b408c81151e1d07b67b88111205d07a6221863a82730bbc17b8138837310f431d4139809e24448aa40658086019a01fc4371c6e150a01cc03b0536019405181cb139e08848ea803f0071019601d837300ae0192061c19b0f4e0f9a032c03b06e607ac0f68375086e455414d90ce80770c5c01d806505de0f7c0ca80c303d644940739207038a072c07fc057219d032e221843d03d1030e18b803b00ca0bbc1ef83d9062e00ec03282ef07be0e1c18b803b00ca0bbc1ef819b040a148409c83e10eda06540b580c3019603fc0dc8d011a0a2ff461a850d16622264451918f10ce0b442ad855f0a520cda0dcc139062e00ec03282ef07c21db41ef8195033605ac0618513037233fc5fd879303e2341a0dcc1390a260c5c01d806505de0f843b683df032a066c0b580c3037230cc5eb81f10f2630da0f8c6f30a520e6c92341b98a260c5c01d806505de0f843b683df032a066c0b581e101860cd42068a4d149609a41418c77199a3c043c989f303ea07c467d8d0319fa1f2c2fe818b0736481c1678899039e1a2490087c70372173c91984030a5612fc67b440d818600ec18b806505de0f841ef816b0336065428983350eda2cc444c88a3231e219c168855f0ab614a4206426984d203bc07388c4881b0c5c01d806505de0f84061833788ce1e4c67484d119f10cd63b68bf91662228c433855f0ab6119c5f9879317fe14942688bf681ff032c18b803b00ca0bbc1ef819b040a148409c80ff0a260d5c757410387260cda07fc3170076019417783e10eda0f7c0cd81e101fe34f462980e7061e0c5c90382cf03621b0469d85fd225e062a07fc1390196143418b803b00ca0bbc1f0876d07be06540b580ff17da303c5ee8f010d422cc460688a30bfa219c206855f08ce30043c98c110a4a134460540ff8272032c078803b062e019417783df01ce030c01d831700ca0bbc1ef819503360814290850d240e03fc2a28a1922c6424c83040ff8a1a03fc0818009002210d40338055110909a6826867b01fe44cc32540cb862e00ec03282ef07c21db41ef81950336030c10280cb1a6234d46798c09189632947808d33031622643e3817f0f2634da065c3170076019417783df03360814290813907c21db40ca80c3019631246978c0519d61a741c980f106ae1bd440f8823104e483c45b8c9d03160f74780896a819704e418b803b00ca0bbc1f0876d07be065406182050a1e032c6038cf1072603c41ab86f5103e4154413867b116e0b3c34d83dc819704e428783170076019417783e10eda0f7c0ca80c3040a1a7419a830f019617f42fb840f07ba09a4458440f840a0c5c5238a4519da33bc3608565059d032e34e850f0eda0654065889911361f1c43683dd17ea1e4c67a840b8a520e6c91943dd86ae0ef219acbdb18620e4c07883570dea42a41de4139862e00ec03282ef07c21db41ef81950336030c102833507ba102c09c8b8516462ea45d78b3d0d3a032c44c87c702fe1e4c5d94139862e00ec03282ef07be066c20583dd066a0f840ca80c30f2604e2206c6db028325a42ad41398e1a2e843b68139163e2e445c38b8d0736050209cc70d174205ac37a840d164e2efc5e18b3f07260c3c065889911421f1c8a6875920f218f409c88a704ee419c5b54139964a148c18b84bf01ce04e2206c50b081a2cb45e8852910c605fa206c50b0e1a2e8436d88a310ce156c2af8b2508ce10342688ba6881b2c9429484d11641102e1ee8335062e00ec03282ef07be06540cd83e1018608143ce8b8f17622e843c98b1c87bb0c5c01d806505de0e1c1ef4335862e00ec03282ef07be0cd41c3c6b710c90cd619a83170076019417783df032a066c1f08205067227cc892838707b3039c469438793f226ac4bf852107b20e1c59a8b4716322cf4285805f0f2613445b185411f910cd618b803b00ca0bbc1ef86c110c903764b4855c80cb03742f6822300c9057e03590ce80cb037401d833500c902f649780bd004504f648e891f0045019609e80dd0bda18c42c183a105e616e401d8205054a2434290815f13f225fc4d583390bd201941ec8387166a2d1c58c8b3d0ef6142c02f817d1f9624647cb43878bfa2f245b68b291756142c02f838687b32ebc5e78b6f143a2d14285838785063ea219cc339154a2f1a19cc339168217bc5a143398bee17f45e2415f929627dc09e82050076243429080dd0bda057c318858307420bcc2dc87b501860c5c68e8f0106720e1c1ec840d0972102c035804b081e0f745af8c230bee2d72205c40b086216a433744b9862e1b0468e81d3040a0a947a7924f087610f426889c2881b24d4498890487b30c5c68e894b02be160c1d082f30b721ed410283d9081a10442df8e2e882310cc905440d915e012a1ecc6c1054a0fb422e8655088610fc4ad8e2f081e11e21c3c6c1054a29742bb8a9d07da104420686471e9e11044e14339807603742f689f70c62160c1d085b90c5a297445690ce866b17b48b3413d8076234c3ce8bb881bb03743ce813c842337f47e185db210504f601d80dd1772234a06ec6310b060e843da80c3040a0c5c19a8f010972084406e813c828314a40a0413d97122ca45e58bab178e2eec2948ba10f49037610884b90c62) (q (ReplayFast.packedGroup 6 0xd2c5f783a107ce0a4c6338391103e03bc10a80ed0ac2097c77542238dea1dbc08ac3d920fd043e3d3819b09b204e401d837306ce0dd41a583171836328c63a830f0dea1034653876f07fe088c0818a5317c2043c08c811507423cd47fa825f07cd088e1118822881b136401d836706e631d4151813919461b1c3d3834b062e1ed4266839b03c2326c5f08393020602e484743ff89b200ec1b3837318ea04e4651869d06ea0f741ecc8b10447483c1114269982e09a45ea439b8746066c29b8767042a14bc0764223861e138c36f86e30d421a743008d10840b294c53880ef0a4608520fad09f0aa23d820f7c3a30ecd07a619885b080df0e8c3c783e6805b01bc793802d1e09019644a80651e363c240848f2c827300e43608b1080a73c547ab81151e0900e602980a500760c5c1cd8053139e029401c803b06e60c5c07684d9098e06541e383d520ba081417b90cf246219c208ec0b90a4e0472095c52701e20e4c05c811d828e1f843ef8851104212b433e810281f707a46d8807f1b6d016607d907122a1014e02c811d014600ec1b9805703ea0ffc0298039042e424c7a180811ea9016602c811d014600ec1b9805700a637f208ec31700b203b2032c06520f63bfa032c121021e3bf202cc03b06e60dd40cd825b0076014c032837300b101be0379017023a425a037c12502563fa2029c1ef03360c5c076805303de07d405183ff03360cdc09c822300de114c713422388a639b209cc03b078a0b0c050803906e60d9c18b82a5008e49046a781251aa2356c6b8859116b5014e0f7819b00ca00ec1b38317054a088c05081391ad2014c1e280472481014e029832f865e3a82111c1ef033643fa0f7c03b06e60dd412d822303ea0d9c0f78c91197e327c63c8cbd19622d6c3bd86a70312119c1ee855f10ce22d20f7c03b06e60dd412d822303ea0d9c1a58317054a07bc6478b5318e6322c64b8c950dea1aac3bd8721116222ac907837b0db62cc408185ef18322f7c64983a1226d07be01d837306ea096c111836703de10341fa806507b23af2207d11b12d2157a206c25b193a329463a8ca30ef61a9488d920f16aa22c41ee43d983ea0fe21e4d0cf032a019a0f7c5ed0be217ec2ff8cc3184a07bc14d916687370f4c07643879142226c4378a010b3219fc23f42698dea040c8a383dc844709a411143378bb63f0c74f426989a61394367805300ca00ec1b983750dd609a4073833707420e8c1e2854104b62f8c19790f4866f028401d8367062e0a941f39241008e0cc2134c03b06e613940328375062e03b41e9826784b60e1c750421780760f4c18b80ed01420f141b382a50b62011c6a2924083eb00ec1ba84e303ea0dcc12d404785ee085c023826683eb00ec13483d303ea00ec1b98057078a0f4c0328367062e0a9407680a11ad2490410b804704ce383409cce7300de38b2023c04702c6118c09c426984d2019401d837306ea0cdc1c3805980b238321c3c07f1da90cde271825a866b377403f8d80865f39cc03d8e0c84d3138c0328ea100760dcc1ba825a83eb0c5c0fa425ba23a09a412d8cb684d3144c2878c9c84b7143465241e980f601f46e641cb888648120dfc4410876008a065d09b023a4062032c03b06ea032c0cd84d924e600e41b38317054a03b427180a105860b1c27284cd0ad206fc03283e705e60e8c0e586750c36174c33841cb941a270a032c2a5062e00ec065819b06ea136427180ed01420b0c4b984e5099a15a446d856106ce06fc163927300720f14032861b20b6348c92085650bae10ec4e1406580760dd41b980cb03361364197831709c603b41b38ff314fa13942b08215054a028416184cd0ad2236c0df83c5058e49cc03282f704ce38c42bc85651a4610ec2424065a4821b4c2bc8064837f0a6c12d40cb80760dcc1b38375062e0a9429089cf014a03b424384c7032a0f1c845808f03d206fc0e59137019608163da924102bf15040af40cb85ee032c2be901283d30dcc4bb83d306ea147411e843500ce433a025c0c5011e11c4274403f9af235f40408d82807300e43da803b06ea0dcc025819b032a0f1c01f92410daa057e5f18d6a8097012c009803b06ea0dcc18b80ed0586430401c843724ce49041e28949219d012e18b80ed00760dd41b990c1086e0814025866307ce0e841cf815e809709a401c803b062e03b4102837506e607a40dc87cb06ce38dc05282c701421ed421b82a5009600ec18b80ed218249046e78fc31b1109a601c803b062e03b41618205043a0dd41b981e903721f2c1b38e371c7e029493782c7218202843da82a50bda088c19a924104d21b4c42c8d791b0a043c19c43358bda38dc21b804b85e60e841e4839f0ce622bc30e804b0caa1c2c20985dd1cc109a601d837506e617b41118039062e03b4161821d014a0d9c71b8e3f24de4904369895f0671081618b80ed014a028c200803b06e6430401c87b506ea38dc21b83c50cca0a6c92082230daa1b4c032857909c610c44928fe702ce2f8c5da40659b7a362201cc03b062e01941e98039058603b201cc317007601941e9803903eb028c076403980760dcc4e782a5062e0dd421b806502724754332822307a600e40f481b9080203b42b28e310af210c42688049083504e617b888880cb00ec1ba8373037210dc1b3831723aa07d405180a100ca) (ReplayFast.packedGroup 6 0x16642288594841707942fc820a826748e409987db10491c862028eca8e3b1b34170885522b91b7e7ef85e11e3504d609985e10269051e07881468083010403646db86064922349c099012a235a33cc9b70bc219e4793467f8d5a19f60d98b008cf3042478a464b8d96192a0a0c1410dbd192e0f380428c8f45942e646318d462022220c77b0a1e1102316c0b523cd182e52a917701ad1676189837307c1037e06f803a824304840938f0289e7317c2f383f1004513ae27984eb0dce47422cbc5970cee167212cc25304b2436a2dfc355169916e62df85b889e313ac42084f087bb07ac1ee45e9892249122f0c1110bbb113472e45db8ed61ea22ecd0130e7a121c39645a1891a28342ec44158daa1b4c20a40f581ea38da21fc4f709f216841fc849d086a10fc50685d50afa004c20c45d7941a12344ad8ad082cf0ba417281668ba7026414f45bf8b7e321c3b78c848b7f1ddc3b98cc68b73332c644877d1991123e9268a0d091e2ae428f452d9efe14b22d8c3130636076a2c1c551048606e22b9c00d00ad15962a8823f0371157e18289a68abb1fcc105455b887a10ec3858a830f661dbc35b8a7a825709049128dab025629ea2a8c72b0e761eca2a2c6bd059d14ee17782e5044914a60f3863f1119145634f91a6828f0e4c40f81470fc62092268c28d22a912e637a8102895b0c6c0f5821c890b0cdc701447f9292058a024c0490bc21062238c5cb045709541154443893a1452220c3110d3a48ba209c31f0ddd10361d189ba87ff0b0c019917887e71a84235887e87bb0eac84443c58d520d6c15a40b186321adc058922487372a048ff8c4280df00ec18e80e300dd0cbe35b922685131adc18c91a084cf1a7c3704179816a05e462140d9816e036212dc6ad036646b410541ed8d4e0a7c40782b7109222dc240867d0e4106fe2e5822a82bf066403341398be62362095c76f1505043e31b876f14fd03ee3fa828881bb143c39040a38bea2bca050c82d1ac5012e6a98d6300fe350a023c53b075e03243b38693097d010e1cb80b50b8900ee01d837506e6043c18b803901da012c1e280a300ae0284052804306ce0a940f480472482096c6b4404b80760dcc18b803901da028c02b80a50086043c1ba825b065d00e601c803b06e60c5c025823d00ae028c8e3404b8076010c087837306ea012c26380dd00760f4c021810f01f5047642686e08097012c01d8043021e0dcc1ba80dd07a603ee1b9837504cd037612d8e0c809700e4073922b00760f541e3819507a605ac021810f02720dcc1b383750696137402580dd01f6307c60e812b17a903ee07d811d061e06fc30081ed17da03c40af41ed8dea1dec34e8be50dc2213408141bf97be323c0958c8c823b32d4655812b17d503ee0f6815f01f632d4655811d17d503ee18780fa82bf32dc656811d17d903ee37a869d0dbe226444d837b10da040c1ee850f17c9037663e8c7b175a31da025cb1b169e0a8c5a9839316c22d7c06e804b16ad037631683f313e61dec1cd8ea6809702e434e804b167e119c3bd852701ba1b6a025c6c7061e1b8444c85c503c21ed449092408087043c09c803900760dcc1b38375062e14844e780a50386074c11e80ed09ba131c1e98195078e422c0258043037e1472021c0fb008504761c9811c81f71b440af4043a482010c867403f81f600fa1f9cbbf167e18045ce439b96660a0c5a5426987de0fac28e84a28397074c0e186c1054a38bc0e581bf04471c2c3d9410f862e00e40cd87a7021e073410bc29b0c220f9c177821e842b195433941159522170a087c03b06e6043c599819b09b22d5409c87a7062e08145a58283022a138c5a9411596be1a8408a8b32840b0e7c14983e6822b180433c410f8f4e066c26c813900760dcc1ba8317021e309c6638ca50d4204541d084e307ce325c13f82930c0229640f18c64822b00ec1ba83730272331c26c8ca506ce31f415186a10d8e0c3c5f6839309c6133464b8cad0c020f6405c889911aa171429581e10f6a332a087c13900760dcc0878115184a08142668caa840b04e401d8373062e1e9c1b38c7b0dea081466486c90546144c0cd80390696088c1d083e704fe0a4c63181e304d2294c077821501da158412f895f042d09a623586a70d82208c41387ed1062206445b91af08fe15cc391809107e618a48e385bb036217b41044223894a33241ca8ca917d603c408180b9104a1f8c0b78146840b066c1a584cd073620e46558beb052602e4078839302060ffc6314115821e1a9c0cd803b06e60d9c18b8205182e045463f87b51072078413f90fd09c631ca08ac03b09b20dd41a5876f0de60452102c10f0d4e144c3d3803b06e60d9c1a583170dea088c2068c290ede09a483f88ab06f61f1c102440d83360d2c266839b107230745ea8293017203c41c9810318260ffe412816f00be1f8c0a242238dea0a8c36386a70a2600ec1b9834b061e088c1c981031046209c90788b707ba1dbc1ec83ff0f6a13340f088150172138c64643ff80760dcc2718c9887b30c3c30086e084471bd435385130f4e136401d837306ea0d2c18b83ff081a104c11183d88827066c1d083e7061e208c41387ed116e0f743b7829318ce138c64c860120cd10361118bee87ff1e9c0cd803b06e60c5c1d187b507360f9c0f0827f21fa138c5ef43d98336)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22b648e88ad059a18cc31a888307d600542199163124219444ec85ed0fea0fac1f685f5126310c4488491d910622b416686330c6a171c3fa843d0866247449886551aea16e2498c3eb001a0054219865100ae248248ec5ed07d60fc42e086c1115a18cc31a85c7123a194444183eb001a005421988f5124345548a4491d8bda10f421986551ac20c6c1c2491195362a7c3b78aa2915b17b4441867285bb0b744f648838cca22b43198883115a18d4332865b1186244244ac8951351244631a83ed07e2178c0068f2b115e22161f58884920b2bfc30088da91870fc41f58021001a44b435985c0915b0fb433283f10cb6178c3fa88c3115a2bbc4828299052e18dc53b89a111122c0c2ff877f152e138456f49058cca0fb41f8865b0bc6230c45689d491b710c454b48c387d6003479588859eb60fac88783ed110a134445bc43100b22702442c3eb110922b632d8665087a230c45b863b052e134446d88ad0bf2267245bc6650c6e22da46dc3eb07da17c42f988d988622632462c5ef1535230e0068f2a916f27441f583ed0be217bc2f98431153612c44c648b5804200340a982cd03a91a2e171868b0ddd22b61f583ed115a22d42e5910300e63eda45ac3eb222201cc7e0488991122c0a456c3eb07da3d4c79f8f5d115a3bd2457c9d913aa17dc4bc48ad9aca09842e58a6891570fac1f68058912b26243be89a491132bfc3be8a76910b01cc7de48838fea0fac1f682cd053610c402c886794c62a6c3be8a9e90cb0fac703486387d63a0a42cc43d08760c7c44183e2909b289c3bc8a3a908b0fb41f5843090830fc41f7872d12591e5621d879489a3005421984d090631b0c1694827937a0d444ee4819937a0d344da41b58da60bcc17b86d104e61952001c00303692026468890b012626d23fac3eb1d8e0d842298e168fcb1fd470b4361801a0152116c32d03520d841438285036a08b43f247f580fe3b7a312c6b90b75118e48d8a3f06ae29fa0e7c463009e13fc31241c18382073c011476185d21d823f6c465149e01a40358d91029626ec34b87d88b5f16bc1a6835b171d1f86248842907f11f7e02884fb16191e5600f81008db316b4708454d859a44b2247c0e7092a123a1ffd0270a9a4082093c7950db2405a090c3ff0242048c093811f1e1111e60028009096a11e421a84168f331e64209478f89fa47b23c1d0eb0e0309647e044e98d9e13a2296c52d07f91bb62e082350b750f7619083dc8dcb1be435887830e85037634e86f301b9184e04b86da8a830c6c14d88388a4f174c0b889e289070dd43ce83130526476a1ffcf5102423bfc0968f2c85bb282c3be8a0684b71e14191412184b62af40908f4c84b73d4479240d386061ab40d985ff0572096c40782dd2356034a168c2831cd10a3e1d0839f00d5097635086e082e702d41c685c481ab11ac06c8845090500e618f80d50f46326401c8cd1073e0a2c1f34039993205e43d1841301aa00e458b831f0dca311c1868b110c0e0a646908d2507ca0f9c1b4837307422e9c6748ce318060a8c380864b100d03b61cf828f07cd038e18180930d520d7c30940d582d600e458b81790f46104c2f688130c0e2c446238d251a420c340f280ed01aa096c3e48ce3229a44c40d880e3244903b601c8b1702f202445d3809319c646a4071c3731931038642587cd01a9030606a91cd23d100e6060819518062e9c2728d1b09a6137c0718d151a2600e41688ce3109e280412e40c189ca346c0768ce300762e9c05f80c11806150468a852702e6137c0708d1311a6143429090a681db1e8c37686e5188e0c0407684e51a360c7c26f83e309a6344c1a58d150d5e0ffc14f46ed8dca311c18084e51a360e7c1d0839d19a2300c67481e309be134c3ef8d131a2a0b4436691c281db137c0768301188e1b960bc85118f46204a076c17901da2c44690417d82fa017c7ca40ed9a2605e407687a3082503b60768617188d03b604881b30d5e0c7c26980ed09ca1bac68a80bf1a3626fc601834b05a20ad415b885683db02dc62141798d6e338c35a8d130d6234ac37286ed03da342c0bc835f174d07b635b8ce30dda2c5c18186b51a26025c3588d2b06b641ac40788490a22132c68d850b0efe07b2376c6b51a261adc67186ed18061ac469584e51a36142c2698d150d361f7c8c28099174d1bb637286e90d6e338c35a8d130d361f843fa8d0b0742065437683e706961fb4180878e8feb1ad468987e10d6234ac35b8ce30d360bfc1ad87ed8ba62e9a3f0c4d31a2a139468d86b719c60ffe407884904ba2e9a0bcc6e707fe334435b8ce31a561a9c23d831f162e025c181829f100e203c8d5884902f2300c1d085110996346c2858c9905320f9c92280ab1c9514463538d150a2246ba0bcd18f0d6e338c18186e705421a1c32581791a4a346c2658d150d9a12bc021840303c2179a3efc0b501722c5c2698d1487ff054c67186cf073e0c7c20982270d161a1c35a86b31a260ffc623828f03d60f9c17d821f1fae05ac05981b107362c5a1ffcd211a2634ac1cf8ce303fa06cc3ef8e8b00160a2c8ed83e707fe49145d38513013240aa3efc5f3221634923e5c0b70c611eee05b839a8f6b1ab415a47a986f21eea3d2c28507160f0a14ac31b052a0f7a3c7c29b188d1dae3598b108e7b0c1c2ccc57503661ab415a880d10de) (ReplayFast.packedGroup 6 0x5421986570c2e096403687830f722c2c3c0877715ce3e8458947b98fea269c3be87731f422c3a3c1c7f514fe29ec3b7877b15063e84537417980c224c444187f507d605e432b861705ba216c12cc7830f72096413090ca8f733e8c12a8fa48b3f439c86a82531f7505e60bc87f5110624c4030859f001a18dc02b459f87d6005421982450c2e06e44de89d920761e043bb89cd13c236ac3c389b900da20645044179910600340bc824100ad12b625690df0772421a256c3b5076e42020bcc85b219d03ee8aa90ce80c324c4441843d08760fbc0bc831b130a01841f091db05e60bb41d1839d10b61c2c2cf87b90f1a433a030c93102f226140dc83eb047e090c0308f39089a42e2030c01f126205e44c281b906d210ec082823f11060fac1f680fb21c6432c82481a9095a195c875806110b63e92030c03d04c201844f480f1121d03ee4988179130a06e4121823f11060fac07d8f3f095a0fac42d80711f4503ee4988179130a06e4121831b0762220c1f580150866270c1f380ed074201b432b80fa9387195c1e381b904860ec41f58c2d10b603ee07d8f5d00e23f0207dc1b704aa03ea0dcc611037126160bc831b11060fac006898507c223d40508551066b0cd46e5498591060054219839f074201b431b80ff801a03fa0bcc179116718dc4bc41799262035444187f507e20fb44d4865702f226943b7877b135a26641d187650ed23e8437887050a4614cc4a18985132a0a8c05c88b305ce0bf418e83130bd623344c089a114aa2264325827512f922ce1d1883907c205ac1a58147120d05e649888830cae26a406a8629087a0fac303860d063e268431d899d0aea1a942c9886f1166270c1f091db10e605e44be89ad0c7e43aa4e1c34b06d2241c4c286f50e46143c289899909ae26424d5c77b14dd269e3be877f15c525a647b877d11b924c606a892f87d63b0242dc01510b51c0602c8a8e8907016453143258e1647b42b242b9875a30b20bcc9a107d60054219839f07460e844be89ad082201b431f870081ab03540bc863713b205e431b82b90bda220c1f883ed064a17f424189d5124319242f144838c6618dc05087f5120a1ddc2c189211342120c208867289070c6c010800d090607746b0492187e20fb436985e70aa22476173915e920b0fc41f68b0713de26b22c1c3f107da29dc4f78988864b18cc05087f507e20fb457786d30bc6179c324855105ce0bbc57d83e10eee29ca0bcc0d5057217b43fa83f107d60fb40bc83250bc619242c189310bfe1804579458381aa18d44ec83ed0bda0fc415c80d502f20c942f186490fea0fac3008930864b17b41f583ed120905e606a82b90bda220c3fa83eb002a10cc0bc8aff11122c0c4d0876f0ef60c6c5838adf107204fc0cc91d500ce45220bcc3f107da05e42f142df87e20fb457789ef133905e61f883ed13de19244d289a90ede26b206ac0a10bda220c3fa843d08760fc41f58021001a007c1f686cf02a603542f189ef0bce3db432482df03b60b9c17782270dde18ec35a8179123a0f9c1f092450b060da408280af125e0c944c089911242241a192c3ed0bda0fac2ff8325129710c454f492f801a007c05783eb155e28ac4978921824e026478243258bda0fc41f685e70bc60fac2ff832507d6286c543891f0366144c85d491d94fe26245398a830bfe1dc453184e114dd05e62f68153001a00840ed87f507d623cc0bc8af714160a0485881b3146d05e63fa877f0ee62bac57d84e10bfe05e2479c9a90ee626b206ac2b901aa18dc4ea40d58bda054c15c8a2f0fea2c0c354891d160e1dc456f84e509ae132c4798ab301aa2b2a48ec2b916061b3c05085ed11060fac00a8433123a29dc439876b0826160c3428caf124124760a98a2f0d521fd41f5800d003e0bfc3bf835b15be139426b88f3015a2acc2138097101e40148d583b903da132c56548ad8da21be43d942b9915a24742f682b90372264c42280a28b3729ec2f78a72857325a448e88ad0b8e17b444187f50c6e08fc15c85ef15ee1df433989b714e50ae648e8969038a08fc120863711060fac4d582b9161628cc1ad8e991d5a01fc7a542b9935624744b481c5047e18dc45687f507d60fb415c8af714561dfc1ad8adb21ee3ab4270842315250ae62f6891d0f621a6c4d588830ce625a40e282410c6e06c4456862907d6005421985f10aea166c43882b712960ae21e2ca1b05fe0f1215cc5ed0f621ad434d87f50572269c3b98aa285731fd427084e7109a0bfc1e282b91576025c47d49ab8b8e24744b4823f0bda220c33989b7038a06c44568a7b14e617c42ba89aa936f35d409f84109357220c314843d08661ec434d86b50b3621c415b89ab10e635d432a49ab942e298c5338a8109ce23724d3caf70be22a7a4bfc9d90bde27424b5c43d086623162a0831b040a1952051c8c501462a4a462c5f1118925a644185ed0442247206ac30301a9247645685ed07d60fb448e863712d217cc2fcc5f908622a4a4b4c5ed133a17c42f7898d134a136c0a98981132226a421d83eb001a007c27084e70a32266405488cd0a16025c80b491d915a27442f98978915b17b444187f507d6003400a84330c6a18cc45688c300ae24744d489a50ede26b4339894ba29224d63289154923b17b41f583ed0862247206ac09701a924762fb85f91535)) (q (ReplayFast.packedGroup 6 0xda4082837706e60f1c14c80a107d6003400a85930a3a032c368865106c2014c12480a70426039203dc061024a01ec1e98674819724ec49b877b125501ee0308127024a0d8403d82990536035406589d912f217f44e8407b8a9e23cc1f5807b1cd9153e1b088648197032c485452f8a6e23a2065c3eb01963d6a250c3eb04861026029856b0cf1090e006801f014e13640574127863e089c092812707d6104c35a843b0a3e0d8400f8369020a00340a980af00a624ec03087f51d861c5475e412782a6104c3598021001a07744e8806107d641da092c0610fea0fac010800d1d860494093829912f2090c0a9831f0ed6089c89690c313ba1c5c85a424387d6049c006829900ae0a4c00a843322aa01843d6812513b222bc12189e1058b0fc41f689208487018409281270532003402b83eb12f21fd421d83f1003e1dbc4ee8fff1216153c2fe862513a1049e1f58ec100c2049c8ed831f06c204941f883ed123a179c12588ae824f0054219915507d601c60068e9b1c4e01c402a8e06824b0fc41f689ef136e0a6c336410f93522a7c57b91f9146d03561f883eb004200341f485bb058a0752029c12700a5032e1f5909b1bbe3784065810b024a4194889852f108212843d9406181aa0fac7608061130a0d84204406180c2090c32b810f1106156c42d839f229608122adc7f50ab6057c2c9c5930b2e2bac3b78ae68b2f1dd43bd8b128b272c2c587877115c5057e00a843302bd156e00a8fd1145110261f58fb8841f01fc75d40618cae0284087898500c207f444187f508760fac00d84330c6e18cc1078a052186370c85c90bf0aa218bc1f2891d217615541f58015215a09544e689b1033209661cf83cc8487195c050810f11060fac367831f048618dc2a891db10b609644d842438d9e028412186e70f65090e087876b087a18ec18f8657130a220c21d83eb002a10241b482430e1620e45148fd11f71102618f843d087621cc42e83e082f302d4071412b8d76128a087c06102f204ac53d830f0d8e1fd42cb810f1262035444186290c6e18d432b8a7f14e61e0c3bd869d12aa29bc2ad821b1b4a48dc53b87050a6607942ba8a3f14d6164c15184088ab70fac00a8433103227b2095c9310256165c1a5817900c2035431487f507da1b3c05086370c6a18543038a7f14e6298c53b81e50aea19f43528593142e21ac1b6855b24020dec51f891b14da12e42028955008e29aa33ec3010d5219f22cbc179137904ae0bc812b1379083e010800d11bd04ae441812b041e0912204c39310de02e440b420f82f22614030820f050627b2107c0d5036218a40bc820f03a229cc2cb886b24020184441821b14ee225c31e867302f2083c0e88a7300c203540d886290b2e21ac9008a7714da217c44d88710fe618dc53f86a5081229ec18786e0881318545318405226229ac186921484370fc41f6864d0435083e03081fd00420034877812b11060912095c24102f201843fa843b07d6007c31b8a7f132a285c912812b041e29ec0878a3f0ef629bc2048e3f020e0b4c1d785371cc51026756840920bd265631a8a730c6e29fc12083eb036642d41af891a841f05e431b8a7f0c6a29cc352824100c2035444187f507d60fb4912812b14f6043c51f877b05461bd4537820f075e14dc3c180471a4618f432b8a6b14ee29e488384a7222d0b560789052841f0fac00a843300ce45ba104c20f05aa08224c2c88311e70fac74d417991060fac0bc8e9a8b9f16b4589877915cd16b63bf877315d50ea61d491f48573269c585878115cd05e6143806191061fd44988179057201842e785ad09ae185c4c289988b5b16b44798617132116b63678021054a154491285ad0c2e18dc05848f38c2e1b3c1f5800d003e26044c2899909ca2334056809711e60ed480249858ef2415c4d648f387d6402c6cd85508ca70d3404b900a8b9f0ae40bc90570b9e018415c81791262035431487f507e20fb432b863704362764185877715f62c1c34f85752336164a2e7c6330571018615c817900c224c406a87f51312185c82b8a7b0c520fc41f68a830eea18cc30c88f114de29cc5318a770d3e15d42c9886b10be480444d85ce84cf0c4413345cf8d3e1b8416a83110b9e237420284cd14d50c8e2028a6a857305e4030893101aa18a43fa83f107da194c0dc86170cae184430c88f110ce222415c8a7b021e29cc53f8783246e1a942ba877b12aa148c2c98a6f10d614cc8c78a6b080a02e48ae42b98fea24c4329861703720ae419188b3961e1dcc58542b9910605e432989310cae0ae2329c17900c224c406a86290fea0fc41f6898913522254479877f0ca626644d086570c2a18347d09237131a26744a185230a661a942ba89950b26101405c886b231e45720bcc0611262220c3fa83eb002a10cc0bc898912fa22cc4d488f30efe266432b8fa1103122ce0bc88b2903301b412c410f94f6043c54143238efa1ddc31b8b1282f3018449887f502f20c8c4f688190c2e0b7240cc7f51032283c36880a10aa120663bb8617140d0c8e0bc806112621fd440c83230c2e2612191c88307d6005421986d1064615440368dc91b8a094c6c7498587e20fac1f689851506028432b88f10aa229dc31f8de28647195c1914985930a1ddc4e1c63713b1261631b89e086470ebc191481980c224c444187f507d6) (q (ReplayFast.packedGroup 6 0x1c543bd8a6f0812165c4aa83af0a6e1d9c34287830c9229dc1f6804714d613541618867080a1ff2161c4950ad612b40b1823d0585165e51f843b07d603c40819061104a147c3ed813502da14be26c88dc81f7003402a80fa85870ba48d040fb88aa1fd40e882b9070e102425084550fea074415c8387081201c403084ad058e03ec1c082c30a5e3e842cb82b9095a0054219806d0f52039c0f447a9833a07a2297c65f049103ee22a87f503a20ae41c38409002a10cc2978fa10cbe194407d452f87d614bc3be8a5705aa25b2297c3eb14b60b544b842c787e20fbc4e982c72365102621d801f020a14bc080438791661df43bb8b1283a317b422a80610fea10ec1f5801f12ca04ac15286bd06de0414456810d03a2218c1b0840883a30a9435e88ad00e201843fa800d15061dd453785dd00ae1ea41bc89890e960b4c18785090a2e06c40e88a6714e6097435083868bbb01c43fa82a50d7a22b4541877514de007c22a843b00c20dbc08284ad87d61022086c06106de115403887f5021a1d2c1bc89e30eee26f2086c2a50d7a22b400f843b020a00342568a83147e1dd45378517015204341bc89bc821b29bc8ad83eb13de17744d98f27021a3c522eec3eb032e17744aa49ef87d6414c7a580f1021625540cb9086895b0a9435e88ad003e10ec08283eb001a1ddc4318a5f0a2e0d3c054831713c6414c16a91a3095a25d24f1c2a50d7a22b41bc89e08257003400f812b103302bc24a83528ac71b4437c80a10f650d4e006801f015e1aec03880610fea1d0412186f910c62064537412b88aa01c403083eb07de0cec50b83050d46048c3a5834b14aa226c8fb85d30256299a091c7f500e2115405083eb001a0d4c541877514de145c53380990bce402c2b58fe90246015478243538df21b4421d83f107d60fbc00f872d0f661aec533851b01321e1c805810106a6274c51f433b8fea0fc41f583ef0eee0cec35d84a30a2e218c36886f90142214a19dc5630675275e22a843b003e265408289cf95ca23a219dc45507d60034457806107d61d2c22a843b001a007c082833b06e2015c0168ae5207e27824cac3eb001a22ba2b1c4550fea10ec1f5851b132a273c80583b706b20d3c7f48a3b1426158c47449cf88760fac00f89850f0e04044e989a705aa284c04c8a4685ab0d3c16a49a7929a02644ae499587e20fbc2f389850da2216a4c2cabf013228ea2f3c3f107d60fbc6ce85e692cb115403887f507e20fac00683ef003e29ec44189650a2e2adc0888a33015e0d6404c8d9d1b362652088c7f508aa01c453d88830a2e2adc030843b07e20fac1f7801f054a0dbc0828a57069e261408888f7012a36744cac72d2015044635e82a507e20fac1f783171c9a4684396823d1b5236740888d80930b003400f898501510dbe35e86ff06de1d0a4c2c3170d7a220c21d83eb003e041452b834f1262468c82980f112da12b60cb84ad210e08cc0858f4a92cb1fd422a807114f6220c03083eb07de1d2c4b286bb094624c4121496580c21d2c22a89210dfe237c498c37913b1237e006801f015e237a490c0610e961154006801f0e821af405788df06e2276246fc3eb0876003400f8105115f0154029488388760fac006801f10c62b8c36886f901421ecc35d86bd0a3602bc55b8a330a1a21ae04c901690cb0fc41f589648a9f0fc41f5854e90c7218c575877715c5218e3c08779161d217e4cc8781134921764cc87791359216e050872c90831de452f48198eea2a0a3fec3eb07da442438a91048ed710142658ac68dcf185c110467d875a194433cc2911859194e7d089708b2f0a342cb4643802a10cc03391550ca23e822a7c6b30c1a16ea22ac54f00c20fac22a8ec282f705ec8ee445587d6003402a84548a9f01c448d87f508760fc41f583ef002a10cc00f86790c8624dc3c08777125624fc36890570f0e1be4050806d121e0404481872d0f66274c35e891712260d342a7464380e2246c33c80610fea0fc41f786cf0c8624ac3bc893f01421cb4372464380e2246c33c86b10d9e0fc41f5800d07de007c28b84e50152248c463856b0c861cb43d9832f0dfe244c32989168cf31fd421d851d1276147c3be84d7126d177607885dd1e2918be05a8625812e182a134c43b0d6a09a22f3cd9b0e59156e26b80a88a9f017c7d6421386ea1ff2038c36100e1049e078816d1ca101c6109807100c20fac3fa843b001a007c2a783e5024e081418e83130ab60da41bb8105014e19e449d89370ede165c49f455b80e2049c1028313063a0bac03082130a9e0f9405087f513b2156c4ee876f13c2165e32886708ab70fc41f5800d07de007c2ad4127802a10cc8aa81268ab71cb448580a70059049e03881270a9f0054219829304b745540f4421380e20054219831f040a01ee8aa836103d101c61b0821300c201c414c824b004201ec306800d0c2e4642109c07b00e2185c3068021001a44b410980b112f2430c431421387a615cc1f58e9b041f083c703407180e21fd4109885b02be0e7c4ec89cd0eea096c32889e0842701c403d87f507d6084c149865f079627644d8825b139a06644a3805f1c4d096e3ba877b13c2096c4ee421380e215cc093c3eb2291049605a839a80e301c414c806101ab003402a824a80e30a6403083eb00f61fd433880d502be01c206ac01f0876) (ReplayFast.packedGroup 6 0xe1c1d883f107de46cc72691a1070208f40e28231112a0a1c7a4412387d60fbc36184a2821b1fd415c83b108760fac00683ed0a3e15ac26c84d511ee219c0c1805511f101c63fa877f00e2014c03084e501f7289c04c8aaa80e31df41d882b91466024c04c896909b22ada030c693143e024c472405389ae09a2016c7f507d60184038845501f600b4029810d024608dc0958ec302622c4c38a901709ae2612098c06101f61fd409181d10a9e0fac22a810d046e014c21d801f0ee60e3c51b8af705fe0d6419188fb0306024c7f48333101e47dc3ed8835132a0eec07781010296376c098432381f61fd4016812300e2139409541d188aa03ec091810d046e014c03880610fea0fac53f8a171d861c5480b80930132237426f8a668257173c5418a7f0ee229ba091c12301f61b3c1f883ef10b603ec358810d08aa018421d83eb001a007c3a186ff020a015409585e11e96044c78a412ba0163f6408b8f04824703ec358810d08aa018421e83eb001a10cc3a5874112a622ba086c05301f6003400f82d480a703ec22a807100c21fd421d83eb001a007c086836f020a048c3a5837900ae014c4f1812b137a1de44e6412b801a007c272855a8247043407d86b7054a1b3c21d83f1001a0fbc00f872d065e0f0405484e50a35043607d802d0fea10ec091812b0b5a0744086412b8fea00b409180fb02a6181c30a83eb07da2c4c54f8b030ef22b9c265919915a5043603083eb0fea00b40918ec3087a10ec07d86cf054a1adc3d9870b08aa0d742d689df067e0432091c0fb0d9e0a9435b87b3005a01c403087f5087a10ec1f58433150629fc3b88a6f021a135c76189530a3e1c5c4ef402d81f6115403880610fea10ec1f883eb07de007c1f68123005a29fc09586b702a646cc0828a3f021a29bc28e850f0ffa418407886150c0e25545318a77008e0c8a095c0fb001a007c09582d5a4aa02ba095c071024600b450b8a7f01f6115403087f507e20fac1f7823709160dfc8d986b514ce144c435412381f61ac42b1402d81f6018421d83eb001a007c091812b09be147c057802d08aa0034091801f01f604ac26f80af0876147c1f58a371576026480b850d15ce10244ca412b825603ec091800d003e029c11b806107d600b60168ec2846f10ec28e81d189ae147a016c7f50e2a11541ae812300e201841f589df13ae0e140169097046e0ee4874412b88aa048c006801f014e01c41f588fb146e060c049835920163fa41bf88e915ca22e44ca412381f6115403087f508760fc41f5800d07de007c1f686b702a646cc082810d0a3a181c30a812b06c2014c05484c502462b4c54f9199160504ae22a843b0a3a03ec03087f507d60fb426f84d302462b4c55d8a9f15ce2c0c202850d2209048e3bf87fd15862a3c2028ade82230a2411e832e821b03ec22a800d003e139426b80a905120cbc11e84ac81f7115403880610fea10ec1f5801f01f6074408281230256043452b82a307120d3c08882b916163b0c16283610e2a222436584ad0122190c0c3813301e225b41d78fa10a6e45cc0b4865112d202cc16e830903ce0a148b84111825611540e8810d14ae0d3c091801f087604143fa83eb1106167c3c3896d01e2369c45681110d7a179a086c12b02460b54086833b054a0d4e35e88ac85ab04ac3fa877d0246007c22a843b03a2041407d807100c20ae4162836111120b542f78af710ca128216ac0fb125d04ae091801f08aa10ec0e8810501f601c403087f507e20fac1f68a7b147e1b1c151812b14fe118c76182c50d3a1c3c38a877b111229bc2cb89550f060ebc02385370c7a1944535876705ba1a140f385bb14e6166c2ba888d220e445c43a84a710fd04ae0388a7b024603ec05088ad0d721af4539812b0bfa17bc2c1410d801a007c08688188247007c22a843b03a2041403887f507d60b5453d8a830ede29fc1b085dd02460d4c029412380e20b542ee8a1714f61fd4541876f14fe0b0c006801f0a2e02bc09145dd8fea01c416a836114f62a0c3b78a7f021a177216ac7f500e20b0c00f84550876074408280fb00c20fac00a83870f521ddc52f80a110c622cc16a89750ac215ac33a866b129e0582459c3f107d60fbc39691930da6378457d85ef160d218e43183530675218e00f84550876074408283eb06c2043402947a98fea0e1c03882c308aa074452b834f0142167c08889310bcf0fac1f788df0d76090c251411188aa0fc41f5800d07de007c08885170e5a28cc0578ab7013236722cfc45500c20fac006801f0e96044428b8a33015e2adc04c900a83a3115403880610fea0fac006801f03a20b0c2cf83870dfe0dbc7df80af06762adc519809906b224842f3900a8b3f1fd403881d105860184006801f14f62a0c3b78a7f0dfe0dbc7df8a17015e048c3a5837113790b0e43189c683a301c43fa83f107de46cc47481d105860ae453d89ab14fd0b0e22a806108760fac006801f06de1aec057851b0e960dc402b805315ca00b20e8c409075103ee03887f503a203ec53d8a7f0ede1dec5418a6f08120ea422a807101f61fd40e88a7f14f61dec537876f1506102403083eb1d861c5438787170876165c4aa87830cbe19444f6859f0a3e0b0c7cc459f87d6005421991550b3d0b0e22a807103a20dfc07d8a7f0fea29ec3b78a8300c20fac76187170e1e)))) (q (q (ReplayFast.packedGroup 6 0xd2c0b582b282e30a842c7858122ae2a02095c74d00a600b43fa812b09ae299c0a4c1f509c229cc1fa8a6280a700b43fa83b100a61d343b9812b070e138426b81f5153e2aec1fa8af680a70ec43fa805316260524585817115ee06442f685ef058a22220c8c05316261fd40a483b116160c2c0b88af70d3e0a040c8920111321b82140c05316261fd40a482b907622c2c185817115ee0a0443384c915a61a7c3638fa11ebe25c452d838d054602e490b87f507e20fb40f0825d0bd62254444861903ce19cc14882dc85032c2c01687f50bf60fd455d8a9511322294900918f03223e844b88f5f14b60a042608ad285031b1c05c91e7039b1fd41f883ed03c217ac44481e7080a0b748ae8523246d064631e86510c920b7444481e7111905c60b887f5076205240298b13058e222415c8b0b061606440e6889504ba219c1d686511b4a1da47d087050a4614cc4b88a5b15a60e34151840501721c720b8c7f5076205240298b13058e222415c8b0b061606440e6889504ba219c300801508660b74140820d059a18f47d0897100da05c2166c7f3114a1fac90085cd0cee1b820b8c02d07da017c0b842c78c060b1212ec1e503c6222410d82dc839b1fd41f883ed11e222240e681e70cfa0b720e6cb0b0fea219c1f883ed11e222242fa825d058e073455d42c78bea1a8437088992402463c2668ad3080a1744257863d0ca5097658587f510ce0fc41f688f1111217d436388fb039a2aec12e88a509de0fb4299804711d225c43168a5a839b18441f883eb07de1afc8b491b30b8218d452d81b1039a209c44f8a3683230fac1f6860f086105260fa805315ee00b40a48ae709c22a7c1fa84d7157505260298b1304ee2c0c57b802d07e20fbc16386170c2a26a454f83f51576137c35a88fb236606440a48a5a858f014c589827716061b2c0a98a3705420bfc0878a9f09b62aec09c8813099e139c3428ad311f632bc05b81911416310c1c581e723bd04e651b8af7004200344d481db0271043e0a98af7005a0084006841d07ea2aec35a881303b6043a13bc607058905260f286cb07120a8c26f88fb0612131456980b723be0ac2029c7f50efe014c0a4892a84af07d411bcaa315f60fd455f41f583ea0b3430688c28293014c0a4802d0042003400a801f09c2242c48f81f5017a0fd426b892283eb18d42a741d192ce0fd44ae418387e20fb454b88f1131905c6714841f1c5505263fa877d126d04c603382768247029432486511112079c16e40a583c21fd41f883ed0bd622240f381e505ba22541d6867880e3190c0b040538fea1dfc3be83b1001a007c1ae8053012201c409882b9070e102405280a711ee02a416383090306295c1518389024625b41d787b9098214dc6918651159e222451e82dd016e079c8f04123816a12e44118d4701ad02963fa877f00e204c415c838708120ec4048835d0efa04344b6817103a20e3405284c71466048c56782a105fe492452b86cd0172201c8fb870511d217143ee88351b4a148c0a483bb04ae0b720e8c17101220d74006801f015e2adc163851314ae0e240788132826304c426f84e509ce0744547413181221fd41f8800d07de007c58280a909ae136c26285cf11d613c456191b30c0e0c240c189990d9a02dc5268adf03ca035c151838923bd01c6006801f00e204c40a99254826301c4048835d0fea1df41d883f107de0ae41c382c511121b2c24d84d9098246cc47b8acf14ae0c240c180b705460e2406b87c306f6171425c81e712da0b7432887b8824702441ae800d003e28cc05382ff2492201c1bd84b912da04361d7819720e9038e1d7875480e31fd43be83b10876003400f851f015e02a40a982b9070e2adc20482c50a26222400683ed09c613340738867159e101402a81f480a71fd43be802d087601c402981310fea0ae41c384090efa0ec401683ed01c604342b584d909aa3fac47b88670306107c7f640e38246130451984d9159e23dc0c180b701c504c628f8ab70a260d8408cc4531e110446229802c80a701c408c81310bda044411b805306ba1fd430386170c1a0c8c38a87130a26287c5598991155e0bfc9248575036648b44064323801a015478441d1805a2aac30683f515b504c6038811100a600b41f6813109c207448f18e4e82631a2c088823700a60d743fa877f07621a34807902b06460dfa08cc071022208dc029835d0fea1dfc1d8802d07da04c434581192036403c815837f0842074427083238d9e00b43fa83f107de173c8d986b315b616242c7902d0aca3ff20e8c35d0fea1dfc5478a1b150e139417f9249099623844078a8b030646ac0f64119805a0fb4346851302322afc2708409150e3f6c2108fe0826301c402983ed02621a342898119157e181c30a840909962acc5438fdb080a2a9a098c2371c95044611b86cf0fea10f421982a50d6e054c144832f0f66254c0888e4b0d9e1c5408c8fe30c1a1592088c111065e1b3c15281530bda0a243fa8f090e2a3c3436c856480e310f42198071054a04c4367823700a61adc19781110f66254c2f081d10d1a38320e8c111087a10cc19786cf054a1adc3d989530bc20fac1f684e509c2074404a8279150d07461f583ed04f22382098c7f50efa0ec401682b9070e10242f0810d02462adc23e809512d204c43608af307ea138c4334131862e) (ReplayFast.packedGroup 6 0x30c09288f70db6024c49b412595c6014c53d8043161e05ac21d800d003e06544b68101126e147402a850f021e295c1c980f10dbe0244099410f874647d2061c05314f6010c58783a30876007c403837b018623dc0ca896d020224dc25c91f514ad030e0218b0f07da030c05a80b712da011c56740c3901e46ac51983031b31010e02987f50e9a043c2c980c30ede29ec0928a33008601b60b58199033625b447b8179126d010e3fa876f028e010c1f2836913b1010e3fa876f14661bcc364843b07e20054219801f07da295c1ca8147126e041402189a5063623c44b5820507ce2bfc50383a10c7e25b403680f1208e41441298f8c80871d841aa86a905420c040c88a0703c6010c1f383a112da040c07888231ca211a440a816d0ba602e447b8ab7098e2b3a021c2a105ca0c7447b80932492201c02181710b890646180835505420e7c10d820515fe0c740f288f701264924403837b0b8a040c0b8c0b712da2b3c29a8162824b043c02987f501861dbc53d874d0b2604943fa876f02e20dcc4ec417187ca051e14c89d882570c4c1ce836707c504963fa876f0876007c0b58199033625b408088f7126e02d40928a57073a0d9c8ba41258de60d5c08180f1028e209429587db159e04d428984c1156d030e3fa810f0e9a164c029843b001a007c53f8b0b024a04ac55d80c309c623ec188817102d6066402a89710202147c49d80a9016a025434780d706960d9c3e18a5b06f61bdc081417180a629fc0928313040a0054219807a818704ac55d805314fe049418987f5021e1d340508593005a0fc41f5801b002a007c48883f515ee1b0409c8171033600ec06183e305f204541b381ca82e324ec3608abb0626003400d8015003e23ec05480952352471c1b38d49039504ae0298a7f02560a644ee412b8e9a02840298a7f024a1b0c0958139887a10ec179839d044504ae2ce89dc824b043c585805314fe1fd43a6859307e20fb451b83050d4604e418d829b11e22c0c09285ed0c22186457b8911152a226444d920123ee14a4505839f1aea030c1a588fb053e024c49d4125821e2c2c3fa874d07e20fb409c88f11606164c0928abb09aa24442fa805314fe0a6c18d8a370d460c14150812b03c2089209cc1251576043c5858a370d460c143fa874d0b260fb44d4813909aa244430084c10dc22b4c45091ef229a2c0c10d9067141504e64d481251576043c51b87f50e9a164c09c84d513522bdc2f68b0b060a244430d8a9504362284505914d20cd04e62f681251576043c5858a370d460c1415087f50e9a164c301860f160624440f2812b8d92136426086e111f62b4c44c80b7080a48042e287510ba104960878a370fea1d342c981911606049409589a90272183c0b8413993522c2c18286a30bda1b8444d91f715ee186c0d984e3150223ea095c7f5021e1d3401686110c322bdc1fa8910824b064451b805314fe1fd4087874d0b2604ac10a812482570644581810f16160fac4d481390bee04ac0d883e90c6a2772095ca37060a1a8c370889b23ee04ac532412580a629fc3fa810f0e9a02842c9843d08760fbc18d829b043e06c4092867507ce0f94179839d064904960b58199033625c409288fa842b10f421982b7053607ac10a42b785ce008400a81fb0526081415ac15f05030d848674191821e2c2c51b86a3005a0fc41f583ed11e2086c0c889a91416180c0f1828321fa252a0c8c3f107da23c44d48a370042003457b81db07ea17f40d98a9f0c123a2a0b8c911021e2c2c35183d9113647dc450914d03ca17dc182800d041629640d8827f13ba18d4095829f06960154127412b813224ea087c74d0fea10ec0068433003e04ac08784e709c2185426d88fb099e2b9c0a98abb0a322b4c29e8a37015a149405b8097060621a481488570aae49d2087c1f502562bdc3a6802d087610cc1f68a9f07ea043c55d82810c0e13145738b0315a614f429284051d9904ae0fa80a102561d343fa877102e22b6c26b82cd09ca07d451584e11526135c557800d003e0fb447780ad012e06443038aef0ed6391a0c8c4d7155e23bc04b8a9307d60fb48f241718de61fd43b886c9005a10ec006801f0d4a064427384e10c2a136c47584cf02a62aac28c8ac3144e02b4235809702e240ac346892a83231fd43b8812b0e9a1b2421d843307da064410382811556137c35a84c511d6104c2888ac30a7a181c4cc80b715be0c3420281e514da3574766887b0ea62072140c0a102561d3426b82cd09ca135c50f8281036206cc4e2899105321b9a140c4d709962a9c006801f015a07d41f883ed0502264430b88f1156617c4202901d00c2248a140ca1f004200341f681fd03b63a148fc84050c0e2aca103ca8f09ae2a1a0c8c6f30fea1dc4050812b063e1d34364802d08f60fd454782810bda181c30b8a97131a0b3450d819109962a2a0c8c1b3060207943fa8771005a0fd454786a50de611ac15c82b70fe6064415a820711c20d2c13f890c859b1b3c21e843b001a007c27286b70f661c2c1b380a9065d0ae62ba86c910f61a0429482a1054627c450d8a4305260d9c8ed4281805a0fd423d86a503ea028436787f507d6003400f84e502a6132c4708a1b015a2a2c150809708d605c40c8884b0d0246bc2c385850e3226bc74585652021064601683f5056e1f3430981ed1382)) (q (ReplayFast.packedGroup 6 0xd540388867005a255426c8a6707ea29cc1638889080a17d425788cb0dc102e63fa805300be010c541806d142e1aa453d83050ef629bc03788e9147e0d540388867005a237405c8a670ae2285c1f6849512360dfc049900d083e3ab205cc4a508f613ba038c4c90ae229ac28484e309aa23745338097084e46bc424880e80df014c3fa8a7b0ef629bc0368a17060a1aa415080431506148c299853714d6255405c8071147e1bd41aa806f11ba030c43380e110d2034a070c05314f60c1442791f7084e034e26a8a668187014c53d82a1060a01c451f80b90d8e1fd4061885710aa479c451825d14aa17b42fa85828187014c53d80b90d8e010c541802d22ba10142108a77170219240e640718172014c53d86c70fea010c54183f107de1c148d98f5f1b4a18f432482dd11120e5c0f3881705c221e442a90d110d229cc35f8a6680df014c0218a830fea29ec3bd8a6f0a6629ac29b89550172148c0368a17060a1b1c15084d914ce21a446a884f10ae17b41f991e7058a1724444406d8086014c54186d10fea0fc41f782a500da29ec3bd8a6f123601bc3d991b30de228fc23180c314d601c4291853712aa041c08180b902da208c46e885109b221a4533407180a6010c541805f00da29ec3fa877b14de1024069807112a9034e1f783f10086014c541806f236601b453d891b026e05bc08340c387de0fc40218053150601bc8d9806d14f61fd43bd8a6f12360fb402384cd12aa041c0b688dc80df014c02f806d14f61a743fa877b14de246c0218a83005a10ec34286c30d82038c533851f14e6255428983f510ce13242b88a6b0a46138c05c8dad012a2372036c05302a6185453180531236017c016843b03ea02c453988dd07ea299c26b8a6f0a3a143c0c28e7280bf010c029843b07da05ac02f806d150601bc537827714ee02c448d81a10a3a143c02380a514d6054c30a872114c502c60fa8a73005a137c53383f509ce298a052ca1703ea29cc016800d003e23740528a67015a142c1fa809714c61854267902b14d6163c3dd40a583ea29cc1f583ef0d6a136c251881314c60244069898880df01b4029805f09ae299c35384cb14d605ac48d851309ca246c533846b11ba0254070848080db017c021843b00da135c28f806f07a60ad2037c01f001a066c054805508760664080868f065e24fc4898923118e274c04b8165122d01b602f804308760fbc21983ed00da0bc417683a307420e7409c83c715d6297c4ba85430d6e12fc51d8ad706aa3cc2036c0a100da017c18f83e1014a003400f806f0b3a0b541b0805f04d2007c1b4843b020a07d4052834b00da00b4010800d002a02c431480c301e2244c05e891712461aa437a850b07ea1c8c09e88b109ce11a430988c681e30fb428786df01f607c42f080611eca3d840ca841f134e03c452140fb89ce018408c40c384d224ac07d868d03e102c60fa8021001a09240ed86170ce9029621d851c80df010c02f806d03ea029418f86cf087a10ec010800d003e0fb41c181530d6e250430386150f66076438591a100de02a44e6890b13aa2704262850f0e422722052c01f13c2273c087406d87a6017c18f8043004200340fa8299053607642b980a50876003400f851d15d201b46d589e080db10ec00f810500d9029602f81f507a6008414c829b016215cc0ca805f0876003400f8101033e147426f80af00db1a3c485405f802a10cc3fa806d0ef6030c02f80a500ce0f4c1e5843b003e0a642b9810122ea048c1378e248247242c1ab89b8814b066414c89cc80bf030c3fa806d0ef61b1c021805307e20fac00a8a8314de04cc46e8311026a28fc151805f0f060ebc29b80e30c7a1944324865f0cb6253c20481690d0a0b7444485bb01660e440f38a73102e21e4868405f80a601b43fa877b14de04cc46e8135147e0a8c18880431506030c13f86c702d6255405a839300be02941c980b505460c4436382e12356048a02fc63d0ca2192416e888900be099209ac04300a604d454141338fea01b43bd805314de010c541816b032e10241d4810681871fd4036877b0086014c0618a8314de04cc09ac56711d104ce3fa806d0ef6014c0618a6f00862a0c363816b07da28fc15181330f06011c0cb86510c9229ac46e82dd111202dc188839103ce0b62099c0c300da05ac08341238622036a083c01f0876041c0298955147e1bd43fa877b14de246c231810301e2208c41287db026a144c533852f07260a8c021805315061fd4091918c81871fd4036877b01860ad449540c38fea01b43bd843b003e030c09982b50b26289c1af81710202043a099c39d06260d9c1f040c3801a01543fa806d0ef6030c0928a4c8187007c21d810501860d5c151806d0d8e05ac02187f5002a04cc2c98199033625d447f839301e212e418880b5104a20843e087e303c2051402f8259141d04ce1ab87f500da1dec00a84330746167415a8a2702e2019c099904313f505c6182816b07da065402388eb0f962b0a099c00d00aa258c078805f1f0e27f4776412582be433a061c35705461fd4036877b0d8e05ac0218015139a27840cc819b0746251c468839301e212e418880b51046209440a87e303c205141e6805f136101b6021805314f62c3c1d1806d018616744ec40c380a6051c53d406d946601b41af893680db014c53d8a3300da) (q (ReplayFast.packedGroup 6 0x199c081823308760fac010800d0f421e8c3c5854f03b208c4146851d0212030444288430e36114c7bc410980721db456d8a7315f62bbc4ff8193060e0e643d2863f2475040e023803907e20fac1f68e8b0182198433385e307d217e457740c18be617fc1f883eb07da19842f188da808f0fc41f689a9021a2bdc060810302123a2c2f98b030bc619840234109820603040868af702122c2c36789a9087a10ec1f883ef0366277451b82a50d6e48940a9869906da1e2c38541038182043457b8109161626a4375805314fe040c0d989dd146e0dcc912410382122c2c30a80c107d60fb454f91891d0903060868109161626a4010800d0362076c0ec87d306321adc11882cf021e024413f86eb00a629fc145810307c6282c0b580e703c6030447d410f82122c2c010810d001a076c0ec81b115ee26a40a9876d04fe0fc41f686610f421e8c14685e315ce29fc505806d16060e2c0c985f3134504360848b0b07e20fac359810d021e1bb42dd86671169043e084860d161504360848b0b0d660fc41f58114821326a4084810d021e282c0f1876d04fe0fc41f583ed0cc2199c33491fb0b760fa4581869b036204662fb8dbe821f043408483eb00420034333828d0cd221940ea83e8821b014c53f829300a629fc0218b1307461b4408489a9061e1b1c13f83f107d6008400a8a0b008e078c7af876514b61a141518391022a0a6416381b11a9607ec58192410bee02cc4c18886821326a413f8af70212282c0f18514821326a408481e504362c0a084caf7135217f4084876d031622848a6830f04fe0832084c053052629fa083c3ad1125040e1d1813881f71e4432140f18d4246ba077c6af0ba503b636183c081c717847fc40e18bf6099a069c7710815032e35083d881731ac43cc404988ba0122056c3a3244100e63868038814b04240bb407b82d60ca2023c039008d017e2298e12808f0fac1f6865f00b2252a01cc7f500be011c01c80a50b261b44050807b063a20e41b080d303d101ee023805f002a10cc03d804700be1fd401c80a50b2620e417380ad0a820e8c44989cd0ef623dc4d28a07031e0b42056c0470fea00e405285930746017c21d800d003e0a642ce883907ca032c28e8361063a0da4053810500c9029605c84e3008e017c02180a5015a23fc07089e107ca04dc1b48795127e049c52f40a580be029407180b9008e017c021802d11fe25d407083a107ca0f9c07681670a6a2b5c05b8043008e017c1f3831314760f941a58039161e0c4449f81810c6103b6849815d20da15c2071c04700be010c016800d003e02b44ba83a101c21d841f283e702c6424c18988f5127e029c2b0806481c30054219807b852601ea069c01508660c7456240b98072011c02f8043005a1fd41f883ed014202e418d829b0a8223c407683e7161e24445838a0f07420e7409c86c70d3a17d40f3897514be038411b86c314760c145c080d281c30a6c18d82170c2216d433a40b980be029405c40c383ca43f205cc0b90072011c02f80430fea2c3c48889ad0d3a0c3c30080c3147603845078293040a0f9418e834b11fe1b8444d91f70db6024c49f40e180861fd401c8911161e1a744d681e3050643f2061c04300722c3c34e80a1008e017c18986c1040a04e450783e703c6038205cc0a10072011c02f8043005a1fd40568b0f046e2bec48889ad0d3a02e41028a0f03c6030c51d86c302720f9c070c27f21f9030e0d980c301a7136447f40c38bf62e7c13340b995f62c3c2fd89ad0042003418e83130b6223fc51d826723f206cc450861b229a086c5c58a0e815b017c052403980be010c016803909ae07d42708237014b0d8432181e880e3430c4bc4039808e017c02187f508760034219801f00e2029415680b915d600e427384db11fe133c28c8abf015a025c29e850b1fde154c81440b9863e02e2052c047063e030c0218a3b01a618540a94071808e0c7c02f8205001a0054219841d00e20294069c1f501421b3c023805f008600b421e843b046e28ec35a812b0445030e023805f01730814006801508660292038c41d008e0c7c02f81f5008600b4038847b07ea030c11b4071883a011c18f805f03ea010c016807109be08dc41c8299138901c6023831f00be010c05c807111fe20e414c88d081730ab420e81f501420c7c367802d07e2008400683ed0d0a1ad411b88390a8207bc14c81db132213ac861842480e3011c18f805f040a07d405086cf0086104c28887b30bda181c42c834b017201c457d80c390720a644e840b9801a005421989ad014b20e414c805704b501c6181867f00db078c0f28a02808f010c029802d07e20fbc541806d142e011c0fa8277016229cc53b88dd060601c41fa85f114ce1ad48d98813147e26241aa859880e3014c023807114de02c446e806d0876298c26d8519031e0292038c04700a601be26b8a67029200b2023c05300da285c35482a100862a0c3fa83ef07da29ec3bd830514de01bc4748a3f06aa01c45358047097e13344aa84c105e2237453387691a46109c3288889100e192c16e40718fea014c02f8043150601b450b86a914f60c143bd8a6f00de23a451f835500e2219c37a80b901861e0c08686510c9203bc16e8889072217d408e881e818702e40298a7b0fea017c0218a8300da285c35483050ef629bc03788e9147e) (ReplayFast.packedGroup 6 0x25f44d086b90d62079c4ce90d1134900fe08480d30eda00e40938999021e269423d800d003e17b401f816b0336066446680a91286241c1888095016a234c3058980807f0d840f48361014200b401c80150866455414983e5007e04c62a89092821f00b40fa84e1021e2672093c76d005a1dd44d281f50172267430a810f87ea2632069c0390f3a1fd2036cd731b1a35f40398dcc80a72bcc2fb8aee808f0fac1f684310905010e0408e6c8073003402a8039021e0fac849820e8073043c021804707e20fac1f6862900721db43318659021210c402c85e3050e2a5c54f8a6313821e4c3d387a30c6a2a8c5478a9b0af22a4c379869d031615d444c88a111361f1c437886d01a6165438f8959036206cc1a58127143500e63148043008e00e4029806d13520e8c14189dd1416167431a821b146e2bdc581830103661ab42f9857503ca16542ae8870821f043c0218047087a0fac1f6812b026604c401c805300da2a7c1d184310c12183c30a85ed16062bdc31d8b0b03ca167434f8a37036646da098c10f008e04ac1f883eb07da198c32c84310bc604c454b413393520424331803882633a8c74e85cb1d4904ae1f583ed237d043e849810e824f0e84006801f0626468c16583df0d86037c054405780ae39a2091c8e5031a299a08ccae3059227ea087c04711e5037603f8e0480ef2a64139405780ee388a021c0dd00ae2a7c1f6804307d60162083c2e9020d03261f783ed019212fa083c2f5044903fe188830914f5015e02183ed07d610c402b874d0086011c08382eb01fd041e050804300ae041c0fe8047002a10cc455818314c6043c31e863f0cde27c431481eb02320f7409841198e9a238407f88e3031a0c2418a8a9b14361a741ad846c821f015c0838047008622ac531838f0e9a00e43b69079117a47dc11080ff03620c541e24107808e010c02b874d063603fa051c0a305be2a5c2fd8afe81ff0fc41f688f1087a00542198221044a07ac8aa8655219e458c33740578072010c1f583ed00ae1e4c07f4057820e00e402183ed03fa011c1f5805702d6043c3c58791108a04640c987008233160c53d8a630bea276a087c16b03fa0fac1f68a83120a064c4ed8aeb0f422c3c2fa84311545015e083804300ae0fac1f680ff908a03fa02bc04307d60fb4218827d00721e2c3b6804303fa011c1f5800d07da0164867818314c627c454d8057050a0e2c0e480a30245041e0218047002a10cc8aa81eb01ba041c1f583ed01ff016455140dd8086211205ec0bd031a063c53740bd91ba064c4754043808e0a0402180390cc6011c0994043824e02f430886170bda0fc41f688f1008e2c0c5858af700861db432e87931626446c44c92010a52282c0f583a4808700b40218657212502f605e865d0cae04aa05ec0ff0c32049c18d86110c2e17b41f883ed11e20284021876d0f4e1e4c09a80bd16062c2c57b8a5b15ce446c44c92010f8e14a4538817f141614944b88ad915a502f62f686190c2e184409380ff00861e9c3c981350cc61db402380bd02d603745218a5114ae2934233840f0a1e245a06ec3cf0f4e1bcc0fe8015086603740c18a9b15262a3c087806712b209ec06989f1117e21dc294410f8042003400a801f032a04f44708357088103761ea80a107d6005421980dd1d323ab403c810f22aa019c849815103d6374448c410f87d60fb47d6841f1f5d03761ab8355001a015448981c5049d02f609387a70cc603fc30c831b008e005421980bd07be0e841cf89491266091c0e2810f02320d5450d89e501ba289a08cca43149a27a406ec46702f902f62f686190c2e184409380ff0f4e1e4c09a86630eda011c21d801f06960d841b9851d020a052408c80bd01ba295c5098145122d02f6010800d002a007c5798a2b028a02f208cc01f08760414010800d002a046409c813c82932b8c513892b028b157c09cc09100c9037630b846701ba24dc0c4850f214103761ca86f30bda446c44c889b0f8e21b43ac80d301ba148c481813302c104d63b68b13161e2a8c52f8afb15d61a74233911b113621b409c8145052a0d2c09a83bc828b005421983a1073e25244ba817d141d04e63b6816b081e04d6287893e8087049c18d8047002a00e40218671162620e409f83a30ed24754616923d219d03fe02381b901fe04ce00a843322aa2524616865d0257424c016412780a6197402380150866049c8aa89491859049e023828082470c2c1e18837241e1b7434e869f15ed047690883c2808f011c14d80530cd2011c14b810280a7014c01c8a7e80db00e40218b12808f011c01c866900d9046601c876d1536290c50d83550abd043e4a88355129904360c680b7239d036e05b818d01b501b6036810987d60fb402c88d880db011c01c866707d601b40d883e9008e00e400683ed00b210c454980c100aa017e1f583ed08620fa402c8a9300be497c760410387d60fb445b406d820608cc023803907e20fac333806d10ca45a46a5823109a2042402f871b021a3d5c88680731f7504362298e0c80bf0fac02f8ec2821310ec6e3406d82120fb41f88047007219842f181030eda09fc010800d03b20a34036810d15de2bcc34e8118821b0fb41f88047007219842f18103004200340ec828d00da042413f83eb0d4a030402c8431236e2a6a084c3ed07e2011c01c86610bc6))))) (q (q (q (ReplayFast.packedGroup 6 0x32451380710d361ae43588adb01a626640d980b481a70a5c4e640b595c609fc2fe8119051a2732038c03b14de0bfc050827f00720fc41f788ad15d60e3c03886990dfe29341a683bb106e11a406980b50fea0b0c25881f513322b6c0d987b481a718dc4e640c9814200fc01d80390d7a22b406486670cca1fd40a982c2819300e435e803b14de00fc05a874b06f2273205ac0a1115a2bac1c7827f07e20fac1f6876d0cc219a43cb85bb0bc62b8c56d80b515bd01c6537827f07e20fac36986cf014e2b7c57187f50616199c33483c30b7620dc56d920f00e102d6185811d00e102b61f883eb0169019636b80c8807f00ec01f81a7017a084201fc03b0072003400f803f0696019435d87310d621af43fa82c3015e02b4069891b14ce285c28680991c95034e006801f015e1e0482b8ab7126e28cc503850d01320a1480440ad80760b0c01c8a6f12562aac5718a27030e0c2c07791f720ae20d44fd828512dd019601f803b00720194537892b030e02b43fa802d014e012c09840ad807629bc1a5803907e20fac1f7876d0e6a028439388ad0da61b3c5758adf15c60e3c18583bf106e483c0388adb0b7617b437140718d3e17bc36e4065807e00e41f883ef00e2019401d80390fea02b401d80b080e300e403887f5005a1de406484df09ce012c4568256819300ec01c80ad8ac60b0a053c6cf0da20b0a038c03f00720fc41f780658e6a028439383eb01bd00fe01f801f007210ec7ff403f807600fc16b891b1256064c108403f908e00fa030ca6b0a4a2a0a01fc0390076068c1a2925b123624ac48b803f00c20a1c1428907121e242c19081eb0c6e028434a82fb0d061d22030c03b123600e474c834d01ce03ac2a28912807f245c1d58159075e243c064893f050a249c292889c807700ec00a84331292035201dc071001a015401c843b07e20fbc00f803f06d60ddc082803b00c20f9c17582e302661cb4032890a807700fc06983d5005a00e41bb8375001a00ec1f883eb07de007c05389c50d76128c39f80ad0b8620244e881270b22368c6d0872c815b00e401d800d06ea0ddc01089c50d760fac00f80a707de128c39f83f103ba075430885ba807f01c40068055007200fc3cf812507c900fe0388039007e01c401d803902422aac09a8abf015a0f6c18f87f50eea2ada09ac12111ce00ec4918071007200543c4903f07c2263c7e8814f026620aa090c039026a0fac1f78120826b00e403880ad0267003400f8a1482431aec25180390d7601c40068055087a0fc400d84330096048401683e121260bac4f54121809610ec1f883eb07de1c9457e869901bf424c19a40d580e20a02069c071001a015400a8433079102b63ce83e080e300e43ce8039014202b435d88ad05322784069829b053200b401c87f5001a01540108775028e07d48968a0500e2114c6ff40d38532273401c83eb004200341f78299053602b428b86bb0946090c1ba8263140902b614c803b138901863ce8038807f1e741f2403b807200fc469847b001a007c054803b01be0bc43ce8212807f02b423d80390876003400f805511ce02bc01f806100ca40e409040618f3a018201fc0390f3a11ec05688e7007e01860309219121501861bb890a807f00e43ce802d007e11f4006847b003e02bc05688e700aa10ec00a843300c2065403381010d1e17841e98500807f003423d801f015e02b44738055007e00e400a8433026624ac069806702960654347837701a904ce01c800d08f6007c05780ad11ce015401f80d300721e743fa8015086645547e8829303e215541ff40d383fa008400690cf053207540698e3c815b11ec01c800d003e04cc46980ad01520bc401d4133801a00fc23d8039003e02bc09981350272035606980d482731e7c159856b243104d601c879f033626fa099c00d08f6007c0578055007200fc0fe843b07e200841f7836b06ee04140ea80d301aa066c4858065024e17840508d7b0e59049e1f883ef1b2a365c39640d583fa008400681d508f6007c05780d51226451446340d583fa008400681d500c238f2069c1fd004200340ea83f107d601c435c80b58c66170a056c8d30f3e003400f8213033602a203bc1b107e20fac51981b315e6276435c87d0807f00fc069876d005a00e414d84b100ee02b406a8af307ea2a6c30c89c30cd902b601c84b107e20fb447889b706ee276203bc039007e12c414d83f107da23c405080d30eda11ec00a8077115a02b44db896b08220f1c0f58559079a3f440af80c9032a13b2056c03901a600fc03b829b06361db423d8021001a035405680b506ea0ddc17b81dd0439035630886330cd902d6069803f00ee1db423d80b5015b0a6c18d876d0042003400f83e1024e0bc405681dd007602a48d440ad81aa00e203bc03905361db4010800d0d061ae435e80ad00ee02d409381dd01ab18dc06a412785361db418d87ee816b0a6c050802d00720ddc2a8866d0c3227441fa89c080ef0a6c1f883ed11e2028418d8433136e25ac20883c703d601da056c0390d7a1ae425883f107da23c4056813f20ae18f41a5837713aa26d44d8890b13a225fc18281e701de1fec446403f80720fc41f7803f135a1b4437c80ad0142192405a86991342480435c86b10d7a22644ce89a5130217bc52a40b58c7a1be436883f107de028482b86490d32) (ReplayFast.packedGroup 6 0x1b24030818d00de2a4c56380590bda181c08681e515dd01be1fa86ab14862a2c151846b05621f0c3e4888f229a16042c3820880c323841fa88ee80bf011c00d84e10992138c02f8309061623da02fc047007e1fd400d803900be018435c806515e623bc56382a1031a1ddc05b81ed15f618943e1878720ae17b44b389ff058a192c5774061808e00fc3fa803907e20fac030877715e618cc30785ba80c3028401c88ad00c2183c57d40658d721af45154061814200e4456805315f5017e1f583ed00be17b4218405f80be018404c8097118d018602f86ab00c223dc04a893680c3011c050803f0fea00e43bb86e1114646ac030806515ae0d4c511406581b6011a030c0a10072235c1a988fe80bf1aac02380a10072017c03086e1114646ac03788ad0d7a288c03288d680df00fc3fa80470eee2b5c47f8065831a15ea030c047007e00e45198acf11ee063405b80d70f8a28048d7850913b20de490c405f808e00fc01c82ad00be2b3c47b818d016e0e6c03b89d9134a18dc14b86190ce9017e3558047007e1fd4370889b114647dc50091ab06660d2c1db8359124e00fc01c80f103da142490c88d0808f00fc016801b007600e40378a7b00be011c34d86bb0d721af45338a73142e0fd41828a630992138c3708a6b11ba226c05b80971402235431280f10a4605ac2848570808f00ec01f801b00de29ec02380610c1e29cc34f861913120c3c3048a77014200e44568a8300be1fd426a84c909c61b845338a6b11ba226405b920111aa1d3c44b4061808e00ec01f801b00de29ec016803907d60fbc53180611312184453983f514ce145c25184c109b2024453588dd016e03fc46780e080c300ec0238a6300c229dc01f801b00de29ec01c83eb07de07f4187861b015a06c410587f10fe646ac45280cb14ce145c25184c109b2024453580d911b9018601d803f003601bc53d83f107da086c478860313da2624539828303c61a7c87e40478076011a02fc03b007e006c037803907e20fac2f6805f0d721d6a02fc5ed14f6166c53985fd0b05014e01c83f1112100fe01c879b003700ec029801b0fea00e401f87250e5e29bc21d83f107de10cc1f680a10f0a1a6436a86d3124a29ac0308a771bce017c2028a6309ba239a00dc01b0076014c01f803907e20fbc3b680a7005a02843968065058629ec37c88ad20ae245435d86bd13da29cc5338a1707ea298c03880a3131217f40d980f68147014c01d876d005a00e40508065058622b435d8a6707e200fc05383ef0e5a1be448a8a7307ea298c35e8a1714f6415c4f6801b07da23c430c8a770b36079c52a88992402434431e866a80e329cc53d83f107da09fc141898911e2186453b866d0b3615d40f3863d0c8e2952032c0390d6201c401d805300ca29ec053801b14de00fc01c843b07e2008400683ef0a36246c26f8189034e028439680ed0962153c50b81db131229cc0d9907280e300ec029806514f61db400d803f0072003400f834b0e861bfc05880bd00aa246c7f281a71bfa045c728401b807e00ec01c843d07e2006c21987330fea029c05089ea80a700fc01d8039087a10ec1f8800d07de006c2198053014e028c1a580a113d6015428d86bb115a1a6416186ff01da2d44125801b07e210f401f803b00a6029c219803901460edc05089eb06960fbc35886e50d32213437f834d108201c2051c0a1007200fc21d851b0d7602d401d8053014e0fc41f7872d115a0b0c26f81a71cd5014e01f803907e200341f787f50e6e1cbc3928053014222b434c80a300aa02d46ab843b0866249436786d50a12030406983590192361c24a81291b3d034e49b8913127e249c18586a30a4a0502064ca3b0a4a288a060ca2706b224aa05ac187032624aa051c8e7007d017e8a7803b017a00fc01c872507e20fac0068055034e02844298d7908a636d2029c039007e1c94397873707e20fbc152869905d615140298495229d014e21d87ae807f003402a803f00720fc41f680b50146017c34d86b90d621af406087f50cc219a43c28052818307f413f803b00721db41619057053a48641a583710182064c1838781199e28cc03b91fc818329ec5398deb142d017e05181fd016a028401f803b0072008400688ad00be1fd416181f5018203242f686650c0e1d2c1a580d306f227840ec8779051200e405083f107de00ec01f80a300be1fd405386990dfe10ec05a88ad05860324332874b1c7e18541f583ed0162298c48d91f312be09e2069c03b01a61de453b8a1703ca0c0433f40d380762a0c583873d1475032601d87f507d60fb4023843100b21de455140c194e61de457d405f814200e445683f107d60fb433086670cd21e5c2dd80538bc6017c060805280bf0fb41f886610cd2178c1f580c900be07942188059152d0326268810280bf19a4333876d04fe00ec1f583ed1c6205ac023843100b2017c55181b107ad028e050803f007600e406488ad0146262442e80d28147028401c88ad00760fc41f5801508660fb414884b111e2455416187f50cce19a42dd841107d60fb4218805901462a8c0c189f10f5a114c31f8f7a819300fc01d80c913120a5c4de40c980721ac401f80c910be034e3fa86690211032605a80390d6200fc14b80c90fea1e044ec40c9807e0a5c3348102816b00ec53780b5030e24aa05ac03f0072)) (q (ReplayFast.packedGroup 6 0x49e2238e9a81cb195c201843100b2088412280e502423062072c147010f01fc3de40298cb601540348a4f08ca195c01491d5010e088402580c3153203941e882bd064e069c26b80aa818704fc6b34087805247540938e0b024e0154232861d009e2b4401491d50cae196c52780690096359c0438a9905fa39241e8812104420d2c0b586290bc2020c27b84f90e7e196478b8b471672030c5a086a508da2d22093c65b00524754093807f089202247064127a3aa051a044c73f0bd1021e0a58067000a2a6409283d107fa100426e92128053196c02a8a4f08ca195c014915b048a021c8ba80891d5a08840908117930e305a044c055149e1194014808722ea196c8ad8657022d021e044812a8053286432d865700aa012c0938ead010e05040148e48824f119430e804f15a2293c06e815902822b0408bc0dd048a088408b807f1c0238440938dfb065a305a08bc0dd048a395470181170289037606e8e9882b30244122822102b220440a3807f1666049c708415988ca18740278ad1029614142818067000a047478b813f9a8a01fc6aa40558cb6195c867915b23aa0b6c0ac840300b20574090843104420154724813f025a2cea0aec44722dd056632d8a19219d054611f8d1e829f03046eb414d889a37da0a4c337042212140408e0a8123390403f8df880533a1c0148090828f113470141459d3239549148e8e812b025470f80291c3102562f28e1f1c320254710414189f6035203ace9f00ea39c209fc60521e101568ad8ead00aa00240128e49027e0244743413f89f60532048c2af1d3e3a540488e5c827b0b4c36187390a3d04e606a84f9068e3ab46b38d631cba3a540538657065a08840908059026b10c461741338bc2045c7ee413182960682095c14b0cf5047630e8a890c76196408e412995f21a5c28386890b81049e1008dfe80cb03040328744824b014478c80bc82473fc474c40b381663ab2090c1211db102ce05990a52105048674f82011d0d047606087448233497475d4111835e043e011810988ee023a030c04f0c3a119456885a908de00dc2db863b00c20304083853b02122a32086c0d501ae1e3a084c1ad0afa177c65c81dc820b12cc3ae41038e2e265a07fc48907f503ee24f8a0d15922b4207bc23f24e103d64f384d50b5103c651a8037080246c47e640ef891a16a2076c44708923d5a075c0092329036e31080da807f00fc27940e181ea147a04ec449088e3af2001c029025a0abc00182af0139037e36091b881b713fc05e406f809a01ba06cc25518d902ce0598ea7076e3a62059c3b31cf1025e2268096807b00f4059400d801a070206bc00d039d031e00680c681ab003422d4089801a0222069c00d0375032e006881a8193003456e40c3801a4762060c00d0df502f60068444816f00348954023801a008a030c00d0c761bec03040b58a7200ea059c26114d1025e04b8dfc816309840df408d811a4002056cf83129d025e50c8096814f003422d84f709f23c5c03840a38e120d1a04cc029055e08b204bc4471cd902561578091822608b203bc00d146a119402783fd07f6169c22185a080e312448dc406f9212127c4b983f70c710196344850680c3076400581ad0d861a6202fc6c32351014e0068f5f103623a2023c39f05ce0c4c18d8d8b079900fe00681f303f2008a01dc00d13763cec3b3403980e63e9a016ce75015d008636a84e8803f0bac17983e080373b5c20f8ecc802b01e4714400d808e00fc3fa801b007600e400a800d09c213542718ab70eee2afc3c3905701f625744fa819d02f5003600a8047007e006c2a4803b00720fac1f6800d09ae139425881f50996081c09188e513222abc5538059050e17fc05b8607239e0794559400d802a011c01f87f5003600e41f5800d07da007c55b8a870eee2afc3c3905701f6257403289f4803f028400d803907d60fbc35d8517115a128c00f915b07d60fb413c803f0221007e023803f01221fd200ac47b008e00fc01687f50036017c03084e5099a014c00a82370eee2a6c1fa8af2802b017c01c801b00c2139402380a10042003400a801f0f0e415c456869b0d7a01bc54d895913e2286c185838d050a04f41ac852680df006c07d803920ae1e1c23d803f005a017c03084e5099a014c02383eb001a0fb41fa81d113fe01960bd85671316015402c865f219d014e05080390d7222b402980711545014e01c86b900a6180c30880ad0362011c01f87f507da1ddc5678a9b134a2bfc2358307050e04ac10584050cbe1fac768918f0e9e12aa030c05f008e00fc3fa801b00de132c04a806100ee23dc3bb88fe80c311ec023803f005a1fd40308065046e0fd43bb8a9a812b00fc00d803907de0fb437c892880ef011c050803f0fea00e435c88ad00ee024654d8777154501de01c86d501420fc41f786b90d321bfc02986030c2217b405681b1008e0c2401f87f500360fb403886c90eee269457f8a57031a0a1c10581e505461fac8e78173016625b429a84be80e300e435c80530c06184405088ad008e2c3c4d68b070d420a1c0614065808e0c2423d80a1007e00b43fa801b00720fac1f68af3152606343bb8059046e17b43c388ad12ce18bc032406f80be11ec02380a1007e00b400d803907e20fac1f783ed09de1b3c35884b103ea1a64456810f0de21bfc11b8307050e) (q (ReplayFast.packedGroup 6 0x433c558814b0c9a1a3c41f8339014e10a406941558cb605540a4415f8cb605240d3815d824e433a0a7c637029e002a0acc195022105560a590ce80cb052c0324139800e00640ec40c588e611bc2764023818a008a099cb9b17321dbc5cb41098266339c669835719c1037606e8b94801b013c006810901a9049e022845d22aa19340934135974a3ba45c94133974a2e0c1aa8b78810716bc5ba8b7f06a22dda031c083001e0afc03180a10cb604be22e861d023a04b678590ce82570ebc01d409596a616e404a412988720376597858b179d02ae06e8eac8107196c05580830156187432d800f006604740318659014204a40ed916101ce0672094c033003a06ac4b040ab80c6196c0558155219d02ae0078e650c3a196c019811d00c61964050812903b6458486780a108ba0114558864d07ba106c05584c1034d04a600e8a3882471b54777411d88ba3f9c0da411b8142117455880690c9a2bd208cc0450133026441f4111914e433a076c0691531034e7b38453221d029e0768e10810742f486740159d6e00540414095802a3ada041c5af16fa2ddc5bf8aad16e901e65b085bf169d0056772812f02363c82007c00f00523b2432b808323aa003c756808300f2196c30e899b1cba0484110804d161a028c4c38b3702260052037c7cf00dd01e603c8a19010501e60078118802b456c724400f8cae01e40148e850106475403c80290cb608847678e9d0402005403c80291abe3aac007882d0106050406a80a71cb6028c7498059065a04d203cc079010628642238e8280f3020c8ea8083001e196c30e899b01a6044403c82db22b60252088c083001e111c32d8e9b00623c42069c65b0c3a266c22e804522b6455412880d31432456c223815914323aa2069ce991caa3a3c720832d0352044c07c82288133130c20d400f8106475400740478e7618ea007c029001e011c74240918e120d0a023c0910cb6003c04c8e891d02387c73f80d31ca6196473e80471d19026600780830122196c069804d161a4724051865907ca3a347448e811ca639fc73e8719076a0cb4672863718e1024600780911c3e01e432d8e7e8123003c744882d0106196c73f80811cce0244018844f1d0502464198110801f020c8ea8029001e024471480790cb63a72048c0830cb6003c0148ecb1d3a3aac7498081012e456c4198e470132396a007c82d0c3a117432d8091023a06d4007815c823b02443ab809c8123020c048915908523bca048c0910cb60572048c083105a0134095811d00620444048411d810604ac8ad842d0cb604743d5812902450266096809882530564099411d825610b4041804d161a04a432d8221114e03f4022845d12922ac432c8ee100ca26ec326883f0836049c62784cf18a204742f78c4c825710b432d80831066286409587ab209e0804099c44f1d3504ae041804d161a229c419842d044203f432c8ee107ca15c46198b3f1876061c1a78e6a824f011409341119fce01140268b0d08ba456c789806905d20442093c83f0992106a08ecc3318aa314c628876f1c750246022845d00d2229c04781af018d020e041809100523b22041c6570105045e55a8b0c81070244705811d0106045c39f865b0bd20cda08bc0870122020c90181212406088406a80911d5a1f7c45380fd048a045a041c0911c160244041411d81223aec641809180520244704865b0239024632d90cf025602442238e071a8a20b406a84f909ee049a095c65b219e480c03f8146824f3c5c3f04091889a0242076c07f1d45024670680ed010e01144a781492392383c2a588a7029637ec09b84471c0e10a424c91a5045e0242007d1c508520014007852c81db03b432d8029023b01fc74e40ed8052382205bd1871c11023e23f806680ab131c47e40398072255c876403980723bdc03c8f44807301fc01c4029805201548b180638cb6052202ac0550052100c031865b0292023c08c814123aa04e2047c0290cb6015a031c029012e020432d81270052015e50c814880ab00a402a865b00ea38aa02ac0970102196c02b404784a60cb402a40298052458c076804714424312023c02901da011c11f81190052458c095865b0186012c32b8060808f03b408c80ed1d5a058409584650052458c32d804b00d2293c0618a9905d2013c32b84030c3a16a401b85b713ce00d4568811d08de03d47eb815f09b61fb4023814b00c604cc047803f016e0ce43f341618052458c70580ed889a00a48b180ed14421ef2076c02922c603b40958069149e00a4232804f105a458c32b84030c3a196c2d480370b6e279c01a8ad1018611bc54c806101ea3f5c26d82e9047e057c3f680470296018c347808f007e02dc19c8e10808f011c0d2415f88ca01a4527856f153104ae01480e5a2c6021e32d90ce80ab046c1b19259105100a60b58657080618a402a8465149e01a432d802901ca0d2c8ea822100b210c402580c315320bf41e88087024230e40958285183230ac31a86370ca230fc6228c470d4a11b2095d0e508a63d1a043c02901ca4754043865b01ca47540148e9b08a6380a072c0290cb6015452786570806088402c843101ca20cc8ba812b1d5a04844c38c2e8257049c09584471d5104ae8ad883302b2394c71e812b1cf905660ac84471d2105662238e45028b396409fc113013104ae089832d1705) (ReplayFast.packedGroup 6 0x1c024c0291abe043201dc0e5001d005606a8038801319640044013a2423d8c0398fc4801300a4003800f0012288432d8011086200ec30e80151d9e03dc009803908ca030c0a480ab1c123c2c30e800f01ee18ec0a080d5014604240e282bf1c722b52009c65b001200ec00a81530c3a18ec00780f7000e28842188012807f44847b1807f1d4d00ee8b1800e802b003c00380090cb600a401c85b50b4a03546af8a0c8013196c003800f0c3a002402484310b52462c00a86d10c92193c01d91b10ebe2a3200ac007001e012421880350c3a00243c6865b0c7608fc8c585a909ba125c07a8037002a00a4025805f22c2362c075924f007e00e40618e0901aa2ad407181290672448a025c1a70291012600789e70c3a00243c68007005216347044047801e08fc30e878d000e004e0088029002600e200fc31500590056003800f002a10c426d85a8802b054c007861d00121e34003865b0052005401c846500d2238c6c58934802f029c88f4015801e054c30e80090f1a001c008865b005200e42328015047e004e009823f01aa1c2407e83430a76362c520401582a6015400586e90059004620e89e700b1002600791630cb6003c2da85a50012004400780070b6e016421880290072030c0a48465051e03b491883d10027042405540118cb6001c014861d0072030c06a8ab50021002632d80090c9e1944867804f025601aa004c6350052001c32d800f0b6e002402c84310b6a169430e80390186052423280d5149e2ad40768011012a0aec1be401188ca23a4384834905de09c43ec4009801e458c32d8635001e16d420986cf000e1694014803901aa2ad403380a30156054c2098c6e800f195c00480072436032a006c7610a760c6c89b88c4800f003c32d800722c6012a003c65b0012003c30f845d0c3a007c024800f0012196c003861d001a1e340a4400d801e007c02340078012003c30e800d01ee196432d800700220b8c17683e08023003c004861d003e187c22e80110e721ca44f58a0d002e1a62008c0090ad6003c00f861f2025001e007800d0cb6001c17282ed00c6090409740078142003c00680630012196c32c87df08ba18742b58007038a041c0e381bd107a004c4018169005a00440d2903f137612a2003c009001a003c0318241003e196c0038739092601946b6801480cb1ba416086c4800f15ac007861d01ee007c30f8a0d161a001c00c848f03b60b3c72688c90349018e00780090c3a007c32d861f08ba18ec0508049a31627aa00fc2f300c5003600785b50012187c30e800d046a028408e801e801b0034024800905e6003c30f85b505da28345868019000e0b9432d848f0a762b82024c04900c7117430e82f71fce45f432d827280930024050865b001e011e2da861f003f2834031401790a6005c566400d801e002432d823d054e003403290ce801b003c00482a70e7e08fc2da87df0c3e11741c0800d05e60cf45068af123d900362b5873f0556147450682f91fce105426e8169034900260078009047e187c30e800d0cb6007c31d80a10e761cac0238049097a13f410c8a2d044a04e2023c61d001e08fc31d872b0e76028430f82eb0d3213f4031401f8cb600340078009003e011a024c11d0d31007e00f800e808f012c8678fe70219004622e8049082a0042006c00f22c6002432d804b008e003432c845d010e01140328761011d01967f3845d07a23c2a017c31b00590036007800d22c6196c0ae400d8012003c006801f805e23d2006c65b008e003432c801e80c718748c58a2c808f003c004823f0c3e1874028823d161a0474281850500962ad48f68046801b196c0078009047e196430e800d0c761cec395805500c62c342838473043203148b3815112ee458c00a4063800e006446081d90a7640fa006c633001e002411f865900c62c342da865b00ca00342dc806782a61bbc1be82e50e120d22032c00f22c6433a031c007003215343db405582a61ec4005402d8a76041c112913703d6195200fc7e51d4d00466b68f7d05f50026007916300110036328832b13750026007800d0b6a196c30f861d014218d43198009023a018c34780112352462c58680a300cd0046004800d001e16d432d8011059e070c0e9926105d20b94009918b0292069c0ce8b0d0a6205a2009c04f008a043c06a4011801a18cc31a865b231600b2004c6590cb6004400f865b0cb200440068635001e0f948b080092462433a004c009002500b658680a300a9004632d80111fce01b2008c00d0c6618d4050800f0cb600b4008801701162c348f6870900aa0afc00ac015219d015663780aa805b003c00680a10c6a196c22e8013057e0192009c033015e00b48a1804922ce0754009805480cf01e4055400980124402032c12d0291018e0288116802b117403389490235003632c865b08ba003c8c5800d0c6e03045868dd72192433c0a4806723920192006c65b0cb20034041853b22c2018c22e8629219e030c0a4804500ce2ac40348127120205ac0a586510d1e45d406e80148107238c10c84cf0091003632d918b0cb21174007814901a6053c0ac80d3001e117432d8149009600340058977062e048c096400d81a6196c03181550d1e044400780bf0682433c0558045001a020a0aac65b02aa0442069c15f0cb6044432d80630cb205241d083e1063e)))) (q (q (ReplayFast.packedGroup 6 0x14001807f000e00b46ff800b1c2211c4700400b888e001403f80230e22381a001c01122c6002c2238eb9002200c40028d5f04fe3a1400a8ecf044208040018ecb00de23d40388e471d56017c15786351829000e22380050016005476782011d72004401880071da23a4c0db87f90f7e1fa447a8eab22b6000c72340158016111c75c842f00230094005c0111432002c223800504fe45ba008c00b088e0042005c447001607fc005882d002a001c01885ab00310056005809d22c6111c0038ec5000a3a4412a801d1d7e011413f8e83045600542e3874f107e3b1c20e804322b647540108ea8803b111c00291c90085002e2238005006a002c0038447000a09fc01c400b888e002a00cc429234a12d424c804508be013c00c83fc801315ac8c0849501ce353401989cb0152067c454801d07420022011c02300fe026a010c8330041004e11984fb0476016c0808fff1fca0e9c1a180130d0a1a4408a84368047111c0024021800e1ccc2b68afd0a4210d4051894922aa00ec13a81f70212198c08c8430800b00140108a191d35008600281468033011c0114011a19e001600280111612112c7614011800a002e2268e06800b2864224800500160064003809f0022001c225804880331124002800b0032008404b81d71cf50086010802d889a3852010c449000a112c0058019014211340128e131c0228846ff826b1c1e00843328e110b9635143338e17238222043fb8be91c0a124402a4025889a3822010ca311bf50066016844b009202dc388844d007a37da005ca1900c1001650c84490142002c90181e9029a0184039845d000e10a424c8f1109221f8466b856b1462077c6fc8005004a11e40108e0f1bf637fc47e84191c0a021425d85bd22820abc08980cd0176050a005c0a108920184031800b005e0064027845f1fce016200cc01900c900be028800b80ca002c01780668017002c033c4591c6501966a28df7009e117c22580591c25018e050844900c2017422581e900e601447094061889a383202fc2d3093a037a008c94f000a01a432f84910ad6100452e8fd3149e22ec1368465009e2b4432a86610021016678884290fc2124423c85b32061015611c873f01c1002e215883f0baa117c0278fe700162b448d286270182101a028c4911e2210a43f0856b08f20142010c56b004217645128cde80a718ec21b812315d901462d185b30922008481a8f16807f00fc400404b8852008a01ece110b96108c01e8e00809338cc0398e12808f105401fc5b3007d004e1a187070025010621480fe807f2bb4092403b85a6489416583130d0a176a00bc74f002d008e20b888b004500e621488ec806b01fc709402f88522ac43f08a49107d00b671a8e14805312dc3b187030179007e13f8148803301f470e401784aa00560db87ff0c89004e048917500a202f2003c657000d004621a80b4801f13dc046400d8e8e014a005c42b087d00260638168800f19640079163002600a4003801f0012003c006865b0c6e16dc01b803511a6002c0ee831b0082041c29d8dd2801b00a4003801f0012004c05c800f001a1cfc32d86330c6e004421891611d9e32546108c90801b003c0148007003e0024043804f003218cc009865b08ca02e430e80110862005c31b801501aa035c02081070a76003402384fd007d00660038029003e00240438633001e004c32d8465009e187406a840d005e005631b800b06ea053a009c00f22c600a4003801f0012004c0438637001e196c0148007003e030c0304013802a00a4003801f00120064065804f01d2004a00cc65b002a118401d8029000e007c004800f0c3a00442188039009e006400b863701b602f427e802d020e14ec02080470d3246c42ef8a61197243248aa40478c6e1a1c4788c91192a17bc649404185d60bdc112403f8d3246c42ef8a611972432491e402d886215e44bb814914c248f200cc22713261ac40a880d70e8900560079163001e00fc510800f007e16a432d8029000e007c0048019047e2a1437e8014803300fc32d80190052001c01c8465001e196c0148007003e002430e853b00c240fc175802c807f00a4003801f001218dc32d8029000e007c0048019001e00fc4c98011086214ec64a8c81207e1ddc64c4019807600a4003801f0012003c30e86370016010423a8c5f008e458c00c40478e521cfc4b980f105d6151200cc65b0292003c0148007003e002431b804108ea00644f385a9010e119406a80c108de141c07a84dd026101060079163010e00ec00784650052001c00f80090c6e002c0a9897708623b3c2bc8a6122a900ee0148007003e18cc004401f905a3792004c659001e001c00f800908c2187432d803b01ae011c3c6863b047e45841f2804102ae159c91a8049086216a401b8035151a017c0d681da809308fc1f2916113ce0162023c0070092003a020c91d082621cc18f868723b61f6200fc6590012001c007861d0076007c218865b0b5216dc07a84dd0f1a3fdc0a4401f801e1874025878d0cb6052432d8055001e012c01d801f038a011a00fc00902ae196c29d84610c3a38dc2a38063003e0c54328804080c7003c8648fd080ab196c007861d00961e340a480090076012c007861d0f1a279c003805502a601666c88a610af245aa02ac03b0012012c0078d8b1fa1012e00780090076) (ReplayFast.packedGroup 5 0xd602e8019a2b6000e01c81b1069605ac03c802f0766000c045886105960b4c189883100920ba417286851272267c0b1806f0276020c5f8400380f200bc1d9803500c60abc08f8039069605ac00c80490006001c02c80d90079000e0d8909300da03441108003048e305200cc4fb16ee00641f290930ad220140364079807200d40318005069605ac03c80ad02b6117c00040798092029401e40759aee012201ac05d00c60abc08f8005007206c403a8b4d00f22ddc1db80350ad2064c5bd407983620d2c0b5828b15620004003824c80eb018c08f834b244a218416582d3062620c417286850a4215842b480350ece0edc099405d82d6052200ccd59010e01e2002c0050031009e3a78553004d012e2298010807300e4025809e8087199c01a403b805e010c01d404b9432026c0084009808a117c025400580ba025c02e8005001201c401c8075014f475403e4075961200bc03a915b0ad60d2c89f80a380c6012409f803c80f30f945bb4005804a0014051909100f1028e8b1805c813f113c036409788a2005203acb0900e9017600280108013113c004806c808710bc02185cb22b2090401e822b0049002604b8005800a002404d84f50ac245b40464005800a44d2004c00500ba018c1988009013502761b28034800b34e4047845300da0014044809a800b114c036808f000a16a4248809a800b009403e808f08a601b400380590136124404e83f90afe001401e409d8e22010c0038059085200ec058803c8137115c01c408f88b201c203dc07100f60162000c059000200ea005c00b011d025e50c80108123158427a84610a7e04144a2400f89f602f43118091001e256a04ac021035201a2009caa10025024624e85d680ef00dc03b408f83b22aa40ee408d88a601b2045c2d30d7a1b0c49640038006048203ac00300e9021e00180b28107000c4c3408180063a5a03fc0031acd01f60018eac80f3000c7b440738006408a038c0031db501be0018ed680db000c75d406b80064052034c0032005019e001902080cb000c812406380063922030c003204d017e0018fec80b7000c803405980063b7202ac0031fb9014600190448093000c72e40478006412a021c0031db100f60018e948077000c764403980063b5201ac0031dbd00ce0018e70805f000c74f402d800642ca012c0031d0d008e00190ae8043000c7fd401d8006431a00cc0031c5500560018a191d7500460018e0a801706b4064400594ea202c32040038896000c22380051d8601fc50c8e128007111c0028081012e000c8ea915b22c609fc50c916f1d0639147548833028a3a42001c447000a01fc7038175088e)) (q (ReplayFast.packedGroup 4 0x2e005800f19aa336c66e8cd90ede3b4a007c35f1a12343458a8ed30036024c3a78064801704d40998ed2801310bc0188005009a001c005804108be3f9c2148499055200fc004400b8016001c02c400b954200ea000c00b0002000c03e913b00b9002e0b581490002424c00a400182d6000c03e800123aa0522000c00b000a001c0b58001008a117c001807d047200e439f804f00fe028424384930192014c2bb80988017010c01c800300fa1cfc4968049000a001c0b5800108be08e402c804f0eda002c12f87d5002201bc014810b019d002e01c800300fa1cfc4968049000e01640318027127201ba001c00f005e002c0368003004a08cc025400f82d6002c0369093000600948b1801e8017028403f8005009e000c012800b08ca00e40038071003200bc51a8037092210042d38a0d0afe0d2c01a8063023e003c0248083010a015c3eb80f3010204dc0484057807221f4417862b0206027201ac00b0072001403f80a10006009451a8037092210042d38a0d00ee119402780fb099245b200cc003004a002c00380710466080a005c003004a00dc01c8a35000a013c03f80a1069605ac00c8233000201ec22f85a901de31742db8235001500660b58056800705ac00180050032004401a8079000e000424c808c80f3006402ec08f0021) (q (ReplayFast.packedGroup 3 0x1a001c003000f01b42298006800700f4001803903623534518807500c5001e0088005802a424c8ad91630009000e0018032800b00140048023014e002c028832d0226001c00e8b09005a03e484a4009807a0014053800b1612028c6bb8046800b00340058009014e017c0358069012a01540108be90ff21fa4584805b005601cc034800700ca2c2402d8005127a198c033801700c1003600180a6801700e4053834b0026029c1a584fb001644cc7ff400b800a20cc053834b001a456c8b184fb027a0024036892d001625ea006c83b0009002e26c84fb000e0d2c6ac84d509ae130404383e5234a002c0068f9f2115) (ReplayFast.packedGroup 1 0x201c40028202800300e400080251442001a000c0030072000403e80330112)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36881 : (runProg 6 (evenMask 217) (s36881,get4 s36881 0) p36881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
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
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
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
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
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
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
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
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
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
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h4 h8 h22 h38 h68 h78 h85 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36881 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3539,(R Z7216 u85 85),(R u1 Z9 1)⟩,⟨Z1002,Z4402,Z1002,Z1002⟩,⟨(R Z1763 u102 102),Z5275,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2667,(R (R (R Z6718 u4 4) u68 68) u85 85),Z2667,Z2667⟩⟩,⟨⟨(R u8 Z373 8),Z3820,Z7424,(R u8 Z373 8)⟩,⟨Z1206,Z4550,Z1206,Z1206⟩,⟨(R Z2140 u44 44),(R Z5454 u22 22),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2929 57),(R (R Z6795 u4 4) u68 68),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z666 u78 78),(R Z4122 u78 78),Z7722,(R Z666 u78 78)⟩,⟨(R u27 Z1396 27),Z4702,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2317 101),Z5691,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3142 121),Z6903,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u8 Z788 8),Z4264,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R Z1550 u78 78),(R Z5127 u78 78),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2544,Z6064,Z2544,Z2544⟩,⟨Z3283,Z7042,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3591,(R Z7267 u104 104),(R u65 Z33 65)⟩,⟨(R Z1038 u68 68),Z4438,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1821,(R Z5321 u22 22),Z1821,Z1821⟩,⟨(R u101 Z2734 101),(R (R (R Z6735 u4 4) u68 68) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z488,Z3862,(R Z7462 u104 104),Z488⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4586,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2162,(R Z5476 u22 22),Z2162,Z2162⟩,⟨(R u57 Z2949 57),(R (R Z6823 u4 4) u68 68),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z684,(R Z4154 u78 78),(R Z7775 u104 104),Z684⟩,⟨(R u91 Z1428 91),(R Z5063 u78 78),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2381 u78 78) u102 102),Z5778,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3181,Z6931,Z3181,Z3181⟩⟩,⟨⟨(R Z826 u78 78),Z4296,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u91 Z1585 91),(R Z5152 u78 78),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2570,Z6222,Z2570,Z2570⟩,⟨(R u120 Z3307 120),Z7092,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3656,Z7303,(R u65 Z125 65)⟩,⟨Z1140,Z4474,Z1140,Z1140⟩,⟨(R u101 Z1902 101),Z5377,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R (R Z2827 u39 39) u53 53) u56 56),(R (R Z6752 u4 4) u68 68),(R (R (R Z2827 u39 39) u53 53) u56 56),(R (R (R Z2827 u39 39) u53 53) u56 56)⟩⟩,⟨⟨(R u91 Z548 91),Z3884,(R Z7531 u104 104),(R u91 Z548 91)⟩,⟨Z1348,Z4622,Z1348,Z1348⟩,⟨(R u108 Z2250 108),(R Z5498 u22 22),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2981 121),(R (R Z6844 u4 4) u68 68),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z737,Z4190,Z737,Z737⟩,⟨(R Z1494 u85 85),(R Z5082 u78 78),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2431,Z5862,Z2431,Z2431⟩,⟨Z3205,(R Z6967 u85 85),Z3205,Z3205⟩⟩,⟨⟨Z914,(R Z4332 u22 22),Z914,Z914⟩,⟨Z1630,(R Z5176 u78 78),Z1630,Z1630⟩,⟨Z2591,Z6341,Z2591,Z2591⟩,⟨Z3425,Z7135,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z3757,Z7356,(R (R Z326 u5 5) u39 39)⟩,⟨Z1164,Z4514,Z1164,Z1164⟩,⟨(R u101 Z1998 101),(R Z5425 u22 22),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 Z2894 120),(R (R Z6774 u4 4) u68 68),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u108 Z595 108),Z4084,Z7638,(R u108 Z595 108)⟩,⟨(R u27 Z1377 27),Z4662,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2266 108),Z5615,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R Z3076 u44 44),(R (R Z6869 u4 4) u68 68),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z772,Z4226,Z772,Z772⟩,⟨(R Z1521 u22 22),(R (R Z5100 u22 22) u78 78),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u108 Z2462 108),(R (R (R Z5997 u4 4) u68 68) u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3257,Z7003,Z3257,Z3257⟩⟩,⟨⟨Z936,(R Z4368 u22 22),Z936,Z936⟩,⟨Z1654,(R Z5213 u22 22),Z1654,Z1654⟩,⟨Z2639,Z6556,Z2639,Z2639⟩,⟨Z3463,Z7184,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,Z7232,(R u65 Z21 65)⟩,⟨(R Z1012 u4 4),Z4414,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5283,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u120 Z2679 120),(R (R Z6722 u4 4) u68 68),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3824,Z7438,(R u65 Z437 65)⟩,⟨(R (R Z1223 u22 22) u56 56),Z4558,(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨(R u108 Z2145 108),(R Z5463 u22 22),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2933 121),(R (R Z6800 u4 4) u68 68),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z672,(R (R Z4130 u22 22) u78 78),Z7738,Z672⟩,⟨(R u27 Z1400 27),Z4722,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2329,Z5715,Z2329,Z2329⟩,⟨(R u121 Z3150 121),Z6911,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u8 Z792 8),Z4272,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u27 Z1554 27),(R Z5132 u78 78),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2553,Z6088,Z2553,Z2553⟩,⟨Z3294,Z7057,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3598,Z7278,(R u1 Z43 1)⟩,⟨(R (R Z1063 u5 5) u22 22),Z4446,(R (R Z1063 u5 5) u22 22),(R (R Z1063 u5 5) u22 22)⟩,⟨(R u108 Z1846 108),(R Z5326 u22 22),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2753,(R (R Z6739 u4 4) u68 68),Z2753,Z2753⟩⟩,⟨⟨(R Z507 u78 78),Z3868,Z7475,(R Z507 u78 78)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4594,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2188,(R Z5481 u22 22),Z2188,Z2188⟩,⟨(R u57 Z2953 57),(R (R Z6829 u4 4) u68 68),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z688,(R Z4162 u78 78),Z7847,Z688⟩,⟨Z1447,(R Z5067 u78 78),Z1447,Z1447⟩,⟨Z2392,Z5787,Z2392,Z2392⟩,⟨Z3192,Z6937,Z3192,Z3192⟩⟩,⟨⟨(R u1 Z836 1),Z4308,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u91 Z1592 91),(R Z5158 u78 78),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2578,Z6256,Z2578,Z2578⟩,⟨Z3313,Z7112,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3713,Z7333,(R u65 Z130 65)⟩,⟨(R Z1144 u85 85),Z4482,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u38 (R u37 Z1907 37) 38),Z5383,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨(R u120 Z2837 120),(R (R (R Z6756 u4 4) u68 68) u104 104),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u91 Z557 91),Z4054,Z7553,(R u91 Z557 91)⟩,⟨Z1353,Z4630,Z1353,Z1353⟩,⟨(R u108 Z2254 108),(R Z5507 u22 22),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z6848 u4 4) u68 68) u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z749,Z4198,Z749,Z749⟩,⟨(R Z1499 u85 85),(R Z5087 u78 78),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2435,(R (R Z5964 u4 4) u68 68),Z2435,Z2435⟩,⟨Z3209,Z6976,Z3209,Z3209⟩⟩,⟨⟨Z922,(R Z4340 u22 22),Z922,Z922⟩,⟨Z1636,(R Z5181 u78 78),Z1636,Z1636⟩,⟨Z2598,Z6454,Z2598,Z2598⟩,⟨Z3436,Z7158,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z349 u72 72),Z3763,(R Z7371 u104 104),(R Z349 u72 72)⟩,⟨Z1181,Z4522,Z1181,Z1181⟩,⟨Z2064,(R Z5431 u22 22),Z2064,Z2064⟩,⟨(R u120 Z2903 120),(R (R Z6781 u4 4) u68 68),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u108 Z607 108),Z4094,Z7649,(R u108 Z607 108)⟩,⟨(R u91 Z1381 91),Z4670,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2270 108),Z5671,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u108 Z3094 108),(R (R Z6877 u4 4) u68 68),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z776,Z4234,Z776,Z776⟩,⟨Z1528,(R Z5107 u78 78),Z1528,Z1528⟩,⟨(R u108 Z2473 108),(R (R Z6008 u4 4) u68 68),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3262,(R Z7013 u104 104),Z3262,Z3262⟩⟩,⟨⟨(R u91 Z964 91),Z4376,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1658,(R Z5217 u22 22),Z1658,Z1658⟩,⟨Z2645,Z6592,Z2645,Z2645⟩,⟨Z3491,Z7192,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,Z7244,(R u65 Z25 65)⟩,⟨Z1016,Z4422,Z1016,Z1016⟩,⟨Z1801,Z5312,Z1801,Z1801⟩,⟨(R u120 Z2686 120),(R (R Z6727 u4 4) u68 68),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z459,Z3835,Z7443,Z459⟩,⟨(R u120 Z1234 120),Z4566,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u108 Z2154 108),(R Z5467 u22 22),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2939 121),(R (R (R Z6808 u4 4) u68 68) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z676,(R Z4138 u78 78),(R Z7746 u104 104),Z676⟩,⟨(R u27 Z1404 27),Z4730,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u38 Z2346 38),Z5759,(R u38 Z2346 38),(R u38 Z2346 38)⟩,⟨Z3161,Z6917,Z3161,Z3161⟩⟩,⟨⟨Z796,Z4280,Z796,Z796⟩,⟨(R u27 Z1564 27),(R Z5137 u78 78),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2560,(R Z6140 u104 104),Z2560,Z2560⟩,⟨(R u120 Z3298 120),Z7071,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,Z7287,(R u65 Z68 65)⟩,⟨Z1132,Z4458,Z1132,Z1132⟩,⟨(R (R Z1867 u68 68) u104 104),Z5354,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2784,(R (R Z6744 u4 4) u68 68),Z2784,Z2784⟩⟩,⟨⟨(R Z511 u78 78),Z3876,Z7502,(R Z511 u78 78)⟩,⟨Z1327,Z4602,Z1327,Z1327⟩,⟨(R Z2195 u44 44),(R Z5488 u22 22),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2973 121),(R (R Z6834 u4 4) u68 68),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z692,(R Z4170 u78 78),Z692,Z692⟩,⟨Z1461,(R Z5072 u78 78),Z1461,Z1461⟩,⟨Z2412,Z5800,Z2412,Z2412⟩,⟨Z3197,Z6942,Z3197,Z3197⟩⟩,⟨⟨Z883,(R Z4316 u22 22),Z883,Z883⟩,⟨Z1606,(R Z5163 u78 78),Z1606,Z1606⟩,⟨Z2583,Z6304,Z2583,Z2583⟩,⟨Z3335,Z7122,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3719,Z7341,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1148,Z4492,Z1148,Z1148⟩,⟨(R u38 (R u37 Z1911 37) 38),Z5400,(R u38 (R u37 Z1911 37) 38),(R u38 (R u37 Z1911 37) 38)⟩,⟨(R u120 Z2841 120),(R (R Z6764 u4 4) u68 68),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z577,(R Z4064 u22 22),(R Z7588 u85 85),Z577⟩,⟨Z1357,Z4642,Z1357,Z1357⟩,⟨(R u108 Z2258 108),Z5550,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6854 u4 4) u68 68),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z755,Z4208,Z755,Z755⟩,⟨Z1504,(R (R Z5091 u22 22) u78 78),Z1504,Z1504⟩,⟨Z2444,(R (R Z5976 u4 4) u68 68),Z2444,Z2444⟩,⟨Z3220,Z6991,Z3220,Z3220⟩⟩,⟨⟨Z927,(R Z4348 u22 22),Z927,Z927⟩,⟨Z1644,(R Z5191 u78 78),Z1644,Z1644⟩,⟨Z2619,Z6496,Z2619,Z2619⟩,⟨Z3443,Z7173,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3783,Z7396,(R u8 Z356 8)⟩,⟨Z1194,Z4530,Z1194,Z1194⟩,⟨(R u121 Z2100 121),(R Z5443 u22 22),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 (R Z2909 u104 104) 120),(R (R (R Z6785 u4 4) u68 68) u104 104),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨Z621,Z4102,(R Z7661 u104 104),Z621⟩,⟨(R u91 Z1388 91),Z4682,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2274 108),Z5677,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3105,(R Z6888 u85 85),Z3105,Z3105⟩⟩,⟨⟨Z780,Z4248,Z780,Z780⟩,⟨Z1535,(R Z5113 u78 78),Z1535,Z1535⟩,⟨(R Z2485 u104 104),(R (R Z6020 u4 4) u68 68),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3267,Z7026,Z3267,Z3267⟩⟩,⟨⟨(R u91 Z973 91),Z4384,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5247,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2650,Z6692,Z2650,Z2650⟩,⟨Z3514,Z7197,Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3577,Z7253,(R u65 Z29 65)⟩,⟨Z1028,Z4430,Z1028,Z1028⟩,⟨Z1814,(R Z5317 u22 22),Z1814,Z1814⟩,⟨(R u120 Z2692 120),(R (R Z6731 u4 4) u68 68),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z478,Z3858,Z7448,Z478⟩,⟨(R u120 Z1242 120),Z4578,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u108 Z2158 108),(R Z5472 u22 22),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2945 121),(R (R Z6818 u4 4) u68 68),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z680,(R Z4146 u78 78),Z7762,Z680⟩,⟨(R u91 Z1424 91),(R Z5057 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2376 u102 102),Z5771,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3174,(R Z6924 u104 104),Z3174,Z3174⟩⟩,⟨⟨Z813,Z4288,Z813,Z813⟩,⟨(R u27 Z1571 27),(R Z5146 u78 78),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2565,Z6191,Z2565,Z2565⟩,⟨Z3303,Z7077,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3619,Z7298,(R Z87 u68 68)⟩,⟨Z1136,Z4466,Z1136,Z1136⟩,⟨(R u101 Z1897 101),Z5363,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2797,(R (R Z6748 u4 4) u68 68),Z2797,Z2797⟩⟩,⟨⟨(R u27 Z531 27),Z3880,(R Z7523 u104 104),(R u27 Z531 27)⟩,⟨Z1331,Z4614,Z1331,Z1331⟩,⟨(R u108 Z2203 108),(R Z5493 u22 22),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2977 121),(R (R Z6839 u4 4) u68 68),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z726,(R Z4182 u78 78),Z726,Z726⟩,⟨Z1473,(R Z5077 u78 78),Z1473,Z1473⟩,⟨Z2424,Z5829,Z2424,Z2424⟩,⟨Z3201,Z6949,Z3201,Z3201⟩⟩,⟨⟨(R Z908 u22 22),(R Z4324 u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1626,(R Z5171 u78 78),Z1626,Z1626⟩,⟨Z2587,Z6328,Z2587,Z2587⟩,⟨Z3384,(R Z7129 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z3752,Z7349,(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1158,Z4506,Z1158,Z1158⟩,⟨(R u38 (R u37 Z1915 37) 38),Z5405,(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R u120 Z2887 120),(R (R Z6769 u4 4) u68 68),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4074,(R Z7593 u85 85),(R (R Z589 u4 4) u44 44)⟩,⟨(R u27 Z1369 27),Z4650,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2262 108),Z5605,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3070,(R (R (R Z6859 u4 4) u68 68) u104 104),Z3070,Z3070⟩⟩,⟨⟨Z760,Z4216,Z760,Z760⟩,⟨Z1512,(R (R Z5095 u22 22) u78 78),Z1512,Z1512⟩,⟨(R Z2457 u44 44),(R (R Z5990 u4 4) u68 68),(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3234,Z6996,Z3234,Z3234⟩⟩,⟨⟨Z932,(R Z4360 u22 22),Z932,Z932⟩,⟨Z1650,Z5198,Z1650,Z1650⟩,⟨Z2626,Z6520,Z2626,Z2626⟩,⟨Z3449,Z7178,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u8 Z363 8),Z3789,(R Z7417 u85 85),(R u8 Z363 8)⟩,⟨(R Z1198 u85 85),Z4542,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2112,(R Z5448 u22 22),Z2112,Z2112⟩,⟨(R u57 Z2917 57),(R (R Z6790 u4 4) u68 68),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4114,Z7691,(R (R Z643 u5 5) u45 45)⟩,⟨(R u91 Z1392 91),Z4690,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2310 101),Z5686,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3132 121),Z6895,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z784,(R Z4256 u22 22),Z784,Z784⟩,⟨Z1544,(R Z5117 u78 78),Z1544,Z1544⟩,⟨(R u121 Z2529 121),Z6044,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3274,Z7031,Z3274,Z3274⟩⟩,⟨⟨(R u91 Z982 91),Z4394,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1759 u102 102),Z5251,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2657,(R (R Z6714 u4 4) u68 68),Z2657,Z2657⟩,⟨Z3521,Z7205,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3540,(R (R Z7219 u85 85) u104 104),(R u1 Z15 1)⟩,⟨Z1004,Z4404,Z1004,Z1004⟩,⟨Z1765,Z5276,Z1765,Z1765⟩,⟨(R u120 Z2674 120),(R (R Z6719 u4 4) u68 68),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R u1 Z408 1),Z3821,(R Z7426 u104 104),(R u1 Z408 1)⟩,⟨(R u8 Z1207 8),Z4552,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z2141 u44 44),(R Z5459 u22 22),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2930 121),(R (R Z6796 u4 4) u68 68),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z668 u78 78),(R Z4124 u78 78),(R Z7733 u104 104),(R Z668 u78 78)⟩,⟨(R u27 Z1397 27),Z4704,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2320 101),Z5692,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3143 121),Z6906,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z789,Z4266,Z789,Z789⟩,⟨(R Z1551 u78 78),(R Z5128 u78 78),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2545,(R Z6072 u104 104),Z2545,Z2545⟩,⟨Z3291,Z7043,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,(R Z7268 u104 104),(R u65 Z34 65)⟩,⟨(R Z1039 u68 68),Z4440,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1824,(R Z5322 u22 22),Z1824,Z1824⟩,⟨(R u101 Z2738 101),(R (R Z6736 u4 4) u68 68),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z499,Z3863,(R Z7464 u104 104),Z499⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4588,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2168,(R Z5478 u22 22),Z2168,Z2168⟩,⟨(R u57 Z2950 57),(R (R Z6825 u4 4) u68 68),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z685,(R Z4156 u78 78),Z7793,Z685⟩,⟨(R u91 Z1429 91),(R Z5064 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2382,Z5780,Z2382,Z2382⟩,⟨Z3183,(R Z6933 u85 85),Z3183,Z3183⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4302,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u91 Z1586 91),(R Z5154 u78 78),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2573,Z6224,Z2573,Z2573⟩,⟨(R u120 Z3308 120),(R Z7097 u85 85),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3707,Z7309,(R u65 Z126 65)⟩,⟨Z1141,Z4476,Z1141,Z1141⟩,⟨(R u101 Z1903 101),Z5379,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R Z6753 u4 4) u68 68),(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R (R Z2829 u39 39) u53 53) u56 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3885,Z7535,(R u91 Z550 91)⟩,⟨Z1350,Z4624,Z1350,Z1350⟩,⟨(R u108 Z2251 108),(R Z5500 u22 22),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2982 121),(R (R Z6845 u4 4) u68 68),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z739,Z4192,Z739,Z739⟩,⟨(R Z1495 u85 85),(R Z5083 u78 78),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2432,(R (R Z5954 u4 4) u68 68),Z2432,Z2432⟩,⟨Z3206,Z6972,Z3206,Z3206⟩⟩,⟨⟨Z918,(R Z4334 u22 22),Z918,Z918⟩,⟨Z1631,(R Z5177 u78 78),Z1631,Z1631⟩,⟨Z2592,Z6364,Z2592,Z2592⟩,⟨Z3432,(R Z7137 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z343,Z3758,Z7357,Z343⟩,⟨Z1167,Z4516,Z1167,Z1167⟩,⟨(R u101 Z1999 101),(R Z5428 u22 22),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 Z2896 120),(R (R Z6775 u4 4) u68 68),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u108 Z598 108),Z4086,Z7643,(R u108 Z598 108)⟩,⟨(R u91 Z1378 91),Z4664,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2267 108),Z5616,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R Z3077 u44 44),(R (R Z6870 u4 4) u68 68),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z773,Z4228,Z773,Z773⟩,⟨(R Z1524 u22 22),(R (R Z5101 u22 22) u78 78),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2465,(R (R (R Z5998 u4 4) u68 68) u104 104),Z2465,Z2465⟩,⟨Z3258,Z7008,Z3258,Z3258⟩⟩,⟨⟨(R u27 Z941 27),Z4370,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1655,(R Z5214 u22 22),Z1655,Z1655⟩,⟨Z2641,Z6564,Z2641,Z2641⟩,⟨Z3465,Z7185,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,Z7238,(R u65 Z22 65)⟩,⟨(R Z1013 u4 4),Z4416,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨Z1798,Z5290,Z1798,Z1798⟩,⟨(R u120 Z2680 120),(R (R (R Z6723 u4 4) u68 68) u104 104),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3825,Z7439,(R u65 Z441 65)⟩,⟨Z1229,Z4560,Z1229,Z1229⟩,⟨(R u108 Z2147 108),(R Z5464 u22 22),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2934 121),(R (R Z6802 u4 4) u68 68),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z673,(R (R Z4132 u22 22) u78 78),Z7739,Z673⟩,⟨(R u27 Z1401 27),Z4724,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2341,Z5716,Z2341,Z2341⟩,⟨Z3155,Z6913,Z3155,Z3155⟩⟩,⟨⟨Z793,Z4274,Z793,Z793⟩,⟨(R u27 Z1558 27),(R Z5133 u78 78),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2554,Z6109,Z2554,Z2554⟩,⟨(R u120 Z3295 120),Z7062,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3601,Z7279,(R u1 Z45 1)⟩,⟨(R (R (R Z1065 u5 5) u22 22) u53 53),Z4448,(R (R (R Z1065 u5 5) u22 22) u53 53),(R (R (R Z1065 u5 5) u22 22) u53 53)⟩,⟨Z1847,Z5330,Z1847,Z1847⟩,⟨(R (R (R Z2775 u22 22) u53 53) u56 56),(R (R (R Z6740 u4 4) u68 68) u104 104),(R (R (R Z2775 u22 22) u53 53) u56 56),(R (R (R Z2775 u22 22) u53 53) u56 56)⟩⟩,⟨⟨(R Z508 u78 78),Z3873,Z7477,(R Z508 u78 78)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4596,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2191 u44 44),(R Z5485 u22 22),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u57 Z2954 57),(R (R Z6830 u4 4) u68 68),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z689,(R Z4164 u78 78),Z689,Z689⟩,⟨Z1449,(R Z5068 u78 78),Z1449,Z1449⟩,⟨Z2401,Z5788,Z2401,Z2401⟩,⟨Z3193,(R Z6938 u104 104),Z3193,Z3193⟩⟩,⟨⟨(R u65 Z859 65),Z4310,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1596 91),(R Z5159 u78 78),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2579,Z6276,Z2579,Z2579⟩,⟨Z3326,Z7114,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3715,(R Z7335 u104 104),(R Z139 u68 68)⟩,⟨(R Z1145 u85 85),Z4486,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u38 (R u37 Z1908 37) 38),Z5388,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨(R u120 Z2838 120),(R (R Z6758 u4 4) u68 68),(R u120 Z2838 120),(R u120 Z2838 120)⟩⟩,⟨⟨Z560,Z4058,(R Z7568 u85 85),Z560⟩,⟨Z1354,Z4632,Z1354,Z1354⟩,⟨(R u108 Z2255 108),(R Z5508 u22 22),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6850 u4 4) u68 68),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z752,Z4202,Z752,Z752⟩,⟨Z1500,(R (R Z5088 u22 22) u78 78),Z1500,Z1500⟩,⟨Z2437,(R (R Z5969 u4 4) u68 68),Z2437,Z2437⟩,⟨Z3210,Z6982,Z3210,Z3210⟩⟩,⟨⟨Z923,(R Z4342 u22 22),Z923,Z923⟩,⟨Z1640,(R Z5182 u78 78),Z1640,Z1640⟩,⟨Z2600,Z6456,Z2600,Z2600⟩,⟨Z3437,Z7162,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z350 u72 72),Z3775,Z7383,(R Z350 u72 72)⟩,⟨Z1182,Z4524,Z1182,Z1182⟩,⟨(R u57 Z2067 57),(R Z5432 u22 22),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 (R Z2906 u104 104) 120),(R (R Z6782 u4 4) u68 68),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨(R u108 Z610 108),Z4096,Z7650,(R u108 Z610 108)⟩,⟨(R u91 Z1382 91),Z4672,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2271 108),Z5673,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3095 108),Z6884,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z777,Z4242,Z777,Z777⟩,⟨Z1530,(R Z5108 u78 78),Z1530,Z1530⟩,⟨(R u108 Z2474 108),(R (R Z6012 u4 4) u68 68),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3263,(R Z7014 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u91 Z967 91),Z4378,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5219 u22 22),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2646,(R Z6616 u104 104),Z2646,Z2646⟩,⟨Z3508,Z7193,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,Z7247,(R u65 Z26 65)⟩,⟨Z1019,Z4424,Z1019,Z1019⟩,⟨Z1811,(R Z5313 u22 22),Z1811,Z1811⟩,⟨Z2688,(R (R Z6728 u4 4) u68 68),Z2688,Z2688⟩⟩,⟨⟨Z471,Z3837,Z7444,Z471⟩,⟨(R u120 Z1236 120),Z4568,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u108 Z2155 108),(R Z5468 u22 22),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2940 121),(R (R (R Z6809 u4 4) u68 68) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z677,(R Z4140 u78 78),Z7755,Z677⟩,⟨(R u91 Z1421 91),Z4732,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2348,Z5760,Z2348,Z2348⟩,⟨Z3170,Z6921,Z3170,Z3170⟩⟩,⟨⟨(R u8 Z797 8),Z4282,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u27 Z1565 27),(R Z5138 u78 78),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2562,Z6152,Z2562,Z2562⟩,⟨(R u120 Z3299 120),Z7072,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,Z7295,(R u65 Z69 65)⟩,⟨Z1133,Z4460,Z1133,Z1133⟩,⟨(R u101 Z1894 101),Z5356,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 Z2790 120),(R (R Z6745 u4 4) u68 68),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z512,Z3877,(R Z7504 u104 104),Z512⟩,⟨Z1328,Z4604,Z1328,Z1328⟩,⟨(R u108 Z2197 108),(R Z5489 u22 22),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2974 121),(R (R Z6835 u4 4) u68 68),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z694,(R Z4172 u78 78),Z694,Z694⟩,⟨Z1467,(R (R Z5073 u22 22) u78 78),Z1467,Z1467⟩,⟨Z2414,Z5805,Z2414,Z2414⟩,⟨Z3198,Z6944,Z3198,Z3198⟩⟩,⟨⟨Z898,(R Z4318 u22 22),Z898,Z898⟩,⟨Z1620,(R Z5164 u78 78),Z1620,Z1620⟩,⟨Z2584,Z6308,Z2584,Z2584⟩,⟨Z3337,Z7124,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z247,Z3721,Z7343,Z247⟩,⟨Z1151,Z4494,Z1151,Z1151⟩,⟨(R u38 (R u37 Z1912 37) 38),Z5401,(R u38 (R u37 Z1912 37) 38),(R u38 (R u37 Z1912 37) 38)⟩,⟨Z2850,(R (R Z6765 u4 4) u68 68),Z2850,Z2850⟩⟩,⟨⟨(R Z586 u4 4),Z4066,(R (R Z7589 u85 85) u104 104),(R Z586 u4 4)⟩,⟨Z1358,Z4644,Z1358,Z1358⟩,⟨(R u108 Z2259 108),Z5588,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6855 u4 4) u68 68),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z757,Z4210,Z757,Z757⟩,⟨Z1506,(R (R Z5092 u22 22) u78 78),Z1506,Z1506⟩,⟨Z2445,(R (R Z5982 u4 4) u68 68),Z2445,Z2445⟩,⟨Z3221,Z6992,Z3221,Z3221⟩⟩,⟨⟨Z929,(R Z4350 u22 22),Z929,Z929⟩,⟨Z1646,(R Z5192 u78 78),Z1646,Z1646⟩,⟨Z2621,Z6510,Z2621,Z2621⟩,⟨Z3445,Z7174,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u8 Z357 8),Z3784,Z7400,(R u8 Z357 8)⟩,⟨(R Z1195 u85 85),Z4532,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2102 121),(R Z5444 u22 22),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 (R Z2910 u104 104) 120),(R (R Z6787 u4 4) u68 68),(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨(R Z639 u5 5),Z4104,(R Z7663 u104 104),(R Z639 u5 5)⟩,⟨(R u91 Z1389 91),Z4684,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2275 108),Z5678,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z3106 57),Z6889,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z781,Z4250,Z781,Z781⟩,⟨Z1537,(R Z5114 u78 78),Z1537,Z1537⟩,⟨Z2488,Z6032,Z2488,Z2488⟩,⟨Z3268,Z7027,Z3268,Z3268⟩⟩,⟨⟨(R u91 Z977 91),Z4386,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1712,Z5248,Z1712,Z1712⟩,⟨Z2651,Z6702,Z2651,Z2651⟩,⟨Z3515,Z7198,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3578,Z7259,(R u65 Z30 65)⟩,⟨Z1033,Z4432,Z1033,Z1033⟩,⟨Z1817,(R Z5318 u22 22),Z1817,Z1817⟩,⟨Z2697,(R (R Z6732 u4 4) u68 68),Z2697,Z2697⟩⟩,⟨⟨Z480,Z3859,Z7449,Z480⟩,⟨(R u120 Z1245 120),Z4580,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u108 Z2159 108),(R Z5473 u22 22),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z2946,(R (R Z6819 u4 4) u68 68),Z2946,Z2946⟩⟩,⟨⟨Z681,(R Z4148 u78 78),Z7763,Z681⟩,⟨(R u91 Z1425 91),(R (R Z5058 u22 22) u78 78),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2377 u78 78) u102 102),Z5773,(R (R Z2377 u78 78) u102 102),(R (R Z2377 u78 78) u102 102)⟩,⟨Z3178,Z6926,Z3178,Z3178⟩⟩,⟨⟨Z822,Z4290,Z822,Z822⟩,⟨(R u27 Z1572 27),(R Z5147 u78 78),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2566,Z6194,Z2566,Z2566⟩,⟨(R u120 Z3304 120),Z7078,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨Z88,Z3620,(R Z7299 u104 104),Z88⟩,⟨Z1137,Z4468,Z1137,Z1137⟩,⟨(R u101 Z1898 101),Z5366,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2804 u102 102),(R (R Z6749 u4 4) u68 68),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z534,Z3881,Z7525,Z534⟩,⟨Z1344,Z4616,Z1344,Z1344⟩,⟨(R u108 Z2205 108),(R Z5494 u22 22),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2978 121),(R (R (R Z6840 u4 4) u68 68) u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z728,(R Z4184 u78 78),Z728,Z728⟩,⟨Z1476,(R Z5078 u78 78),Z1476,Z1476⟩,⟨Z2427,Z5841,Z2427,Z2427⟩,⟨Z3202,Z6956,Z3202,Z3202⟩⟩,⟨⟨(R Z909 u22 22),(R Z4326 u22 22),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1627,(R Z5172 u78 78),Z1627,Z1627⟩,⟨Z2588,Z6332,Z2588,Z2588⟩,⟨Z3412,Z7131,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u102 102),Z3754,Z7350,(R (R Z298 u78 78) u102 102)⟩,⟨Z1160,Z4508,Z1160,Z1160⟩,⟨(R u101 Z1995 101),Z5409,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2889 120),(R (R Z6770 u4 4) u68 68),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4078,(R Z7595 u85 85),(R (R Z590 u4 4) u44 44)⟩,⟨(R u27 Z1372 27),Z4652,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2263 108),Z5606,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R Z3073 u44 44),(R (R (R Z6860 u4 4) u68 68) u104 104),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z764,Z4218,Z764,Z764⟩,⟨Z1513,(R (R Z5096 u22 22) u78 78),Z1513,Z1513⟩,⟨(R Z2458 u44 44),(R (R Z5992 u4 4) u68 68),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3236,Z6997,Z3236,Z3236⟩⟩,⟨⟨Z933,(R Z4362 u22 22),Z933,Z933⟩,⟨Z1651,Z5199,Z1651,Z1651⟩,⟨Z2627,(R Z6538 u104 104),Z2627,Z2627⟩,⟨Z3456,Z7179,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u8 Z367 8),Z3792,(R Z7418 u85 85),(R u8 Z367 8)⟩,⟨Z1199,Z4544,Z1199,Z1199⟩,⟨Z2117,(R Z5451 u22 22),Z2117,Z2117⟩,⟨(R u57 Z2918 57),(R (R Z6791 u4 4) u68 68),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z656,Z4116,Z7693,Z656⟩,⟨(R u91 Z1393 91),Z4692,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2311 101),Z5687,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3136 121),Z6897,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4258,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R Z1547 u78 78),(R Z5120 u78 78),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u121 Z2532 121),Z6048,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3276,Z7032,Z3276,Z3276⟩⟩,⟨⟨Z985,Z4396,Z985,Z985⟩,⟨(R Z1760 u102 102),Z5255,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2661,(R (R Z6715 u4 4) u68 68),Z2661,Z2661⟩,⟨Z3522,(R Z7207 u104 104),Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3545,Z7228,(R u65 Z19 65)⟩,⟨(R Z1010 u4 4),Z4410,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1773,Z5278,Z1773,Z1773⟩,⟨Z2675,(R (R Z6720 u4 4) u68 68),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z411 1),Z3822,Z7430,(R u1 Z411 1)⟩,⟨(R u8 Z1209 8),Z4554,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2143 u44 44),(R Z5461 u22 22),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2931 121),(R (R Z6797 u4 4) u68 68),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4126 u78 78),Z7735,(R Z669 u78 78)⟩,⟨(R u27 Z1398 27),Z4706,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2322 101),Z5705,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3144 121),Z6907,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z790,Z4268,Z790,Z790⟩,⟨(R Z1552 u78 78),(R Z5129 u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2547,Z6080,Z2547,Z2547⟩,⟨(R u120 Z3292 120),Z7047,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨Z35,Z3595,(R Z7270 u104 104),Z35⟩,⟨(R Z1040 u68 68),Z4442,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1830,(R Z5324 u22 22),Z1830,Z1830⟩,⟨(R u101 Z2740 101),(R (R Z6737 u4 4) u68 68),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z501,Z3864,(R Z7467 u104 104),Z501⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4590,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2170,(R Z5479 u22 22),Z2170,Z2170⟩,⟨(R u57 Z2951 57),(R (R Z6827 u4 4) u68 68),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z686,(R Z4158 u78 78),(R Z7804 u104 104),Z686⟩,⟨(R u91 Z1430 91),(R Z5065 u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2388,Z5782,Z2388,Z2388⟩,⟨Z3187,Z6935,Z3187,Z3187⟩⟩,⟨⟨(R Z828 u72 72),Z4304,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1590 91),(R Z5155 u78 78),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2574,Z6234,Z2574,Z2574⟩,⟨Z3309,Z7108,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3708,(R Z7312 u104 104),(R u65 Z127 65)⟩,⟨(R Z1142 u85 85),Z4478,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R u101 Z1904 101) u102 102),Z5380,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R Z6754 u4 4) u68 68),(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R (R Z2830 u39 39) u53 53) u56 56)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4050 u78 78),(R Z7542 u104 104),(R u91 Z554 91)⟩,⟨Z1351,Z4626,Z1351,Z1351⟩,⟨(R u108 Z2252 108),(R Z5501 u22 22),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z2998,(R (R Z6846 u4 4) u68 68),Z2998,Z2998⟩⟩,⟨⟨Z745,(R Z4194 u22 22),Z745,Z745⟩,⟨Z1496,(R Z5085 u78 78),Z1496,Z1496⟩,⟨Z2433,(R (R Z5956 u4 4) u68 68),Z2433,Z2433⟩,⟨Z3207,Z6973,Z3207,Z3207⟩⟩,⟨⟨Z920,(R Z4336 u22 22),Z920,Z920⟩,⟨Z1634,(R Z5178 u78 78),Z1634,Z1634⟩,⟨Z2593,(R Z6410 u85 85),Z2593,Z2593⟩,⟨Z3433,Z7144,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3760,Z7358,(R Z347 u72 72)⟩,⟨Z1173,Z4518,Z1173,Z1173⟩,⟨(R u101 Z2000 101),(R Z5429 u22 22),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 Z2898 120),(R (R Z6778 u4 4) u68 68),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z603,Z4088,(R Z7644 u104 104),Z603⟩,⟨(R u91 Z1379 91),Z4666,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2268 108),Z5661,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u108 Z3090 108),(R (R Z6873 u4 4) u68 68),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z774,Z4230,Z774,Z774⟩,⟨(R Z1526 u22 22),(R Z5103 u78 78),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u108 Z2467 108),(R (R (R Z5999 u4 4) u68 68) u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3259,(R Z7010 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u27 Z945 27),Z4372,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1656,(R Z5215 u22 22),Z1656,Z1656⟩,⟨Z2642,(R Z6570 u104 104),Z2642,Z2642⟩,⟨Z3488,Z7190,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3568,Z7239,(R u65 Z23 65)⟩,⟨(R Z1014 u4 4),Z4418,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1799,Z5301,Z1799,Z1799⟩,⟨(R u120 Z2684 120),(R (R Z6725 u4 4) u68 68),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3830,Z7440,(R u65 Z450 65)⟩,⟨(R u120 Z1231 120),Z4562,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2148,(R Z5465 u22 22),Z2148,Z2148⟩,⟨(R u121 Z2935 121),(R (R Z6805 u4 4) u68 68),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z674,(R Z4134 u78 78),(R Z7742 u104 104),Z674⟩,⟨(R u27 Z1402 27),Z4726,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2342,Z5752,Z2342,Z2342⟩,⟨Z3158,Z6914,Z3158,Z3158⟩⟩,⟨⟨(R u8 Z794 8),Z4276,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u27 Z1559 27),(R Z5135 u78 78),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2556,Z6124,Z2556,Z2556⟩,⟨Z3296,Z7066,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3602,Z7280,(R u65 Z66 65)⟩,⟨(R (R (R Z1066 u5 5) u22 22) u53 53),Z4450,(R (R (R Z1066 u5 5) u22 22) u53 53),(R (R (R Z1066 u5 5) u22 22) u53 53)⟩,⟨(R u108 Z1852 108),Z5341,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u120 Z2780 120),(R (R Z6742 u4 4) u68 68),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z509,Z3874,(R Z7491 u85 85),Z509⟩,⟨Z1307,Z4598,Z1307,Z1307⟩,⟨(R Z2193 u44 44),(R Z5486 u22 22),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2955 57),(R (R (R Z6831 u4 4) u68 68) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z690,(R Z4166 u78 78),Z690,Z690⟩,⟨Z1455,(R Z5070 u78 78),Z1455,Z1455⟩,⟨(R (R Z2404 u39 39) u45 45),Z5796,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3194,Z6940,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z866 65),Z4312,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1597 91),(R Z5160 u78 78),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2580,(R Z6297 u85 85),Z2580,Z2580⟩,⟨Z3331,Z7118,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3716,Z7337,(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1146 u85 85),Z4488,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u38 (R u37 Z1909 37) 38),Z5397,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨(R u120 Z2839 120),(R (R Z6759 u4 4) u68 68),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z565,Z4060,(R Z7572 u85 85),Z565⟩,⟨Z1355,Z4638,Z1355,Z1355⟩,⟨(R u108 Z2256 108),Z5525,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6851 u4 4) u68 68),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z753,Z4204,Z753,Z753⟩,⟨Z1501,(R (R Z5089 u22 22) u78 78),Z1501,Z1501⟩,⟨Z2438,(R (R Z5970 u4 4) u68 68),Z2438,Z2438⟩,⟨Z3211,Z6986,Z3211,Z3211⟩⟩,⟨⟨Z924,(R Z4344 u22 22),Z924,Z924⟩,⟨Z1641,(R Z5184 u78 78),Z1641,Z1641⟩,⟨Z2616,(R Z6464 u104 104),Z2616,Z2616⟩,⟨Z3439,Z7163,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z352,Z3776,Z7385,Z352⟩,⟨Z1184,Z4526,Z1184,Z1184⟩,⟨(R u121 Z2093 121),(R Z5438 u22 22),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2907 120),(R (R Z6783 u4 4) u68 68),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R Z612 u68 68),Z4098,(R Z7652 u104 104),(R Z612 u68 68)⟩,⟨(R u91 Z1383 91),Z4674,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2272 108),Z5674,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u108 Z3097 108),Z6885,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z778,Z4244,Z778,Z778⟩,⟨Z1531,(R Z5109 u78 78),Z1531,Z1531⟩,⟨Z2477,(R (R Z6014 u4 4) u68 68),Z2477,Z2477⟩,⟨Z3264,Z7022,Z3264,Z3264⟩⟩,⟨⟨(R u91 Z970 91),Z4380,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5220 u22 22),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2647,Z6660,Z2647,Z2647⟩,⟨Z3510,(R Z7194 u104 104),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,(R Z7249 u104 104),(R u65 Z27 65)⟩,⟨Z1022,Z4426,Z1022,Z1022⟩,⟨Z1812,(R Z5314 u22 22),Z1812,Z1812⟩,⟨(R u120 Z2690 120),(R (R Z6729 u4 4) u68 68),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z472,Z3841,(R Z7445 u104 104),Z472⟩,⟨Z1238,Z4570,Z1238,Z1238⟩,⟨(R u108 Z2156 108),(R Z5470 u22 22),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2941 121),(R (R (R (R Z6810 u4 4) u68 68) u85 85) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z678,(R Z4142 u78 78),Z7756,Z678⟩,⟨(R u91 Z1422 91),Z5010,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2356,Z5767,Z2356,Z2356⟩,⟨Z3172,Z6922,Z3172,Z3172⟩⟩,⟨⟨Z809,Z4284,Z809,Z809⟩,⟨(R u27 Z1566 27),(R Z5141 u78 78),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2563,Z6178,Z2563,Z2563⟩,⟨Z3300,(R Z7074 u104 104),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,Z7296,(R u65 Z70 65)⟩,⟨Z1134,Z4462,Z1134,Z1134⟩,⟨(R u101 Z1895 101),Z5361,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 Z2792 120),(R (R Z6746 u4 4) u68 68),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3878,Z7512,(R u27 Z518 27)⟩,⟨Z1329,Z4610,Z1329,Z1329⟩,⟨(R u108 Z2198 108),(R Z5491 u22 22),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2975 121),(R (R Z6836 u4 4) u68 68),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z695,(R Z4178 u78 78),Z695,Z695⟩,⟨Z1469,(R Z5074 u78 78),Z1469,Z1469⟩,⟨Z2415,Z5814,Z2415,Z2415⟩,⟨Z3199,Z6945,Z3199,Z3199⟩⟩,⟨⟨(R Z904 u22 22),(R Z4320 u22 22),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1621,(R Z5165 u78 78),Z1621,Z1621⟩,⟨Z2585,Z6312,Z2585,Z2585⟩,⟨Z3339,Z7127,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3722,Z7347,(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1152,Z4502,Z1152,Z1152⟩,⟨(R u38 (R u37 Z1913 37) 38),Z5402,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z2858,(R (R Z6767 u4 4) u68 68),Z2858,Z2858⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4070,(R Z7591 u85 85),(R (R Z587 u4 4) u44 44)⟩,⟨(R u27 Z1364 27),Z4646,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2260 108),Z5598,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z6857 u4 4) u68 68) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z758,Z4212,Z758,Z758⟩,⟨Z1507,(R (R Z5093 u22 22) u78 78),Z1507,Z1507⟩,⟨Z2449,(R (R Z5984 u4 4) u68 68),Z2449,Z2449⟩,⟨Z3232,(R Z6993 u104 104),Z3232,Z3232⟩⟩,⟨⟨Z930,(R Z4352 u22 22),Z930,Z930⟩,⟨Z1648,(R Z5193 u22 22),Z1648,Z1648⟩,⟨Z2623,Z6512,Z2623,Z2623⟩,⟨Z3446,Z7176,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3786,Z7401,(R u8 Z361 8)⟩,⟨(R Z1196 u85 85),Z4534,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2106 121),(R Z5445 u22 22),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 (R Z2911 u104 104) 120),(R (R Z6788 u4 4) u68 68),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4110,Z7673,(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1390 91),Z4686,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2304 101),Z5679,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3112 57),Z6891,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u8 Z782 8),Z4252,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1539,(R Z5115 u78 78),Z1539,Z1539⟩,⟨(R u57 Z2490 57),Z6038,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3270,Z7028,Z3270,Z3270⟩⟩,⟨⟨(R u91 Z979 91),Z4388,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1726,Z5249,Z1726,Z1726⟩,⟨Z2655,Z6704,Z2655,Z2655⟩,⟨Z3517,Z7201,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3579,Z7261,(R u65 Z31 65)⟩,⟨(R Z1036 u68 68),Z4434,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1818,(R Z5319 u22 22),Z1818,Z1818⟩,⟨(R u101 Z2729 101),(R (R Z6733 u4 4) u68 68),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z484,Z3860,Z7450,Z484⟩,⟨(R Z1248 u72 72),Z4582,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2160,(R Z5474 u22 22),Z2160,Z2160⟩,⟨(R u57 Z2947 57),(R (R Z6820 u4 4) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z682,(R Z4150 u78 78),Z7765,Z682⟩,⟨(R u91 Z1426 91),(R Z5059 u78 78),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2379 u78 78) u102 102),Z5774,(R (R Z2379 u78 78) u102 102),(R (R Z2379 u78 78) u102 102)⟩,⟨Z3179,Z6927,Z3179,Z3179⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4292,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R u91 Z1580 91),(R Z5150 u78 78),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2567,Z6196,Z2567,Z2567⟩,⟨(R u120 Z3305 120),Z7085,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3645,Z7301,(R u1 Z101 1)⟩,⟨Z1138,Z4470,Z1138,Z1138⟩,⟨(R u101 Z1899 101),Z5375,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2806,(R (R Z6750 u4 4) u68 68),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z541 91),Z3882,Z7527,(R u91 Z541 91)⟩,⟨Z1345,Z4618,Z1345,Z1345⟩,⟨Z2207,(R Z5496 u22 22),Z2207,Z2207⟩,⟨(R u121 Z2979 121),(R (R Z6842 u4 4) u68 68),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z731,(R Z4186 u78 78),Z731,Z731⟩,⟨Z1477,(R Z5079 u78 78),Z1477,Z1477⟩,⟨Z2429,Z5850,Z2429,Z2429⟩,⟨Z3203,Z6958,Z3203,Z3203⟩⟩,⟨⟨Z910,(R Z4328 u22 22),Z910,Z910⟩,⟨Z1628,(R Z5173 u78 78),Z1628,Z1628⟩,⟨Z2589,Z6336,Z2589,Z2589⟩,⟨Z3413,Z7133,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z300,Z3755,Z7352,Z300⟩,⟨Z1161,Z4510,Z1161,Z1161⟩,⟨(R u101 Z1996 101),Z5415,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 Z2890 120),(R (R (R Z6771 u4 4) u68 68) u104 104),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4080,(R Z7629 u85 85),(R (R Z591 u4 4) u44 44)⟩,⟨(R u27 Z1374 27),Z4654,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2264 108),Z5607,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3074,(R (R (R Z6861 u4 4) u68 68) u104 104),Z3074,Z3074⟩⟩,⟨⟨Z765,Z4220,Z765,Z765⟩,⟨Z1516,(R (R Z5097 u22 22) u78 78),Z1516,Z1516⟩,⟨(R Z2460 u44 44),(R (R Z5993 u4 4) u68 68),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3251,Z6999,Z3251,Z3251⟩⟩,⟨⟨Z934,(R Z4364 u22 22),Z934,Z934⟩,⟨Z1652,Z5206,Z1652,Z1652⟩,⟨Z2632,(R Z6540 u104 104),Z2632,Z2632⟩,⟨Z3460,(R Z7180 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u8 Z368 8),Z3816,(R Z7419 u85 85),(R u8 Z368 8)⟩,⟨(R Z1200 u85 85),Z4546,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2135,(R Z5452 u22 22),Z2135,Z2135⟩,⟨(R u57 Z2924 57),(R (R (R Z6793 u4 4) u68 68) u85 85),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z660,Z4118,Z7696,Z660⟩,⟨Z1394,Z4698,Z1394,Z1394⟩,⟨(R u101 Z2313 101),Z5688,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3137 121),Z6901,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u8 Z786 8),Z4260,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1548,(R Z5124 u78 78),Z1548,Z1548⟩,⟨Z2537,Z6056,Z2537,Z2537⟩,⟨Z3277,Z7037,Z3277,Z3277⟩⟩,⟨⟨Z989,Z4398,Z989,Z989⟩,⟨(R Z1761 u102 102),Z5256,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2662,(R (R Z6716 u4 4) u68 68),Z2662,Z2662⟩,⟨Z3524,Z7209,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3563,(R Z7230 u104 104),(R u65 Z20 65)⟩,⟨Z1011,Z4412,Z1011,Z1011⟩,⟨(R (R Z1786 u33 33) u39 39),Z5282,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u120 Z2678 120),(R (R Z6721 u4 4) u68 68),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3823,Z7434,(R u1 Z415 1)⟩,⟨(R u8 Z1218 8),Z4556,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u108 Z2144 108),(R Z5462 u22 22),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2932 121),(R (R (R Z6798 u4 4) u68 68) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z670,(R Z4128 u78 78),Z7737,Z670⟩,⟨(R u27 Z1399 27),Z4708,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2325,Z5706,Z2325,Z2325⟩,⟨(R u121 Z3149 121),(R Z6909 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u8 Z791 8),Z4270,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1553,(R Z5131 u78 78),Z1553,Z1553⟩,⟨Z2551,Z6084,Z2551,Z2551⟩,⟨Z3293,Z7056,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R Z7271 u104 104),(R u1 Z41 1)⟩,⟨(R Z1041 u68 68),Z4444,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R Z1842 u4 4) u44 44),(R Z5325 u22 22),(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨(R Z2748 u85 85),(R (R Z6738 u4 4) u68 68),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z506 u78 78),Z3866,Z7474,(R Z506 u78 78)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4592,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2181,(R Z5480 u22 22),Z2181,Z2181⟩,⟨(R u57 Z2952 57),(R (R Z6828 u4 4) u68 68),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z687,(R Z4160 u78 78),Z7836,Z687⟩,⟨Z1446,(R Z5066 u78 78),Z1446,Z1446⟩,⟨Z2389,Z5786,Z2389,Z2389⟩,⟨Z3188,Z6936,Z3188,Z3188⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4306,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R u91 Z1591 91),(R Z5156 u78 78),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2577,Z6254,Z2577,Z2577⟩,⟨(R u120 Z3310 120),Z7109,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3710,(R Z7330 u85 85),(R u65 Z129 65)⟩,⟨(R Z1143 u85 85),Z4480,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u38 (R u37 Z1906 37) 38),Z5381,(R u38 (R u37 Z1906 37) 38),(R u38 (R u37 Z1906 37) 38)⟩,⟨(R u120 Z2833 120),(R (R Z6755 u4 4) u68 68),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4052 u78 78),(R Z7544 u104 104),(R u91 Z555 91)⟩,⟨Z1352,Z4628,Z1352,Z1352⟩,⟨(R u108 Z2253 108),(R Z5506 u22 22),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6847 u4 4) u68 68),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z747,(R Z4196 u22 22),Z747,Z747⟩,⟨(R Z1498 u85 85),(R Z5086 u78 78),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2434,(R (R Z5963 u4 4) u68 68),Z2434,Z2434⟩,⟨Z3208,(R Z6974 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z921,(R Z4338 u22 22),Z921,Z921⟩,⟨Z1635,(R Z5180 u78 78),Z1635,Z1635⟩,⟨Z2594,(R Z6432 u85 85),Z2594,Z2594⟩,⟨Z3434,(R Z7148 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3762,Z7364,(R Z348 u72 72)⟩,⟨Z1180,Z4520,Z1180,Z1180⟩,⟨(R u8 Z2029 8),(R Z5430 u22 22),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u120 Z2900 120),(R (R Z6779 u4 4) u68 68),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u108 Z604 108),Z4090,Z7646,(R u108 Z604 108)⟩,⟨(R u91 Z1380 91),Z4668,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2269 108),Z5670,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3092 108),(R (R Z6874 u4 4) u68 68),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z775,Z4232,Z775,Z775⟩,⟨Z1527,(R Z5106 u78 78),Z1527,Z1527⟩,⟨(R u108 Z2468 108),(R (R (R Z6000 u4 4) u68 68) u104 104),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3260,(R Z7012 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u27 Z954 27),Z4374,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1657,(R Z5216 u22 22),Z1657,Z1657⟩,⟨Z2644,Z6584,Z2644,Z2644⟩,⟨Z3489,Z7191,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3569,Z7242,(R u65 Z24 65)⟩,⟨(R Z1015 u4 4),Z4420,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1800,Z5310,Z1800,Z1800⟩,⟨(R u120 Z2685 120),(R (R Z6726 u4 4) u68 68),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨Z455,Z3833,Z7442,Z455⟩,⟨Z1232,Z4564,Z1232,Z1232⟩,⟨Z2150,(R Z5466 u22 22),Z2150,Z2150⟩,⟨(R u121 Z2936 121),(R (R (R Z6806 u4 4) u68 68) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z675,(R Z4136 u78 78),(R Z7744 u104 104),Z675⟩,⟨(R u27 Z1403 27),Z4728,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2345,Z5758,Z2345,Z2345⟩,⟨Z3160,Z6916,Z3160,Z3160⟩⟩,⟨⟨(R u8 Z795 8),Z4278,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u27 Z1560 27),(R Z5136 u78 78),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2557,Z6130,Z2557,Z2557⟩,⟨Z3297,Z7067,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3603,Z7282,(R u65 Z67 65)⟩,⟨(R (R (R Z1067 u5 5) u22 22) u53 53),Z4452,(R (R (R Z1067 u5 5) u22 22) u53 53),(R (R (R Z1067 u5 5) u22 22) u53 53)⟩,⟨(R u108 Z1858 108),Z5353,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u120 Z2781 120),(R (R Z6743 u4 4) u68 68),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R Z510 u78 78),Z3875,(R (R Z7493 u85 85) u104 104),(R Z510 u78 78)⟩,⟨Z1324,Z4600,Z1324,Z1324⟩,⟨(R Z2194 u44 44),(R Z5487 u22 22),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2956 57),(R (R Z6833 u4 4) u68 68),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z691,(R Z4168 u78 78),Z691,Z691⟩,⟨Z1456,(R Z5071 u78 78),Z1456,Z1456⟩,⟨(R (R Z2406 u39 39) u45 45),Z5799,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3196,Z6941,Z3196,Z3196⟩⟩,⟨⟨(R Z878 u85 85),(R Z4314 u22 22),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1598 91),(R Z5162 u78 78),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2581,Z6301,Z2581,Z2581⟩,⟨Z3333,Z7119,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3718,Z7338,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1147,Z4490,Z1147,Z1147⟩,⟨(R u38 (R u37 Z1910 37) 38),Z5398,(R u38 (R u37 Z1910 37) 38),(R u38 (R u37 Z1910 37) 38)⟩,⟨(R u120 Z2840 120),(R (R Z6760 u4 4) u68 68),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z566,(R Z4062 u22 22),(R Z7573 u85 85),Z566⟩,⟨Z1356,Z4640,Z1356,Z1356⟩,⟨(R u108 Z2257 108),Z5529,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6852 u4 4) u68 68),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z754,Z4206,Z754,Z754⟩,⟨Z1503,(R (R Z5090 u22 22) u78 78),Z1503,Z1503⟩,⟨Z2443,(R (R Z5972 u4 4) u68 68),Z2443,Z2443⟩,⟨Z3219,Z6988,Z3219,Z3219⟩⟩,⟨⟨Z926,(R Z4346 u22 22),Z926,Z926⟩,⟨Z1642,(R Z5190 u78 78),Z1642,Z1642⟩,⟨Z2618,Z6480,Z2618,Z2618⟩,⟨Z3441,Z7167,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3780,Z7394,(R u8 Z355 8)⟩,⟨Z1193,Z4528,Z1193,Z1193⟩,⟨(R u121 Z2096 121),(R Z5441 u22 22),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 (R Z2908 u104 104) 120),(R (R Z6784 u4 4) u68 68),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨Z618,Z4100,Z7656,Z618⟩,⟨(R u91 Z1387 91),Z4676,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2273 108),Z5675,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3100,Z6886,Z3100,Z3100⟩⟩,⟨⟨(R u8 Z779 8),Z4246,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1533,(R Z5112 u78 78),Z1533,Z1533⟩,⟨(R u108 Z2480 108),(R (R Z6018 u4 4) u68 68),(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3265,Z7023,Z3265,Z3265⟩⟩,⟨⟨(R u91 Z971 91),Z4382,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5221 u22 22),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2649,Z6668,Z2649,Z2649⟩,⟨Z3512,Z7196,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,Z7251,(R u65 Z28 65)⟩,⟨Z1026,Z4428,Z1026,Z1026⟩,⟨Z1813,(R Z5315 u22 22),Z1813,Z1813⟩,⟨(R u120 Z2691 120),(R (R Z6730 u4 4) u68 68),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z475,Z3854,Z7447,Z475⟩,⟨(R u120 Z1240 120),Z4572,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u108 Z2157 108),(R Z5471 u22 22),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2942 121),(R (R (R Z6817 u4 4) u68 68) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z679,(R Z4144 u78 78),Z7759,Z679⟩,⟨(R u91 Z1423 91),Z5020,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2367,Z5768,Z2367,Z2367⟩,⟨Z3173,Z6923,Z3173,Z3173⟩⟩,⟨⟨Z810,Z4286,Z810,Z810⟩,⟨(R u27 Z1570 27),(R Z5145 u78 78),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2564,Z6180,Z2564,Z2564⟩,⟨(R u120 Z3301 120),Z7076,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,Z7297,(R u65 Z71 65)⟩,⟨Z1135,Z4464,Z1135,Z1135⟩,⟨(R u101 Z1896 101),Z5362,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 Z2794 120),(R (R Z6747 u4 4) u68 68),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3879,Z7516,(R u27 Z522 27)⟩,⟨Z1330,Z4612,Z1330,Z1330⟩,⟨(R u108 Z2201 108),(R Z5492 u22 22),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2976 121),(R (R Z6838 u4 4) u68 68),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z724,(R Z4180 u78 78),Z724,Z724⟩,⟨Z1470,(R Z5076 u78 78),Z1470,Z1470⟩,⟨Z2418,Z5816,Z2418,Z2418⟩,⟨Z3200,Z6948,Z3200,Z3200⟩⟩,⟨⟨(R Z906 u22 22),(R Z4322 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1622,(R Z5169 u78 78),Z1622,Z1622⟩,⟨Z2586,(R Z6320 u104 104),Z2586,Z2586⟩,⟨Z3341,Z7128,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),Z3724,Z7348,(R (R Z296 u72 72) u102 102)⟩,⟨Z1154,Z4504,Z1154,Z1154⟩,⟨(R u38 (R u37 Z1914 37) 38),Z5403,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨(R u120 Z2886 120),(R (R Z6768 u4 4) u68 68),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R Z588 u44 44),Z4072,(R Z7592 u85 85),(R Z588 u44 44)⟩,⟨(R u27 Z1365 27),Z4648,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2261 108),Z5603,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3052,(R (R (R Z6858 u4 4) u68 68) u104 104),Z3052,Z3052⟩⟩,⟨⟨Z759,Z4214,Z759,Z759⟩,⟨Z1510,(R (R Z5094 u22 22) u78 78),Z1510,Z1510⟩,⟨Z2451,(R (R Z5988 u4 4) u68 68),Z2451,Z2451⟩,⟨Z3233,Z6995,Z3233,Z3233⟩⟩,⟨⟨Z931,(R Z4358 u22 22),Z931,Z931⟩,⟨Z1649,Z5196,Z1649,Z1649⟩,⟨Z2624,Z6516,Z2624,Z2624⟩,⟨Z3447,Z7177,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u8 Z362 8),Z3787,Z7408,(R u8 Z362 8)⟩,⟨(R Z1197 u85 85),Z4536,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2109 121),(R Z5447 u22 22),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2916 57),(R (R Z6789 u4 4) u68 68),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4112,Z7688,(R (R Z642 u5 5) u45 45)⟩,⟨(R u91 Z1391 91),Z4688,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2307 101),Z5680,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3118 57),Z6892,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z783,(R Z4254 u22 22),Z783,Z783⟩,⟨Z1541,(R Z5116 u78 78),Z1541,Z1541⟩,⟨(R u121 Z2516 121),Z6040,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3271,Z7030,Z3271,Z3271⟩⟩,⟨⟨(R u91 Z980 91),Z4390,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1752,Z5250,Z1752,Z1752⟩,⟨Z2656,(R (R Z6713 u4 4) u68 68),Z2656,Z2656⟩,⟨Z3519,Z7204,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3589,(R Z7266 u104 104),(R u65 Z32 65)⟩,⟨Z1037,Z4436,Z1037,Z1037⟩,⟨Z1819,(R Z5320 u22 22),Z1819,Z1819⟩,⟨(R u101 Z2732 101),(R (R Z6734 u4 4) u68 68),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z485,Z3861,Z7455,Z485⟩,⟨Z1254,Z4584,Z1254,Z1254⟩,⟨Z2161,(R Z5475 u22 22),Z2161,Z2161⟩,⟨(R u57 Z2948 57),(R (R (R Z6821 u4 4) u68 68) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z683,(R Z4152 u78 78),(R Z7772 u104 104),Z683⟩,⟨(R u91 Z1427 91),(R Z5061 u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2380 u78 78) u102 102),Z5776,(R (R Z2380 u78 78) u102 102),(R (R Z2380 u78 78) u102 102)⟩,⟨Z3180,Z6928,Z3180,Z3180⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4294,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R u91 Z1584 91),(R Z5151 u78 78),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2568,Z6216,Z2568,Z2568⟩,⟨Z3306,Z7091,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3649,Z7302,(R u1 Z103 1)⟩,⟨Z1139,Z4472,Z1139,Z1139⟩,⟨(R u101 Z1901 101),Z5376,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2824,(R (R (R Z6751 u4 4) u68 68) u85 85),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z544 91),Z3883,Z7529,(R u91 Z544 91)⟩,⟨Z1347,Z4620,Z1347,Z1347⟩,⟨Z2222,(R Z5497 u22 22),Z2222,Z2222⟩,⟨(R u121 Z2980 121),(R (R Z6843 u4 4) u68 68),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z733,(R Z4188 u78 78),Z733,Z733⟩,⟨Z1483,(R Z5081 u78 78),Z1483,Z1483⟩,⟨Z2430,Z5854,Z2430,Z2430⟩,⟨Z3204,(R Z6961 u85 85),Z3204,Z3204⟩⟩,⟨⟨Z911,(R Z4330 u22 22),Z911,Z911⟩,⟨Z1629,(R Z5175 u78 78),Z1629,Z1629⟩,⟨Z2590,Z6340,Z2590,Z2590⟩,⟨Z3415,Z7134,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3756,(R Z7354 u104 104),(R u8 Z308 8)⟩,⟨Z1163,Z4512,Z1163,Z1163⟩,⟨(R u101 Z1997 101),Z5417,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 Z2892 120),(R (R Z6773 u4 4) u68 68),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z592,Z4082,Z7633,Z592⟩,⟨(R u27 Z1376 27),Z4656,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 Z2265 108),Z5612,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z3075 u44 44),(R (R (R Z6862 u4 4) u68 68) u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z771,Z4222,Z771,Z771⟩,⟨Z1519,(R (R Z5099 u22 22) u78 78),Z1519,Z1519⟩,⟨(R Z2461 u44 44),(R (R Z5996 u4 4) u68 68),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3252,(R Z7001 u104 104),Z3252,Z3252⟩⟩,⟨⟨Z935,(R Z4366 u22 22),Z935,Z935⟩,⟨Z1653,(R Z5212 u22 22),Z1653,Z1653⟩,⟨Z2633,Z6554,Z2633,Z2633⟩,⟨Z3462,Z7182,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u8 Z369 8),Z3818,(R Z7421 u85 85),(R u8 Z369 8)⟩,⟨Z1201,Z4548,Z1201,Z1201⟩,⟨(R Z2138 u44 44),(R Z5453 u22 22),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2926 57),(R (R Z6794 u4 4) u68 68),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z665 u78 78),Z4120,Z7720,(R Z665 u78 78)⟩,⟨(R u27 Z1395 27),Z4700,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2316 101),Z5690,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3138 121),Z6902,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z787,Z4262,Z787,Z787⟩,⟨(R Z1549 u78 78),(R Z5125 u78 78),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2541,Z6060,Z2541,Z2541⟩,⟨Z3280,Z7038,Z3280,Z3280⟩⟩,⟨⟨Z993,Z4400,Z993,Z993⟩,⟨Z1762,Z5257,Z1762,Z1762⟩,⟨Z2663,(R (R Z6717 u4 4) u68 68),Z2663,Z2663⟩,⟨Z3525,Z7211,Z3525,Z3525⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36881 ok36881)
