import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s23446 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 15704998060) (lf 9150449837458353291292) (lf 15704998060) (lf 15704998060)) (node (lf 1810637) (lf 8117459208518689669180) (lf 1810637) (lf 1810637)) (lf 16040714415)) (node (node (lf 918820095555379332) (lf 878300893853155356) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1387172460931514421) (lf 9371972933313251541088) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 52232641470535) (lf 140754200363192)) (node (node (lf 2080563207) (lf 878307492936286266) (lf 2080563207) (lf 2080563207)) (node (lf 35738221977645) (lf 8117234003248553295886) (lf 35738221977645) (lf 35738221977645)) (lf 140202699579551) (lf 70927023841377)) (node (node (lf 990878240020267148) (lf 864776900026302492) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806492703664571351088) (lf 120958090969136) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 66527500738601) (lf 3391797))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 12685025453) (lf 8265006128515753967656) (lf 12685025453) (lf 12685025453)) (node (lf 1827023) (lf 122059079008326) (lf 1827023) (lf 1827023)) (lf 17248886961)) (node (node (lf 927837191354318991) (lf 963877533244899358) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1515687) (lf 127552476479496) (lf 1515687) (lf 1515687)) (lf 14967087323) (lf 68727732019293)) (node (node (lf 101715094446217) (lf 1135014321366990912) (lf 101715094446217) (lf 101715094446217)) (node (lf 103916399599773) (lf 130851414065166) (lf 103916399599773) (lf 103916399599773)) (lf 6913040483) (lf 17249050873)) (node (node (lf 999886538786652302) (lf 864785696119324716) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1613893) (lf 129755526299716) (lf 1613893) (lf 1613893)) (lf 16712016073) (lf 3350935))) (node (node (node (lf 10134560903) (lf 107213659177000) (lf 10134560903) (lf 10134560903)) (node (lf 105015240155279) (lf 9150620980841263448104) (lf 105015240155279) (lf 105015240155279)) (node (lf 15101141137) (lf 140753058660456) (lf 15101141137) (lf 15101141137)) (lf 2007157)) (node (node (lf 10403111059) (lf 1144021519011135528) (lf 10403111059) (lf 10403111059)) (node (lf 8120639513) (lf 8117234002149041668108) (lf 8120639513) (lf 8120639513)) (lf 68725718556701) (lf 141304224719085)) (node (node (lf 102815008776339) (lf 1144030866671910996) (lf 102815008776339) (lf 102815008776339)) (node (lf 9298010295745849426076) (lf 140747421515796) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 130307766132933) (lf 3227913)) (node (node (lf 125356406571140) (lf 1135012668878323776) (lf 125356406571140) (lf 125356406571140)) (node (lf 127008023044231) (lf 127558113624156) (lf 127008023044231) (lf 127008023044231)) (lf 2056427) (lf 3342663))) (node (node (node (lf 92919001391241) (lf 878294296514854936) (lf 92919001391241) (lf 92919001391241)) (node (lf 106114751783081) (lf 9298276011418640646208) (lf 106114751783081) (lf 106114751783081)) (lf 12544308438262509879316) (lf 16980549845)) (node (node (lf 99516339658901) (lf 1008913530592428078) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819341499) (lf 103363488743436) (lf 12819341499) (lf 12819341499)) (lf 9298167940976408625308) (lf 2089087)) (node (node (lf 51129237020685) (lf 1135032463510175844) (lf 51129237020685) (lf 51129237020685)) (node (lf 17114341567) (lf 8707854076080038838292) (lf 17114341567) (lf 17114341567)) (lf 131407277777095) (lf 3490073)) (node (node (lf 10920940896786848227336) (lf 8265006119719660945432) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 13490495625) (lf 108863462883376) (lf 13490495625) (lf 13490495625)) (lf 16980484301) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 1597573) (lf 1597573)) (node (lf 59927477755949) (lf 8265105201110486532124) (lf 59927477755949) (lf 59927477755949)) (node (lf 15906480325) (lf 140750105870396) (lf 15906480325) (lf 15906480325)) (lf 17248936173)) (node (node (lf 1171471) (lf 954870333855924252) (lf 1171471) (lf 1171471)) (node (lf 12416622741) (lf 9150621013826612281444) (lf 12416622741) (lf 12416622741)) (lf 122609976533143) (lf 8523833403)) (node (node (lf 10268893319) (lf 1008913531397734458) (lf 10268893319) (lf 10268893319)) (node (lf 68723839311917) (lf 107761669537806) (lf 68723839311917) (lf 68723839311917)) (lf 9371954918371161129118) (lf 70927023611969)) (node (node (lf 1302559) (lf 1026906486611935260) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595545776) (lf 107764756545596) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 15638257893) (lf 3522869))) (node (node (node (lf 1155205) (lf 3441021) (lf 1155205) (lf 1155205)) (node (lf 12684992653) (lf 9371810772940340330536) (lf 12684992653) (lf 12684992653)) (node (lf 16040714439) (lf 140750776959046) (lf 16040714439) (lf 16040714439)) (lf 1007733)) (node (node (lf 97316511015049) (lf 1135014319085289502) (lf 97316511015049) (lf 97316511015049)) (node (lf 1368215) (lf 103363220307976) (lf 1368215) (lf 1368215)) (lf 14967070931) (lf 70926889361469)) (node (node (lf 101165338640520) (lf 1008916280780783688) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115557138589) (lf 84672327663636) (lf 106115557138589) (lf 106115557138589)) (lf 1053968771944571074) (lf 17249050817)) (node (node (lf 8191210140077751713934) (lf 1116987275252531244) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953868501719538221060) (lf 120959567364166) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1925227) (lf 3522881))) (node (node (node (lf 11208351879) (lf 107214867136570) (lf 11208351879) (lf 11208351879)) (node (lf 16040583343) (lf 9371846803936382615596) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 8707908159957497610334) (lf 5839167571) (lf 5839167571)) (lf 8121131061)) (node (node (lf 29139004497941) (lf 900827139401121836) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622837) (lf 84671790792716) (lf 16711622837) (lf 16711622837)) (lf 123709890978005) (lf 141304224653501)) (node (node (lf 981871590655615122) (lf 1117010368419266646) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362592303) (lf 8117414150532183326740) (lf 4362592303) (lf 4362592303)) (lf 15638241477) (lf 3244301)) (node (node (lf 11745435815) (lf 1144024266179592264) (lf 11745435815) (lf 11745435815)) (node (lf 8486466157489704943750) (lf 127558247841886) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 68726792478765) (lf 3342667))) (node (node (node (lf 7379454317793297612932) (lf 878307490654584856) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12953460911) (lf 9371909869724328706120) (lf 12953460911) (lf 12953460911)) (lf 117112149942421) (lf 16443416757)) (node (node (lf 117110136316053) (lf 1135014320159031342) (lf 117110136316053) (lf 117110136316053)) (node (lf 16845856923) (lf 8117450174931155845132) (lf 16845856923) (lf 16845856923)) (lf 53332690001951) (lf 14093889002893577273406)) (node (node (lf 10478164998020038606860) (lf 1144040762276560998) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819226783) (lf 120956614574106) (lf 12819226783) (lf 12819226783)) (lf 1071984270166999206) (lf 3277083)) (node (node (lf 11879653513) (lf 9150593950447406153752) (lf 11879653513) (lf 11879653513)) (node (lf 12175328519692063621130) (lf 127555160834096) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 1957999) (lf 3359079)))) (node (node (node (node (lf 106662426886276) (lf 3375481) (lf 106662426886276) (lf 106662426886276)) (node (lf 12685025453) (lf 9298167905236374257692) (lf 12685025453) (lf 12685025453)) (node (lf 15906480269) (lf 122058944790596) (lf 15906480269) (lf 15906480269)) (lf 2105583)) (node (node (lf 9961593105863866925062) (lf 1135014318951071772) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 134702859460757) (lf 7305577260705321746440) (lf 134702859460757) (lf 134702859460757)) (lf 122060220711062) (lf 16980598971)) (node (node (lf 10671546503) (lf 1144021520219095098) (lf 10671546503) (lf 10671546503)) (node (lf 95509714830349899919622172) (lf 127552879132686) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 70925010329693) (lf 70926620958785)) (node (node (lf 10551960982613777367054) (lf 1144000076923781148) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1153027620096901296) (lf 127555966140476) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 15638257865) (lf 3473719))) (node (node (node (lf 1613957) (lf 3408255) (lf 1613957) (lf 1613957)) (node (lf 1433647) (lf 9371846801737359360040) (lf 1433647) (lf 1433647)) (node (lf 16040714383) (lf 129757136912476) (lf 16040714383) (lf 16040714383)) (lf 1666398940121808978)) (node (node (lf 9731940489) (lf 878307491728326696) (lf 9731940489) (lf 9731940489)) (node (lf 3825639465) (lf 122054918258696) (lf 3825639465) (lf 3825639465)) (lf 16846119067) (lf 114852675792889672121417788)) (node (node (lf 50029859676187) (lf 1135017070347386952) (lf 50029859676187) (lf 50029859676187)) (node (lf 103915996946589) (lf 96766955749396) (lf 103915996946589) (lf 103915996946589)) (lf 64328745918533) (lf 9482770506747171569856)) (node (node (lf 12148088965) (lf 864790094165835828) (lf 12148088965) (lf 12148088965)) (node (lf 125908377247941) (lf 130855172161606) (lf 125908377247941) (lf 125908377247941)) (lf 16040960235) (lf 3227973))) (node (node (node (lf 7305658333200028598407) (lf 117660831580246) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1450033) (lf 9371846811632964010042) (lf 1450033) (lf 1450033)) (lf 14698602707) (lf 7852564565)) (node (node (lf 83418980732527781374738436) (lf 1035935128222482476) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416524441) (lf 108861046964236) (lf 12416524441) (lf 12416524441)) (lf 123709890928797) (lf 139104664395965)) (node (node (lf 1286173) (lf 1035951072684589152) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 8117459186528457113620) (lf 4228341791) (lf 4228341791)) (lf 16443547845) (lf 3162383)) (node (node (lf 15503515783) (lf 1035945571703898198) (lf 15503515783) (lf 15503515783)) (node (lf 57729259986953) (lf 140753058660456) (lf 57729259986953) (lf 57729259986953)) (lf 1639378441399517228) (lf 3359063))) (node (node (node (lf 122891) (lf 1026927927625547800) (lf 122891) (lf 122891)) (node (lf 12953460909) (lf 8486529204579442917448) (lf 12953460909) (lf 12953460909)) (lf 134704470204565) (lf 13872528070710125199416)) (node (node (lf 7822230220957885309074) (lf 900827139937992756) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35738222026797) (lf 120955675049996) (lf 35738222026797) (lf 35738222026797)) (lf 69825364418591) (lf 140203773386943)) (node (node (lf 103914386186381) (lf 702645114417414168) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738356260913) (lf 103364428267546) (lf 35738356260913) (lf 35738356260913)) (lf 1908841) (lf 3408169)) (node (node (lf 15637749897) (lf 9372062965723380514840) (lf 15637749897) (lf 15637749897)) (node (lf 1695939) (lf 8560289146082511536176) (lf 1695939) (lf 1695939)) (lf 13503516619794991923246) (lf 3539303)))) (node (node (node (node (lf 1409392645) (lf 3473785) (lf 1409392645) (lf 1409392645)) (node (lf 1941677) (lf 9372062967922403770396) (lf 1941677) (lf 1941677)) (node (lf 7449862223) (lf 140750642741316) (lf 7449862223) (lf 7449862223)) (lf 15906709681)) (node (node (lf 96216999387271) (lf 878300893987373086) (lf 96216999387271) (lf 96216999387271)) (node (lf 516135) (lf 103363220307976) (lf 516135) (lf 516135)) (lf 6241869851) (lf 16846119099)) (node (node (lf 1253401) (lf 1008913531800387648) (lf 1253401) (lf 1253401)) (node (lf 139101174472891) (lf 8117450176030667472910) (lf 139101174472891) (lf 139101174472891)) (lf 15101321437) (lf 141304359002337)) (node (node (lf 122608365592731) (lf 900812294115098664) (lf 122608365592731) (lf 122608365592731)) (node (lf 1614019) (lf 1605700) (lf 1614019) (lf 1614019)) (lf 15638241481) (lf 3391803))) (node (node (node (lf 4764803079) (lf 117660831105035) (lf 4764803079) (lf 4764803079)) (node (lf 12819243183) (lf 9298167911833444024360) (lf 12819243183) (lf 12819243183)) (node (lf 1679561) (lf 129757271130206) (lf 1679561) (lf 1679561)) (lf 2056419)) (node (node (lf 1812111379) (lf 1026927928699289640) (lf 1812111379) (lf 1812111379)) (node (lf 4362543129) (lf 81373255860236) (lf 4362543129) (lf 4362543129)) (lf 68725718605853) (lf 141304224768189)) (node (node (lf 85232590957989897410068490) (lf 1026937276360065108) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7084401006900703232156) (lf 1212436) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 15638241507) (lf 3547567)) (node (node (lf 98967590600836) (lf 1135009370343440442) (lf 98967590600836) (lf 98967590600836)) (node (lf 56630687899719) (lf 1933420) (lf 56630687899719) (lf 56630687899719)) (lf 16040943843) (lf 3162439))) (node (node (node (lf 9740205152082650513412) (lf 136352529252472) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 35737416605737) (lf 9371846814931498893376) (lf 35737416605737) (lf 35737416605737)) (lf 1744981) (lf 16712114405)) (node (node (lf 99516339626131) (lf 878304193596047406) (lf 99516339626131) (lf 99516339626131)) (node (lf 1531963) (lf 127552744914956) (lf 1531963) (lf 1531963)) (lf 8265136760400524181660) (lf 9445872513900345000124)) (node (node (lf 33537051025421) (lf 1144037459110920259) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341855) (lf 127553281785876) (lf 8523341855) (lf 8523341855)) (lf 13208364209916567371814) (lf 3326223)) (node (node (lf 57727649128457) (lf 1117019161089736806) (lf 57727649128457) (lf 57727649128457)) (node (lf 15638012103) (lf 7305793455477668479024) (lf 15638012103) (lf 15638012103)) (lf 16980484331) (lf 3342685))) (node (node (node (lf 1206988890263601156) (lf 1144021517937393688) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12953460881) (lf 9371981927318366765128) (lf 12953460881) (lf 12953460881)) (lf 1098995421161226388) (lf 140754200461544)) (node (node (lf 1237015) (lf 1035935128759353396) (lf 1237015) (lf 1237015)) (node (lf 33539064504349) (lf 140746884644876) (lf 33539064504349) (lf 33539064504349)) (lf 123710025162911) (lf 1153061708313116862)) (node (node (lf 121506572181645) (lf 711654512695427100) (lf 121506572181645) (lf 121506572181645)) (node (lf 96718788228421268288241712) (lf 129752707727386) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 66527500755017) (lf 3178801)) (node (node (lf 15772115117) (lf 8264898035527627112476) (lf 15772115117) (lf 15772115117)) (node (lf 1925315) (lf 8560172059089269456956) (lf 1925315) (lf 1925315)) (lf 17114718439) (lf 3244397))))) (node (node (node (node (node (lf 155655) (lf 3309935) (lf 155655) (lf 155655)) (node (lf 15704998062) (lf 9371810766343270563868) (lf 15704998062) (lf 15704998062)) (node (lf 1941709) (lf 120958896275516) (lf 1941709) (lf 1941709)) (lf 140203773452463)) (node (node (lf 918828891648401540) (lf 878304192388087836) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11363716799950966136852) (lf 9298276029010826690656) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 1540282755446358038) (lf 2056315)) (node (node (lf 5838725143) (lf 900827140340645946) (lf 5838725143) (lf 5838725143)) (node (lf 35738221977629) (lf 84671925010446) (lf 35738221977629) (lf 35738221977629)) (lf 9371954918371161194702) (lf 70927023841345)) (node (node (lf 990895282651873428) (lf 900805697045331996) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 141300197744829) (lf 122057602613296) (lf 141300197744829) (lf 141300197744829)) (lf 57731139051561) (lf 3424565))) (node (node (node (lf 1122437) (lf 3375485) (lf 1122437) (lf 1122437)) (node (lf 11879686285) (lf 8412580081105698816040) (lf 11879686285) (lf 11879686285)) (node (lf 1958095) (lf 127556637229126) (lf 1958095) (lf 1958095)) (lf 1908913)) (node (node (lf 927837191354310790) (lf 1008913529518686238) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1515671) (lf 140746616209416) (lf 1515671) (lf 1515671)) (lf 14832853203) (lf 70926889558109)) (node (node (lf 828746454143238280) (lf 1144021520621748288) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 139100906021037) (lf 8560280120191559106574) (lf 139100906021037) (lf 139100906021037)) (lf 15504023779) (lf 141304224751841)) (node (node (lf 999903581552459926) (lf 900814493138354220) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 55531042054213) (lf 130855037943876) (lf 55531042054213) (lf 55531042054213)) (lf 16712016041) (lf 3375425))) (node (node (node (lf 11208302727) (lf 107213927612460) (lf 11208302727) (lf 11208302727)) (node (lf 11745419407) (lf 9298275998224501112872) (lf 11745419407) (lf 11745419407)) (node (lf 1646737) (lf 130857722298476) (lf 1646737) (lf 1646737)) (lf 8389599349)) (node (node (lf 14161240211) (lf 878300894926897196) (lf 14161240211) (lf 14161240211)) (node (lf 12953526453) (lf 8559955859918876213260) (lf 12953526453) (lf 12953526453)) (lf 12839366271999406669852) (lf 141304224719069)) (node (node (lf 120407194820755) (lf 1008923977362178134) (lf 120407194820755) (lf 120407194820755)) (node (lf 9298023808193998979228) (lf 96766955749396) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 15906709733) (lf 3326217)) (node (node (lf 3154452519) (lf 1144019868133081152) (lf 3154452519) (lf 3154452519)) (node (lf 8486466157489772093634) (lf 129757136912476) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1941613) (lf 3162443))) (node (node (node (lf 6198790635083801870468) (lf 878296495538143256) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318524493969) (lf 9372062987713613070400) (lf 97318524493969) (lf 97318524493969)) (lf 12544308438262509764628) (lf 16980549813)) (node (node (lf 117108525703317) (lf 1026927929101942830) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685107355) (lf 8117414146134136815628) (lf 12685107355) (lf 12685107355)) (lf 1826911) (lf 70927023726687)) (node (node (lf 51131384569877) (lf 1144039662764933220) (lf 51131384569877) (lf 51131384569877)) (node (lf 12819325103) (lf 103364428267546) (lf 12819325103) (lf 12819325103)) (lf 128108608413863) (lf 3522841)) (node (node (lf 11879653543) (lf 9298023787849274884120) (lf 11879653543) (lf 11879653543)) (node (lf 15638012041) (lf 8560181059691454447664) (lf 15638012041) (lf 15638012041)) (lf 16980484269) (lf 3391845)))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (node (lf 59926672416781) (lf 8412724189696705167388) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758931085) (lf 108864805060676) (lf 13758931085) (lf 13758931085)) (lf 1958125)) (node (node (lf 25840603750407) (lf 1008913529384468508) (lf 25840603750407) (lf 25840603750407)) (node (lf 16443187381) (lf 9372081032898448162936) (lf 16443187381) (lf 16443187381)) (lf 122060220809414) (lf 17114833147)) (node (node (lf 14429659287) (lf 1026927929907249210) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311901) (lf 1163278) (lf 68723839311901) (lf 68723839311901)) (lf 9371954918370892693662) (lf 70926889590881)) (node (node (lf 52228882915343) (lf 1035913685866692636) (lf 52228882915343) (lf 52228882915343)) (node (lf 1153027620231151800) (lf 108864268189756) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 136904835916005) (lf 3359031))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (node (lf 15906349229) (lf 8412616109902717845544) (lf 15906349229) (lf 15906349229)) (node (lf 13893165199) (lf 8560289158177139441734) (lf 13893165199) (lf 13893165199)) (lf 958547)) (node (node (lf 9731956873) (lf 1144021518340046878) (lf 9731956873) (lf 9731956873)) (node (lf 104465954029718) (lf 107761266884616) (lf 104465954029718) (lf 104465954029718)) (lf 16846151899) (lf 68726792364093)) (node (node (lf 101165338624136) (lf 1026930679290298440) (lf 101165338624136) (lf 101165338624136)) (node (lf 139101174472885) (lf 7231817312605183361044) (lf 139101174472885) (lf 139101174472885)) (lf 1876069) (lf 17249018081)) (node (node (lf 12148121769) (lf 1135001673762045996) (lf 12148121769) (lf 12148121769)) (node (lf 11953940559313576148996) (lf 122059079008326) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7449976939) (lf 3547567))) (node (node (node (lf 13355835527) (lf 107215269789760) (lf 13355835527) (lf 13355835527)) (node (lf 16040452239) (lf 9371846805035894243374) (lf 16040452239) (lf 16040452239)) (node (lf 14430150867) (lf 8781695136252470034526) (lf 14430150867) (lf 14430150867)) (lf 8389566565)) (node (node (lf 46731190542357) (lf 954870334929666092) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526441) (lf 96766418878476) (lf 12953526441) (lf 12953526441)) (lf 139103053766869) (lf 141304224522429)) (node (node (lf 981886983952629915) (lf 1135024766928781398) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362592287) (lf 107762072190996) (lf 4362592287) (lf 4362592287)) (lf 134706081079493) (lf 3260685)) (node (node (lf 15503532199) (lf 1008922874427998292) (lf 15503532199) (lf 15503532199)) (node (lf 1646665) (lf 129757271130206) (lf 1646665) (lf 1646665)) (lf 68726792429613) (lf 3391829))) (node (node (node (lf 7379454317793767399558) (lf 900827138058944536) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879702673) (lf 9150593976835685220424) (lf 11879702673) (lf 11879702673)) (lf 134705007206597) (lf 9298276040562678857908)) (node (node (lf 117110136348821) (lf 1144021519413788718) (lf 117110136348821) (lf 117110136348821)) (node (lf 1126004373065261210) (lf 8560172032700990390284) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 69825498701855) (lf 141304358985951)) (node (node (lf 86322065875085) (lf 1135043458626453624) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114325167) (lf 130852219371546) (lf 17114325167) (lf 17114325167)) (lf 1044962122311188646) (lf 3490077)) (node (node (lf 15637815465) (lf 9298167903037351002136) (lf 15637815465) (lf 15637815465)) (node (lf 1679555) (lf 129754184122416) (lf 1679555) (lf 1679555)) (lf 69826438291503) (lf 3408231)))) (node (node (node (node (lf 872488965) (lf 3408249) (lf 872488965) (lf 872488965)) (node (lf 11879686285) (lf 9371954881531346681884) (lf 11879686285) (lf 11879686285)) (node (lf 6375989319) (lf 127556503011396) (lf 6375989319) (lf 6375989319)) (lf 1958065)) (node (node (lf 9961593105864873598986) (lf 1144021518205829148) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16443154581) (lf 81372987424776) (lf 16443154581) (lf 16443154581)) (lf 999917328870719638) (lf 17114816747)) (node (node (lf 14429708439) (lf 900827140743299136) (lf 14429708439) (lf 14429708439)) (node (lf 106115557187765) (lf 129751902421006) (lf 106115557187765) (lf 106115557187765)) (lf 1585337444088922204) (lf 14167680482238421467232)) (node (node (lf 87421577519247) (lf 900806796556959774) (lf 87421577519247) (lf 87421577519247)) (node (lf 1597507) (lf 129754989428796) (lf 1597507) (lf 1597507)) (lf 15638257833) (lf 3506487))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 26941189316623) (lf 8265096200508301541416) (lf 26941189316623) (lf 26941189316623)) (node (lf 1843407) (lf 130856648556636) (lf 1843407) (lf 1843407)) (lf 2056437)) (node (node (lf 11879456909) (lf 900827139132686376) (lf 11879456909) (lf 11879456909)) (node (lf 3825639449) (lf 127552476479496) (lf 3825639449) (lf 3825639449)) (lf 9224371956933029675162) (lf 114852675792886373586534460)) (node (node (lf 85232590831888008332066826) (lf 1144024269602144328) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 139100905971885) (lf 103364025614356) (lf 139100905971885) (lf 139100905971885)) (lf 13134604257418583777378) (lf 3252619)) (node (node (lf 15369412777) (lf 954862086713409588) (lf 15369412777) (lf 15369412777)) (node (lf 7822338331541218279556) (lf 1802332) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15906726115) (lf 3260741))) (node (node (node (lf 1122313) (lf 123158389719136) (lf 1122313) (lf 1122313)) (node (lf 26941189365801) (lf 8265042170506912530496) (lf 26941189365801) (lf 26941189365801)) (lf 14430134419) (lf 7852564533)) (node (node (lf 86321931657363) (lf 1116999921515298860) (lf 86321931657363) (lf 86321931657363)) (node (lf 16711622825) (lf 1146892) (lf 16711622825) (lf 16711622825)) (lf 139103322218653) (lf 139104127525053)) (node (node (lf 15944730714125) (lf 1117015865977405536) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341883) (lf 8560181044298291658772) (lf 8523341883) (lf 8523341883)) (lf 9003074085041039229124) (lf 3211535)) (node (node (lf 1384489) (lf 1117015862554853472) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 140753327095916) (lf 57729259970569) (lf 57729259970569)) (lf 13429788191944845590572) (lf 3408215))) (node (node (node (lf 221195) (lf 1035935126880305176) (lf 221195) (lf 221195)) (node (lf 11879686289) (lf 9150611991234194735176) (lf 11879686289) (lf 11879686289)) (lf 1098999269653364932) (lf 1693423836756607032)) (node (node (lf 7822230218758660702340) (lf 954870335466537012) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35738222026781) (lf 122055186694156) (lf 35738222026781) (lf 35738222026781)) (lf 123710025195735) (lf 1153061709118554334)) (node (node (lf 121506572230797) (lf 774702708455473176) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222010417) (lf 107762474844186) (lf 35738222010417) (lf 35738222010417)) (lf 66527500755045) (lf 3424553)) (node (node (lf 8560118009301034123400) (lf 9372080980121890029592) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1794255) (lf 7305793462074738245692) (lf 1794255) (lf 1794255)) (lf 13503584176538449985582) (lf 3309929)))) (node (node (node (node (lf 4630618117) (lf 3506553) (lf 4630618117) (lf 4630618117)) (node (lf 12684992653) (lf 9372080982320913285148) (lf 12684992653) (lf 12684992653)) (node (lf 6375989263) (lf 8707854102468317904964) (lf 6375989263) (lf 6375989263)) (lf 2105581)) (node (node (lf 96217938927759) (lf 878307491057238046) (lf 96217938927759) (lf 96217938927759)) (node (lf 319511) (lf 107761266884616) (lf 319511) (lf 319511)) (lf 6376087635) (lf 9372081034554964132026)) (node (node (lf 1261038683667218452) (lf 1026927930309902400) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 103916399665325) (lf 8117459183229922230286) (lf 103916399665325) (lf 103916399665325)) (lf 17248821471) (lf 141304359002305)) (node (node (lf 122606218043535) (lf 1035920282936459304) (lf 122606218043535) (lf 122606218043535)) (node (lf 1630403) (lf 120959433146436) (lf 1630403) (lf 1630403)) (lf 15638241449) (lf 3440955))) (node (node (node (lf 1543626759) (lf 107212585435160) (lf 1543626759) (lf 1543626759)) (node (lf 11879702671) (lf 9371954888128416448552) (lf 11879702671) (lf 11879702671)) (node (lf 1843405) (lf 130856782774366) (lf 1843405) (lf 1843405)) (lf 2056403)) (node (node (lf 10134659219) (lf 1035935127954047016) (lf 10134659219) (lf 10134659219)) (node (lf 8120705081) (lf 7231790286609372577804) (lf 8120705081) (lf 8120705081)) (lf 68725987057749) (lf 139105067180253)) (node (node (lf 87421711769747) (lf 1035944475614822484) (lf 87421711769747) (lf 87421711769747)) (node (lf 9298023808194401697964) (lf 120956211920916) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 130307497681093) (lf 3383707)) (node (node (lf 125356406571176) (lf 954868683783176256) (lf 125356406571176) (lf 125356406571176)) (node (lf 98530627489893313900199942) (lf 1949806) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16846282987) (lf 3211591))) (node (node (node (lf 9740205152083657170950) (lf 138551552508028) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1369121227842879528) (lf 9150593972437638709312) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 51132995510293) (lf 16712114389)) (node (node (lf 117108525670547) (lf 878307492130979886) (lf 117108525670547) (lf 117108525670547)) (node (lf 1414197357364871227) (lf 129751768203276) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 9298167940976811344028) (lf 9445872513899808129212)) (node (node (lf 51129237069837) (lf 1144037463741677664) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953575611) (lf 129752305074196) (lf 12953575611) (lf 12953575611)) (lf 13208337187768711561254) (lf 3195157)) (node (node (lf 10920940896786848227366) (lf 1135043455203901560) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 13490512009) (lf 107763951239216) (lf 13490512009) (lf 13490512009)) (lf 139104127639781) (lf 3318163))) (node (node (node (lf 1206988891270258698) (lf 878294296783290396) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 7084346957107568115856) (lf 9298276015816687157320) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 9003002017000365523092) (lf 1153058410180968632)) (node (node (lf 2080579607) (lf 1116999922052169780) (lf 2080579607) (lf 2080579607)) (node (lf 68723570860085) (lf 8707854071681992327180) (lf 68723570860085) (lf 68723570860085)) (lf 140202833862815) (lf 1148555359906676926)) (node (node (lf 121508719730837) (lf 756690508969213980) (lf 121508719730837) (lf 121508719730837)) (node (lf 11806492703664705601592) (lf 107763951239216) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 66527500754985) (lf 3211569)) (node (node (lf 15772115119) (lf 9297915703657241051164) (lf 15772115119) (lf 15772115119)) (node (lf 1925339) (lf 8781532987974186729532) (lf 1925339) (lf 1925339)) (lf 16040911023) (lf 3309933))))) (node (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 9371846795140289593372) (lf 1417261) (lf 1417261)) (node (lf 1679501) (lf 122058407919676) (lf 1679501) (lf 1679501)) (lf 9372022478413690945710)) (node (node (lf 918828892453732493) (lf 878307490923020316) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1387172460663054356) (lf 9372063005305799114848) (lf 1387172460663054356) (lf 1387172460663054356)) (lf 1540282755446259734) (lf 8523849851)) (node (node (lf 10268893331) (lf 954870335869190202) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311925) (lf 8117261024846317568014) (lf 68723839311925) (lf 68723839311925)) (lf 8265145767599913156766) (lf 70927023808609)) (node (node (lf 990895282651873420) (lf 954848892573876252) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557171377) (lf 127555160834096) (lf 106115557171377) (lf 106115557171377)) (lf 66527500509225) (lf 3473717))) (node (node (node (lf 13221568645) (lf 3391869) (lf 13221568645) (lf 13221568645)) (node (lf 103915728511117) (lf 9150449844055423057960) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695887) (lf 129755660517446) (lf 1695887) (lf 1695887)) (lf 2105521)) (node (node (lf 79724190736521) (lf 1026927928028200990) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564839) (lf 96766150443016) (lf 1564839) (lf 1564839)) (lf 16846135515) (lf 70926889492573)) (node (node (lf 84122707067016) (lf 954873085252239432) (lf 84122707067016) (lf 84122707067016)) (node (lf 139100906021021) (lf 8707854072781503954958) (lf 139100906021021) (lf 139100906021021)) (lf 15772459235) (lf 141304224751809)) (node (node (lf 999903581552459918) (lf 963864887921655852) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 55530236715013) (lf 140750642741316) (lf 55530236715013) (lf 55530236715013)) (lf 136904835670185) (lf 3408193))) (node (node (node (lf 13355786375) (lf 107214061830190) (lf 13355786375) (lf 13355786375)) (node (lf 16040452263) (lf 9372062974519473537064) (lf 16040452263) (lf 16040452263)) (node (lf 1843345) (lf 140753327095916) (lf 1843345) (lf 1843345)) (lf 8121131109)) (node (node (lf 945840594210685075) (lf 878304193461829676) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12416622761) (lf 84671790792716) (lf 12416622761) (lf 12416622761)) (lf 12839492374438441861148) (lf 141304224719037)) (node (node (lf 120409073901723) (lf 1026938375871692886) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564735) (lf 7231970434992514236436) (lf 1564735) (lf 1564735)) (lf 134705812644037) (lf 3178765)) (node (node (lf 6912548903) (lf 1035937875122503752) (lf 6912548903) (lf 6912548903)) (node (lf 7896134315035445444742) (lf 130856648556636) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 68726792478821) (lf 3195211))) (node (node (node (lf 7379382255801213173892) (lf 878297595049787416) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879702697) (lf 9372081002112122585152) (lf 11879702697) (lf 11879702697)) (lf 121510330785989) (lf 16443547861)) (node (node (lf 99516071190661) (lf 1035935128356700206) (lf 99516071190661) (lf 99516071190661)) (node (lf 16845873339) (lf 7305793435686459179020) (lf 16845873339) (lf 16845873339)) (lf 69825498701915) (lf 14093889002893577404510)) (node (node (lf 51131384569869) (lf 1117019164512288870) (lf 51131384569869) (lf 51131384569869)) (node (lf 12819325087) (lf 107762474844186) (lf 12819325087) (lf 12819325087)) (lf 131407143526599) (lf 3162395)) (node (node (lf 11342766217) (lf 9371810764144247308312) (lf 11342766217) (lf 11342766217)) (node (lf 1044945627757707400) (lf 120958090969136) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 139104127590605) (lf 3457381)))) (node (node (node (node (lf 1597575) (lf 3506547) (lf 1597575) (lf 1597575)) (node (lf 59927477723149) (lf 8486511165991677591580) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906611405) (lf 8560181070686570725444) (lf 15906611405) (lf 15906611405)) (lf 17248936169)) (node (node (lf 9961448981879698046982) (lf 1026927927893983260) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12685058197) (lf 76974940848136) (lf 12685058197) (lf 12685058197)) (lf 122060220809366) (lf 16980599019)) (node (node (lf 10671546515) (lf 1116999922454822970) (lf 10671546515) (lf 10671546515)) (node (lf 68723570810925) (lf 120955809267726) (lf 68723570810925) (lf 68723570810925)) (lf 9371950412022486253726) (lf 70926889590849)) (node (node (lf 10551816850382935736334) (lf 1116978479159509020) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1153027620231151792) (lf 1540156) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 128108608659625) (lf 3408183))) (node (node (node (lf 1220741) (lf 3359103) (lf 1220741) (lf 1220741)) (node (lf 15906218125) (lf 8486403086197690269736) (lf 15906218125) (lf 15906218125)) (node (lf 16040845519) (lf 122060555403356) (lf 16040845519) (lf 16040845519)) (lf 1007715)) (node (node (lf 11879456911) (lf 878297596123529256) (lf 11879456911) (lf 11879456911)) (node (lf 1515577) (lf 108860778528776) (lf 1515577) (lf 1515577)) (lf 14967070875) (lf 114852675792889672658419772)) (node (node (lf 1269787) (lf 1035937878545055816) (lf 1269787) (lf 1269787)) (node (lf 106115557073053) (lf 7305604288900155785236) (lf 106115557073053) (lf 106115557073053)) (lf 59930162520133) (lf 17249018049)) (node (node (lf 11611218053) (lf 1144008873016803372) (lf 11611218053) (lf 11611218053)) (node (lf 11953940565910645915652) (lf 127556637229126) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8255283307) (lf 3178821))) (node (node (node (lf 13355901063) (lf 109964250185800) (lf 13355901063) (lf 13355901063)) (node (lf 131404458745999) (lf 8412580087702768582708) (lf 131404458745999) (lf 131404458745999)) (lf 14698586323) (lf 8389566549)) (node (node (lf 46732801155093) (lf 1008913530458210348) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526425) (lf 103363488743436) (lf 12953526425) (lf 12953526425)) (lf 121510733455517) (lf 139104664527069)) (node (node (lf 981886983818403986) (lf 1144031966183538774) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8523358271) (lf 8117450179329202356244) (lf 8523358271) (lf 8523358271)) (lf 16443613413) (lf 3293453)) (node (node (lf 11745419399) (lf 1135023663994601556) (lf 11745419399) (lf 11745419399)) (node (lf 57729259987013) (lf 130856782774366) (lf 57729259987013) (lf 57729259987013)) (lf 1639378441399517284) (lf 3473749))) (node (node (node (lf 7379454317793767399556) (lf 954870333587488792) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879686313) (lf 9298167929425630068808) (lf 11879686313) (lf 11879686313)) (lf 121510330671253) (lf 2039929)) (node (node (lf 6641530511650192507012) (lf 878304193998700596) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548349) (lf 8781532961585907662860) (lf 1548349) (lf 1548349)) (lf 69825364451415) (lf 141304358887647)) (node (node (lf 103914386186389) (lf 1144050657881211000) (lf 103914386186389) (lf 103914386186389)) (node (lf 17114325151) (lf 96767358402586) (lf 17114325151) (lf 17114325151)) (lf 1071984270166769830) (lf 3359007)) (node (node (lf 12416524425) (lf 9371954879332323426328) (lf 12416524425) (lf 12416524425)) (node (lf 1794253) (lf 130853695766576) (lf 1794253) (lf 1794253)) (lf 13503584176538450182222) (lf 3424615)))) (node (node (node (node (lf 1409359877) (lf 3424633) (lf 1409359877) (lf 1409359877)) (node (lf 1548461) (lf 8486529180390187106332) (lf 1548461) (lf 1548461)) (node (lf 7449731143) (lf 129755526299716) (lf 7449731143) (lf 7449731143)) (lf 17248919785)) (node (node (lf 81605370723245044522893318) (lf 878294296917508126) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1098981675520925844) (lf 8559955857719852957704) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 1794139) (lf 17114816731)) (node (node (lf 14429642887) (lf 954870336271843392) (lf 14429642887) (lf 14429642887)) (node (lf 106115557187757) (lf 130851414065166) (lf 106115557187757) (lf 106115557187757)) (lf 193522637217886) (lf 141304359002361)) (node (node (lf 105014032031887) (lf 1035914785378320414) (lf 105014032031887) (lf 105014032031887)) (node (lf 565315) (lf 130854501072956) (lf 565315) (lf 565315)) (lf 136904835915945) (lf 3522871))) (node (node (node (lf 1006706695) (lf 3539327) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060943) (lf 9298113868637915480104) (lf 61026184060943) (lf 61026184060943)) (node (lf 1695889) (lf 140752253354076) (lf 1695889) (lf 1695889)) (lf 2007267)) (node (node (lf 11879456905) (lf 954870334661230632) (lf 11879456905) (lf 11879456905)) (node (lf 8120639541) (lf 129751499767816) (lf 8120639541) (lf 8120639541)) (lf 1810525) (lf 141304224768237)) (node (node (lf 85232590957989897477251082) (lf 963886881576763476) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 139100905971869) (lf 107762072190996) (lf 139100905971869) (lf 139100905971869)) (lf 13134604255219359170628) (lf 3318163)) (node (node (lf 15369314437) (lf 1135006071808557108) (lf 15369314437) (lf 15369314437)) (node (lf 8412634141899923931268) (lf 1818718) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16846266603) (lf 3293509))) (node (node (node (lf 40134926082057) (lf 125357412974692) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737416622125) (lf 9150485886046581620800) (lf 35737416622125) (lf 35737416622125)) (lf 14698569875) (lf 7852433461)) (node (node (lf 99516071190675) (lf 1135014320024813612) (lf 99516071190675) (lf 99516071190675)) (node (lf 16711622809) (lf 120955675049996) (lf 16711622809) (lf 16711622809)) (lf 139103053717661) (lf 9445872513900345131228)) (node (node (lf 33537051025429) (lf 1135030264486920288) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228243487) (lf 120956211920916) (lf 4228243487) (lf 4228243487)) (lf 1892455) (lf 3244303)) (node (node (lf 26940786663433) (lf 1135030261064368224) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512069) (lf 140753461313646) (lf 13490512069) (lf 13490512069)) (lf 1639378441399468076) (lf 3490135))) (node (node (node (lf 1155085) (lf 1116999920173121560) (lf 1155085) (lf 1155085)) (node (lf 12953460905) (lf 9371972920119112007752) (lf 12953460905) (lf 12953460905)) (lf 990909030104334484) (lf 1693419988130267192)) (node (node (lf 7822230220957683957892) (lf 1008913530995081268) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 68723839311931) (lf 127552744914956) (lf 68723839311931) (lf 68723839311931)) (lf 123710025195679) (lf 1153061709118554302)) (node (node (lf 121508719730843) (lf 954846693550620696) (lf 121508719730843) (lf 121508719730843)) (node (lf 70922862567473) (lf 122056126218266) (lf 70922862567473) (lf 70922862567473)) (lf 57731273498697) (lf 3457321)) (node (node (lf 12550791341) (lf 9297870667660967264284) (lf 12550791341) (lf 12550791341)) (node (lf 1925327) (lf 107764756545596) (lf 1925327) (lf 1925327)) (lf 16040943847) (lf 3178861)))) (node (node (node (node (lf 4630683653) (lf 3539321) (lf 4630683653) (lf 4630683653)) (node (lf 15906349229) (lf 9371846796239801221150) (lf 15906349229) (lf 15906349229)) (node (lf 7449731087) (lf 8560289157077627813956) (lf 7449731087) (lf 7449731087)) (lf 1941681)) (node (node (lf 927828394321764486) (lf 900827138461597726) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1396149973103722518) (lf 108860778528776) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 8255168603) (lf 2072701)) (node (node (lf 1261038683667218440) (lf 1035935129564659776) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 103916399665309) (lf 120955809267726) (lf 103916399665309) (lf 103916399665309)) (lf 17248821469) (lf 17249067257)) (node (node (lf 122608365592719) (lf 1116985076229275688) (lf 122608365592719) (lf 122608365592719)) (node (lf 1728707) (lf 122058944790596) (lf 1728707) (lf 1728707)) (lf 136904835899593) (lf 3506491))) (node (node (node (lf 4764852231) (lf 107212853870620) (lf 4764852231) (lf 4764852231)) (node (lf 16040468655) (lf 8486529186987256873000) (lf 16040468655) (lf 16040468655)) (node (lf 1679505) (lf 140752387571806) (lf 1679505) (lf 1679505)) (lf 1859795)) (node (node (lf 10403094675) (lf 1116999921246863400) (lf 10403094675) (lf 10403094675)) (node (lf 3825541145) (lf 7305577262904345001996) (lf 3825541145) (lf 3825541145)) (lf 53332555767837) (lf 139105067180221)) (node (node (lf 102815008792731) (lf 1117009268907638868) (lf 102815008792731) (lf 102815008792731)) (node (lf 9298023808194401697948) (lf 127553281785876) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 15906676963) (lf 3178761)) (node (node (lf 125355869667460) (lf 1008911879311720512) (lf 125355869667460) (lf 125355869667460)) (node (lf 98531217785703672605851654) (lf 2097280) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1958123) (lf 3227975))) (node (node (node (lf 9740205152083657170948) (lf 139651064135806) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1369129474381430828) (lf 9298167925027583557696) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 12544308438262509879364) (lf 16712114357)) (node (node (lf 117110136283283) (lf 900827139535339566) (lf 117110136283283) (lf 117110136283283)) (node (lf 11585104751533025091610) (lf 130851279847436) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 9298167940976811278492) (lf 9335178535360133824700)) (node (node (lf 51131384569883) (lf 1035953271707844708) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953575599) (lf 130851816718356) (lf 12953575599) (lf 12953575599)) (lf 13208364209916567142438) (lf 3375385)) (node (node (lf 10920940896786378440712) (lf 1144050654458658936) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 128106595147913) (lf 8560172052492199690288) (lf 128106595147913) (lf 128106595147913)) (lf 16980484325) (lf 3440993))) (node (node (node (lf 9887652997285959254020) (lf 878296495806578716) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1482805) (lf 9372062992111659581512) (lf 1482805) (lf 1482805)) (lf 1098999269653250196) (lf 140754200461496)) (node (node (lf 5838675991) (lf 1135014320561684532) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860077) (lf 8560289126291302236172) (lf 68723570860077) (lf 68723570860077)) (lf 122610245099679) (lf 2105473)) (node (node (lf 121508719730829) (lf 774704907478728732) (lf 121508719730829) (lf 121508719730829)) (node (lf 11806492703664705601584) (lf 108863462883376) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 57731273269289) (lf 3309873)) (node (node (lf 12483674284) (lf 8264925057125391384604) (lf 12483674284) (lf 12483674284)) (node (lf 1053962173398220994) (lf 9445615774628938547260) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 17114718415) (lf 3342701))))) (node (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 33538393350157) (lf 8265096193911231774748) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832738501) (lf 129754989428796) (lf 14832738501) (lf 14832738501)) (lf 16040960233)) (node (node (lf 918828892453707908) (lf 900827138327379996) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12685090997) (lf 9372081019704308629600) (lf 12685090997) (lf 12685090997)) (lf 122609976631495) (lf 8389615675)) (node (node (lf 10671562903) (lf 963877535123947578) (lf 10671562903) (lf 10671562903)) (node (lf 35738221912093) (lf 103363622961166) (lf 35738221912093) (lf 35738221912093)) (lf 9371954918371161194654) (lf 70927023808577)) (node (node (lf 990895282651824268) (lf 1008892088102420508) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 869299194305118384) (lf 129754184122416) (lf 869299194305118384) (lf 869299194305118384)) (lf 13282196222757367775272) (lf 3506485))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577741) (lf 9298023796645367906344) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 130855172161606) (lf 14966972615) (lf 14966972615)) (lf 1153052362330144944)) (node (node (lf 9731956877) (lf 1116999920575774750) (lf 9731956877) (lf 9731956877)) (node (lf 1564823) (lf 8560081958509419560968) (lf 1564823) (lf 1564823)) (lf 14832853147) (lf 70926889492541)) (node (node (lf 101165338640532) (lf 963880284506996808) (lf 101165338640532) (lf 101165338640532)) (node (lf 106115557138605) (lf 8560289127390813863950) (lf 106115557138605) (lf 106115557138605)) (lf 15772475619) (lf 17249050849)) (node (node (lf 999903581552427150) (lf 1008900884195442732) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 11953940565910847266882) (lf 1622086) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 9150634525732254580904) (lf 3440961))) (node (node (node (lf 10134610055) (lf 107214464483380) (lf 10134610055) (lf 10134610055)) (node (lf 12819226767) (lf 9372080988917983051816) (lf 12819226767) (lf 12819226767)) (node (lf 1008919579920498832) (lf 140753461313646) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 8121131093)) (node (node (lf 1220629) (lf 878307491996762156) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 7231817308207136849932) (lf 12416622745) (lf 12416622745)) (lf 12839492372788973043740) (lf 141304224653533)) (node (node (lf 837756402579759250) (lf 1035945575126450262) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362592315) (lf 103364025614356) (lf 4362592315) (lf 4362592315)) (lf 16443580645) (lf 3195149)) (node (node (lf 6912598055) (lf 1117002668415320136) (lf 6912598055) (lf 6912598055)) (node (lf 8486430125394151096454) (lf 140752253354076) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 59930565189677) (lf 3244363))) (node (node (node (lf 7379454313395251101828) (lf 878300893584719896) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 106114751783057) (lf 9371900862525073948744) (lf 106114751783057) (lf 106114751783057)) (lf 121510330785941) (lf 16443547829)) (node (node (lf 117108257235077) (lf 1116999921649516590) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819325083) (lf 107761535320076) (lf 12819325083) (lf 12819325083)) (lf 69825498701911) (lf 14093889002893577404478)) (node (node (lf 10478164998020038606868) (lf 1135033563021803622) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17114325179) (lf 1261594) (lf 17114325179) (lf 17114325179)) (lf 1071984270166999238) (lf 3195163)) (node (node (lf 12416589993) (lf 9371846792941266337816) (lf 12416589993) (lf 12416589993)) (node (lf 876635) (lf 122057602613296) (lf 876635) (lf 876635)) (lf 9298226494919463764140) (lf 3539301)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 1450157) (lf 9150593952646429409308) (lf 1450157) (lf 1450157)) (node (lf 14832738445) (lf 120959433146436) (lf 14832738445) (lf 14832738445)) (lf 1958121)) (node (node (lf 9961593097067773902854) (lf 1116999920441557020) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16443220149) (lf 78074452492296) (lf 16443220149) (lf 16443220149)) (lf 118211594469526) (lf 16980599003)) (node (node (lf 14429642899) (lf 1135014320964337722) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810909) (lf 122055320911886) (lf 68723570810909) (lf 68723570810909)) (lf 1843297) (lf 70926889394241)) (node (node (lf 10551960982613777399822) (lf 1134992877669023772) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1153027620231119024) (lf 120958896275516) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16712016103) (lf 3424567))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 130304812884109) (lf 9150485872852442087464) (lf 130304812884109) (lf 130304812884109)) (node (lf 14966972559) (lf 127558113624156) (lf 14966972559) (lf 14966972559)) (lf 811091)) (node (node (lf 97316510998665) (lf 878300894658461736) (lf 97316510998665) (lf 97316510998665)) (node (lf 4362543157) (lf 120955406614536) (lf 4362543157) (lf 4362543157)) (lf 14698569883) (lf 114852675792889672658288700)) (node (node (lf 32437673631771) (lf 1117002671837872200) (lf 32437673631771) (lf 32437673631771)) (node (lf 139101174472877) (lf 8559982885914686996500) (lf 139101174472877) (lf 139101174472877)) (lf 59930430971973) (lf 17248821441)) (node (node (lf 15369347241) (lf 837768496401563700) (lf 15369347241) (lf 15369347241)) (node (lf 125908377215173) (lf 129755660517446) (lf 125908377215173) (lf 125908377215173)) (lf 8255299691) (lf 3195205))) (node (node (node (lf 13356032135) (lf 116561319952468) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959783715618958) (lf 9371846808334429126708) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14295916691) (lf 8389566517)) (node (node (lf 46732801187861) (lf 1026927928967725100) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711688377) (lf 107761535320076) (lf 16711688377) (lf 16711688377)) (lf 139103322218709) (lf 139104664527037)) (node (node (lf 981886983952621714) (lf 1026943873429831776) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4228341807) (lf 108861583835156) (lf 4228341807) (lf 4228341807)) (lf 15906676933) (lf 3326221)) (node (node (lf 15503581351) (lf 1144030863249358932) (lf 15503581351) (lf 15503581351)) (node (lf 40136939708425) (lf 130857453863016) (lf 40136939708425) (lf 40136939708425)) (lf 1639370194860933164) (lf 3490133))) (node (node (node (lf 106507) (lf 1008913529116033048) (lf 106507) (lf 106507)) (node (lf 106114751766673) (lf 9371954905720602493000) (lf 106114751766673) (lf 106114751766673)) (lf 134705007206549) (lf 1693423836756607080)) (node (node (lf 7822122132367603810436) (lf 878307492533633076) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35738222026805) (lf 108861046964236) (lf 35738222026805) (lf 35738222026805)) (lf 69825364451359) (lf 141304358756543)) (node (node (lf 121506572230805) (lf 1144052856904466556) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581121) (lf 7231970438291049119770) (lf 1581121) (lf 1581121)) (lf 1071983720075411622) (lf 3375401)) (node (node (lf 15637881001) (lf 9298275989428408090648) (lf 15637881001) (lf 15637881001)) (node (lf 1925325) (lf 8560280138883256778800) (lf 1925325) (lf 1925325)) (lf 13503584176538450182190) (lf 3457383)))) (node (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 1417357) (lf 9298275991627431346204) (lf 1417357) (lf 1417357)) (node (lf 5302181903) (lf 130855037943876) (lf 5302181903) (lf 5302181903)) (lf 1941737)) (node (node (lf 87420906365063) (lf 878297595452440606) (lf 87420906365063) (lf 87420906365063)) (node (lf 516153) (lf 84671522357256) (lf 516153) (lf 516153)) (lf 6376104027) (lf 17114816699)) (node (node (lf 7895918115861830975622) (lf 963877535526600768) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115557187741) (lf 8117414147233648443406) (lf 106115557187741) (lf 106115557187741)) (lf 193522637217884) (lf 17249067261)) (node (node (lf 122606218076303) (lf 774711504548495400) (lf 122606218076303) (lf 122606218076303)) (node (lf 581699) (lf 108864805060676) (lf 581699) (lf 581699)) (lf 16712016101) (lf 3359035))) (node (node (node (lf 1543577607) (lf 3178881) (lf 1543577607) (lf 1543577607)) (node (lf 11879702695) (lf 9150593959243499175976) (lf 11879702695) (lf 11879702695)) (node (lf 15101173961) (lf 127558247841886) (lf 15101173961) (lf 15101173961)) (lf 2007251)) (node (node (lf 792713258540826760) (lf 1008913530189774888) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 4362543145) (lf 8117206980551277395980) (lf 4362543145) (lf 4362543145)) (lf 68725718605909) (lf 141304224768221)) (node (node (lf 85232590957988797898440714) (lf 1008922877850550356) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 139100905906333) (lf 108861583835156) (lf 139100905906333) (lf 139100905906333)) (lf 128108474425541) (lf 3514795)) (node (node (lf 15369412781) (lf 864793392700719162) (lf 15369412781) (lf 15369412781)) (node (lf 8412670172895966150788) (lf 1900648) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1941739) (lf 3342661))) (node (node (node (lf 9740205143286557491204) (lf 126456924602470) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 35737416622121) (lf 9298059838636526469184) (lf 35737416622121) (lf 35737416622121)) (lf 8043744303020015894674) (lf 16980582645)) (node (node (lf 117108257235091) (lf 878300895061114926) (lf 117108257235091) (lf 117108257235091)) (node (lf 9150449853405299277976) (lf 122055186694156) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 9298167940976811344076) (lf 9445872513900345131196)) (node (node (lf 51129237069845) (lf 1144037459110920203) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341871) (lf 122055723565076) (lf 8523341871) (lf 8523341871)) (lf 61029942616135) (lf 3293455)) (node (node (lf 57727112241161) (lf 1144037460319125600) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 103365904662576) (lf 128106595147973) (lf 128106595147973)) (lf 15906726117) (lf 3277149))) (node (node (node (lf 1206980094170578948) (lf 1135014318682636312) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11879653521) (lf 9150620998433449492552) (lf 11879653521) (lf 11879653521)) (lf 1098999269653364884) (lf 1693423836756508728)) (node (node (lf 7822230220957885309060) (lf 1026927929504596020) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 33539064504365) (lf 129751768203276) (lf 33539064504365) (lf 33539064504365)) (lf 140202833862871) (lf 1153061709118423230)) (node (node (lf 103914386137229) (lf 1116976280136253464) (lf 103914386137229) (lf 103914386137229)) (node (lf 11806208975238779568176) (lf 127553684439066) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 57731273498665) (lf 3522857)) (node (node (lf 15772016813) (lf 7822176177757792567324) (lf 15772016813) (lf 15772016813)) (node (lf 1794243) (lf 8117450201319434911804) (lf 1794243) (lf 1794243)) (lf 17114718443) (lf 3195245)))) (node (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 15906218125) (lf 7379562412976084877352) (lf 15906218125) (lf 15906218125)) (node (lf 1695943) (lf 120959567364166) (lf 1695943) (lf 1695943)) (lf 2105577)) (node (node (lf 927837190414786694) (lf 954870333990141982) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1564857) (lf 1114120) (lf 1564857) (lf 1564857)) (lf 6376087579) (lf 70926889607277)) (node (node (lf 84122774184073) (lf 1116999922857476160) (lf 84122774184073) (lf 84122774184073)) (node (lf 139100906021045) (lf 127552879132686) (lf 139100906021045) (lf 139100906021045)) (lf 140752589668572) (lf 17249067201)) (node (node (lf 855771350710796430) (lf 810742500590780460) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1859779) (lf 127556503011396) (lf 1859779) (lf 1859779)) (lf 136904835899561) (lf 3309885))) (node (node (node (lf 9597689991) (lf 107212988088350) (lf 9597689991) (lf 9597689991)) (node (lf 97318524477583) (lf 9150611973642008690728) (lf 97318524477583) (lf 97318524477583)) (node (lf 1843401) (lf 129757942218856) (lf 1843401) (lf 1843401)) (lf 137455329886418)) (node (node (lf 14161191059) (lf 1135014319756378152) (lf 14161191059) (lf 14161191059)) (node (lf 8120639529) (lf 81373255860236) (lf 8120639529) (lf 8120639529)) (lf 68725987057693) (lf 139105067049149)) (node (node (lf 120409073885339) (lf 1135023667417153620) (lf 120409073885339) (lf 120409073885339)) (node (lf 9298023808194401632412) (lf 130851816718356) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 15369789637) (lf 3211529)) (node (node (lf 125356406538372) (lf 1116998270368809024) (lf 125356406538372) (lf 125356406538372)) (node (lf 98531217821735768159698950) (lf 122060555403356) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1925347) (lf 3293511))) (node (node (node (lf 110511187370117) (lf 878287699444989976) (lf 110511187370117) (lf 110511187370117)) (node (lf 1369129474381414440) (lf 9371954901322555981888) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 12544200348022960848916) (lf 16980549861)) (node (node (lf 86321931657349) (lf 954870335063883822) (lf 86321931657349) (lf 86321931657349)) (node (lf 1414197357364863002) (lf 96766418878476) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 9298154428528259072156) (lf 9445872510601273245884)) (node (node (lf 33537050976269) (lf 1117018065000661092) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953575583) (lf 8560280123490093989908) (lf 12953575583) (lf 12953575583)) (lf 128108608643271) (lf 3408153)) (node (node (lf 89464347826477860678582280) (lf 1144052853481914492) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15638012101) (lf 8781532981377116962864) (lf 15638012101) (lf 15638012101)) (lf 15906676909) (lf 3490145))) (node (node (node (lf 95118293082253) (lf 878297595318222876) (lf 95118293082253) (lf 95118293082253)) (node (lf 1387141674337476628) (lf 9372081006510169096264) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 1761367) (lf 136905574121656)) (node (node (lf 2080563219) (lf 1144021519816441908) (lf 2080563219) (lf 2080563219)) (node (lf 68723570860061) (lf 81373390077966) (lf 68723570860061) (lf 68723570860061)) (lf 140202699612319) (lf 70927023841401)) (node (node (lf 846763051944411276) (lf 810733704497758236) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11806492703664705568816) (lf 1441840) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 66527500738633) (lf 3375413)) (node (node (lf 15704899756) (lf 8265006121918684200988) (lf 15704899756) (lf 15704899756)) (node (lf 1679557) (lf 108864268189756) (lf 1679557) (lf 1679557)) (lf 17114718383) (lf 3211631))))))
set_option maxRecDepth 524288 in
private def p23446 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x140364c7d807235423c6c29d0c6231f43c64dc983260aaa6e3c4a30c7d1e5614e87ab0f291d9e41087669b8b16fc1014dc387320ffc1d94db7895a065c6db4dc1959a2e3c0ad8b6280b7076402d4dbf8e7e1d1e41087469b7b0e741fe4d97873200c41da4bfd8026365a5fbcbf70d4a2ff2400c91912461c1448f47d78fae20043d94dbb894213626dcc5ff1aad36de0a48db5801602726d9c6950ded36c635585d0993b004c0ec8079193a097a099c0130265290e5218a390e0a291a6d7c247055536b601f802100c536ae02384909b27137426c86910cc2364a6d0c35f1b42069a6d4c36505d52b161258c5a82bb36a40b2815d158936a656a815916d1369e3548c309b4b0da41b28d569b47270c4de8705137d368615183869b3f170431f4d9d842e08026cdc44b0c7d36660f6812100c5365e0ec8c869017202c3184d95817a03d26b3c00b029d1fde3fb88211acd364e2338d919b0e18fa6c7c01b0a5e1cca6c6c1071a81355600683fc8eb7065c6aa405d90421d6a02dc05d0002016a62ac10718a9362e2818d898226123a3eec8150fb9361e1cf85bf07f916ee2e085ba9b0b00fc055809c9b070e7c00845bb8b7e18fa2dcc5bb0b7218fa6c0c1bf05120aaa6bfc0290101046608c80ee9ad300a46b44d7d873e18fa6bdc5bd1af3085c0ff4d7784620b641014d758a2213126b9c0a71ae3085c3f94d638052358a6b7c0a70fe535b601f80ab18c91d3e3d0874e9ad7092c6ab4d69842e021a6b3c77b04b935661258d588fdb1fb440b88329acb16f41fe4d63842e06e26b0c24b1abf16f40ff4d5d8cc21b5a205c399081600ac2a483b49ab702f436f4d5985b2355e2de82029aab02f425681489aa7004c03c4765833a0dac051413380ee1d143a3881f10421d9439f8133000601626a8c01300b1353e171814a8ed320043b446b98d721b1431f4d4d842a06f26a5c0791a9331a42e84ca1802607646504d478bfe1cc26a2c24b013d1df63ed877c9a37006c68d4d43805e101c23683b2992310346484d4180ce019416881268ff707142ac450b8fb61fea283c50b07e6141a69fc3f507f614122fec5fd0bee0ff269ec10f0919336e1b38cda9a77038469cc2c705291d463a8881f0e791f263e483e88e83203c3a04d37859e34062d08680905b34044164d3590421fda699c0e3030134c616a8c849a5f168c6924d2d86c21c7c1c74d2b825e0b72694c2a3053e067a693c82f10593496169867a9a47127c0c581329a430a9c1c74d1f9a3201e23d7c8210f5d346e68d80768b4b169423e4d1d8896123a68dc3a91a331d3c3d087b69a2f1ef440787548f531ea43d5882a8f07205c3c14d15819a0a0a3cbc82f0f2d2cae0ad8b2a9a27164c688456d8b2617e42b64d11839615aa687c1a5050533661698cd890132024141459f8b3e19ea686c65f0bba1b52685c35f071d33b615a8cec9a130b4c32b85a30cf5341e2cd81c08f130b2c1b0827507111ce639c87889a0b1a2c37947cb904e1f2a681c15716c93406417881099ef0afc67b4775900e1dd267fc5e30db533f63d38815902e205267dc65f0db133e634586d699ef077c67ac67519e71dd4403881899e30b0c14a4cef857e1924676c67519d70a040d2c781102506860d082a7034933a632f85dd0aa6339e31c86d499cb198c36c4ce38e721ea23f7c8070fdd338632c8cdd054219ea66fc65d059219ea404c75f02351cee39d88090c611d7e3c0875e99bb148c2b54781904e1e0266dc6970ded1e2e39d878b05391dce40b87728fd320bc3f44c7982360a7463c875c99b3195c33d476182b62cea39bc7370ec1335e34b863e99a31484668434f869e335634382da8fa320bc3e84cd38d161bd2668c3b90ab5333e2db81fe999b112c23c46df894e052236dc6df0c661b6a665c10b1993112c2464cc78cc21b721c8c34906fe0a7463c87a2825718cc31d8476824b04ac1518124871b0e4414f838c998b0b4c661c65b0cfd330605e8148997f19942a94cbd85a207ca3f9c02918cd1cd639a87f2997708b4208802901051fe63fc87b1901e1ec265cc2a5071132de207802702f2020265ac2cf0d0131660158c58878f0e6c1e34cb38056102c041447d85a61a0223ac4750c6e11f2658c6330c7611ca111c223010515b60e5856c995f0b4c33f4cad81d211e2655c2d50d0132a616a867e994f073c652c5230ad1328e32c8678994301e464fc25b193b1d1c410877a990f0f446434c9b872a14bc00b83aa8e6701e43a487330f620eaa64cc52f0b9d325e3a58c9590021f5a649c44d0c7d32462db83fc991f16c41fe4c8d807a322e11a8090991312b41fe407980de01e2641c0b31905321e01c8058990b195c33e409180e20242641c21318cd320611d809e98ff0b341c74c7d904e202a3dcc81f0f7131ee14e877f18f320bc3c54c77879e30a263ac1e900cd31ce01e809081bf0db434580de98e31d14637c81f0ea131b640f876498d71d9c410875298d31fec3ed874c98cf10140414c65884a027a631c4bb0c9a1aba3efc7e10fbd31861a382f105b5317e224848281bf13ec38c86f681a7034c06f801098bb0d9c34b82ea98b710c405141b5836a004262cc40b0769315e1a5837e98ab0b3409446038c06314e0e7856e949b0ad415d8a4c98a3072c2b44c4f855e0c041404c4d821612322acc5210ab1) (q (ReplayFast.packedGroup 6 0x1f2765c03d07753b2635584c69d8f0b8c1004ec58032058403b4ec3803601da760c0bd1d7f0b8c0a64ebd837206f42cb8cde9d771be4379829f0c6619f275cc6450cdd3ade2fd8eb5839e15a267bc0550b0a33da347c0fb02391a36346868f07f93ace04d81a68dcf0d5c3734eb18ae61562757c00503810f761ee80450ac13ab61cc840707f93aae2de8dda8e331a2c38c86d49d53192433a4ea786b60baa752c04b0856027a751c6850dcd3a8638b836b0bfe334a74fc69105d60d8c6f04e9d8e063a6e1a6837a9d3318cc31b84f7091a0a9c37b4da98bf21be269ec34b06f529de2fe86f494e70ffc69e4a71866a34ea517c0cd023528b609e8da8945729c45178a2d0ae628aa538ca730b0215ec5384a7394ee15dc5394e9786963a5638682bb0ce633f41bd4e93816602126bac4971ae939ee038818b093e39ec0474e91894210b41fe43e9872e0fa2747c36d0df53a3634e84d69d171e4c3fa85d0844700a41114d3f87ea34fc281836d0de93a263ba87849ccf399c660477183b61dc42994e87894e13623b8c7c50ee13a161fd84d89d07009c0bc80869bd311c46f443e99a4616ac1f44e81803201e23bccc6f0ef137361ca852f1b9939fe6378e6e9cfb12b40d34e7b8eb21f2273cc0bb055539de34882ea9c1f10447074e75802203640e04e7380da0162738c19b013939962558e648a7712ac254853a9cdf00f420b808e87d31ef41f44119802e0ea402b84590231024e11a8092815f007c0574c8b883a322a736c2b50ce139ae26e84d90cc21a3431f4e698d2e0d9c37a4e6786ca0532706c01d1c1914ee29d854b0c7d39962e083fc9cc715143ab4d8d9b1a0192057c0af044539862d584950f25397e08984909cbb16ac2e740a9807e02a272dc4190f2508fe04e823f013d3966714807c9caf0e8c48d4daf848636ba72ac19b033a0aaa11fc369047d02a60548c809ca705bc05e814c9ca3128426b473f8e7e1d1c68d4e4f817e121c22b4e4d853e068a6e4c04700920aaa691c4151a451f3e0ca8dc88c631f3c31845b38b660ff23e6c7e30f991f4e224848308c21f2c3e94e4b8f161dbc0ef4e49809e0aaa723c3cd1c7d39160478c7100ed390e16381289c8300d402b4e3f803614bc71ece2900ed38ee1de8d17011d38e62de8c889c6f07fc10081c91c6b0d8c127456188521582718c4111c6138ce208822d0052021a718c21f010d38be68c8d8e9c3f197470f45b58b6a31ca716c41b0316024a715c0ed0cd203ba6a2c4311a8938a668c83aa8b6b1d4c3a380788b6716d42d9863e9c4f02e40a987e09c4b06e40de854d0529388e31e848c9c4312c4174814c81ef102407b4e11883638422afc55f0a51387e164867c81ef153c6cb40f181ee001c0784e1d843206f270dc4a5094e0baa70cc4af0c7d385e1258de09b7b1b3435d8dc71b7a18fa70acbfd1b7e354a709c16108b6202a708c18b011d383e10f80829c1b116c1d44cb3858a19a414a4227844e32ca705c74500f93826018854f076d381e1b386970df51e463f787909bdb10746f64e0584763782701c7b71c031d3c03b4dff86c60baa6fec7bb0e8e01da6fdc6610db11cf63dc873c9bf3113c0624df78d3236a26fac2ab1be7043408880108faf31bc04745c98d4a17522e3c45b003a17242e384c70fae363a6f8c7ad09321e4a644c42d191137be6e880629bdb00d464545078f321e921dfc6050a0e155423f83be9bd708ec0504135893204d26f4c4690c7d379e0b0801900f937962b285289b6f14fc2a8863e9b1f116c1d64d238aae0ef268dc01300ed33b6203802f08da0eda656c035011d20be1058d52904f00d404847a98f521aba412c42b0096028a410c23518e5000e0c587e10006023a40fc5ab046a17ca2b0c561078d205e215804b0139203e01a874518de0242406c0450736200a405c06f1a351cce00d8732900f0e546c747e58c9233b23f0c0731a451d860a987608f5719a465643a9872a0ea21d6c39507590e9e1ca83a687570e541d543bf872e0efa09cc073027104de0398136826b01cc09a43bd872e0ef2049c07101250236038808c812b01c404a408f80e2023a1ddc397077501de037807680f701bc03d407d80de01f23d0c42f1b6d1dde3d587768ec71eac3b1478f902e1e3a3acc7a10eb11f0e41087c28fab1f843ea47cf8fc21f3a3b5c7e10ed51f8e40387e48fb7209c40547c7904e20923e2c8270fc51e6641387988edb20bc3b6479f8fb61e7a3dec80f0f791e4e40f87928c63203431843e98f8e0fa23e1c7c507d11e4e3e183e8853b1e4c14e47918f220a723c7c78f0539378e1ca83d30a5e005c6e64c73882e01c46394d3d804a0ed269bc72d1a6d33862298d3c8b3f0b4c2cf458b8b1633823c4c71f0f11326e1e98c9a87930e6c1e443c387360f0a22bc39d08ad0ece1cc83b2989f194c62743c587360f12294c39f0a510ede1cc83b6876b0e641da4dd78732375a6a1c3991a8536162128d849a131c846844de18432333a62cc39918b1377e22c84d89bbb012c2158c809bb7083c0ff4dd9841e06f26ebc031080e11ac2a883b69b8f12946e348038046004211fc23f055515163ed88028a6f14dc2a2863e9bab1a441004dd1808237426e9c02303d206f26e8c0430555373e2d585f29b9b0eac6e5c7f90b9d1d0e00f808080db1e843a1406b80d6) (ReplayFast.packedGroup 6 0x3a7c2f34ff787ee00427fac02d051a07027f9c00903713fc614381ba9fdf02f40a74fed82260aaa7f5c3cd075536b608f8dac815310940544fa7820e049a798c20d1e610e4615b83909cf7106c73d413782a604da74bc6431d2d171e1f385c69d97105c7654eab856a3aaa7cbc64b1f4d3c3e3228f0e9d670da47594e13872a384a6c7c01d1b1d3e2e15a8f969f0f0d347c543bd882e0ef27b3c3531f0d380620f8e009e5f15dc7974f338c923cca763c2151d8d3a4e2028e929d3f0c7c74f4ea9856a3aa23fdc5770ff5372e6e583aa8ecb10bc3b24cf1881e3d9a194c32919e13b8e2db8ee28a5316fc2944a718cc629c27f4c10b1a39167e32c859e9fcf18fc14781c09fcb27744e1870d13bd3f4e10c8fd29fc70f346914c75808a0f6c63a4fe1820e069a7efc35d049d3f762d585f09db33b0417182111db13f6e148863e98eb008c63a4fd98cce154a7ebc5230b1a3142717c01b1c5e3b126efcf2b1bbe3b0a405c3951015356e0b78d5a94e70f8453947238e4634c27eac4a702ea137a170c21105c208e40fe47d98fb21d3c7624d938802108428c8d9298eb02d463a4d17879a38f2646c03d082e345c6464fd3804607c42a181bc9fa3061c4be4fcf9a32379a7e6c2d50cf93f2e20f83c4898b02c400f8045083e0f6c2624f15843e321a411c0b11e291cee06a80108937126c39d88230d5d3f2610588069f8f0ff46bec39d1af939ce1e981d91ce6326a741c40f042e3a0a7e2c16b0eb53f0e32d86788a930f7c2a48d969f83004c5fe8dbf1e493efe1cb849708261e4a1f4c4fb0ded089e1e883e8816702cc1134fbd88120f7c2a083b49f77125c2634e0988123822743c40f1d0d37de0a28df6842710141098e929d970f3c7654fb98836023a7dbc027010d39ce73987b69f6b112c2454e5b892e396a7d9c3d11a453aae7cb81a51cd908f611e8eaa9f631a1c3574fa58ca60a0a6e0c64b1f4905760ae8dc09f5f13a478c4fad8cd203a469c4fab8c8a16047d4c2bf0ce13e9e18682809f4b172c34382fd0d593e8e1608ef49f070d4c7c14fa18c8619ca2e9c5d318d201ea7cfc0fd023533563cb8cd49f3b01540ef4f9b8c9e0a0a7ccc5a308f93e5e32482809f2b1c941678c849f271c4478bc6491e2d3e4632b86789f1f1a1c16e4f8d86d61be27c5c7031a371a1437447d78fae346a7c4c7c7102517ce20e85f29d2b190c74a4f878d121ba239fc013006a1cfc02c4f8587a62fa27c1c68909d61ba22b0c3d90ac13dfe32e8f7e9f030b2414a4f7f859219fa678c66901d633c27becb6702b62eca7bdcb6702a62ce27bccb0b03162ed27bbc15715913dd61cd839d1e153636429801082230da403280670222363409081c90555321e0588c869ee711140334f718cb632a20e7c1cf049d345e68b8d229edf169465580629edb0cb41c64f6b80460a1c0f681b89ed3096c15b825c9ecf05f47aa4f65894e3afa7b1c6d10c7d3d6e25084211eb5353e25381751a9d3d861558daf05c207f2760c16d1d813d7e146802d03713d7614381ef03713d6e28c85089eb337b411a87789df3106c77c47798ef2096a7abc21b01093d560148f4e9ea700a47a8c229010518161fc86049e9f08a4043431186ea0c427a6c5bd0c0917ce2f980909e9701140334f4985ce07f27a3c3f9002129563848a549e8b00140de45f38eae15142f94f43804637627a0c41f07b601141e34f3f8a46159a643c01f18cd1cf601c83d1190e1cf46914f3d993e01ea188c6a906211d0e20781730e853cee02585609e7305b43ad4f37845616dc7634f358a9a14f431f4f33856a0a12798c6ab0b563522797c1c50ab714842ad4f2d865e1b6a2b2c431009615941e34d9787fe365a111c4050166088a795c01b07513ca620683fb0bb2137a793c519088d3c9610580789bbf05446ef4f238d2629da790c7b50a16173278fc11309193c762c48ca69e370ffc1ea83b29c0310141ed80b1088d131603283c502163502261c4c51c021f62061c0c308ad118e261807a88bf118c315845e945f0acc5174f198206317a372c6850dc93c5e15a86729e2b10143a14e49809a3922743c1731d0d3c4e03082d10245000e00187449e2310541dd4cf599ea076a787c57f0ce9118622484608f1b14843c64f0d809610ac1e24f0b8216123a784c27907193c1e3e288129e0b00140df4f03834a0a12780c407076d3bfe137838c9dfb00b40df4efb88fe105c765497192e225fc06689849df3062c6564ef7842e020a082c10501893bd632386729de7133c33086d49de313ec073c36d0df1035e07380d700213bbe6db876980620eda09bc0b900321da409b4eed84360d0a775c21503fd3ba6084810500213b9e6e880109dcb006c03c4249848a0924155480387ee200a001cc6d18de106c0014ee38432080271ec01b1c793b860878010938f15ec4e347698ed21d2c03e439184ae070c1c84095807a105c04a4edf842a0d0a736c6491cd93b7600d8d1f07513b6e01a80589db30fec1004ed7809a0f1a635c02d01d91cce1ca873282ab02e40aa8e2d0fc331ac3f04e79805a39e407747d7806a1f5c3a24ed5832e361264bc20b0ba1130e64b84c289c31ebc70643bd807a0ef226dc4db07da1382769c405014e0202768c3fb028a080a088c111020e0192767c69114593b362128446900b1d3c4024d499a92))) (q (ReplayFast.packedGroup 6 0x3c9a83cc1970a1141de40b8ecd09f23c320b8c1711ea941d614181670ed61e1a839c72d0b2e19ea811c70d204541461408e8903b90a1615980cd050940b62cb8ca2a053148481450218a9e29ca084c107021202726fcc6ff138104ee4e989d6821b043409d80db1bf140161cc84071d213f2e04f836901391a2634482da9f73008c0de82c50f9e3744810445382b601da087c453021e03127d9c0351f713d9632d867c9aab012c21583c6936f10c46aa8c5a8b6316c42068e90936326c44db82fb13813d8e10781fc815f103c0574e7f9cfe1d126dac4ad1b693d2e09681809e9303bc16380f49e0308346a54e8d841a41aa6f7ccc909bd149e29385689a47199c31f428b8516151c0dd4c999b9a32640008d230fe91efe6f787be9baf101c6eb80311e0214ac29f85cd1b8e3a32794c0391f653a4e0cb8fee844f00e420a8226844b08940b88e929dcf0b8c0c344b78c761b5a085c10b09210e9e25b83a69ce310bc7384e7d95de0f3457a4b3f80361d1c3d7807707560ea40a88b3e9c7f40b459c4def8a8a17b26eac107034536ee36590508d7f1afc7b14211842207fa6a8c0cb1db931e673e814c972708e47a44b6b972605945e14b63808a0f6c7e54b3f8a5611647944b1580662ee2587cdd51ff52c3630e8b0e811f0af401a8827011e070c5864b0f8066188c61f4b0d81f60d5463c4b038a3236ea399c4ad1d81047e08f8dee89731b4c20685e6806700cc25c4105841e1cca019c03301520412399c1e900463d0c0dc900f0cce154c1cf86390a4a3fec0ff80bd04723b9a082c01b00660414311820d160e2e442978733047a0eac01e8b951a461eb257fce1f0cfa19640df44b9897200ca399cc7517150416019810509731ccc7a14341885e065c04e433f87b63d2a082c2050066170c1d080b5067e188c0f480231e860b847b581b9051e154c31e839f0a4a37bc6e880111d8e041219fc03303d2406a098c1751ec9023622c8e5080672a7c8388c9b0f6e01b404680ad084a201c102823b0142319400280330092011c6a881d304f606e41af9046811b02342b8852f19361eb43db806d1c7e201c102820d02a231bc3da850b0b8601bc1d08395067e00d46a881d3068208f46ed8b950b520fbc1fd85bf20b21074098869d011e1e4c5b18189097205245c79005197e137a1a0cc9b0f6e01b401a8d5103a6201c1028e3f0f5a0e547af806f047a40441a08b3f02a62daa1a0c03502622d9a19fc151160e08f46ed9011162a16a41f783fb160641640ad90450d3a2c34587851909b90236118852f19361eb43db806d1c7e201c102820d02a231bc3da850b20e60cfc01a808d104e062420e823d172a08f459f8e1302a62f146a78b6a867f201c10682051c7e05442978b0715fe384c0a9823d046e08e45868b03162a0b8c2539059029a1a74060833f208e0d02839c23120e600d44138d51083a074c7af823d172941ce5838f5f051a08f41308b1506861a7482c413198de16ac20e808f02621e4a6c0c02d008e3602838c623176d1f4e07e87d29b27129c6c9506f9a4e1ba24e9c6e11b461c1c38489d29b9b16ac6e6506d8d3a3ffa835c6a7205533d615f8cf49a33379c68c8d8ea0d330bc833c3cd183d41968329067079a2ab2833cab320cb0f4c1e78c22a0c7106c3c950618d4a40aa82fccdf037d4096812874ca0bb3254263505b8c761b527a1c1e91e8538363528c029be337c470650598b56173282bc6a702be3522724c2891c9141566a98dbf1c81414e2d58de29e6305947984fff8036135c26e845902a23ffa828c4a702ea1372806c28d2019044601f80ab1ada04446c24d9f840637146cf4e51880214647284e0b82a64114705504f9e5e3e1c2f74c998b5632627f5c01b0a5e3faa764c45b092e3b22826c1610d4a3522825c3cf18f93ff62098ffc8b5f076439e449d8b5e12743c94c9f993e3c92824c5c103fd411e16182aa8e6714ac399504588323ff2821c0bf08e5410614480f08a1b123c286503f84121aac2ea503d8fc614ca62fc0fd18bd40ee62e8d568e371c6c6695039868607d419e503786ba0e2272dc5ab1cb540d634e84daa06716ac20a8792a0631cbc1c6502f86c21be2816c45b176518c65d986ab1719161e7d1858688c311243188460a05716ac2e847ef8fde2062814c7db0fd61fea7a6c24b1e99409e19881bea04b142c2ea5023860a3aaa810c0c10021407e67986709b3333cc0ee47cf83da0794155419b8136066c3e78d98a03b041c1554d238f72348a6d7c011017636ba0a0c10d0281406e10a8f5ea02f05ec26c4dad842a35826cccdad0345066e011803f0336026c80b47cf804600fc04d8d990f9d403e01181ed201d406610a8ff4a02f3664155501586d60d743984db1841236c26dac42f032e36d40a750139bee080a745c5ab1d154046171821503f9403e14481b8a01b02f40b68c6a9ffb01cc7fe4fef895a3fba805c5470c7d4026670880ca00f0d7c1c3414186ca05040d14e53894e394a594c03f00960f923b0c76116522da60b08b6896531d845945005800e06f2801c1871fde0612738c0471ce108fe024823ea003090405043c980960f22794c40d1e52179a599d00102ca05845995001971e057c59d4fff80fa34641d44fcf9f9e38327fec49f0f2538662538ec0896312c470c4ffb840237fc0ff4ff98382) (q (ReplayFast.packedGroup 6 0x203e4078d52a0630f4c58a4221844207f27c4c0130b5d3dd60098f7500f11fd62d585cf0fea1ff4637874f1916000403c4f779aa631a472e4f53880a3d4a3bcc235083a1de27bacdbf2095390e3d388150ced374e25f86ae98b30f5462c4d3b8e0e21624dcc57912bd26d64da82ef137134ae3a68d030a16116481a85d49a3f14041b681130dee18ec249454b86aa03ec3c5453b8a9614ea021c04300cd340e00d8d1f075933061ce839907d6137423d469b8d3635f2575ce7d15d5099e1ae8267071d2ba61ae8269071d2b1e15f85850ce92aee1b086f69513330405b47cb8f962b3a520c7611481055e5638ae902ae2aea51ac0231a5528ce6818b3493f73e247d847cb9736058459a462f879e00ca302c6051d71117640c88130fc61f2c29a862f08b927de4fd8a33097e12ec4fb49fb946a28e425e89fa946728cc4fc40d5858e2a2406a4d2b83ca06f24c3cbc116ee056c56c41cd839a261a63cc70b13192a26146812694832afc7bb8af0947f0fac1fc85e681ab0b1c54480d5054a0e1a1a8c3511a55063e271818e942b205433947dd89d60d6468d460590361f7c28b45138cde1f7428943f5911a0042091c8870021042e2bd8581142903961f8860481ab03543948a89071903560918c791a76374c0728f75147e390c5208fad01aa01141498fad0216080c6cf83fb08ad042e1af8f0b021611441fa85089eeb2a24818412980a604a27a1c98f13221bfc4c64cf399e60afc0e181dc99831014043414b8e161c0450c40e59ba60d7c09182c701ca0fec0a580e1024d28ae2b8856b1455273625384d6905b20b47b340e59a76048c10140d585260354072873b1b060fdc1fc8f75198107360a881cd139928ce51984c114713c663858c3487eb0fd41014dd395120b1c1c34d3b95120b1c1ae8386947f0b1c06a8a3e94371c1450d4c1b941e284437f8a1296cb05645b24bf789e23c62354c6a917ee301a354c6a90d4e306a0a3c35f028d330622b869b0c7d31e61b09046951309a45444147828e067a544c12304e207f2520c2c7024d28f637f8a3a945728f45154a3f852a18dc0624a3d947a15d42c1857f148128f651e85790afa28fa51eca3d0b0a2a220a3cc79028d315626084bf126d14a60099054839b130425f89ca82470b1c1ad8387041e048c15582372091048e163835b070e083c6e98293024607346be873b1ba23152091c2c71a7603843338f430245073629482c706b60e1c10782371ba641240e68ea68a530d6c82341d184d207fa0e6c29319820fdc34c84af039a1cec31f81b703a214a20e6c3f707f61cec0e681fe930f27344c384bb130927364c789cd097a27526e9c2c7052a048c3338dd28e77039439d4fa18392026c84345078692141a714c01708361cfc70980770e921d043a28c6f002642024c5c51b0c4d260e00b8e291aa50ebe4c683af131225ee3228672875f26341d790b88a0f0954630850706f10ebe4c681b312f619dc4c685710b0a15ec4c1898b0a4642ec1d78cbf0bba3e844c750bb931a3bd44c250b99e2e25fa85bc6930de5396600d81651cb142d60e4824ea16700c46ed820f20920fbc2df8db71dde18fc33481c0a10b0f4c0194c8f8862323a742c3ef1d0936ae40b8dab01393de67bc8b669ff71a647fd4c83804e320a7e3c39b07320f92739c1071bfb13ec0d144918736107c1fe43c199c200441e081150921114e0bb84528b67005c739453b873214ec2d945d98d7617643668fc680af023c02b43bd802637f41de4ead880e1284676846d0732108480b8e511d5a197c34685db0dad1a263cb8688999b19846664c5b8b6e3fea126c24d18b53ede227844d0299114e208822f1f6d000e229815b00051ace0e1825303b51ac60e4908487031ac431486b286fb0b14155429787020a5c1be4e0d8a222e3a6d3cda71c1a301a6d3c6a71b4d42c61748d9e9cdb19246878e6c94bb1c1c52e507d857234f27fec40720f932661e68c98872f0e5c7fe481f883a207a853c423214d41ce16790729ccf02f473342858caa0a12344c3530d113c9e2008f26851707bc1454e4f8952393a759c1071d6533260898cc8877f10b41df413380e604ca73ac02d1ce939ae1fd8e6aa15f1a4c1fe50ad879a2c52855c6990c7d0cfe7a080b1003e164c19f50a98cc606fa29bc4690a6d40ce1cb9032a14f0e641ff8d649aaf10c46ab50a5842e321a64bc5ab192d428e0158c828c7b18f431a84769aaf35142de824b001a0ff40508df71aad4286236909f805e3c6a84ec3df1a85024e20e8092a0b3187458a405b87a6016a78ec5fb1e391d0e05887428dbf013406083c502261b7a664c4f919910e9e29785ab072a34d43d787c3074e416284dc6ab1811426610a8200a12f387c07650958aae16ac20a85f0a1270cb418bc3170401409e81381bca12317fc847c36b0de94236003800b00cd422e0668b4aa1130d8c100508786d2093a842c3691fd9297637f870514b9420e5ed8be508b62d0a81bc261059640da701c01b1c060eb23bcc779012142060478e409c473c340258425078e205c63281131c463ada83fc4a702de1362764c1631d9138c60138e309faf01141e38fd700cd329600d839500de126465250178a32405a652c7930e8a114a027c005009e32941da507d87c23c9a7abc17d1ead41ee0fa80a09b6316ac6d84f278842) (ReplayFast.packedGroup 6 0xbb41808303060a0bbc5248a0514fe29440fa86911d9e292c50e8f17102620743c08ce318ae095c4e48a310bc63ccc06381ad13ce0a145338dc989aa331a6dccfab036e29d2347c3090d1e29fa08dc0c702351d763488a508d1f0bc41838a51140a075e09e83651ced0356128825304ae292452c8327071a094c524825714b20c9c16182510dfa0e1c15381d701aa279a0ebc2bd06ba0d7c5258a1d0386152c3ae881103ae1a3a660ca5103ea292253bc99513ef29443eac1f51495077e0e281de8ec71964839462b89421372241c0fd1f3e1d743b187d1103a120c3158672890b3e3c0b3876b0f390a7614e87d5090926de8578a7682d3059c63881688fa7372405145f780aa08ba0c6c315040504061598f9a8117022c080818c8a03033c06588668217390c10d836104f21c7c1c782cb021631fc21e84430a0242e455d902f0d2617fc2fe89b7001a002403480b68a0309e41b0871f071e10f4151810b1c860c5428086950bed140628083f91e45140622284350a0a10cc1ce8491091d042e0858e43062a36e2117c65320a1051e7bd8ae682170d8413c871f071e0b3c16582a1054631fc721832f065a0c54718902f0dea3bc475084e309fe140431986390d26003c00483eb1c96051c0a680ed09ba330408588fb10ea223c4b58949127a03243278c550fa5042e17689f71d6a177c1178a411102042c3f24eb58012189c769857114821f944404ea18d261a5438f8433205d3a7e1678d2c9cdb071c2a549f7917e22dc4fb8f189c9717e46d4856f073610ca2fbd0910bee1bd2721c71f1dfd17de2fb82029c630b0c19383889c5b34a48034d919cca3642711c34903860adc7254ca785ce329a70bc1af03fd357e0128dc287db0fcc1f684469abb072480e4cbd80363c92653cced026a36da638c15316cd31462d58bd18dc610643dfc5570f7e3ca25e3c2151abd2e761e78b14972b1b4c3658626950b3c946388c8a94bf2a14543870d14bd2da60a98b6897230a8c14f81a68507033c1414b8b819e12f483a45e58bb617941fe417782ee3d5259ec41f07b63f5a18bc317010d2c3e16182cb037d2c1e18e820095431af41158a3e953708ac7fa47b3856a39b2360c66108e51ad635a86c11af91af635e86cf1af91aae3d98c950f6a142c0b186ab098e0f9c2e64a8f8486333a50cc6630529283e2db8ec71ff1280e3468d5c89fb13f478f45938b263142500c1c70bd615624ffc35f034d26560e1825703b507560ea878b0f4620441bf81d783b219da0eac1d503ae390c1bf498986923a52401c49720c5084e0b982128feb0ffc1ea8e228ecf082c3fa46cd8c3a42b2364c16b1c611aee2db841107f916be34383508867108421e83fc8793072485f81f2875f00c46db8fe68083082c0208bb885cf17041729098826b02fc016817b051a119c07a4041840a16dc1738207080601040ff85431dc6153c2a6853d04622e7c16c8b891d8e0b945b38f351afa0ba45ce83af07e6371c22a8451173604d45848e171746329c2198a9b002616bc1e48b96886700fc401413582b638b40c587530ece04d21d7cb9d16ce2e7c24883fd172e10942118b0903422e8c653818b0aae10d44ca42e9884212a41fe4041880608142db82e7040e09441d785431dc615340208ec705d22e4479a8d7d095e0ff4248842508462e2c5838c8d172901065c6852b1c7a3b8c2db81ff06c614f42a6854305ca10cc016901b039232f479a8d7d0f9e3dac05f8df51dd2045402081168c030b2c574443382a2100c3b086d31b8e35f4648843309b90ebe1e584030b6e07fc2a18ee30a7a182c75a83af0d921aec1e98b910c022eb2364c3cd079e2a821d7c3cb0c1616dc0ff8ee306c608c42a1805300460ebc1e68b9102223b1c547824f16ce31cc0f2875320361d1c59e81531d851aee29e8ee30a8616dc0ff84031d6a0ebc54c8a9d0c030b9420f84910786114479a43af8a8614f42db81ff1d6a3b8c1b1854d0806008c7a08b8b05ca3dac0888f351afa3744127801103ca1154846843507f90b9e102820705ce2e342db807504a207fc80c8ee31e6e1d847fc81810c0206ec0e081c900461aec36483191d42342430b81f3055a0ebc22286cd12ff25fc5008a030e0a27fa4bfc97f14321c24507497f8e0e1c4450946cd95462f445d28bc716820f4c70943af931226044c6897f1322313c383878110260eba35dc1c906860b2c574861503e518061028207171a3cdc77185b71d3e100c2f342e7881a16dc2f384b90d761b346be81ff1dc62c3c17384a71922180454c80231f720702300c6010c2e2e545c88f89083e2e2a65ecee305ca378480c8f5f051a14ac79a81c91c7a02fc65e815118d53fe62db84091dc6153c0188ff89eb307647ac50c19f96068a2d9c0350b6542fe14f824ea17b087c6674751806a3b6c3a88c8aa1773ba40934b1187fe0f7c1da4a8f951e3f4c588506380e2418a711d0771c4536be0168dae98f731ec843467b859e19ea85cc3611b651ea625f87a91d3937d61b48df4a03b0da480e50878c9e0c1414050818cb63f323afc2850ebe28ba82ac4ab0a05018616880611e260aa4755857103e53e0603f81868cbb19747c0504b827a026c0d041ad9e2606b47744ee18c8a19d208ac1151dc139de1928e76961b0f3c5865047899e11ca3e4c5ab083a1f2281acc711f65)))) (q (q (ReplayFast.packedGroup 6 0x178c2ee86bd143a15ac2c0857f125a344445946bd873e00241cd89651a2206f22b5c7630bba178c17285710c3a0fe41f5839f00120fc450e85810ad61a2c6de86bd19ca0702467c5f90acd15ae5de8b530e0e1c1451f88cf073e0e6c2b586bd054232e25a9c39f073625a468888c0947f0e7c1cd891d1a2222c250ec5dd177a0e7c1cd895d0ace15ac2fc86bd05420a944b183890e0e246a3b1c5e705ca15c41cf839b0ec6287430585668b07160c2c2895e943b2ef44b289670b0a1c2c49688cf887e25423b1c5e705ca15c430e8bbd0ec62594595896711761bfc1658d2d12d11d8e1cf839b0ec6159a439c39f0736257468888b88ec70e7c1cd8d110bf222f445f86ff1181179e2b8839f0736179c2b582a10d01179e2b880090bce178c2ee8cd90379179e2b882e5177a259c2f389690e0632d448e45e785ca259c2b883f907d621cc48e87630bce042c42b487399be23e43278bbd073a0e6c157870f060a25446558fc310e624ec68a87870e6e04744a384f789ee122a172c571177a00241728c9f16a628fc0e08cd90cc6233c5ef8a1d0ae61c1c4b18bf38d1635f250ec2e5193e15c45a98a3f19b228744dc4bdf923e15cc48d48cf85ca2d4c64f8571147e336446780090382155430e832b01ca2f7c5f94b5385ca2ef42f18cd50cda2d4c21f89b88f130abc84340e5a06e1e240724cd58456178c64f82e50c3a2ef43058bd917e60dd466a8f991371335666a8f9912d5335621f8bbd1f32254c48f87010f1225b25a9c573129e1c2c4b048cf91a615cc46749b996a626e44954b538aea2d4a660c9250aea24e264fc2e50ae2002464f85770af6417c4af4c9f8ae2002400688b90aea15cc45988bd1f8e32ac221806296d300240de42e58bbe0b945b48a950bbe0b945b485dd177a110c2228c67117e22f438588b698cf15ec2be892e85cb182c17248d191a22322599c92f12621bfc49942e58b3e17742ef85550c3a2ef41fc839d16662f7c5f9820105ca3cd25fdc39111b52f7e5ec85710012081c5728c8718ce42f405383c897b30e641cd8bdf0aae2f62599c8d111aa234c464870b087e2332576cb33117d2a5654a884095cb0e641cd8ae50aae2bb25f9c39907362fcc2ab8bfa96d3002475e4b538ae624ba595cb2b12cd2346469857911a12cce458870d11792cae4b2870d12392b56489892f0e1a24c255cc48b10a12a562bd885894f3212c2218912864b0c941004a77960e06e253ac8ef05f62402534ce5712290bf626880e308e90bc617e82f105ea235217ec8c705fa2482533c3f904010bde17b88c5061a243a17bc2f705f62352528c3eb0012020c1968080949f0fac0048f4e8e7f1cfc1de85771c79292e3348478949307643a84a31846a16d2517c55710ad28762218858940b00240068f6e8a77197c2a942ff910a240417f89208813102429d49f785463482235c4a1073211ac2328d90896f18dc25b49e781e2410c07647d996d22cac5a647258aae0ef2263c7d9098d19ee392867a939312ac79a497b952a0f3c5a9400184161de411a8001193d20262f187210db51f561688d5c8ebb1a2c32b87150dad18b631685328d67190c3428dd28d1f0a7c150809b1722093c27185e90dc918a616582751a59181616080c90c92343c78b42c5842a3daa0b1cb33058a2ae40b18ad48a471a4436e45078cb2154a1c8c8e90e1a239a18dc71719a50b165998acc83c3407c0f0429b895a10bc83c428586be0d7405042618c861c2c33941d586ba09841c741b18c9e0a0474486b2835b0acc064864f061e202208ec0fd145d046e66a881081ab29f452c82bb035a293c14288190eea035408d8a49023a06dc53a81b114fe0bd452881ab146216044ca87d4836306dc53a82bb14e206ac5028a3105e6160453b411d823629240d68a4f01aa29f452c8a6f0e22047453881ab066628145188fad036e299c53a84bd0b02181208ec11b149229f40d68a4f050a204c3e38a5914de1c4453f87310c86302418d833114a2281425f8fb08237035453e81ad149e0a1440e8ce314b229bc38882bb02360b1c69e837b052e28741a4825914963574518411b86120c1c53f8a711409035653e81ad149e0a1440e8ce314b229bc38882bb023628c40d880d5149209643478c57143903560d8811b146229bc52c89e714fa06b45278285103a338c40d873710321dd438882bb01aa0dfc1a4834713ed035615d825106e2035452589c903ea29441798a0500fe06dc53a85810536075408e429b853603ec0ee8a1d00a6026c05b41b1823628c45378a5914fa06b45278285103a338c38882bb06f60a5c1a4834704b23304525411b94de29644f38a7d035a293c142881d19c6206c39b8711057624cc16281ab0362292408d837b20fa0d2450e8a4b039237d208dc2bb05da0c243478a7f143a198c07d811b05290a1652c8a6f0e220aec77a8a67050a279c339864514ea0e440d98a3087230aec339864514ea190c53f86770c5219a42bd8a791e3a148c525834904ae0e440db837f01fa29243d18a690f2e112c630875d0c7d0a1652c82bb14de1c4477a8a671f5a0a145188db914923eac53a82ed057619cc33b86290c8615ec53f8a79063e3c74528850714950a1652c82bb0e2206cc4bd8a74835b29f45378a590e223c5c53e8a5914de06b432482bb19d506b638882bb1266) (q (ReplayFast.packedGroup 6 0x2422e902705da051c48d82e50732305422f88ef0ca62c1c48f871908f9117e19a83311242172c463445d828e141c48d8229096a03341728bbd0732117c490864b182a1a9c2e588c70caa247c385891909a2245458381ab116216045fc85a7123a1644489845d158d169e2aa843f0b4d2c1e48d839f00120e6c47781bf1f16344c3c2891d0fc615cc3e6c5210a69195622f850704520fdc1f580090caa135c32d8e1f0cbb34bc0df465587322ef40a3845f12420b9460a86a70a0e08a40668009001e134448a865519be32ac477886901e6374a32ac0090b46175670f81be88bf141c11484b5019a051c26984d5123224540a3891b0012117c2ea891f19b2417a2eac651028e0b945de870512461a2c46786d7123a198c2b988ef08ba3aa222fc147123619441728bbd0ae2117c48f8705124611743458ea90dae198c477445f8ae2246c32880091a12163c0df891d0cba148406385350f9a117a283c229019a051c1728bbd073e0e6428385d509a6197c36b89190aa61a2c49187050b2e247a2eac14705ca2ef44908399182a1a9c5fa4507845203340a382e5177a0fdc1f5839f07320bb42838337066206bc49088ef1162193c15882810f02204c2ea8553197e196426b843f123e2b1c48945d59cae1c64563891e8a0f03340a383f9064a19544908bbd07f200240dc859f123e1bfc4918eff1c2d0c961fc83248453033411483f9028e141c2ea89208a0f2ef40a38507123e29de3858919088a212a283c399177a0b94354839f0e32141c5de82e507321aa40048f99204d1c6600485970b46409a32ac331160d08a60668399177a0b9411486a9042a195227bc39d073613da32ac399177a0b9435483f9001229dc1cc8bbd05ca1aa41fc80090caa167c58381c08cab2ef4386869d07f23c24690422987f208a406685d585ca1b6c192c337064908a632a80cd028e0b945de8399182a3c6465c8719040a0e640048cd50452409c29585d50ffa1d3c03d8ace997325ac15d839f07320e6c0d581af1a2609b447e8961165619242b985210a6a1f9c39c8cb905013c665de896b0e0e25bc1fc8f089e1723545de896b0e0e25bc15d814705ca0e7c1cc8009073a22fc0de81b904b2199c2a98cd70ae216244878b2b068e0bc40e281db0ee61e9c1bb4f0983fe3bfe1fc90910d2e080275ec00d07e2027404f85ff1de11c66139885a8cab195438c4dbd85a60e641ce839b0d023c2c2d28595129624c46de896690bf196c239471985ca0e7c1cc87190ebb19642cb85528e330e64004800f1c3e23f40df82d31eca24fc38c887701e6422a38cc5a319551a26004859f1d79195606682e507f21b6c32b86d50d220cdc10040cd828e0b945de88850eba3bfc44780cd0e1e1c24448889304fb195c34586d4819b03344408eff1c3e223a066c88b1dfe223c3ae8147110a0b941cc8009073a003c13e82af1e12217c07680cd11221b6c32b82ed08f61b5438c88890d22224c32a8d1511061a243bf40cd84fa3bfc447875d028e22141728bbd073e0e641ce869d0e061aa4449833d182a335c352865b169a03344444f099dfe223c0048cab1f9a19642d181be9dff051c4428bbd0e22222c222883c8ebb051c4428bbd07ee0e7c1cc839d001e3b843ae888f0e221c1c445889301be1a2c0a486bf1afa3174331888311020bbc5c4475d828e221477082e5177a0e7c1ce8eff11161c2444986bf0eb93bfe0a388851dc21c8c42f84cf1112003c00480ef0732387c84588809dc32ef41fb83eb073200241ce800f1122137c386888f2102387c32d8ecf81da11e218bc66108f10846004865f2151051e1fc83eb0012051c5288279071a0c5c0a38a5104f2086c1c641478ad60e645de83f70012003c0e8838d1d9e2ba416682c304223db418a832f029a03b40a38891111e1bfc449810b1dc108467678ae9042207441c680091eb93b3e10881d1071a341c1fc818c8ad70fe41678ae90ad609c40ff456b859e2ba41fc856b071d29461f5800914a2020c138838c9a0f0fe400490990626341c0dc475f81f61d7a65ac5ff040509be448888f0e16222a108cecf07f2424c76783f904de09a4108426f996a09bc7678a51177a0fe484c8ec706260c64770c3990012003c42c885b107a1bfc0a3885d01da0b346964ed389f6336a767c38d03a309c41fc81d0919f0e7c1cd88ce9d6b2a5442b426f9e120fe4849827904dd1f661cf83990012154c14781b884df09bc1728627088a0c9e5de83f903fe080413385ff06320b3c750426f977a0cbc13784450fb109be222800f07ee0c540a6832f04de0c9c5de80091d6a03b407a908118fe0d847504eb58732086c0a347d99116224408587011125055e3ec81569d433a8475a895b0dfe255275ac7050e1625ba750c96b12da1c044a94e898cc211ea2fdc39f073617ec6294b6f825e2dba72bc5990b2e2b52725ce4b12de1c244aa4e4b8e1e1c0c4ad4e439c3e23f23b1c76312d61c444aa4dd3819a2d12172c61705c936f61dc8c0a9b730b047704d5d8cc2411a690c96d0e0625aa687cbbd0ec61c343818ef112d933ae5de8921123e1bfc38589231de2246266acb8919730dd45bd4c9f8e1a21625a9c319065e080250ec70b12311d8e386870f12a51af643a870d10d10b9617285e78732304a2b5c35b04050b9630e839f073615c417285e70ec6) (ReplayFast.packedGroup 6 0x1bdc5fd8633038e154c48d8bdf0a4215646068c1d0fd612043ed4283828e247c06f845d17e6197c331891b050616042b98a3e863f037c06681510012003c1c880f502af19845f940df801e03340a883f7010e05340a38bbd073211f418f891f12461bfc49084d30a6a037c329815681bf051c18f853511de247c5de89230dfe248423e80cd02a2002400784cf01ea037a29acbbd028e0c7c48f89230dfe0e4449044d3819a05441f580090f890c7e5de80cd010e0e643e6831f0e0e244417984d30b4e2fd2269c3910ca60c5a18fcbbd0f9a051c23e80cd010e2434179826d0b4e134c114c399073a1b04114426d819a054417283990012003c36d8535099e23ec07a893d019e2d12043c0cd02a2051c1728bbd07320024007808708fa19243e68691063e3bcc07a8317127a23ec067830304da169c5a24649977a051c043847d019a05441728009001e247c49186ff12421a4418f8ef311de03d432480df0db634341768b0688fb11f44004087828e2ef41cf839d19ae19540438763123e28744904087819a054417283f707d60e64004800f063e198407a84d90db60c8c04387ca8cab03340a8814918ba0fe434b90911dd511760a38bbd08ba195448f89210dfe248c35383670d2e183c37a46a7819a05440a38655177a1174490891f0e16246437f892302920b941cc8c150d4a1a7c35383f902d2226c65a8cea82d3240409783510f3a1dac0b44655977a1174066815107d600243b186550f8b11140404655819a05445de845d0ec61f340a481470f8a195476f8c5c8cab1f1422e80cd02a2051c19e86548f8b03340a88bbd08ba1d8c3e681490f8a0a441468655819a05445de845d0ec61f340a486550c1e3bc232ac3990fce1c344868655114d1f9e1cc890f0caa22a2148c39f073a31741488cd682930fdc007814d1da605223e6cd210e1a1c1c4b747c582a20fdc1f58399073a055c36bca4b09bd11762b8845d05060e46172831f019a003c0a883f7029a0fe41c8815107d635a41cc86d716ca2b3a36bc39917110a0e0668151028e2ef4004800f050603d43308653099e1b5c5f9847c8daf24643828bf31245194e06681510012003c07a82f98cc20e641ce8472850703340a382e507320e7418b88ef056a192406f86db05da3aa4409878105063a2448a40df977a051c06680df12461c1448c84cf122a033c1cc8b4a81bf1a2c0a883f707d60e7c1cc839d001e1afc6be8661122a136406780df168a052417c8c5d12010c5e5de8399073a1c1c18b865305ca1b6c066815107d60e6400486d705ca1b6c066815107ee003c75f476f873205441f580090daf3d3c0ab4653819a05441fb83eb073213642d38b3502a20fdc1cc800f0baa037c0a48c5d0ca6195447680cf120919561798b6e8ca72264067889e8bab250406788fe8b4f0e7c1ce86be88bb03340a88147177a0e7c1cc8009073a003c48f821108ba133c49e853511f603d418180cf0b4d14d60668147123e0b9418f85348b4f1afc5a2431f8cc61a4418f86d68a6b0e6448682f31712134e1fc839088bb0e641ce86c105ca1b6c06683f904da1a44114839186660802114c93d02a2002400788fb01ea033c114426d927a0b9436d80cd02a2002400786d51a1a198c47d80f5019e08a419181c084530e645a6815107ee003c0a68a32842305441fb83eb07320024007847d12a61a2c6be86610cc6136407a893d11f612f40edc0cf169903360a38bbd073e0e641ce80cd045211742d381db04da0e44269847d0d161afc6be821103d633521c8c57100121d8c268839115da06fc2c48b2b038a141c386893f11fa191c67a83750fc9141e2228858872315c41cf839b0b36344c59583910fce1f1439c88130a0e23ec3c4896a8a0f1c3475488fc87230e44386893f12c2148432385348723257c4b5864b0f9909b60ed85a708ba051c1728bbd07f20e7c1cc826d0aa618cc32f87630a0e23ec4b58d21055e1e2446790910f0a2cac1c887750baa385c57645d5932a10fc633450785ca0e645de85a704da0e7c2a9865f08ba1d8c3868335888a216a136c1db0b4e117411480cd028e2ef41cf839900120e6c0df81c11a220cd4386826d165625842b98b9e84db1c441cf839b1a220e64269833708be254413685730a0e2fe219ac1db001207040df845d019a2ef41cc8335066e09b466a4335873e0e6c00481db037e34442d3896512be148447d865308ba2ef43b1896b0f121e1421f87e3137214d20edc5a708ba08a4066814705ca2ef41cc8009066a305432a8aed03b6175438686a71a42233c595875d204e257c2bb8bf88ebb0e7c1cc8fd88bab2ef42d382e5019a08a422e83350caa0e6478583310baa216a0edc655177a11742d382e5019a08a419a83990012076c333828f037a175442d8399177a11742d3865503b60a3c0048667037a175464f465585ca0e645de85a7019a08a422e8335182a06cc0d58f190e1a257c2e588d283b715c41728399177a169c0a380cd0452117419a8c15073e0e7457682b70caa06dc2c48f0b16561c3434f81c51a42234c66b8259121a076c3b7879718c119561cc8009204e188c66a45d584e633522d3c2e500123e642ea8591873e0e643ae4335977a134c19a866319f211f2283c37517b911f623e895b0e0e254a23ec7110e1225b222fc94f0e22257a22ec0cd0a0e))) (q (ReplayFast.packedGroup 6 0x1c3c1cd8e4b11c2347c4a18f99116e064415b81c304ae15c42c785970b4225444a7892905ca0ee4840855b10de1fc43bb8f9c81f7037c5de870f02d223844518f99116e03ec0c8c191129e05260a4868881f7095c2b885a112520b94840886f01f6015471141918a56002482f416981be3e6406680df046605a41028689061210fc04381910ae2163c0d688e311720adc0d88e1f11ed06b632585cb035a0e8c108423387320e7432d81471dc211ca0d6c8b311ba06b4496421191be22d449d81ad84aa0adc0e185210ee106460b4820501be1a2421f8087001200341cd8cab19be3f0c034819120ca0c2449988b311ba23c446782b7036215dc496419192722294438875f11ed05a606680df010e0e64004839d001a003c21f81691dc221f4443814907ea0e8c42f888882d3037c21f8169088a21320b4c147010e1114421884f074621540a4c5df0b21051e1cc839d09a2217a08ec8e30746237a081c8a50746227a07cc39f073624b468988b281bf2ef438680df177903365de870d06de002400781510616033406381690ec61f340a4810301da38ac0778291121a0d1c08e88a706da13ec6d480f8823b0e641ce812f090a12d4239410382a22ef40b487630f9a05241b780c706161c341cd811d114e06b41a580e91fd223ec0a38949055e3e6c48681030efe1e0434b8cdb0f161db43d2909109c606441bb823317f506b6063830b02a2002400780f5127a0a44260890d068e04bc242416982a2002400781692102387c07a416982a20024007909681f32cac07c8151177a1d8c3e6814906de031c185870d073e0e7425a846f19ae24341a3814701d221d415c8485025e229c6878cc90bfe25245fd80fd038e1e3c3cd834e828f031c18581510012003c47d80ed055e3e6c3bf87970b5e229c08ec36d1ce503e65de87cd0ec60dbc3868399073a11cc65886691d32424447d894917f60abc7cd8349038e1dfc3c58103114e033e1b683e8819b033c08e8211177a1c3406680f902d223ea07cc151177a1d8c3e6814906de0c2c386839f07320e741cd82af1f361dfc0d686bd1fd2252423c863321222fec1a4814715da344c1688b2b01f2071c3c541ad977a1c343b187cd07320e7423c8e99129203f40d6421182a22ef43b187cd02920c2c38683f707d6137c49e84c11692293c520411d819e084408e85711c3e054413680cd06162ef41b7858f0b2e0c7c35286a3098223cc49d8939055e3e6c290903d0f090c7e5a48eed15810b9604389370b2e0a0e1d1894e823b08440678e1f02a209b4066808707360a0c18f811d05ca2b0c411897a85cb0f341e98abd10462a42141ce1f02a209b4066830b177a1c3c1b78c5516922d7c172833c8423033c70f815104da03341858bbd0e1e0dbc043839b04220a0c5a88b4916be0cf41e6811d05ca0c7e7e3844114090b960438bbd073e0e747258cd70cb2253c2978aa116c104761858bbd0e1e24a44788925126632ac1578f9b09ee21ac3c389270e6e0472141c151010e0e6c62a84c102b6250421f8149124a2cb41e68b2e8423033c70f815104da0334185839b04223154260815b1282163c2d0814909ee24ec4928b2d077224d2108c15104da0dbc76f8b48819f033c70f8151177a1c341b780870ec61f340a4816903b624f406586bd0422199c4af83a3072108460a883eb1a723d5452041db87320e74334847a82d305441fb83eb07320e7436b40cf82a22ef4386836f07ee0fac1cf8399073a0e6c06784dd09be09b43e688fb02920abc06486bd1fd2252423c863321222fec1a4814715da344c1688b2b038e31ec07cc0f9024d051e1a482af03861e243bf878b01f2040c453836d1bf9033e5de8009019e03340a382d51f322bfa067c70d073223ec06784751279051e28088f3019221b2066c39908e9021e5de839905ca03340a8808703b605a4108828304da30540a3896f0d4a2d3423a85d4828f021c5de8283063e0e640668151042209b40b481470e0623f4181845d10ee03245a2833d05c61dba22ec0870506002416a8dbd15fd0c7e0668151010e0a0c108826d02d2051c1728bbd073224844778c150d4a2d3406480cf10d2420448a43179c96248c490870112310a0e0b4808705ca00246848591037d08460b48087019a0544004800f0421076e0b48087019a0544004800f03b6084607a908101d9076e0a38283042223bc4908087019a05441728bbd073e0e641ce826d0d520cf466b865b122a13040ed4283810e08a632b8bf28423021c066815105ca0fdc1f583990422420426f8229019a05440048169001e021c108908101ea0fac1fb84df073223f449f8303019e2d145a684bd12aa05243b74211842203340a8808702d2002400780ed04da0b941cc822984523052136c3f707d60e641ce84df0cb611e2114cbbd0d4a0e645cd4211819a05440b48009001e03b41cc887711fa032459a41699c3e021e5de81690506021c06fc5070ec5021e0b480cd010e0a0c48682f301be2ef4108826d17e6169c3318228850705a406f8283063e0c5c3318bf2850705a45de80df08ba051c3b188cf16560a0c2bc8391887e2b52141c45d0bcd05a606f800f019a05441fb8087029a11740a382e5177a0e7c1cc839b123e0a0c49082ff182a233c321869f0d4a1c2c595891902d2226c675836d1a3e13ec2f485ff122e) (q (ReplayFast.packedGroup 6 0xbf442284e7107e1ac442842db8d0e0d1c17a82da8237216442482bb0ce20d1c17a811a87eb0aec1bf87a7102a19c4321864512c10fbe1ce839b1b110e462d18571072206ac425885b108e408c42c43e992c2246c4af902311ed0e462cd85a30ae20e7c1cd8d13019a1bf442d885710b2215442588430c860aec2e585210ce23c1c29940cd819a033c49040fd819e03f44b7438b8716216a0e1c0cf0dfa0e7c1cd8299038607141c4884510ae217462985e91d450e2e31280ce87130e7c1cd81c3038a2114301885686f3041c4ff437789d225321aec30505ea23b21a8c34705ea0de21a7c8af060a22c219ec3fb1a7d08ce106823281170d5404542e9873a0ba219ac2b713290c9e1598d14863f0b047cf41b1894206c218bc57f1b710c4e00d83aa85fb1c043ee42fb8456283a172c5390abd0b462078f56857b0b347d342ad8c8e2b1a14ec40116050a461318fa084e3195c33d426f87c2357a134c45109f909561b0871a819f1a7406742538032382a119c01920ad084600c904c83ab01246c041d187de39aa0d8c401202d063620c849c81f7216c067c0fb177a0a74067818d04f206c20c6c18d177a0a740678ea101f60fe41c681d1064e39a410041d1977a0a7406781b18012003400788590e1636320c6c0fb177a0a740678ea106c20fdc1f58009001e09c47b6810b1c6234b41c6826f09ba2944166831501da04060a68a40819f10fc07d80fd07ee0e7400683f1001e0e6c06782cb04ea18a40ea89f7071e0d7c1ad88ab0146053c2868f78819f0a7407d81d1046605a40c688bd116622ec10885790c860d841cc839d1a5a27dc1c68255055a0b3416182ed115a218445781c70cea2044409854b0f0222540808d1509f6033c06380c9116a068c319887b02ea11ea0c6c169031a24bc49682bf18ce213413c810b1a5a0e3412a88c905860bb446e81b111e10636043818d059a34b4311822e831b05a4129896510ea15f415e829107f234b41c6825505860bb447388fb0362063446942538c860afc2c2826903860b44696838d05860b9467b867504a6204c3c0844505da211c4218101065a032441e42e585da0b0c43381b110c6042c41d42d184a209e467b883a84d3190c168825104d2219447281c519ed0b462c28d2d071a0b0c176825519de235a12acd2d05420fe484885ff0d2e3f7c100810b1d7908ce07e844510b9074614e80fb01fa021c5de81d112da06b44b18b331182190c1688ae911d6070c17288ff0cd208cc12a8879071e094467b42e58afe0e64172887905fa224c18787e485cb15fc6dc805519e50b460048b0e83a3074407d829d088a0e3417682d1073e0e6c1508a2b058621643f2884683a3074407d42d1873234b4168827906c2184c81786f51e4e32c2168cd2d04f2021c158c855109a0e8c4274283850624da14ec56b01f5084613c884081f703f40668087073e0e7449182b111de0a740a480fb0422246c48e886905660b441d18575122a196c66b8d2f120222c417d81c50bed0b460668a78853b033414e42c983162d9a158c0cd1c3e0a7648f8a77177909b61cd8ba88423052448d808705aa420448a83a31a02244a0ffc399073a196c23d414786b60b0c1898388825f42440ff40fd819a2ef437081471d42084437f891f04da2ef437f829101fa0d6c004838d071e0c5416581b881fb2ef437f88fb0d0a0fe41fb800f121a0d4c148838d14ce0cb4447814d01fa22f41658ae9040503f64fb82fb05620a7447381c301fa0e3c1af88a7025e2d9a07ec29f059a21d40648f9b0efe152c07e878a853b0ac417d835d0bf62ba44b282cd038a21d40648f9b0efe1e5c3c5835101fb03f44538949052b13e40d1426d828e03345de82110dfe247c1fc82c315d209b4101429184f22162136c2c306b60c4c1c5425587f20fdc1ad869a84670e641ce87aa845f0024006839b1ee64192108cbbd028e1b8419a8ea0828f15ac37080cd010e2ef418b8147122a052421f891b0746244a066c087177a0dbc06686e10e060c5c3e6843f028e052449880df927e0e8c4b040cd977a037c06683350ec505a62c488ce81bf052406f4147873200241ce800f2102196c7b2814705923b3a06fc0cd12de03ec4b38961010e0e7c1ce81690b46168445f8931074624fc32d8cd701be243a0b4c0cd19be05a449885a5032300240df416999be25840438009074624fc32d865c81f7163c46740dfa10221dc15c80551c8615dc0e282ef045d03365de839f07361c3c06680df01f605a44458e4b0c0642440a489510c661a5c4a78d2f121222dc0c882f5056e07142bb85a112520b94840886f00aa08bc47a82c901d61c6414a416981f6033406f80870466052421f85fb035a13dc1b585ff21223bc437c86330d061a5c2718fcd1a5e05a4081834b04aa22d449d886d042224d212ac3a311722574438894504230adc0e280fd07720a720b4c8b3124a24ac4358927120624b415b81c50c9a03f422483470f1903ee06680df010e03ec0b482330422095421f81490359095604384f71de2033c31986831f9a10fc0a485e904aa22cc492892b124e17e43268449205224b212ac5f904da0e8c47188b912ba21c44a282570afa0952136c8df116a24ec4368cc1126a095c12ac05501fa388a108c0870b3e16940d680cf0c6634ba0d6c93312c60e8c4a04169977a) (ReplayFast.packedGroup 6 0x3ebc55c41dd83c203ec1f580090102020c156871710ba039442583371012216437e85e3001e00346c6866314e2077436e883b109e1a0c16f8fa283c303ec0f083250cae09543908bbc864b003c004800d1b1a039442588590e2218945de411b801200340078d8d10b22174424811b108e20b478b41dd81d6077216fc34d1022349c08d86e8855b0cdc67f41e18a0e078412ac36f10a507865de81e101f61c8442c41e18a0e078407280fb07f20ab45de8bf3064a06140c3853304aa04b406388cd1232256c2f182bb069a148c36e89090d06080c16f85fb0f3625443c188151e660e4447a81b7129d095628382ad177a03ec299884303c2061c0c2812d0a0e0ab407d8bf304aa0fdc2f185230dba400c34183530f3221241a382de86a70aec41888131dea0d4c488834d0dd2138c27384d3120d0d4e3d28831068e0dec177835302363d9a1a9c8ff01d6250212ac0fb17e62ef407283f712460e2c0c2812d0a66231c2f185230dba400c480868306a60b7c3cc88311ece138c26982548a6714cc5658bd70d6a08345c3453380822b3435a852184122ee2156c66d0559137e26f88ee8a0f03ec32b850710b2214c5de80e50e22212a283c1e10a0e03ec33188468a0f03ec36281870cae216406386fd0c82137a26ac0e510950e4632285730ce10ab607280fb17e611f20f0c1e1001e00240068d8d055a0dbc5de838b81f60e261cf839d0d710dbe072884b01f61c24194cbf310b90ab6072884b01f61b1432b8bbd0e2221620f0c0e501f60024006800f03c204b4710884b107a36341568847055e0c0c6be86410cc22e2c42742ad81f60e7c1ce86630c7d095648b84e7124507860ae883c81cb03ec39480fb01ca19845f9885d04aa03ec5de870503c1095612a885284eb03ec1cc839d1ab9095607d8399073a357407241ff81c607fa072c0e5109d07fe33081dd87320e7426a847a81cb039407d81dd03fe0952138c65710b107fe2f480fb0d16074c1cf839d0bf218fc42b865f0cae198c54a885510b2211c3fd87ef1d5107760ee885c83c33e5442c41dd88b207840ff8853010e039407d839f0732052442c82bf04e2197c2ee85530ae216642c4884d10ae0ab40e2881110321fa43ba81dd079e01542ae883b0bd60b34574884484e311640f081ff10a609c40434149810e0524138c43f056107fe0438bbd01f61c1442c814904e2168415841e18e5203ea08dc54b0a0d039622c884101ca03ec12a885d04ea1ca4684811b177a021c42c82b10e0a10fc42940e5908203ec1fc839f0736344c3948b5301c9046e2cd85dd0c4d03ee07d83910012003408d806703c2168442c41e181f6216408d8391001214840e1cf7f037d03ee1c8811b01f6216c37e80530716190c0e18535057e07fc2b881e083ff186c308839b073e159c1cc800917c22f6c5f58be917da15ec2c08c9912ba08143ae81b883870e4442082bf038607fc33680fb06de1cc41c4839104ae21142fd8eb50236014c0078009001a363442d8d9904c1070e336884b038615c442d80fb0652167c42241c3872203ec336839f073618442b38eb501f6046c15f885b0c861bf40298fa9102220646938775038607720ffc3910012003408d843f00cd046e07d856b0abe0e44004800d001e1bf4420885b0b3e211408d872b0e3a1cb42c88d8d10ba212c42a8259056e192c42185330ab620c43e387810d0a1ea40ff883c8ab70bf42ce8f8683ff1abc63184b5109e07fc06380eb1f36211a08dc3911082157c2ad885b0b3e2114194884b04b2210c0fa88590c86046a299c2f50a650ca637e885910b6190c1c88841057e19c44088d2707160024006800f0e3e1cbc42e8d8d05fa20fc2a58f67109207d4421832905da0c3480382c3108d0ca63428643057e19c440987c719de318c3598847109e0ca441e459f8dfa0024006800f04ae212c38f872f0e5a21746c6885906ae0afc32186731022349c17e8d1b0b3b152c41f455b8ad60e7c1cd85710ab6215c30885668aef138c27384d3128d15ae30d80fa8abf0e2c1cf83990736216c067861f0c3618442b388570ab62f8c5ee8aa7079e3f1c426455b872221042bb8a950b2221522a5c4e309ce134c428453587222102299c1f510910d3e1a788be8a431964004800d00ce018c2ce8ca88a1b258447b83051235141e275883e8a03230c75588d2834b3e2c0d28ef489fb0e7c1ce8d2289f70d7453a411b819e1bf408d884a87230e4442d44f985460aa40f944f787ee0e741f8839b091613a624781130a110e46067861107220e7c1cd8d1307362edc5dd8a2f174d137e15a8f031e2d134e1ce839b0226124a260c2c10ce512f616082b9123d1276327864311f50f9602983e4890b0d8c7714481937221cc496857f12c911762f586e68883247c16d890c87230e4442d8441019e1c7c42e44418722216c067860d0dfa11041ad859b0ae20e7c1cd8d1307161a1422e90b510ae21544228a010bd61fb4373445d872211041ad82cb071600341f8809f03ea341c1c3444187220b2c2cd85a30ae20e7c1cd8d1301f61bf4397871f10ba11044b3896b12c2243c4aa8eb910221fa46938a011ece3e0c47484e711521ac44a544418ae2168c2cd8391059603ec397871f10ba1bf4342839f0736344c004800d001e215c42c8855109236341a98eb910221fa46938a010dd2))))) (q (q (q (ReplayFast.packedGroup 6 0xbb418782eb110a04f444d835511de0ad41cf80090736137c0df81d31a26097c48e877b038e39b402e879501fe03420a4c9190e16190c34e83f707d60e7c1ce8169123a15e433788130f021f1c14b8cd70cca245426b84bb0a8e2f02091c08307ee0fac1cf839d0246246448f814902d224742bc8271019a248437e86430cde204c3c087c7052e1a5c66b84fd0cca23bc48a84d709763e2c040830d118e09cc2a38bee852f248432180cd0dfa240413080eb036e0bc2075c68718c63ec448a84b5097e076c07588848293048c041891f1236077c1d1891502ae033437e86111d72204c3e3829712320e8c48a8157019a1bf475c881b0fbe204c3c0892104c20524703429782ae033437e8921123e191448c8081073e0e743348cd712023704463827304ea3ec45eb84bf0662221213ac66907320e7417f826b81d611e2130c8ef09f63e2a0efc5710b0a077a12ac76317e6055c32f845f074624dc388893c8247020c0918953057609540b489510af2098449b86470cea2074671826b0ec609c632f8bf284d72ef414b837f0e2e0d241a3895511c2242418481f5119909864a982bb073e0e740ab86650ec6255466b8643121219c467e835084ab254c15d894f074619142bf893702ae1d8c1fa867105320d2c1a48811114623843f483ef0bf6250c66889508247048c3b1871117e6198432f811a82472ef438b8123056e0aec15788bd12d623ec0ff890d05ea0a5c3d287c7035606cc4698dc112bd07fe1cf839d0d2e335c27e86690235048e5de871702460a5c62b837f05da0d241a381ff11d2225c46c830b0d2e28b443f41ff810209ac5bf414989c61452091c0830f4e20543b980f90246020c0a485710b06077e467848082932ef41cf839b029225942b68603117a0cd4473414981020e6c0a481df117a09dc30f8b8482472ef43d3881501f21dcc040839b02d22594091814903be22f413b859b170905261e7861f1759048e040839b0afa0f3445e827716f903e65de87171e1e098433b89610af205a44b34083810624a407c891304aa0524497871105762ef40f087171262048c3d3881504c1048e004800d001e0d4414b8c5712060bb4185889d0d2e28b409141e1922624a40a4892f0e222ef43988933069a24a44978711177a0aec040839f07320e741bf87a7102a3bd4492866103c21ad435c8bd704e609dc310855316d107860ff82748293244c11489330e120d340f08bbd0e4224c40a48309060a20d446488f119c606ac45982b706fd095607c808303ae0954114c71d0452033212ac08301f2075c4898929125e1c4415d8bbd0e2e24c412a827104c2207467182ad113a34f417683051f5a23c2156c083125203e448981d7125e1c445de87171262095413882bb04c220443cb881b0fbe0024006800f055a048c158c4bf0a2d0ab6083808101c63c4c459825904ae232446e81f505b6240a138c93112520fdc1f5827084ab24bc48989290e222ef438b893107ee0fac12a8271924a135c25d8bb284ab244c494892f0e222ef438b8931073e0e7412a830505ea23c4481866919ad0956494892f12261c445de87171262190c43584c1103a338c15d8081073e0e7474b898906f6227446e83471a8e240c1488cd703ea19945b441d7922624a44998709177a095449787310576075c138892912661c245de83f7073e0e741f8839b055a24947f48503124e139c35c8c04855b0aec3848ef5103a338c74d41d7925224cc12a892f05761c241fb839d07e20e6c13a81ff124a3bd440887d1055a29c447882ef1206075c284889d09162fdc49342ad85da0fdc1f58009001a003c09184d906060c1c17988f11192240c33185e30a4507fe1768009001a003c0ff8fad02460c0c4784275925e0aec49489330e1209c643582710cc224cc4948399073a13dc23c8927018e139c241427190d624bc4998929124a3e8c27b8811124e1f442738c5e84ab1c245de872112620784184830505ea23244788903035622cc12b81f511b907863848bbd0e4224c40a4883519c620c43e3868518c6249474e82b7057222cc43585a31ee105267c382fd09c6139c44e84d3124d03e607c814901020776004810b17e6197c33181c0829303e4041892912661ca45de87051f2a24ba07cc931019e1c7c49880cf0dfa020c494808107ee002400683f112661a1407c88b309ee140c49384e703ba24b4396892f18ce190c13c866f1022349c22e81491a363d9c46e889d068a240c759868f2096026c1c38069062a2a220eec4f71262033c39689331252249c27389310d0a033c37e892f057e17ec13088dd10220d5c83740f9926224cc06780831252074c39680f909ee24bc32180cf0dfa249c27381dd106620543378f17137206cc47841dd8d0a033c37e808108ba052437288dd113a17a4148414986b213c468d40e5819e1bf43218a151065020e22280818102020c0ee814901c9046e07d893c81cb077408d808301ca021a0eec2750101046e21f808081f724bc1d1895e81cb0ac426a8083177a34ec07d865f0651020e040872701f50206072884b001200340078d8d010203ec1b7871104e102065de80fb01021adc3618d7c810303ec00483eb03c2020c040833707ee0e7400683f1001e0e6c6c685e310120ab442c86fd0e2e0774423811b1e2e1a440eb88111b9220fc28487d1109e) (q (ReplayFast.packedGroup 6 0x349c50082fd023a040c80a82910d1e35341c340d1810601fc06f805d01fa02041fb83eb073624e4222861f09ae0a0c25d9068819f020400480ce80ff0204004807f019f09cc13b81bc81170fdc1f884f70a0501fe03f8bbd0e4e018402e83890d6a020c141869d035a0fdc1c983f109ee140c5dd8b7f17722e345da82090832139c27288391d1501fe02e81ad0236020c0408705088a0a0a030c05d00c2184407e4061810601740d6811b01020fe40308a6904f21ca45a9838c80c31c1c3088bbc80bb020c040805d0e3e09e4067806102d209c44b3896b0af201fc47e82c31a5901fe040871f04e2042c1fc807f0d2e04ba03fc08102161c7c06782f70c5233bc45f406180ba1c7c067808104f20d8463f808300c221dc4b5896105820c5c32288130f0201fc47e828105da0e3203fc08102161c7c13c83f9028e0802030c08103ba0176040844500ba018403f830505ea022c47d81ff1219022e041806100ba01fc18282f506160344184812306e20dcc1768255177a1c5c1cf839b01c20d7446181570d2e0d9c62e8a2d03ea2044096889911ae1fa43b6825701160d3c68988f90af2071c0718559035e1432071c5e90ef2063c37d40e18c86020c12a8399073a038c0ef867110221f4407580e081c713f434b81b711890386321808304aa0e741cd828303be04f434b8a2d020603841d184bb0a263ebc271848b1289038646581f511be095c0d588b481a30e7c1ce888111061a5c66b84fd0cd2038203fc0610106017412a80d100fe038c07c88f501d23c5a07cc05d01060184068807f01c60aec12a80f910361f7c07d82b1110103ee041805d04aa0184068807f01c60aec07480f881c70fdc1f58255177a1c5c26e839b12a6223c47d84bf055e03fc69e837b114e0d241f788e7129217ec4b283b92072300203fc06101a21274041805d04aa0e7c1ce80fb024e23ec157807f121a335c33280e306f603fe07f87a681c70174004834911ce07d40e0407f81020d1c343814912be038c0d98fb11b8212d4469878900fe1dfc3cb8f4b05b906ce41480ff8f061e22071c2af018e038c7d288750f021e9407f4149868e0e641ce86650f121e0439c87a5105603fc7d88875096a038c23d412780c2034424e808300ba095415d867301f60184068849d0106017412a839f07320e74409881d0f021f1c67181270cca335c31f86830d5e12d43c4847b11da038c1a380ff10cd049e40987c710321f8c02e80fb00c2034424e808304aa077c0a480e911ee049c31686ac824f12d440e8ce310221e5c04086a10b96140403f812711da0d1c16e80ff025a34cc43341498f8e1e0424e8255177a1c5c1c08fb107d21e242e588ed0a02049e0fa898911ad03ee03080d1093a020c02e8255177a1c5c1cf839d024e0e8c0a4866b050603ec5268cd7097603e44fd813c82af23d447d82bb01f10526041805d04aa0184068812702d205245de871707d60fdc26b8bbd02ae187c1f583f709ae30ba0abc0830736419a0a4c4bb08b6254c47a89510af21eca093c49d0106095449e88f3057619cc074c8130f021e22068c0610106017412a80d101d2049c1418157127a0aec3218673102220743cb8ce305b604f434b814882af020c07d8647057619cc4088813103a1e5c3e38ce305b6318c09e868302930c745168d3d020504f648283a31215049e1cc839d01d719a413540e981a20184041805d04aa2ef438b83f707d613740758953111e07fc48680fb12be12fc1a3893d0c963ec4074882b10ea338c07fc4bd06f503ae1fb83eb0106017412a8bbd0e2e137406880610576190c0ef86711026206c40e87c70fbe338c07f80eb0cd2049c07040eb873e0e7466b863f0d0603aa093c009001e03bc62a82b116aa21bc065893681ff190c15d83f707d61374041839f073a0b1c07480e11a7a040c62a81070d5e1a0c6018fdb024d038644483a311190346030808300ba09545de871707ee0fac0b484fd0d061bac34b80d109ba03ac07040e981d2076a075c0ff01d6242207fc643057603e440987c70d5e12fc44180eb868e3a52070c953111e243425f834701d625941ce8c4d12920ee413640d18106017412a84fd0d2e199c030812301a203fc0708d3903660cc445e825911a503fe486834701d721d425e837b0f461e5c22040d189fa1a0c0418255177a0aec321867310261f1c35685c30c3e1d72030c08300ba09545de8717024625ac4aa82bb01f2204c40e878119c603440b489670af203fc03080eb121d01865de871704a202041cf839d0d2e335c27e86410cca23f449f87b3064e031c43b8061117e096412b88d503ea23a207fc71707f203fc487869709fa23f418088d503ea23a412b8e17117d03fe17782f1036e23f2068c08304aa2ef438b896b12aa0aec07c881d19c6204c3c08811073e0e641ce8961074624fc06888fd0cd2335c48780eb05e609ac44840eb868e0dea068cbbd0e2e313c46a8f8b0fd20e7c00683f107360bb418182ef1122243c34b81f5145a23a40518257117e344c4b381c71d6208d4585405d81060174490815704e229a202ec9190106247c091869d0c861c2c0a4891b03be0e8c75c89151022204c40e87810f8e0174480826104ea03aa02ec91b07462454385839f073a1a5c66b83670cd223bc15a8f97118e07d47c588db11de246c1d283a30c86) (ReplayFast.packedGroup 6 0x31e44c742b78e0a295215ac3d313050ac601181ed058e018a041cfe5010637e44df42af948628f451b429986da01fa0a5cc1b0296286c50b4297852e0a62156ca5f14ba2a0c3818a5a853330244e98fe4852f26c44da82f5060a26ba148c21903810a0e5108a390e0628ea140c269158904ce24c813284f3430404e411f823e0aaa12bcdd104e1047e010811e83ab059418840cb81963caa06ec3cd1c25036601681d51b0606fc0b480d901ba095a13bc45501890966376851b0a1105ae0b5825884eb08341058bd684e302f400841b79cce06da0ffcf3503fd09b610c8de11dc628d471a426b800e06fa130c4e10f75097e12f8b1c849b0db4126425f81522aba0dbc1a5034d038605c80e0826f127c6ac8136812300f463787b9012206dc7374259828e16f406f40e1807a038212bd0411cf109562de8ec6820b07a480d8104845f011c0a442298862051a100c5b703ff087425c41e5894e051a0f0c5bd024d077e233846f0b750776250842f01f1076e2168147023a324a0ebc5091fda140a0e1c42d023906de0c48231077d06d62a78bb8801300242f241b3801236420d7c009136d06b60048a028357002421941a5801237ca0ccc0091be9045600481148323002485d418f80121aea0b6c0091dd105a6004873a82b70024647415780120f020a4c0091b5d035e00480d6828f00246b2413d801238e2097c0090d19049e0048e908247002473a411d8012399208dc0091911042e0048c90820700242fe40fd801206d207cc00907f9034e00480d28023002400840eb82b62d9a072c7bb0f5e0c4a071c0090b6103863f08e1081bf3fec10040d18396163466e40cf8316106c0ad8e44819b0104772408b8cca366a043c6fd0a3d020e381870713b5020626884cf068501fe0048db3215e1bda030c1a30fa501760048401084214641fe8d8703a1013e1718202801f107c1ff83d5078a013c1e1400d88020a74210846a801302042218009010e02041fc839f07320e6c00685710c3618443128c150ace003c02e81d3090206bc468806117b2082c57280b1014e0f246bc406187320024043861b001a15c4007839f073618442b3805d03a612040d788d1197e1d7406886fd12ce259447c893b056a0c340d2400f8012021c3968229001a15c41cf839b0c22159c0408445001e186c2c880eb0732022c27b8c171822302c03f855700c1017602e800d010616146338964810722f42bc88ba80bb00342b88009010e1bf41cd88b3125e319c15f8581125a24ac2fd88cf1e7e237449985e90c120d5c068893101ca3a8a007c1d703c1003600480870732187c60940098012003c06780e1019a038c395800d07ee0fac1cf839b1a2603e426b805d01060a0c07e8103184603e400680cf00ba020c06f80e1019a038c39582830736003c1fb83eb09ae0e7c68980fd20d212ec11483b909ee24d2081c00d019e020c06f839b079a330425d8ba881fb003449d83a312b903e60078cc501c503ae4b1857512d10026004800f819e038430f80cc8013038c00680090385003600685970b32003a006c009001a0e6c02e8083001e419432c8ca9195e01a2074c32d1f010386070808104f2110c74f800e81c7017400740e1819e03f402e872d001d033e04080cf0886003a068c39f073214ea067c7210cae19e42cb86570cfa0b4c70f819080c315dc4a8405d88860202007c39f0732003c030805d0cbe177430f855280bb003c07080d1035e018430f806100ba020c04083f7001200341f8839b045e419439884f70a0601a4055837900fe033a070c06100ba020c040827904ee1884117873081a3018402e808101c20344030800f010602041fc839b0706184430f80e320ca0794055824f1dd5038e30d861f0fb10346030805d01020344070c4450e610346030805d01060fdc1f8839b0e5e13dc28180cf00fe01741fb83f100c21cbc27b8503010602041cd8da10c3e02ac83240cf9842187c1e68c3680c3003c02e80fd0cbe0e7c1cc85dd0aa6166c5de8081088a188c23e80d10db63cb41958ff2801f017403080eb01c203ac04080e3016202ac05a8083019e018402e839900120e74007839b088a184430f861b01f2040c07484f705f211d4239807f0e622e441af8379070e05b471540e987f200241ce800d0736261c0d0807f1fd2124c03482a3054e42d407483870e62080c330852281d31bf41cf839d05da1ae4074873103560cb44408eab111d03e63088081088a02ac1fc83f7001200341f8839b0a0614247f4811300d20a4407c819f06ca080a07cc1990f9d03ae0718083019e03e407541039856312c6248bf1164e2bf410580ff846a03ee00d85b481f3187c1cd8bad010202d405580b10c3e186c308839907362bac5f48c3f00363c943a28c6f163e20845e740eb80ba0184075808101c602d406840eb899e147407e40e381c60174040844501d62ef423e827901a301745de847d01fa0e7c1ce80d081d7020c1cd861f20c9038e041806100ba0e6c071906481d300247fa81db0381038e30f80e185f203f2068c6bf0719033e1cf839b0ae2160c4dc848110e634442bf88bc80ff01fc4ad8377115501fe03f88a309ce228203fc4eb09e2250a030c08300ba06b4030807f023603442bf83a301fa033c06f86fd01020e7c004839b088a187c14187310ace3ae449d88110fd2))) (q (ReplayFast.packedGroup 6 0x5744c0416b842e05ac6b443c5a0122d8a1b6c42306d906ae13481aa87870ffc21183d506d90ece200829d199a08da1b9c5190942362c7ad43098802049c2fa8f4083c310040f041e5825e0c2207ec02f07fe0f7c58885370765024e21181e480d309bc23483e114e600941ff8b63008a024c6268ce101fa01a21b6c4470c22147a0f2c40103c9093e7718de106da093a013c0b11046009c1ed804506e5073e10e85b71e82333c84481ce8387100c0e143c182a201721acc42106b10d7e256835e836f394c0b78d93036d0efe0158fbd18b2107c78d800f08d20454204848c872710841c943b9846a0104407427387fe0f540078f1b076a045422586650b76123424884f301be09cc1f643b7896212421ccc977088a27a2138ca7307c215c4012804304de06844cc89c7015d06862b881a100d6266c7b8857913390416311810484af1524018841f067e0bd478d420f9b6e365a0dcc02d041e06e41388b931c91070e21081c2823f07a4016820f2036047c5c9900f04ad0476210811c86c715241cc833e849f16dc10c8ee31bc238dc1b1824e876308247ac43a58b6e04741ac83a4826304c429c9018835b10840d6430980620c221b7c02d06dd0e9610c8c5a847f0a8411f40c3895e030a0adc40302b50a5e3988296874717842ec439f84ea354a1cec01314910e6e7e18ca30ed106f60de8cb303810e662a4803107aa003c78d8d97090e154423b43939316111a1a8c11506a10d2e1eb802f07660ed41a58536859306246ad82c88723083403e438b8b5608246f1437d802e0f4c5244379956a08e4556415796c6055c7a041c3895a070a19fc41f07aa365c018800f1e3614fc225848d055215a476b427b8a3a36ea11cc2351042398c84a408d8d3a023211bc5190c55047e107900f04f608e411b811e84f7083c13d401597660054569833f06f106b628c829d035a18aa19fcb0b0c3e0cfc3118b7f19e2185c5dc823506fa37b43a98d35177a2e341c4c52120d50df65518a990a420dd43fb906a86f32b4c1c18b0b1ae202c454f8b7f174e37b43aa87bd06f22ed42a48b991d960df41c3c61717710de625084210a32185c5dc8379079e15245cc438384462b4a1c0cba706ff0f3c5cc437d9bda1d5c2a2830d09da207a1bcc5ab046a00f441085f30eaa1b843de8efb0a05005600a8bb286e7034c03241a18796074c2c2857d00d63dc44ec40af94e60f8479f89c4802b2b4c00a80af176e17a40aa8ba704460dcc0beca9f07a62e620aac3d1153d02be0588cb70e862d9c411817d07963c9c0578b7f161608d459c8bb502aa2e3200acbb706f206845698e830bd2088c1b98b0b16fe2a7c0ec80150ea2005c59a437388023164015800f1e3619942328115091a14641b985d70a4a189c6788db703a21bac35b81731eb634a4716867f0e610de65db8ad31d0606845698b0b04460ddc54e8b37002a2df21bbcc8d16fd06865db8ad30162007c70780b1196e13143a181a1015e0ddc643820506e22e9c6468c9916250dde5bd8b97191a2c220d0c3e11ffa06847bc899280bb0a74233805c86e7109c25080f880773164007802b1e3618f401d410b89421084085437184462dfa180c30120350dbe0b481b886db0c7417f81b886d301045bf4367966205845c043658046090c1628198838f071c3c7435f876219940d9435d833a091c4124359895a03e200ac1d90029093e1278e24802b00543a842d19dc6378408583631c350a4655f845b15e10a2e10c8ee31bc238741488a8f06c60df213dd0491ec63a9c13d4289805a378414882890291070e2db80f8834f0b446ab413585ce08541458f6082630b9c80c8135201503060988d4f05c203040d3409383860d3c049435795ee057c5ad40939dde36dc23880931bd10d5631a8ce686a700c46f0854f04320f240de435188d212321a7c4691c9d0996018854f1bc209946ec428b851618fa1a6cec707f63b0208bc16d022d013e2de804e8697109c08e431380020c4a1a3c2070416301a1a2c44b09ad0cd61058d028663082c000807885b71fe481f40018e9a00043a2400985b60022124c249178d0cb67908d8e842305843528de704221d2c1f3905c8653378424281ce861714bc1854091882e0242193c3011c390c9673f807a84a716ac12943179a563b92000c77d0a8a31bc000431182ea129c188431384163a020dbc1b71ab505060a08d9e8623356c7338fe1201906de253802d02de06da186c395061a37b2187c7450e96418c64a85c51f75093e150824e838b397c6d5412b9d8e2902068cce1025603d2021ccdd01a2010a095cccb01d9024e2dc8de4807704ac0454001841616ac11a841d0ece0004645881f1042024c7b485f1038a3cbc01d83590f210c363ac82f08617006c10590251e490c2636e8cc70aa20eda183d0b70de61a5407c4305a06a354a180cde105ff121485a41d5840e075202ec4a100b90bf620a87be85e718ec858407380e60bca17cc3fb1ff5037e1fd80de83370da40cd42f787a21cfa17ac40708d50bce1ca8df085e301c43e4423f855208fa0d4c1a503510ade31a86390db1035606a82b714d6294c38380d485df3fdc22b42eb8d32115431f42df94de29b437f8a6a85bb38fc5cc42db89522722161c3191dc50b0652187010e16291209dcda313a604ec38889dc857f337c69281ba8577) (q (ReplayFast.packedGroup 6 0xc420e801900ea0c143eb80431686013c5a3820d0c3a0d5a027c08901823dea021c031083a1f5c0218b8d060a08142f4816b0ea6013c3698b3f0c3a02be30b8f84809f17a40b587530f5e02bc58a83d3009e2ee2093c41f0dbd013e1ca8035011216ac73d8311009d02be5f58c9b02622fa2027c13116ed010e0ac8089036e2d9a018c0431775006600c8031009e0f5402880f71771006600c8bb71776185c5dc83130c462dfa00cc031018e0064057825706c500665dd8031003202245bf825506622a7c5dc80cb86523d02057cb99006231d40be9058806300c4021c051024d00c65dd80af176e086420e8043003209145d38f2907a21eec3e08d350f5e01b43ac8e41104e08c40658b99176642cc6ed8265006211942d48bb91b8610fc6eb40cb87a2032a122c04304aa09145be425580823d62122c04307a20dda10cc043015e3b14108c7450f722e9c7948bb6841f107410740af883a010c057820f87722dfa057c0af0c322ee20d0cba7161a2e62057c043006a00642e18a850a922dfc5d38b9d1731010e54f8043015d039620084d6815f29cc0278ba717322eec0f08b7f20e207843668b7e808714ac5d3803d041e2dfc3098bbb00862e643118bb71fc60f340724043977602d41f0826f004a188c0218bb70aae02bc0f481a0841f08441078bba8423010400c8a30841f014402781e5a0422ee20f0c04101fd076e61383311849067e2ab83d10779062e31982f282f307441f4417787a630fa048c09117c905ae6568fb3083a30ea0b0cf310e4a30920afcf311719055e1328352828f0584263413985ce083a08dcfe3079a098208ac25d1f0e373a070c3211b6a060206ece090a9e00c417d8219037a033e0168289008e0a2a048cbe7019e2db2034c5c31b4e426c61a405180a208f403480dd009e0ffc2de811506b23df4044807502ee2dfc105807b0e8a152405b86110736047417490a7092a108c2e1820f1dde0f2c22c813901c2118c0f281850a1e0aec0488c28822b014403480dd0112013c11e8075016e15241ff836d07962dfc54f83c3176d038655783c3185d0376044804f0062429c11e8075016e0ffc2de8093200a03847bc84a5094636dc7778ced099a3dec4bc4069809e0ffc539826f0aa214fc0ed8423009e429c137844d14e6154429f811b048a170c028814707fe04540f2823d04ea11dc03480750062022425880dd1efa3de40c2832513ea184460f86a51851051e02790a704de1134539853f0aa2129431f41399b6e08541d790190c790146027808902722b4c853854907fe08f401885bd1b3a014434c83d51e3611341074139a14a2b4a08dc5bd2156080a08ac2e704aa12ca048c5bd18de31cc04882312075013e00e8b98808b2f9c77c8b6c803b182c5dc804504a2183c0588611022a0074184804f008a183c5d98bbd02362eda00ec04504a2183c0588115003a00840ab404f822a10a400e8139009d02c605c8a9e809f02c40278146816304540588ad2828f0454214801d047a2b7c09cc40502d502c60bc80b0822b049c08a8b99174e184c5bf80cd0e921ec47f5812b8c1e2eda093c60b1771045600e8ad3080a108c0b5404f809e2a32087c417007a38ea07dc15108b2380a070cda5034a067a06ecd2903310076305801c8197032c17b401d973200745dc40b981722dfa00ec01d008a183c05cc5b3176d013e2d9860f15e901163098b7e803b2a7c5cc8045003a013c3098b4f16862d6c65e87490f623fac3078b58809f00740228ba7009e16f405c8c39024e037205cc0b90126037661880dd0c1e30fa05ccc7101c22de2027c23d009e078405c8cbd04161d243d88feb0c1e18446178c4108b6084205ccbe501ba183c5f4404f847a02e403a8115197a082c07d8231021e29040b0815f009e300a087c7490f623fac05c83950c1e30bc0878c36822b0e545f2908317ce058408a40b9817200f420b801b1c8e39143078c370316024c5bb410f88b6043c71741159c5e3b14087c497061d02e60498c70812b183c61b401d808a429455f8095003a2bc457b82910c1e39f457a83a90a5e1ed4355850b15c216f43088af907d6172409585c6812b2ce48528af7003a100421185bd0126051c093849515de2b24579860f0172062c73e8af50a5e0eac3d68c6f18da02546bb8138808b08f408a8045021e2aaa08dc6a50615043e55a8aa51526043c55885bd024e2abc717852f0c1e2aca087ccbd0e9632543a28c6d1c4e2a5c0498255155e3b24554404580460f6c0228b63078a12246a085bd101a043c21e811a822b2a7c17c84b5022a02c45734115896a04540588af6822b12d45b183dd016212d40118af5157e0a44297801d075a1aac570811507d90be61e28f4107ce2bc420084a107ad0bbe017909f06a2003a175c7170a05092631b905a824f100409342178942040a09fc2151eba0922028c5bd0056085c6bd8d9d1ad2091434c813f05f20c746b181c109f214fc2a88db700a20bac226845105dd0fbe0208e148787004c41781d91b7e3b6a0bbc3d507fe00c411e8d970a7e3c6c05b855103b60f0a0b5c17702d50fb61628248844b08945b340b1816210141f383db06d90fae35285cc86e7184408183730a0612dc2258e5082f3208c0bc84c487d3129c07c427b880209ea1f3c4051c023d045b184f307af17d424843c9830a) (ReplayFast.packedGroup 6 0xcf40078502803b18ec255800f09d2140a007c4ab0d2603e2001c003001e2ee430b8bb6801f00741b8800f1732170c021801d080a429454f8ded061a1d4c24c8d3516ce36c40b88b8c801f000c5db801d07be102a001c01d00e200bc2e1800f082e00f402180031732428c11c8b7e80070f340018fe2801f003c01785c30ae2007425a8043174e2e6420e85ab0a5e009c59c84c5065a2a7c0be8631017201cc1124027805e15c400e8c83004e02c2007c02f00a2170c2b8801d096a00ac0218ba7001e0f5478d803b089600d40138a9f076204e45c6402f805e0114021802f805e2ee4027803d003a2e6408d83cd1672323401a404f803a02cc5bf8f1502aa3232017c5e90ae2007425a8bb9005e2e9c1df803a805f00740178b9906fa2e9c54f8027098900d66418b7e805f18745bf40198f261f0c41b87ff003100760008ad2803317b42b98712801b114c1168cbb1c6600a42db8d791dc6093c18e82631ac5000e1d387ba8003000430e803480032ee400680310b5600bc00e8003000233b4236852b1ca20a740d8869d02a22e3410685d2800300045bf8b99003a2a7c8189070801b000400e8003005e00c42f4801915262d0c009804f1696003412b8151169e01dc3a287b91e5201b2027c00100322d0c00e8a93206201b2000c031083a007400c8235009e082c4078a93009e00c43b3852b005e33b4018841d046a082c4078251003a2aac0008cbc80af01ec6348c96809f007455a804f00ae00c46f687530e8e00bc00e8003213a30541e08ec280af00645ad404f80322d6c0178031003a000c0278057068e3d6461f4057836211b460a404f806237b43a987af0e8e00bc00e80030942100428c81771bbd00be0178035806200741078a9e800300c400e8001154900be017804f003a00c420e8003006a2ad45578aab0b56006c6528a970e66057a01acbb3005e013c018841d17722e642d59031194a2edc0d0803516cd00be00c8b3907fe007401885e9000601d4044802f016e015c2a4839307962dfc5db8031003a0e741bc405787fe00740018421006217a41ea84470a360d2c313402f803a000c0348057005e0f541a78138805f0074001842107fe01a402b909f005e0f541da808f006217a41a58272811f0074001834f06bd01a600e8a9e80af152402b8f7d002600c4108807680af004c1ff801d00060d642d48ed9171a01a4312805680d3004c0188c31184a30fc5b583d102c1015e0348f00808b182c5dd403583d606e200ec01d003200d430980b5023e2d7201ac035008a007201ac019006a2d2c012801d016a17a45398b3d07c209bc0f4854900d62d647b88270806b015c01a83a1020a007201ac01d006a006402b90ad00db188c5ac40578c3a007201ac035003a00645a78045816a047a01acc75003b2dfc01a83a1003a2eec02280350742007404481e101962e9a026c0ed01f603ca022c035008a0e8400e8bba808b00d45bf8bb9046a107400d83a1003a082c02280ff0aaa3d040ed4045997a20147ee4043977201445dd403596fe2e6401a8bbb00a2079201acb9914e614ac3b381e480072a7c01885e9008602440018045006a350c1e5841d002600646a985290e8a1d246378741011e3b6a01ac0351822354c3a28c6f02d638440c48d5b16e501160218b99000601b4018804301222ee46a9874500ae01145d985ab00e23efc5d340459aa61d14637841d101e08c401a85e900262a14022804d05dd01162f480450c460bba02bc5e91aa61d143a6850b083a203c1188c2d20c230f402b8c210c3e0bba02bc7b900e240cc7948499186e2dd4026c18b01f9000e03680310086024420e8003182230e41068c05069a329c10c40038062010c0368091002600d420e80190006013484e8d4321420f2c0578c3f184a3ca402b873c815f08346538b8c809b0244009803501123054542820d17b62e34146901b02f63864098802d01a2074c0f181e718260b8439e82ab0352302c05d804d022d000e0368031008602440098035015e30546078a85041a000c5ed8b8d1db22dca057c031008601b404880af0bd2152419f834d171a08346188c3f184a05940cf40af8062107410c406d8c2e00c402180910bd202240578c130c3a2f6c7ac820706022fd202bc7c100da1d6402b40af806217a40448156812300645a5801916ae17a4038809116b616ac2a4833f16b22d3c1e882270aae0bf4277810e81230064048861d1685024600c8013006a2a145ad8235083a203c10382fb168d010e0278043002600d401881b7015e02440ac8013006a10742f48089150a08d4122880f040e16dc08c80c118050466009808900060c045b840af836e00c420e85e9015e37b411a87530eaa203c3a387af0e823b0c0a880bd006a022412a85b7080600b4193854d0a7a150c08c83b720c909561a68346815f00c40db815900860e545f28497015e2fac178874f069a0e7a057cf37171a05940578e2882b305645f341b78c3a06da10cc0891ef23df43eb41b7808600c45da8219048a16ac7be81b6848b004c618800316f108660188043176a2ee42d581b71766059476c8b8c836f0e54761874510062eca021c0431769056600c8b57002600d420e85e90112094454282351872203c2db8207180a030677582ff2035010e0188043083a0ee2021c0430592013e00c8b388087)))) (q (q (ReplayFast.packedGroup 6 0x1094056810b047e03ec0548a9f01d601ec31182ab021e147c37c8c511866144435289d50db63e441c2813a821f188c10980eb021e2ee45db800101522a7c5cc908515a5043e00080eb00f6188c1098401084a0fa42d480ad047e149c08780a9153e1fd408d8c3f1872310c5e88c2482370004056807b084a188c075821308020fa42d4823f0a4e043c0548a9f17762ed408ccbb700021fd46288ba6821f0004056842501522a7c61e8c41188a311c57c908500de30643fa81c51852155c17e822709da2742085c001008e064c04e40fd8a222ed207dc001015a10941208195014103ae7028000811b000420280a7011a35fa062c9ed13d61c0c4f0408d800202340398182817f006c71f83a90f6e1d3c40580cd0ec201ec1b340b98802101421e80011b6a3b9c3d0408b8002092c04540979ce2123a045c001085e065c050843d027901ee000842f032e01ea03ec229000100ce0008075085e065c01980d100f702b46f5403380023b5454f8bb3095a065c0198bb9080616dc07b4033800210bc271803316fe20bc76e83350e9a0f2c1e983cf0a161df42a28bb7174e012c1e38f3b104a2eec2aa82311b6241840878c96806700cc000402780023b5454f8017032e116404b807d011638fc79c875b1fde2e34318815105b20e443a6879f004e2dfc019c0ad0066205c1e78ba6804f000401381d5177601ec5de409788b2025c28c8e8715a5025e0008e3f1f8a2b4a045c459176601f60008ed5153e005c21784011ca20a741f4869d02a2031202bc5bd1775011600980eb00fa1d243d88bb919362edc3a6850b0e8a2d9c24c806f008a2e9c819860f177501160008bb7009615845dd90610c3e2ef201ac001085e138c25a810b000602b479380010c4602b41d080fa800702bc06580d1008a00d41ec83cb1772000404b8a9f002e1464250840100063ffc34e81dd0b52352a001c001012e2a7c00b8401085e128428c8add15b62b4402b80390f763c4423f861f000500d6569800101a2100428c81dd0b7e128421780450c3e000c05c8151012e2a7c00b85a900fa1d3428580350d3a17445dc40358002100428c81dd0b7e1284217861f000602e407e85c11ca23474045844b00960d741e381b30dea158c2378f5b1caa05fc10a8034812f000405583e31e4d01160008097172a011454f80d1017e036e1e98bb681a30da456940bf8a3210042508fff15ba2b6c8298ad8812f0e84200809702fe045c0d6409780020e8404b840103ba10bc250802d00ba3d1c05f80db036639443618626812f000428c8401085e1284025804716523b3404b86271eb61414377831b01a1045e0008519080210bc250817f046e0ecc17540cb9ae6000205ac0011ce23c9c28c8401085e12841ec861f000602d424740af80022ecc04a84a1080208a204ac60b0002032c05780ad170603343a487b101562a7c5e58c9b012902be0008401086202ba065c00115ae029c06540d784163dda069c0d301ae136208ac3db153d0136016813f051a406405d816d0a560132089c519094210842008372816f16ac05b410f8b563da412e810f0bde1e8c74d410f8fd2349c2d5811504ba096c20a904e820b110c2b28d551e1a3adc2fa81ab104903fe37f89ea81fb0a8c15382a9035e075a044c40103ba10840cb80891b69023e0568421047602840cb8625011e0bd4756829d1ca205fc73b822081f72ca464040f7884a03e2068cd1d1ca1032e20781a6818b16a46a440c18806031406083cb01ee05f2062c0ab07b641da060c00d153e2dfc060882504622b4c0208ca0818306245b38b7f018203ac56940c183b204cc56940b9853a112c0e840b7841641b46a540b5896e0d12059c6570da901a6034870f0e12291a058c04b102e3c347e58113052902be0388228812310941d180e480331b8c2d58419096a125c28886a512ae2564543801919d22a02047c19d200102362028425032e36d41ac808983f6028203dc425095a065c12c4073814e3d4a038c24b1a8a02840238da51da2068a036c45b1a3217140a340298dea0674014404f86d601fa018ce8f0df600a61b580a0801b00c4006860b009d0036111821f0bd2104400686c91ad200a4127406994521c04513400d843e1fcc03485e9001901a610f80df086a063a02bcd350f5e40ac04683a880a314bc16d8c9a80030004585404f80022c82021c63704d60a4c062403d80160014076402f885e065c83d8e92804f082c02b4015802a2f94000825e802b2abc0138015214a2bc401e8045008600ba022cd6d06ca3612021c0231b0a06946b68243214a00fc05584251f96058c3e7819a805f008c01f8d6d046202ac03d8f3d0e9a074c28580631cba14ac0df82b102d20642013caaf186200f4017821d151e009a017c5b7007a00bc771403d80022c7201dc2ab045e1f4a01ac1ef1fe100c60538cba805f10946c284031bee03e2013c2c5004637840cc8d84802b000410282510bd22abc00a8c87156e081c1058b17164a3cdc0e782fb1fa60c041368b0516362c645918b010a56054c68b4015802a36146b6802706ca0d1a013c205190e35b46c28afb04120d945714015807e081421280ab1b0a100c00a802300c604242db8ee306de03e4008814504ed00566b681c91b0a008c0f681988007009c07c4001800600040448015006100ae3878a6e804f) (q (ReplayFast.packedGroup 6 0x2540a980410206100400d806f00f22f346e685ab1792372c033852b1aa63b746a580b70e8a116434e83fb092a40cc5d583d905ca064c30f8dc70b1e30f4183866b01f60a3c09f41038a322ed206dc401019a1d34285804120561a742d58edd08b21d141ca904501b62d9c28e8fd5177a044c5c640db803601bc1ca80b708323982060c7211f2101f608381ca80e301c403e40bf842e013a05cc19b027902be0cd81ce8113201c5db4031880201e4018861100fd00360068ad2808b0054619403381962b4a013cad300f6022c0208045011200cc0e18026815b138c057408b888a2b4c03d80cd00821d243a08045015a036c4c1815501163b7422c84ad0222069c0bd80c1017202fc00784d7211e1b1c01340c1822205ec025852b0322057c0fa8122815b069c256811100f210f4081861f035e39a46b38176804f009c5dc4045808a100c056404580f6010401a81ed03ba030402241eb80f603343a4874107a607aa060c07b019a1d243a080c102ab2edc0aa8ba6818303045db41dd80f601045e082b507a63f2429580bf17862a6c0ee41ed8c2e02b603d8041006a02b20f5cfc902aa2eba08fc9b3019225d2024c049028e047a08dc11b026507a606d83d11815078609081d783c2018a0e5c2d5025104760b58bb681c716540e582d30265034e36185ba812f108405581e718ba37fc31d811d024a10dc08a809703ad02d602984010a32128405a804b01a502d6793802501c60f9430b80b481db00b407880ed13ce199402141c9859a04a2033c023015607240c3806683cf01e401f80ab013d04ae1e9812a83cb187c5db41e380f20b42092c03f0042027404f806580ce1f54032405380a60492099c053026501960328a9e80cf019c54f406380c62a7a035c06b153d04860908a9e83c307b454f41c983e22a7a02fc05f153d061e1f18a9e803f007c54f402180422a7a055c0ab153d008e0118a9e814b029454f403f807e2a7a08bc025022d044e2e1838881c7038c08940e181c2061a0d6c40103590716650807a817b02f40e440dd838a0c1a000c0dd000101c61f9807080531084014410582d60412028c05100f50076210801c83bb10841d241db871601ea02dc05b00f500662ed801883b31c5413e41d7884241520aacbfd00f5019601f806480cf00fc0334063807e018a068c15501a1003e210800e83ab076403d410b82160c540ac41d186c2073e165813c806301e401885c10d2a03da0e4c00b017606ca0e2c00f005105fe0bf835881cf039c7c680a082ff0444210817f03f602820b5c3d902d502c620185b701ed01a603482828033149429d40038032000a000c0b1000100c6018800080e301c4000408981120002014c02900010416082800081ef03dc00040c1803203040004137826e00020dfc1dd000101ce03980008123024400041b9838a0002017c02f000100ee01d8000819f033c00040e181c200020dbc0191a1504d609a8000836b093400041b384f2000206cc0d9000106c66b78000835736b400041a9803233520d3c29b0001068e5628000834300644fb419f80322e520cec0191c61066e1428000832f36ac00041959aae0002084c1090001064e6aa800083233a4c0004149829200020c7c3410001062e72a800083133c3400041839a8a00020bfcdb5000105f6594800082f7209400041778eca00020b8cecd000105b6752800082d73cec00041699ec200020b0c0191ed9057e3ad800082b71e8400041599ad6000204fc09f0001055e00c86268147028c000409981320002024c0490001011e023800082ab10c4000415380322e0a0a3c243000105161258000827f00641c6413d80320e3a09cc247000104ce00c81f2815702ac000403f807e0002050c0a10001027604e8000823f31940004111832e000204dc09b000102960528000814f029c00040dd8856000203cc4250001012e0258000804b00040128a9f00f203740538ad281bb009454f80791ae22b4a04bc001012e0712012c3e1004901e603c8549176d01e603c83ef00f503467a6800080f3034403c8bb681a3000400c80dd0a820f7c295860f0b1235545f08c2701ae309203cc11117760064000807b00ea03445d3804b07aa3c3403c8bb90502056a03cc00107aa3c3400980dd0a560ffc03c874d1942142c11885cf104a16a413480f6822300645bf80dd0a56035c0da80dd82220372062c0c5023e27cc38789e4823f1c0438489e281ff27b407f839881bb037421f8d9681bb000406e811e8263000468e8e711f69047e6b8800114e60ffc76683df07aa043c54f411b800201240e48c648233006415082a5071d04462218d96809f000414c804f0141043e5dc8ad300322dfc5db8fc1174d042e6b0800081f70ab407d870b0e0a1c4453240fb81f61c243878a8a81f729843808a62804b00040128110815b01145d940a980320342047c01916f60104567407b96fe00660008e0500020e0c5dc806f003202a454f807b0c4603ec5b380ad176e2e9c1138499093e2ecc5da8001070601d404740ad847a2eea03dcbb9173200040568ddd070601ec5d340fb800202b431187f480c3018400040eb8546393203dc001015218bc54f40198c4a184c00080ad1bba2ef403d8bb50c462edc0758bb9000202b403d8623021e147c07d86f901522a7c0858c27183e046400c410b8002) (ReplayFast.packedGroup 6 0x401280f1196205640144057800204fc1978161004a147c55d8cb1039a2eca024c68105aa0b4c0314047800205440804043808e26b402489a10e061c2438389ab134e26a46848723087e010a024c047135a01e437e80b9015e0b34167804313521c1421f89a6808f01e437e80470072013a023c0790dfa10e402389a103a202e41668042808f000421d89a708061c4438789a903b226aa021c973132e268c02a806a807301e406e86f1035e17fc27f80a0806b01e4201860b01b900c600080e0803b012c071858b1e0900663808a528007082c64e4001804a2e6420080250032010c00183cb0702007456980a7000205c200ec01d0032000c5dc802507020f4c5db816b177616ac0218b67002e0e54018815100ee00d43a290451769000e0248033000601ec7e48089023a2eea001c04316ce006400b807b0062054400e8047018e3a0c56980770006202c71e81eb0e8a194402480890a5a00e45d8860f175900e63dc8019096a00e42098397077616b423040478066010c5b38019072a01ec00e80750082000c0138bb9167204dc02e404380f600c42008079003a05cc1f48ad300862ee40448056808701e420083e90b520064018817315a605bc0ba801d07a62ee459c8bb7171a187c1198bbc8063100401280190062029c04a80b50092010c049807b011603343a6850b1776022464b83810d3a0f2c25381270101010e03c8401008e012c02f804316cd017e0a285bd0356027a021c031012a029c00c808b00f602d4020804300920e5402ecbbb1672094c5da4047816a00c404a801900f6029c00e8ba7079e043c3078090808700c4222805d009202d404a80790032010c22c846708de011c030804b00f6082c65e83351dba017c3a6852b079e31dc095850b2032309c7468bfe80c300b400881410145011e05b802d00ba012405a80950062009400c8099002233840c4807b04160e0476e4043880200b402e8049016a025403c8019008e1364742907f0022018405d807b041632f418b874d0a561df480c809f046204e412d81d3008603646e340b7888600c204fc09f0145018615482a1054a051c03040b5806202b60538ad2814b336c0ac4047801600140238f49025203ba04fd01301f102165d3816b1775017e00c8edd07a60792018c01900be014c03c8085016a02f40848129058e100401883e91ca6077c0fd80f5000a027a018c01900be014c03c8085016a02f40188109025210040d980051e92037c0ef80f6810b00c402f801900f2042409482c7053e014c0e4840106720d0c02e8e19017a06cc6ea800501423d240fd8084806300c402f801900f2042409482c7053e0724029840100ba38640568dd5017a00140508f4903ee40e4042c4cb01f100c602f801900f2042409482d5058e0a7c02981c9080202d4042802d1baa02f401880a11e9207dc0fa80f90996132414b40819bde0622038c1f701ed017e02f80cb010200645698401004a02945cc802700e22eea052c07b003a02540448bb8812b00945cc4091804a00745dc8bbb1732022606d8002810b100403c84a707d207e40fb814d0016027a040c401004a01e400c83cb070205c40b6800103ee0fa202fc07b08020074042805f010225cc1a38ad28103017c03d8401010a0074569834712fa02044cf80890c3e0242044c07b0802021400e8ad3068e02044cf897d0112024609f89a106062e32044c40112fa009403c86fd0a3a18440b8817d013a02244d480c109ba136c31584a701d6330a044c025003200743028b9917722edc0ed8bba810301ec2008085003a2b4c1a380250102147430f817107962e640448bb8810301ec2008085003a2b4c1a38079027e06b470f89a1009e26a44d687071779017e00c8401010a01e4048805f12fa02041438095132e046c30f8e1f015e2ef44d489a10e0e26b405f80dc812b0064569802500aa0a345cc8d511671020620080850122017c0408401133e25f417686fd0a3a1b2c0b883431a6e18144d4408188020214048805f12fa267c06484b505da0acc13f87870ed6059c096878110261cdc569809513420d0c36880a50cfa26a47c989a7010203c47bd40a59342267c03c8019014a265c16989a9063e3e4c4d289a70a3203ac0cb40a583a6015416b89a30b4219e204ac079003202bc05c8997059e07543f289a8812325cc200808500bf01ec024820b15a5012600e8bb8803300740488401015600fc0c18171030e055c03c809d0092079c0528019037e05fc0c581f703f6017c09082bd058e045c0cf833a80bf02ac00c803f00f2027402480950315006600e8091080202ac01f818302e2061c0ab81e7004a01e408184a704f60fa46c381f703f6394c02f8107197e0064072405f83ce01e420084a71b0e02440558171022a06e400e803f0306061c0ab809d0092017c05b80c2820f02ac01181d7037a070450c80e4820702ac03c803f013a06cc069c0230349030e4e683e90186034a05bc0110332113c086817901d5029620780a5003e3bda056c09f036607dc0df406780ce055a04ac02303ad024603380ab007e060c00e851d02ad00760f182010b6e103407b84a509463cd2001c401096a01d40818095037e1284013803f015605c40c780ad022a000c00e861b012204c419e4095812a2f2c20085b701ee129425181ff00f202541688bca812b))) (q (ReplayFast.packedGroup 6 0x2ee45db8dcd028a2eea005c079015600fc00540178002011200ac00715a602ac202801f1ea1001e003807a8023186c5dc4007800e003e0028bbc800f001c0008025171a186c308861f001e2f0c5cd8bc503b62f02007cb8d0022003c5dc40118a4200945d08ba31b621ff43a78d530065003e00b8051179e3cc40194007800e02ac0f3800d804200fc0f08148800f02ac01f8079013a079c00381f70046034c008800d01f2050c13b400d815600fc03c809d0046079c21c8064800f00045c68007006600340b28075015614847e8400d800202ac01f801503062f12003c0ab000e00fc03c800b83ce0274004c02300c9001e5c6800d0002001c00a8403032a2f12003c09500820f2c7e78e590a56033c59c400580862ed40008009001e1d2c64a801d000a1bf400386db00f2100c0978dfb19ca01d434e800b1ae900260008005000e1bf436d8617000200245e0400f803a00a4055807b004a01d46a980cd011d0026014800f08860022007c001000e1bf400280790db6100c0978dfb19ca00a4055807b003a004c01280750d3a06a41ba8027180a00d45c784970016130a004c001000a001c37e80790db6100c09786d90cae33ec01480ab027e07540078001000e00a437e800500f21b6c201812f015615c436c8657027e009415b860b0bc611142c98009032607a406a400f944628942bf8a1e801700040a8815d02c600b46ca4007842a000400780050dfa001c3318018800f0004017800b001e001401486fd1d5e406417381ab016607040038031007200ac763901105c60fec04d814e807300040438001001600a400286fd001e0b9c059802f1d5e06ac0189019088a069c0154031800a1bf4682817719a500be000800f000a1bf432f801985ce1b52005c001001e002c37e800504920cac1978079004a04640d08019005e04d429d402f9d5e06ec30080a2803300a40028319065e026c0fe400f800a0b0c30b800f0bba0012007c0290456111400286cf0dfa0afc305800915363cdc0154009880600a40558079000a1bf46828cd3001e00640048f448057000401480a7030229044bf400b8002001437e8354800b1bf40058119027e001416581a1007900760568028801700a4055800b00f6029c012800503a62b4c0208d530e921d0400e8b9706fe31f200ec00b005202ac0538ad300f6010400281d31eea2e9a005c00b005202ac03c80050dfa012c015801d001e06d4082807e801f0c1c0bb800e8057038c2d2819280330a9414f8132801710f4014400580320014005801d00521bf403c80a7087a01ac01c401d8052111407d400b8052006422184450dfa068409f8005006200bc0e4801d0056002a018c029087a01e437e83610216003a015c055005627cc38589f080571c0438289ee803b0b7c02a80fe803302ac014400b80161c043858a7c801729ec3828a7e800b000401486fd00f202ac053802b1c3e010c024804f00ae007400c811903420b3c018826703920d6c33e8f65014605ec6e286370c8219640058005091615bc079820303fa03a41fd804713fa284c5048a0d13f228445058a070d0a11242f5902880331bf4021804f00ae00a401580ab00f2006416a81cb00a60a9c154803a803b1bf4021804f00ae387c01480ab03460074068405799b6056475d404f8052010c01580ab00f21bf403e804f003210f414c404f859e06da00cc029015601a4062844300aa0062021c029014e01ac055403d842a05a201cc0a5060d00ae2228028803300ac52b801914b100ae0158a6d0e1229fa015c7030055003e03f800f0de900c6167813c805300a410281b1015100be16082ae8053000402186fd005200bc10d8cff000200c404686fd080a00e404186fd205a3e6437e8e1f1df900c60008405043601e437e851f009e015c02e402f800200a402186fd007a00bc28f804900f600c44de4057800233fa024c0fd00022eca01ac0011c1a3012018c375171900be00086fd005e0614018805f0092025c0ac806700f200fc04e86fd006a02c427a806301f500c600080250792009c0d4402f82b600bc018403d8052010c02b803d00c201ae01280271731018603c86fd00c200e421c812480c3079c0a286fd009201e401f809d00c603ec27a806a8093008403c8061009101ae0f3843b00e1018e03c86fd0bc6055c030c187024900f602b806100021bf428f802500f204ec02e86571a62387c642833706460a8c078803d03663edc239406180f21bf4030405780ae1bf403c806300620c840ac80e680c7015c03c86fd00be018605280e680bf00040ad8a410002009423a82dd1309015e000802508ea1bf402b83370666017c28f815b167229044b8898113221c8c383898c80bf000401282dd0002009423a89cf13761c244e5405780021bf402b851f00bb01744e189c10e0226f202ec05d13be1c3c4eb405d8e061c244ea4057800200c40ad8a4113222604381898e8053010c03c86fd02c2066c09f80b9033a0cbc16782cd0052015c03c805d017a31aa02ec001004a11d437e851f0296073416e811f1675015e00086fd008600a403c80b9059e04fc197816102b63d0c02b808d1481015e00086fd0086058403c80af01720b340ad819b033a068401280ec8053000403c80b9059a04fc18a819b033a058401280570072056c202802908ea2ce452089708053) (q (ReplayFast.packedGroup 3 0x2c5d9800d0026005400b86151771005e002860717a50056002801117a9004e03a8027001a01045da8497002601b45dd804d1671004e772874500de3efc042400d80823b943a6850b0e8a01d4013839500de0bb41c385ab01ae325c298852d001a396c5da400d800200145df8419031a126c3c9400b80122edc002807b00823b943a487410e9a1cd4009800705da0f4c0ea81c500b63b7402c8349057200dc1bd87a7102a071c2c3400980f201ec01f80ab03ce027400a800b0012006402080ab03ce0f2c30580171f9e0034002861b1681006600280250c362e92005c025173200540f3800b0796061c00d807b0082) (ReplayFast.packedGroup 1 0x900f6000430f800e800300cc0028bb70002000a002c00500222ef2000c007000201cc5694001812a0004004807b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23446 : (runProg 6 (evenMask 217) (s23446,get4 s23446 0) p23446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3942 := (m.poolC true [42] [4, 32] 0 1 (by decide))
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
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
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
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h16 h38 h44 h80 h82 h85 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u89 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u59 := (R (R (R (R Z6323 u16 16) u44 44) u80 80) u108 108)
  have u123 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s23446 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5145,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z7699,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,(R u120 Z2842 120)⟩,⟨⟨(R Z295 u69 69),Z4140,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1329 u18 18) u25 25),Z5842,(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,Z2181,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u27 Z529 27),Z4472,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1511,Z7047,Z1511,Z1511⟩,Z2427,Z3267⟩,⟨⟨(R Z719 u80 80),(R Z4757 u8 8),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1632 u16 16),(R (R Z7428 u16 16) u80 80),(R Z1632 u16 16),(R Z1632 u16 16)⟩,Z2662,Z3564⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z1132 82),Z5366,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R Z7777 u44 44) u108 108),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R u120 Z2903 120)⟩,⟨⟨(R Z350 u69 69),Z4224,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u91 Z1380 91),(R (R Z6789 u16 16) u80 80),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u101 Z2304 101),Z3166⟩,⟨⟨Z605,Z4548,Z605,Z605⟩,⟨Z1534,(R (R Z7156 u44 44) u108 108),Z1534,Z1534⟩,(R u57 Z2490 57),(R u120 Z3301 120)⟩,⟨⟨(R Z772 u80 80),(R Z4802 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1712,(R (R Z7450 u16 16) u80 80),Z1712,Z1712⟩,(R u120 Z2690 120),Z3613⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3988 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1182,Z5409,Z1182,Z1182⟩,⟨(R u104 Z2055 104),(R (R Z7829 u44 44) u108 108),(R u104 Z2055 104),(R u104 Z2055 104)⟩,Z2946⟩,⟨⟨(R u65 Z443 65),Z4312,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1404 27),Z6911,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2348,Z3195⟩,⟨⟨Z656,Z4620,Z656,Z656⟩,⟨Z1551,(R (R Z7201 u16 16) u80 80),Z1551,Z1551⟩,Z2579,Z3353⟩,⟨⟨(R u82 (R Z934 u81 81) 82),(R Z4857 u8 8),(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨Z1811,(R (R Z7475 u16 16) u80 80),Z1811,Z1811⟩,(R u101 (R u85 Z2746 85) 101),Z3651⟩⟩,⟨⟨⟨Z184,Z4060,Z184,Z184⟩,⟨Z1232,Z5750,Z1232,Z1232⟩,(R Z2140 u44 44),(R u121 Z2978 121)⟩,⟨⟨Z497,Z4396,Z497,Z497⟩,⟨(R u85 Z1475 85),(R (R Z6985 u44 44) u108 108),(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2381,Z3211⟩,⟨⟨Z689,Z4688,Z689,Z689⟩,⟨(R u91 Z1586 91),Z7280,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2626,Z3437⟩,⟨⟨(R Z1015 u18 18),Z5005,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R u104 Z1857 104),(R (R Z7653 u44 44) u108 108),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u120 Z2793 120),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1110,Z5165,Z1110,Z1110⟩,⟨(R u101 Z1937 101),(R (R Z7717 u44 44) u108 108),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u120 Z2887 120)⟩,⟨⟨Z300,Z4156,Z300,Z300⟩,⟨(R u82 Z1347 82),Z5854,(R u82 Z1347 82),(R u82 Z1347 82)⟩,Z2214,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z546 91),Z4488,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1515,(R (R Z7072 u16 16) u80 80),Z1515,Z1515⟩,Z2432,Z3274⟩,⟨⟨Z724,(R Z4762 u8 8),Z724,Z724⟩,⟨Z1654,(R (R Z7434 u16 16) u80 80),Z1654,Z1654⟩,(R u120 Z2674 120),Z3570⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3876,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1138 82),Z5372,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u101 Z1996 101),(R (R Z7781 u44 44) u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2915 57)⟩,⟨⟨Z385,Z4248,Z385,Z385⟩,⟨(R u91 Z1390 91),(R (R Z6832 u44 44) u108 108),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u101 Z2313 101),Z3174⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4564,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1538,(R (R Z7173 u16 16) u80 80),Z1538,Z1538⟩,(R Z2537 u81 81),(R u120 Z3305 120)⟩,⟨⟨Z776,(R Z4810 u8 8),Z776,Z776⟩,⟨(R Z1734 u38 38),(R (R Z7455 u16 16) u80 80),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2700,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4004 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1189 85),Z5472,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u57 Z2067 57),Z7843,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2950 57)⟩,⟨⟨Z471,Z4332,Z471,Z471⟩,⟨(R u91 Z1424 91),(R (R Z6925 u44 44) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2356,Z3199⟩,⟨⟨(R Z666 u69 69),Z4640,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1558 27),Z7242,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u82 Z2583 82),Z3375⟩,⟨⟨(R u91 Z967 91),(R Z4867 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1817,(R (R Z7479 u16 16) u80 80),Z1817,Z1817⟩,Z2762,Z3670⟩⟩,⟨⟨⟨Z191,Z4080,Z191,Z191⟩,⟨(R u120 Z1236 120),Z5767,(R u120 Z1236 120),(R u120 Z1236 120)⟩,Z2152,(R u121 Z2982 121)⟩,⟨⟨Z501,Z4416,Z501,Z501⟩,⟨(R u85 Z1493 85),Z6995,(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2389,(R Z3234 u59 59)⟩,⟨⟨(R Z695 u16 16),Z4708,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u91 Z1596 91),(R (R Z7301 u16 16) u80 80),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2642 u123 123),Z3446⟩,⟨⟨(R u82 Z1027 82),Z5039,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7669 u44 44) u108 108),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2806,Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3858,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u85 Z1123 85),Z5176,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1941 101),(R (R Z7749 u44 44) u108 108),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u120 (R u104 Z2893 104) 120)⟩,⟨⟨(R Z323 u8 8),Z4184,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1352,Z6755,Z1352,Z1352⟩,(R (R Z2221 u108 108) u123 123),(R u121 Z3138 121)⟩,⟨⟨(R u91 Z555 91),Z4512,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1524,(R (R Z7078 u16 16) u80 80),Z1524,Z1524⟩,Z2438,Z3283⟩,⟨⟨(R Z749 u16 16),(R Z4767 u8 8),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1658 u80 80),(R (R Z7440 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u120 Z2679 120),Z3577⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3882,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1148,Z5381,Z1148,Z1148⟩,⟨(R u101 Z2000 101),(R (R Z7820 u44 44) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R u104 Z392 104),Z4272,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u27 Z1396 27),(R (R Z6864 u44 44) u108 108),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u101 Z2322 101),Z3182⟩,⟨⟨Z622,Z4584,Z622,Z622⟩,⟨Z1543,(R (R Z7190 u16 16) u80 80),Z1543,Z1543⟩,Z2558,Z3313⟩,⟨⟨(R u82 Z923 82),(R Z4827 u8 8),(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1755,(R (R Z7459 u16 16) u80 80),Z1755,Z1755⟩,(R u101 Z2729 101),Z3635⟩⟩,⟨⟨⟨Z139,(R Z4020 u8 8),Z139,Z139⟩,⟨Z1201,Z5671,Z1201,Z1201⟩,(R u121 Z2102 121),(R u57 Z2954 57)⟩,⟨⟨Z481,Z4352,Z481,Z481⟩,⟨(R u91 Z1428 91),(R (R Z6937 u16 16) u80 80),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2368,Z3203⟩,⟨⟨Z671,Z4656,Z671,Z671⟩,⟨(R u27 Z1565 27),Z7259,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u82 Z2587 82),Z3382⟩,⟨⟨(R u91 Z982 91),(R Z4878 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1828,(R (R Z7485 u16 16) u80 80),Z1828,Z1828⟩,(R (R Z2777 u38 38) u56 56),Z3716⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4100,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u120 Z1242 120),Z5774,(R u120 Z1242 120),(R u120 Z1242 120)⟩,Z2163,(R Z3074 u59 59)⟩,⟨⟨Z508,Z4432,Z508,Z508⟩,⟨Z1502,(R (R Z7016 u44 44) u108 108),Z1502,Z1502⟩,Z2401,Z3257⟩,⟨⟨Z705,(R Z4733 u8 8),Z705,Z705⟩,⟨Z1608,(R (R Z7346 u44 44) u108 108),Z1608,Z1608⟩,Z2647,Z3509⟩,⟨⟨(R u82 Z1031 82),Z5055,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u101 Z1894 101),Z7678,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R Z2829 u56 56),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3862,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 (R u82 Z1128 82) 85),Z5191,(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨(R u37 Z1972 37),(R (R Z7753 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u120 Z2898 120)⟩,⟨⟨Z332,Z4204,Z332,Z332⟩,⟨(R u27 Z1371 27),(R (R Z6782 u16 16) u80 80),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u37 Z2285 37),(R u121 Z3150 121)⟩,⟨⟨Z565,Z4528,Z565,Z565⟩,⟨Z1530,Z7131,Z1530,Z1530⟩,(R u104 Z2463 104),Z3293⟩,⟨⟨Z766,(R Z4789 u8 8),Z766,Z766⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u120 Z2685 120),Z3591⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3942,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1176 85),Z5401,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u120 (R u104 Z2049 104) 120),(R (R Z7824 u44 44) u108 108),(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z411 1),Z4292,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1400 27),(R (R Z6902 u16 16) u80 80),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2339,Z3188⟩,⟨⟨Z644,Z4600,Z644,Z644⟩,⟨Z1547,(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),Z1547,Z1547⟩,(R u82 Z2571 82),Z3339⟩,⟨⟨(R u82 (R Z930 u81 81) 82),(R Z4847 u8 8),(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨Z1773,(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),Z1773,Z1773⟩,(R u101 Z2738 101),Z3642⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4040 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1212,Z5716,Z1212,Z1212⟩,Z2117,(R u121 Z2974 121)⟩,⟨⟨Z491,Z4376,Z491,Z491⟩,⟨Z1447,(R (R Z6942 u16 16) u80 80),Z1447,Z1447⟩,Z2377,Z3207⟩,⟨⟨Z679,Z4671,Z679,Z679⟩,⟨(R u27 Z1572 27),(R (R Z7274 u44 44) u108 108),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R Z2616 u59 59),Z3390⟩,⟨⟨Z1008,(R Z4895 u8 8),Z1008,Z1008⟩,⟨(R u104 Z1850 104),Z7643,(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R u120 Z2781 120),Z3749⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4120,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u120 Z1247 120),Z5782,(R u120 Z1247 120),(R u120 Z1247 120)⟩,(R Z2167 u108 108),(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z512,Z4452,Z512,Z512⟩,⟨Z1506,(R (R Z7021 u44 44) u108 108),Z1506,Z1506⟩,Z2415,(R Z3262 u123 123)⟩,⟨⟨Z715,(R Z4751 u8 8),Z715,Z715⟩,⟨Z1628,(R (R Z7380 u44 44) u108 108),Z1628,Z1628⟩,Z2655,Z3545⟩,⟨⟨(R u85 Z1077 85),Z5081,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1899 101),Z7693,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u120 Z2837 120),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3824,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5147,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u104 (R u101 Z1934 101) 104),(R (R Z7712 u44 44) u108 108),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,Z2850⟩,⟨⟨(R Z296 u69 69),Z4144,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1330 u25 25),Z5850,(R Z1330 u25 25),(R Z1330 u25 25)⟩,(R (R Z2193 u44 44) u59 59),Z3105⟩,⟨⟨(R u27 Z531 27),Z4476,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1512,(R (R Z7053 u16 16) u80 80),Z1512,Z1512⟩,Z2429,Z3268⟩,⟨⟨(R Z720 u80 80),(R Z4758 u8 8),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1636,(R (R Z7429 u16 16) u80 80),Z1636,Z1636⟩,Z2663,Z3566⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3873,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1133 82),Z5367,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R Z7778 u44 44) u108 108),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R u120 (R u104 Z2904 104) 120)⟩,⟨⟨(R Z352 u69 69),Z4228,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1381 91),(R (R Z6792 u16 16) u80 80),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u101 Z2307 101),Z3170⟩,⟨⟨(R Z612 u80 80),Z4552,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1535,Z7159,Z1535,Z1535⟩,(R u121 Z2516 121),Z3302⟩,⟨⟨(R Z773 u80 80),(R Z4803 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1726,(R (R Z7451 u16 16) u80 80),Z1726,Z1726⟩,(R u120 Z2691 120),Z3614⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3992 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1186 85),Z5415,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u120 (R u104 Z2056 104) 120),(R (R Z7830 u44 44) u108 108),(R u120 (R u104 Z2056 104) 120),(R u120 (R u104 Z2056 104) 120)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z450 65),Z4320,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1421 91),Z6913,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2351 u38 38),Z3196⟩,⟨⟨Z657,Z4624,Z657,Z657⟩,⟨Z1552,(R (R Z7231 u44 44) u108 108),Z1552,Z1552⟩,(R u82 Z2580 82),Z3359⟩,⟨⟨(R u27 Z941 27),(R Z4858 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1812,(R (R Z7476 u16 16) u80 80),Z1812,Z1812⟩,Z2753,Z3661⟩⟩,⟨⟨⟨Z188,Z4064,Z188,Z188⟩,⟨Z1233,Z5751,Z1233,Z1233⟩,(R Z2143 u44 44),(R u121 Z2979 121)⟩,⟨⟨Z498,Z4400,Z498,Z498⟩,⟨(R u85 Z1481 85),Z6986,(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2382,Z3219⟩,⟨⟨Z690,Z4692,Z690,Z690⟩,⟨(R u91 Z1590 91),(R (R Z7296 u16 16) u80 80),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2630,Z3439⟩,⟨⟨(R u82 Z1016 82),Z5010,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u104 Z1863 104),Z7656,(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u120 Z2794 120),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1111,Z5172,Z1111,Z1111⟩,⟨(R u101 Z1938 101),(R (R Z7734 u44 44) u108 108),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u120 (R u104 Z2888 104) 120)⟩,⟨⟨Z317,Z4164,Z317,Z317⟩,⟨(R u82 Z1348 82),Z5872,(R u82 Z1348 82),(R u82 Z1348 82)⟩,(R (R Z2217 u108 108) u123 123),(R u121 Z3132 121)⟩,⟨⟨(R u91 Z548 91),Z4492,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1516,(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),Z1516,Z1516⟩,Z2433,Z3276⟩,⟨⟨Z739,(R Z4763 u8 8),Z739,Z739⟩,⟨(R Z1655 u80 80),(R (R Z7435 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2675,Z3572⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z1139 82),Z5376,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u101 Z1997 101),Z7787,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u104 Z386 104),Z4252,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z6841 u44 44) u108 108),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R u101 Z2316 101),Z3178⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4568,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1539,Z7178,Z1539,Z1539⟩,Z2541,(R u120 Z3307 120)⟩,⟨⟨(R u82 Z920 82),(R Z4811 u8 8),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R Z1735 u38 38),(R (R Z7456 u16 16) u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u37 Z2703 37),Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4008 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1190 85),Z5550,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u121 Z2093 121),Z7844,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2951 57)⟩,⟨⟨Z472,Z4336,Z472,Z472⟩,⟨(R u91 Z1425 91),(R (R Z6934 u16 16) u80 80),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2361,Z3200⟩,⟨⟨(R Z668 u69 69),Z4644,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1559 27),(R (R Z7250 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2584,Z3376⟩,⟨⟨(R u91 Z971 91),(R Z4869 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1818,(R (R Z7480 u16 16) u80 80),Z1818,Z1818⟩,Z2771,Z3708⟩⟩,⟨⟨⟨Z192,Z4084,Z192,Z192⟩,⟨(R u120 Z1237 120),Z5771,(R u120 Z1237 120),(R u120 Z1237 120)⟩,Z2160,Z2998⟩,⟨⟨Z504,Z4420,Z504,Z504⟩,⟨(R Z1496 u89 89),Z6997,(R Z1496 u89 89),(R Z1496 u89 89)⟩,Z2392,Z3240⟩,⟨⟨Z702,Z4724,Z702,Z702⟩,⟨(R u91 Z1597 91),(R (R Z7305 u16 16) u80 80),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2644 u123 123),Z3456⟩,⟨⟨(R u82 Z1028 82),Z5040,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u101 Z1890 101),(R (R Z7670 u44 44) u108 108),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2824,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3859,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1124 85),Z5177,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1969 37),(R (R Z7750 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u120 (R u104 Z2895 104) 120)⟩,⟨⟨(R Z324 u8 8),Z4188,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u82 Z1353 82),(R (R Z6757 u44 44) u108 108),(R u82 Z1353 82),(R u82 Z1353 82)⟩,(R Z2222 u123 123),(R u121 Z3142 121)⟩,⟨⟨(R u91 Z557 91),Z4516,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1527,(R (R Z7079 u16 16) u80 80),Z1527,Z1527⟩,(R (R Z2458 u16 16) u44 44),(R Z3285 u56 56)⟩,⟨⟨Z761,(R Z4774 u8 8),Z761,Z761⟩,⟨Z1659,(R (R Z7441 u16 16) u80 80),Z1659,Z1659⟩,(R u120 Z2680 120),Z3578⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨Z1154,Z5383,Z1154,Z1154⟩,⟨(R u120 (R u104 Z2045 104) 120),(R (R Z7821 u44 44) u108 108),(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u104 Z395 104),Z4276,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u27 Z1397 27),(R (R Z6865 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2325,Z3184⟩,⟨⟨Z640,Z4588,Z640,Z640⟩,⟨Z1544,(R (R Z7191 u16 16) u80 80),Z1544,Z1544⟩,(R Z2563 u18 18),Z3322⟩,⟨⟨(R u82 Z924 82),(R Z4829 u8 8),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1760,(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),Z1760,Z1760⟩,(R u101 Z2732 101),Z3637⟩⟩,⟨⟨⟨Z141,(R Z4024 u8 8),Z141,Z141⟩,⟨Z1202,Z5710,Z1202,Z1202⟩,(R u121 Z2106 121),(R u57 Z2955 57)⟩,⟨⟨Z486,Z4360,Z486,Z486⟩,⟨(R u91 Z1429 91),(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2371,Z3204⟩,⟨⟨Z676,Z4664,Z676,Z676⟩,⟨(R u27 Z1566 27),Z7261,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2588,Z3384⟩,⟨⟨Z989,(R Z4886 u8 8),Z989,Z989⟩,⟨Z1834,(R (R Z7487 u16 16) u80 80),Z1834,Z1834⟩,(R Z2778 u38 38),Z3718⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4104,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u120 Z1243 120),Z5776,(R u120 Z1243 120),(R u120 Z1243 120)⟩,(R Z2164 u108 108),(R (R Z3075 u44 44) u59 59)⟩,⟨⟨Z509,Z4436,Z509,Z509⟩,⟨Z1503,(R (R Z7017 u44 44) u108 108),Z1503,Z1503⟩,Z2409,(R Z3258 u123 123)⟩,⟨⟨Z706,(R Z4736 u8 8),Z706,Z706⟩,⟨Z1617,(R (R Z7355 u44 44) u108 108),Z1617,Z1617⟩,Z2649,Z3510⟩,⟨⟨Z1040,Z5056,Z1040,Z1040⟩,⟨(R u101 Z1895 101),Z7688,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z2830 u56 56),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3863,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1129 85),Z5192,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1973 37),Z7756,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u120 (R u104 Z2899 104) 120)⟩,⟨⟨Z334,Z4212,Z334,Z334⟩,⟨(R u27 Z1374 27),(R (R Z6783 u16 16) u80 80),(R u27 Z1374 27),(R u27 Z1374 27)⟩,(R u37 Z2287 37),Z3155⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4532,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1531,Z7139,Z1531,Z1531⟩,(R u104 Z2469 104),Z3294⟩,⟨⟨Z768,(R Z4794 u8 8),Z768,Z768⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7447 u16 16) u80 80),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u120 Z2686 120),Z3593⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3976 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1177 85),Z5402,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u120 (R u104 Z2051 104) 120),(R (R Z7825 u44 44) u108 108),(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z434 65),Z4296,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1401 27),Z6907,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2341,Z3192⟩,⟨⟨Z645,Z4604,Z645,Z645⟩,⟨Z1548,(R (R Z7196 u16 16) u80 80),Z1548,Z1548⟩,Z2573,Z3341⟩,⟨⟨(R u82 (R Z931 u81 81) 82),(R Z4850 u8 8),(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1787,(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),Z1787,Z1787⟩,(R u101 Z2740 101),Z3644⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4044 u8 8),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5735,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2135,(R u121 Z2975 121)⟩,⟨⟨Z492,Z4380,Z492,Z492⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z6943 u16 16) u80 80),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,Z2378,Z3208⟩,⟨⟨Z680,Z4672,Z680,Z680⟩,⟨(R u91 Z1580 91),(R (R Z7275 u44 44) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2618 u59 59),Z3413⟩,⟨⟨(R Z1011 u18 18),(R Z4901 u8 8),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u104 Z1851 104),(R (R Z7645 u44 44) u108 108),(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z2784,Z3756⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4128,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1248,Z5786,Z1248,Z1248⟩,Z2168,(R Z3100 u123 123)⟩,⟨⟨(R u27 Z518 27),Z4460,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1507,Z7024,Z1507,Z1507⟩,Z2418,(R Z3263 u123 123)⟩,⟨⟨Z716,(R Z4752 u8 8),Z716,Z716⟩,⟨(R Z1629 u16 16),(R (R Z7424 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2656,Z3546⟩,⟨⟨(R u85 Z1083 85),Z5086,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 Z1901 101),Z7695,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u120 Z2839 120),Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1095,Z5156,Z1095,Z1095⟩,⟨(R u104 (R u101 Z1935 101) 104),(R (R Z7713 u44 44) u108 108),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,Z2858⟩,⟨⟨(R Z297 u69 69),Z4148,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1331 u18 18) u25 25),Z5851,(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,(R (R Z2195 u44 44) u59 59),(R u57 Z3106 57)⟩,⟨⟨(R u91 Z541 91),Z4480,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1513,Z7062,Z1513,Z1513⟩,Z2430,Z3270⟩,⟨⟨(R Z721 u80 80),(R Z4759 u8 8),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1643,(R (R Z7430 u16 16) u80 80),Z1643,Z1643⟩,Z2667,Z3568⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1135,Z5370,Z1135,Z1135⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R Z7779 u44 44) u108 108),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,(R u120 (R u104 Z2905 104) 120)⟩,⟨⟨Z380,Z4232,Z380,Z380⟩,⟨(R u91 Z1387 91),(R (R Z6822 u44 44) u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u101 Z2310 101),Z3172⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4556,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1536,Z7160,Z1536,Z1536⟩,(R u121 Z2519 121),Z3303⟩,⟨⟨(R Z774 u80 80),(R Z4805 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1728,(R (R Z7452 u16 16) u80 80),Z1728,Z1728⟩,Z2693,Z3615⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3996 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1187 85),Z5416,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u120 (R u104 Z2057 104) 120),(R (R Z7831 u44 44) u108 108),(R u120 (R u104 Z2057 104) 120),(R u120 (R u104 Z2057 104) 120)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z455 u89 89),Z4324,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u91 Z1422 91),(R (R Z6917 u16 16) u80 80),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R Z2353 u38 38),Z3197⟩,⟨⟨Z660,Z4628,Z660,Z660⟩,⟨Z1553,Z7238,Z1553,Z1553⟩,Z2581,Z3372⟩,⟨⟨(R u27 Z945 27),(R Z4863 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1813,(R (R Z7477 u16 16) u80 80),Z1813,Z1813⟩,Z2758,Z3663⟩⟩,⟨⟨⟨Z189,Z4068,Z189,Z189⟩,⟨(R u120 Z1234 120),Z5752,(R u120 Z1234 120),(R u120 Z1234 120)⟩,Z2148,(R u121 Z2980 121)⟩,⟨⟨Z499,Z4404,Z499,Z499⟩,⟨(R u85 Z1482 85),Z6992,(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2385,(R Z3232 u59 59)⟩,⟨⟨Z691,Z4700,Z691,Z691⟩,⟨(R u91 Z1591 91),(R (R Z7297 u16 16) u80 80),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2632,Z3441⟩,⟨⟨(R u82 Z1018 82),Z5011,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R Z1868 u108 108),(R (R Z7667 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2796,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3840,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1115,Z5173,Z1115,Z1115⟩,⟨(R u101 Z1939 101),Z7737,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u120 Z2890 120)⟩,⟨⟨(R Z321 u8 8),Z4168,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u82 Z1350 82),(R (R Z6724 u44 44) u108 108),(R u82 Z1350 82),(R u82 Z1350 82)⟩,(R (R Z2219 u108 108) u123 123),(R u121 Z3136 121)⟩,⟨⟨(R u91 Z550 91),Z4504,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1518,(R (R Z7076 u16 16) u80 80),Z1518,Z1518⟩,Z2434,Z3277⟩,⟨⟨(R Z745 u16 16),(R Z4765 u8 8),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1656 u80 80),(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2677,Z3574⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3880,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1140 82),Z5377,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u101 Z1998 101),(R (R Z7818 u44 44) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2923 57)⟩,⟨⟨(R u104 Z389 104),Z4260,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1394,(R (R Z6849 u44 44) u108 108),Z1394,Z1394⟩,(R u101 Z2317 101),Z3180⟩,⟨⟨Z618,Z4572,Z618,Z618⟩,⟨Z1540,Z7179,Z1540,Z1540⟩,Z2547,(R u120 Z3308 120)⟩,⟨⟨(R u82 Z921 82),(R Z4812 u8 8),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R Z1737 u38 38),(R (R Z7457 u16 16) u80 80),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u37 Z2708 37),Z3632⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4012 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1194,Z5602,Z1194,Z1194⟩,(R u121 Z2096 121),(R u57 Z2952 57)⟩,⟨⟨Z475,Z4344,Z475,Z475⟩,⟨(R u91 Z1426 91),(R (R Z6935 u16 16) u80 80),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2362,Z3201⟩,⟨⟨(R Z669 u69 69),Z4648,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1560 27),Z7251,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u82 Z2585 82),Z3378⟩,⟨⟨(R u91 Z979 91),(R Z4874 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1821,(R (R Z7481 u16 16) u80 80),Z1821,Z1821⟩,(R (R Z2774 u38 38) u56 56),Z3712⟩⟩,⟨⟨⟨Z193,Z4088,Z193,Z193⟩,⟨(R u120 Z1240 120),Z5772,(R u120 Z1240 120),(R u120 Z1240 120)⟩,Z2161,Z3052⟩,⟨⟨Z506,Z4424,Z506,Z506⟩,⟨Z1500,Z6999,Z1500,Z1500⟩,Z2394,Z3245⟩,⟨⟨Z703,Z4728,Z703,Z703⟩,⟨(R u91 Z1598 91),(R (R Z7336 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2645 u123 123),Z3460⟩,⟨⟨(R u82 Z1029 82),Z5041,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z1891 101),(R (R Z7671 u44 44) u108 108),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R Z2827 u56 56),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3860,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 (R u82 Z1126 82) 85),Z5178,(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨(R u37 Z1970 37),(R (R Z7751 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u120 Z2896 120)⟩,⟨⟨Z326,Z4192,Z326,Z326⟩,⟨(R Z1356 u89 89),Z6760,(R Z1356 u89 89),(R Z1356 u89 89)⟩,Z2276,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z558 91),Z4520,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1528,(R (R Z7080 u16 16) u80 80),Z1528,Z1528⟩,(R (R (R Z2460 u16 16) u40 40) u44 44),Z3291⟩,⟨⟨Z764,(R Z4779 u8 8),Z764,Z764⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7442 u16 16) u80 80),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2682,Z3579⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1158,Z5388,Z1158,Z1158⟩,⟨(R u120 (R u104 Z2047 104) 120),(R (R Z7822 u44 44) u108 108),(R u120 (R u104 Z2047 104) 120),(R u120 (R u104 Z2047 104) 120)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u104 Z398 104),Z4280,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u27 Z1398 27),(R (R Z6866 u44 44) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2329,Z3186⟩,⟨⟨Z642,Z4592,Z642,Z642⟩,⟨Z1545,(R (R Z7192 u16 16) u80 80),Z1545,Z1545⟩,(R Z2565 u18 18),Z3326⟩,⟨⟨(R u82 Z925 82),(R Z4836 u8 8),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1761,(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),Z1761,Z1761⟩,(R u101 Z2734 101),Z3639⟩⟩,⟨⟨⟨Z161,(R Z4028 u8 8),Z161,Z161⟩,⟨Z1203,Z5714,Z1203,Z1203⟩,(R u121 Z2109 121),(R u57 Z2956 57)⟩,⟨⟨Z488,Z4364,Z488,Z488⟩,⟨(R u91 Z1430 91),(R (R Z6940 u16 16) u80 80),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2374,Z3205⟩,⟨⟨Z677,Z4668,Z677,Z677⟩,⟨(R u27 Z1570 27),(R (R Z7272 u44 44) u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2594,Z3385⟩,⟨⟨Z995,(R Z4887 u8 8),Z995,Z995⟩,⟨(R u104 Z1845 104),(R (R Z7488 u16 16) u80 80),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R (R Z2779 u38 38) u56 56),Z3722⟩⟩,⟨⟨⟨Z247,Z4112,Z247,Z247⟩,⟨(R u120 Z1245 120),Z5778,(R u120 Z1245 120),(R u120 Z1245 120)⟩,(R Z2165 u108 108),(R (R Z3076 u44 44) u59 59)⟩,⟨⟨Z510,Z4444,Z510,Z510⟩,⟨Z1504,(R (R Z7018 u44 44) u108 108),Z1504,Z1504⟩,Z2412,(R Z3259 u123 123)⟩,⟨⟨Z707,(R Z4742 u8 8),Z707,Z707⟩,⟨Z1621,(R (R Z7378 u44 44) u108 108),Z1621,Z1621⟩,Z2650,Z3512⟩,⟨⟨(R u85 Z1070 85),Z5071,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1896 101),(R (R Z7690 u44 44) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u120 Z2833 120),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3864,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1130 85),Z5276,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z1974 37),Z7759,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u120 (R u104 Z2901 104) 120)⟩,⟨⟨(R Z348 u69 69),Z4216,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z6784 u16 16) u80 80),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R u37 Z2290 37),Z3158⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4536,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1532,(R (R Z7152 u44 44) u108 108),Z1532,Z1532⟩,(R u104 Z2475 104),(R u120 Z3295 120)⟩,⟨⟨Z770,(R Z4796 u8 8),Z770,Z770⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7448 u16 16) u80 80),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2687,Z3595⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3980 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1178 85),Z5403,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u120 (R u104 Z2053 104) 120),(R (R Z7826 u44 44) u108 108),(R u120 (R u104 Z2053 104) 120),(R u120 (R u104 Z2053 104) 120)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z437 65),Z4304,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1402 27),Z6908,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2342,Z3193⟩,⟨⟨Z647,Z4612,Z647,Z647⟩,⟨Z1549,(R (R Z7198 u16 16) u80 80),Z1549,Z1549⟩,(R u82 Z2574 82),Z3351⟩,⟨⟨(R u82 (R Z932 u81 81) 82),(R Z4852 u8 8),(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1788,(R (R (R (R Z7473 u16 16) u44 44) u80 80) u108 108),Z1788,Z1788⟩,(R u101 (R u85 Z2742 85) 101),Z3645⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4048 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5736,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,(R Z2138 u44 44),(R u121 Z2976 121)⟩,⟨⟨Z495,Z4384,Z495,Z495⟩,⟨(R Z1470 u25 25),(R (R Z6944 u16 16) u80 80),(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2379,Z3209⟩,⟨⟨Z681,Z4676,Z681,Z681⟩,⟨(R u91 Z1584 91),(R (R Z7276 u44 44) u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2619 u59 59),Z3432⟩,⟨⟨(R Z1013 u18 18),(R Z4902 u8 8),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z1854,Z7648,Z1854,Z1854⟩,(R u120 Z2790 120),Z3760⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4132,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1307,Z5787,Z1307,Z1307⟩,(R Z2169 u108 108),(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R u27 Z522 27),Z4464,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1509,Z7027,Z1509,Z1509⟩,Z2421,Z3264⟩,⟨⟨Z717,(R Z4753 u8 8),Z717,Z717⟩,⟨(R Z1630 u16 16),(R (R Z7425 u16 16) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,Z2657,Z3550⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5108,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7696,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u120 Z2840 120),Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1109,Z5158,Z1109,Z1109⟩,⟨(R u101 Z1936 101),(R (R Z7715 u44 44) u108 108),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u120 Z2886 120)⟩,⟨⟨(R Z298 u69 69),Z4152,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u82 Z1344 82),Z5852,(R u82 Z1344 82),(R u82 Z1344 82)⟩,Z2207,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z544 91),Z4484,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1514,(R (R Z7071 u16 16) u80 80),Z1514,Z1514⟩,Z2431,Z3271⟩,⟨⟨(R Z723 u80 80),(R Z4761 u8 8),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R Z1653 u80 80),(R (R Z7431 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R Z2672 u56 56),Z3569⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1137,Z5371,Z1137,Z1137⟩,⟨(R u101 Z1995 101),(R (R Z7780 u44 44) u108 108),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u120 Z2907 120)⟩,⟨⟨(R u104 Z383 104),Z4244,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u91 Z1388 91),Z6825,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u101 Z2311 101),Z3173⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4560,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1537,Z7163,Z1537,Z1537⟩,(R u121 Z2525 121),(R u120 Z3304 120)⟩,⟨⟨(R Z775 u80 80),(R Z4806 u8 8),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1733 u38 38),(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2697,Z3616⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4000 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1188 85),Z5417,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u104 Z2059 104),(R (R Z7832 u44 44) u108 108),(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R u57 Z2949 57)⟩,⟨⟨Z459,Z4328,Z459,Z459⟩,⟨(R u91 Z1423 91),Z6922,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2354 u38 38),Z3198⟩,⟨⟨(R Z665 u69 69),Z4632,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1554 27),(R (R Z7241 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u82 Z2582 82),Z3373⟩,⟨⟨(R u27 Z954 27),(R Z4865 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1814,(R (R Z7478 u16 16) u80 80),Z1814,Z1814⟩,Z2760,Z3665⟩⟩,⟨⟨⟨Z190,Z4072,Z190,Z190⟩,⟨Z1235,Z5760,Z1235,Z1235⟩,Z2150,(R u121 Z2981 121)⟩,⟨⟨Z500,Z4412,Z500,Z500⟩,⟨(R u85 Z1487 85),(R (R Z6994 u44 44) u108 108),(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2388,(R Z3233 u59 59)⟩,⟨⟨(R Z694 u16 16),Z4704,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u91 Z1592 91),(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2641 u123 123),Z3443⟩,⟨⟨(R u82 Z1026 82),Z5020,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u37 Z1885 37),(R (R Z7668 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2804,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R u82 Z1122 82) 85),Z5175,(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R u101 Z1940 101),(R (R Z7748 u44 44) u108 108),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u120 (R u104 Z2891 104) 120)⟩,⟨⟨(R Z322 u8 8),Z4180,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u82 Z1351 82),(R (R Z6733 u16 16) u80 80),(R u82 Z1351 82),(R u82 Z1351 82)⟩,(R (R Z2220 u108 108) u123 123),(R u121 Z3137 121)⟩,⟨⟨(R u91 Z554 91),Z4508,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1519,(R (R Z7077 u16 16) u80 80),Z1519,Z1519⟩,Z2435,Z3280⟩,⟨⟨(R Z748 u16 16),(R Z4766 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1657 u80 80),(R (R Z7438 u16 16) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u120 Z2678 120),Z3575⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1141,Z5379,Z1141,Z1141⟩,⟨(R u101 Z1999 101),(R (R Z7819 u44 44) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2926 57)⟩,⟨⟨Z391,Z4264,Z391,Z391⟩,⟨(R u27 Z1395 27),(R (R Z6863 u44 44) u108 108),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u101 Z2320 101),Z3181⟩,⟨⟨Z621,Z4580,Z621,Z621⟩,⟨Z1541,Z7184,Z1541,Z1541⟩,Z2553,(R u120 Z3310 120)⟩,⟨⟨(R u82 Z922 82),(R Z4826 u8 8),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1752,(R (R Z7458 u16 16) u80 80),Z1752,Z1752⟩,(R u37 Z2714 37),Z3633⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4016 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1199,Z5616,Z1199,Z1199⟩,(R u121 Z2100 121),(R u57 Z2953 57)⟩,⟨⟨Z478,Z4348,Z478,Z478⟩,⟨(R u91 Z1427 91),(R (R Z6936 u16 16) u80 80),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2367,Z3202⟩,⟨⟨(R Z670 u69 69),Z4652,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1564 27),(R (R Z7258 u44 44) u108 108),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u82 Z2586 82),Z3380⟩,⟨⟨(R u91 Z980 91),(R Z4875 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1822,(R (R Z7484 u16 16) u80 80),Z1822,Z1822⟩,(R (R Z2776 u38 38) u56 56),Z3713⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4096,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1241,Z5773,Z1241,Z1241⟩,Z2162,(R (R Z3073 u44 44) u59 59)⟩,⟨⟨Z507,Z4428,Z507,Z507⟩,⟨Z1501,(R (R Z7002 u44 44) u108 108),Z1501,Z1501⟩,Z2398,Z3247⟩,⟨⟨Z704,Z4732,Z704,Z704⟩,⟨Z1606,Z7343,Z1606,Z1606⟩,(R Z2646 u123 123),Z3508⟩,⟨⟨(R u82 Z1030 82),Z5054,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u101 Z1892 101),Z7674,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R Z2828 u56 56),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R u82 Z1127 82) 85),Z5190,(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨(R u37 Z1971 37),(R (R Z7752 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u120 (R u104 Z2897 104) 120)⟩,⟨⟨Z331,Z4200,Z331,Z331⟩,⟨(R u27 Z1363 27),(R (R Z6772 u44 44) u108 108),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u37 Z2278 37),(R u121 Z3144 121)⟩,⟨⟨Z560,Z4524,Z560,Z560⟩,⟨Z1529,Z7122,Z1529,Z1529⟩,(R (R (R Z2461 u16 16) u40 40) u44 44),(R u120 Z3292 120)⟩,⟨⟨Z765,(R Z4784 u8 8),Z765,Z765⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7444 u16 16) u80 80),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u120 Z2684 120),Z3589⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3887,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1175 85),Z5400,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u104 Z2048 104),(R (R Z7823 u44 44) u108 108),(R u104 Z2048 104),(R u104 Z2048 104)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z400 u80 80),Z4288,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u27 Z1399 27),Z6895,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2335,Z3187⟩,⟨⟨Z643,Z4596,Z643,Z643⟩,⟨Z1546,(R (R Z7193 u16 16) u80 80),Z1546,Z1546⟩,Z2570,Z3337⟩,⟨⟨(R u82 Z927 82),(R Z4838 u8 8),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1763,(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),Z1763,Z1763⟩,(R u101 (R u85 Z2736 85) 101),Z3641⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4032 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1206,Z5715,Z1206,Z1206⟩,Z2112,(R u121 Z2973 121)⟩,⟨⟨Z489,Z4372,Z489,Z489⟩,⟨Z1446,(R (R Z6941 u16 16) u80 80),Z1446,Z1446⟩,Z2376,Z3206⟩,⟨⟨Z678,Z4669,Z678,Z678⟩,⟨(R u27 Z1571 27),(R (R Z7273 u44 44) u108 108),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2600,Z3388⟩,⟨⟨Z999,(R Z4888 u8 8),Z999,Z999⟩,⟨Z1847,(R (R Z7636 u44 44) u108 108),Z1847,Z1847⟩,(R u120 Z2780 120),Z3746⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4116,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u120 Z1246 120),Z5780,(R u120 Z1246 120),(R u120 Z1246 120)⟩,(R Z2166 u108 108),(R (R Z3077 u44 44) u59 59)⟩,⟨⟨Z511,Z4448,Z511,Z511⟩,⟨Z1505,(R (R Z7019 u44 44) u108 108),Z1505,Z1505⟩,Z2414,(R Z3260 u123 123)⟩,⟨⟨Z714,(R Z4748 u8 8),Z714,Z714⟩,⟨(R Z1627 u16 16),(R (R Z7379 u44 44) u108 108),(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2651,Z3515⟩,⟨⟨(R u85 Z1072 85),Z5079,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1898 101),Z7691,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u120 Z2834 120),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1131 85),Z5363,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R Z7776 u44 44) u108 108),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,(R u120 (R u104 Z2902 104) 120)⟩,⟨⟨(R Z349 u69 69),Z4220,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u91 Z1379 91),(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u37 Z2291 37),Z3160⟩,⟨⟨Z593,Z4544,Z593,Z593⟩,⟨Z1533,(R (R Z7154 u44 44) u108 108),Z1533,Z1533⟩,(R (R Z2484 u80 80) u108 108),(R u120 Z3299 120)⟩,⟨⟨(R Z771 u80 80),(R Z4800 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7449 u16 16) u80 80),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2688,Z3603⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3984 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1180,Z5405,Z1180,Z1180⟩,⟨(R u120 (R u104 Z2054 104) 120),(R (R Z7827 u44 44) u108 108),(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R u65 Z441 65),Z4308,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1403 27),(R (R Z6910 u44 44) u108 108),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2345,Z3194⟩,⟨⟨Z654,Z4616,Z654,Z654⟩,⟨Z1550,(R (R Z7200 u16 16) u80 80),Z1550,Z1550⟩,(R u82 Z2577 82),Z3352⟩,⟨⟨(R u82 (R Z933 u81 81) 82),(R Z4856 u8 8),(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨Z1791,(R (R Z7474 u16 16) u80 80),Z1791,Z1791⟩,(R u101 (R u85 Z2745 85) 101),Z3649⟩⟩,⟨⟨⟨Z182,Z4052,Z182,Z182⟩,⟨(R (R Z1227 u8 8) u56 56),Z5737,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,(R Z2139 u44 44),(R u121 Z2977 121)⟩,⟨⟨Z496,Z4388,Z496,Z496⟩,⟨(R (R Z1473 u21 21) u25 25),(R (R Z6975 u44 44) u108 108),(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,Z2380,Z3210⟩,⟨⟨Z688,Z4684,Z688,Z688⟩,⟨(R u91 Z1585 91),Z7279,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2623,Z3433⟩,⟨⟨Z1014,(R Z4903 u8 8),Z1014,Z1014⟩,⟨(R u104 Z1856 104),Z7650,(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R u120 Z2792 120),Z3762⟩⟩,⟨⟨⟨Z287,Z4136,Z287,Z287⟩,⟨(R (R Z1328 u18 18) u25 25),Z5788,(R (R Z1328 u18 18) u25 25),(R (R Z1328 u18 18) u25 25)⟩,Z2170,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R u27 Z524 27),Z4468,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1510,(R (R Z7038 u16 16) u80 80),Z1510,Z1510⟩,Z2424,Z3265⟩,⟨⟨(R Z718 u80 80),(R Z4755 u8 8),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1631 u16 16),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),(R Z1631 u16 16),(R Z1631 u16 16)⟩,Z2661,Z3563⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5141,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u104 (R u101 Z1932 101) 104),(R (R Z7698 u44 44) u108 108),(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,(R u120 Z2841 120),Z3820⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23446 ok23446)
