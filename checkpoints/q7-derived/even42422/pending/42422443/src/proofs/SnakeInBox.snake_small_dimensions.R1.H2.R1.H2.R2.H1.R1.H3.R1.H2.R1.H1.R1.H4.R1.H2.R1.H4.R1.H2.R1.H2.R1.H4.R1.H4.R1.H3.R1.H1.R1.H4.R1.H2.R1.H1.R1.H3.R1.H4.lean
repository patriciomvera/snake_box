import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s30022 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326251) (lf 155653) (lf 155653)) (node (lf 11342766245) (lf 1116991672963498036) (lf 11342766245) (lf 11342766245)) (node (lf 22012305476) (lf 9150611975841031946284) (lf 22012305476) (lf 22012305476)) (node (lf 8255299691) (lf 114359544397850) (lf 8255299691) (lf 8255299691))) (node (node (lf 927837191354310794) (lf 3457381) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12953460905) (lf 1135023663659057236) (lf 12953460905) (lf 12953460905)) (node (lf 8043744303020015894674) (lf 135803645935642) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 958547) (lf 9445795905419894161444) (lf 958547) (lf 958547))) (node (node (lf 10404369013426501156891) (lf 1144021517937393688) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16711688377) (lf 8264898035527627112476) (lf 16711688377) (lf 16711688377)) (node (lf 6376087635) (lf 96766956519444) (lf 6376087635) (lf 6376087635)) (node (lf 8523833435) (lf 9445615774628938547260) (lf 8523833435) (lf 8523833435))) (node (node (lf 794655) (lf 900827139132686376) (lf 794655) (lf 794655)) (node (lf 4362592303) (lf 7822194193255813709854) (lf 4362592303) (lf 4362592303)) (node (lf 17248821471) (lf 127558248153182) (lf 17248821471) (lf 17248821471)) (lf 70927023808609))) (node (node (node (lf 1335435) (lf 3359035) (lf 1335435) (lf 1335435)) (node (lf 10994736874783114616866) (lf 1116994971498381370) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 876621) (lf 9298167921729048674362) (lf 876621) (lf 876621)) (node (lf 110016824868412175078228012) (lf 936856484967907354) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 83417800140907063963435012) (lf 3252619) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916265447573) (lf 1035951068926492768) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832803989) (lf 129754385449002) (lf 14832803989) (lf 14832803989)) (node (lf 1859795) (lf 1071964470836232234) (lf 1859795) (lf 1859795))) (node (node (lf 6241361947) (lf 954848892238331932) (lf 6241361947) (lf 6241361947)) (node (lf 35738222026805) (lf 9371720694350722990108) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555767837) (lf 882795696448110628) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889492573) (lf 127557309071428) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6644129827) (lf 1144021519011135528) (lf 6644129827) (lf 6644129827)) (node (lf 12819226783) (lf 9371720700947792756776) (lf 12819226783) (lf 12819226783)) (node (lf 59930162274341) (lf 8707556838504631844884) (lf 59930162274341) (lf 59930162274341)) (lf 17249050873))) (node (node (node (lf 11074183301) (lf 3293509) (lf 11074183301) (lf 11074183301)) (node (lf 103365905588388) (lf 1035933476740448320) (lf 103365905588388) (lf 103365905588388)) (node (lf 1925259) (lf 9371954912317672259668) (lf 1925259) (lf 1925259)) (node (lf 16040911023) (lf 1062939679261016100) (lf 16040911023) (lf 16040911023))) (node (node (lf 7822230218758660702340) (lf 3383707) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123072213014) (lf 1117019160754192486) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967038103) (lf 140754065686656) (lf 14967038103) (lf 14967038103)) (node (lf 16712114389) (lf 999902483181191228) (lf 16712114389) (lf 16712114389))) (node (node (lf 121508719730843) (lf 774706006654812190) (lf 121508719730843) (lf 121508719730843)) (node (lf 33538661785629) (lf 9297996768450533867548) (lf 33538661785629) (lf 33538661785629)) (node (lf 9298167940976811344076) (lf 13960085646) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224719037) (lf 1071971073811923014) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 99517413531813) (lf 1135001673426501676) (lf 99517413531813) (lf 99517413531813)) (node (lf 1153027620231151800) (lf 7084387488397454164012) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 134705543946405) (lf 999895884232376340) (lf 134705543946405) (lf 134705543946405)) (lf 3383707))) (node (node (node (lf 13490266245) (lf 3359063) (lf 13490266245) (lf 13490266245)) (node (lf 131404458745999) (lf 1117002671837872200) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449731143) (lf 13960110222) (lf 7449731143) (lf 7449731143)) (node (lf 15906709681) (lf 1044942876695887908) (lf 15906709681) (lf 15906709681))) (node (node (lf 1677910037) (lf 864774700667502616) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 6198817663272125448220) (lf 1515577) (lf 1515577)) (node (lf 14295834777) (lf 1112511167039520838) (lf 14295834777) (lf 14295834777)) (node (lf 2023639) (lf 129756332163180) (lf 2023639) (lf 2023639))) (node (node (lf 122606218043535) (lf 1026907585788018718) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472885) (lf 8265105201110486532124) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202699579551) (lf 990899679691243588) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023726687) (lf 1153049062720667740) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 11745435815) (lf 1144009972192886830) (lf 11745435815) (lf 11745435815)) (node (lf 117111747322053) (lf 9150485875051465343020) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870067985174806694) (lf 999913476418420756) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3277083)))) (node (node (node (node (lf 548883) (lf 3375413) (lf 548883) (lf 548883)) (node (lf 101716705222821) (lf 1144013270727770164) (lf 101716705222821) (lf 101716705222821)) (node (lf 1646791) (lf 9372080991117006307372) (lf 1646791) (lf 1646791)) (node (lf 16846266603) (lf 882802294323183642) (lf 16846266603) (lf 16846266603))) (node (node (lf 1812111379) (lf 3457383) (lf 1812111379) (lf 1812111379)) (node (lf 1482931) (lf 1008923973604081750) (lf 1482931) (lf 1482931)) (node (lf 12544308438262509879364) (lf 114361223118884) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023669) (lf 120958090969130) (lf 2023669) (lf 2023669))) (node (node (lf 120407194837147) (lf 774704907143184412) (lf 120407194837147) (lf 120407194837147)) (node (lf 1531963) (lf 9297915703657241051164) (lf 1531963) (lf 1531963)) (node (lf 8255135771) (lf 999880490666934292) (lf 8255135771) (lf 8255135771)) (node (lf 16980599003) (lf 127557309005884) (lf 16980599003) (lf 16980599003))) (node (node (lf 6509797401) (lf 963877533915988008) (lf 6509797401) (lf 6509797401)) (node (lf 4228341791) (lf 9150359766565317345310) (lf 4228341791) (lf 4228341791)) (node (lf 17248821457) (lf 129757942497388) (lf 17248821457) (lf 17248821457)) (lf 70926889590849))) (node (node (node (lf 1597603) (lf 3522875) (lf 1597603) (lf 1597603)) (node (lf 3020251173) (lf 1144016569262653498) (lf 3020251173) (lf 3020251173)) (node (lf 1679555) (lf 9298167925027583557696) (lf 1679555) (lf 1679555)) (node (lf 15906726061) (lf 127557308727322) (lf 15906726061) (lf 15906726061))) (node (node (lf 83418980840616371656237060) (lf 3449251) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702859460757) (lf 1135030260728823904) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510330671253) (lf 135802840809540) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389599349) (lf 15570960426) (lf 8389599349) (lf 8389599349))) (node (node (lf 6241361947) (lf 1008892087766876188) (lf 6241361947) (lf 6241361947)) (node (lf 33539064504365) (lf 8264925057125391384604) (lf 33539064504365) (lf 33539064504365)) (node (lf 105181121531399715726983244) (lf 1153011674090831908) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 68726792364093) (lf 1044956072983101508) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1351717) (lf 878304193461829676) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 9298113868637915480104) (lf 1581121) (lf 1581121)) (node (lf 130307766132963) (lf 936838892378947604) (lf 130307766132963) (lf 130307766132963)) (lf 141304224555201))) (node (node (node (lf 4764917767) (lf 3490121) (lf 4764917767) (lf 4764917767)) (node (lf 129754989961380) (lf 1135012668542779456) (lf 129754989961380) (lf 129754989961380)) (node (lf 630853) (lf 9372062999808240975958) (lf 630853) (lf 630853)) (node (lf 16040960233) (lf 114361021792292) (lf 16040960233) (lf 16040960233))) (node (node (lf 5838675991) (lf 3539327) (lf 5838675991) (lf 5838675991)) (node (lf 1515671) (lf 1135043454868357240) (lf 1515671) (lf 1515671)) (node (lf 16711868629) (lf 135803646214204) (lf 16711868629) (lf 16711868629)) (node (lf 16980549813) (lf 114362364067908) (lf 16980549813) (lf 16980549813))) (node (node (lf 120958896808090) (lf 878300893987373086) (lf 120958896808090) (lf 120958896808090)) (node (lf 95509714830349899919622172) (lf 8265006121918684200988) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9298154428528259072156) (lf 129754184401004) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139104664527069) (lf 1071977671552778332) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 125906229436549) (lf 864786795295408174) (lf 125906229436549) (lf 125906229436549)) (node (lf 1597507) (lf 9297996777246626889772) (lf 1597507) (lf 1597507)) (node (lf 9003056068993060733092) (lf 936852086518677524) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3293453))) (node (node (node (lf 109962438164612) (lf 3490135) (lf 109962438164612) (lf 109962438164612)) (node (lf 1071961176731410574) (lf 1144024264971190339) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16040730831) (lf 135804585361502) (lf 16040730831) (lf 16040730831)) (node (lf 17248886993) (lf 999913477492162596) (lf 17248886993) (lf 17248886993))) (node (node (lf 10268893333) (lf 963853892469833752) (lf 10268893333) (lf 10268893333)) (node (lf 8120639541) (lf 7895918118056491204636) (lf 8120639541) (lf 8120639541)) (node (lf 16711950489) (lf 15570960435) (lf 16711950489) (lf 16711950489)) (node (lf 1693419988264583224) (lf 1062970470150537308) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 999903581552459926) (lf 1116999920575774750) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 103915996946589) (lf 8486511165991677591580) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371954918371161129118) (lf 1153029266276876356) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 115457101795695841518534718) (lf 1153051262549229676) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15503515811) (lf 878307492533633076) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172895966150788) (lf 8265096202707324796972) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257865) (lf 1153035863749296148) (lf 15638257865) (lf 15638257865)) (lf 3227941)))) (node (node (node (node (lf 1204357) (lf 3506485) (lf 1204357) (lf 1204357)) (node (lf 15637749925) (lf 900827140340645946) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 9372062977818008420398) (lf 15638012101) (lf 15638012101)) (node (lf 59930565189677) (lf 1071953478673088538) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10403111059) (lf 3260781) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 1117010364661170262) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509764628) (lf 1062947929356861476) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2007219) (lf 882808885621522474) (lf 2007219) (lf 2007219))) (node (node (lf 8043492070650799079562) (lf 810733704162213916) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 138001528627387) (lf 6862963500321660567580) (lf 138001528627387) (lf 138001528627387)) (node (lf 14832853147) (lf 1153002877997809684) (lf 14832853147) (lf 14832853147)) (node (lf 17114816699) (lf 8707854098070271393852) (lf 17114816699) (lf 17114816699))) (node (node (lf 532505) (lf 1026927928699289640) (lf 532505) (lf 532505)) (node (lf 8523341855) (lf 9371954882630858309662) (lf 8523341855) (lf 8523341855)) (node (lf 7181475939) (lf 1153051256509431916) (lf 7181475939) (lf 7181475939)) (lf 14167680482238152835136))) (node (node (node (lf 303109) (lf 3375425) (lf 303109) (lf 303109)) (node (lf 7315234859) (lf 954868683447631936) (lf 7315234859) (lf 7315234859)) (node (lf 1695939) (lf 9372081002112122585152) (lf 1695939) (lf 1695939)) (node (lf 9298226494919463764140) (lf 8707854079378573721626) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 86321931657349) (lf 3187075) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759956) (lf 1035953267949748324) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232641470535) (lf 16577593520) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389566565) (lf 127558113525802) (lf 8389566565) (lf 8389566565))) (node (node (lf 499741) (lf 1035913685531148316) (lf 499741) (lf 499741)) (node (lf 68723570860077) (lf 9297942725255005323292) (lf 68723570860077) (lf 68723570860077)) (node (lf 105181121517887267174711324) (lf 122055320911914) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 114852565098911132447113276) (lf 9445732872617296904260) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 55528894308389) (lf 954870334929666092) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691421873) (lf 9297942734051098345516) (lf 106115691421873) (lf 106115691421873)) (node (lf 125909316706469) (lf 846758097832984596) (lf 125909316706469) (lf 125909316706469)) (lf 9482770506747171569856))) (node (node (node (lf 1630343) (lf 3293515) (lf 1630343) (lf 1630343)) (node (lf 61027123585067) (lf 954873085252239432) (lf 61027123585067) (lf 61027123585067)) (node (lf 14027432133) (lf 9372063005305799114848) (lf 14027432133) (lf 14027432133)) (node (lf 17248936169) (lf 1153018272636993572) (lf 17248936169) (lf 17248936169))) (node (node (lf 10671562903) (lf 711652313336627224) (lf 10671562903) (lf 10671562903)) (node (lf 1466519) (lf 1144052853146370172) (lf 1466519) (lf 1466519)) (node (lf 15101255833) (lf 114362364092484) (lf 15101255833) (lf 15101255833)) (node (lf 9298276040562678857908) (lf 1062957276011003972) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 4228112411) (lf 878307491057238046) (lf 4228112411) (lf 4228112411)) (node (lf 106115557187741) (lf 8265042150715703230492) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332690001951) (lf 114361826918460) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445872513900345131228) (lf 1071978771064406110) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8412526037914533249156) (lf 1008901983371526190) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630403) (lf 8265006130714777223212) (lf 1630403) (lf 1630403)) (node (lf 61029808365639) (lf 936856484565254164) (lf 61029808365639) (lf 61029808365639)) (lf 3326229))) (node (node (node (lf 1171595) (lf 3277149) (lf 1171595) (lf 1171595)) (node (lf 106114751783085) (lf 1008922874092453972) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972559) (lf 846775146168942612) (lf 14966972559) (lf 14966972559)) (node (lf 1153052362330144976) (lf 1153035864823037988) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1515673) (lf 1026904287253135384) (lf 1515673) (lf 1515673)) (node (lf 8120639529) (lf 9297870667660967264284) (lf 8120639529) (lf 8120639529)) (node (lf 1117015867253227672) (lf 129756332187756) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16712114361) (lf 129757942775916) (lf 16712114361) (lf 16712114361))) (node (node (lf 2080612377) (lf 1144021518340046878) (lf 2080612377) (lf 2080612377)) (node (lf 7084401006900703232156) (lf 9150611967044938924060) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70925010329693) (lf 122059750490206) (lf 70925010329693) (lf 70925010329693)) (lf 9445881521099734106302)) (node (node (lf 1384489) (lf 954870335466537012) (lf 1384489) (lf 1384489)) (node (lf 56629748359175) (lf 8265105209906579554348) (lf 56629748359175) (lf 56629748359175)) (node (lf 15638241449) (lf 1062977065341255700) (lf 15638241449) (lf 15638241449)) (lf 3424553)))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 1204359) (lf 1204359)) (node (lf 15637881001) (lf 1008908580441292858) (lf 15637881001) (lf 15637881001)) (node (lf 1712329) (lf 9371846808334429126708) (lf 1712329) (lf 1712329)) (node (lf 13429788191944845590604) (lf 8117414153830718210074) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 29139004497941) (lf 3482023) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593337380) (lf 1144031962425442390) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330785989) (lf 13960110122) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023603) (lf 114362363183146) (lf 2023603) (lf 2023603))) (node (node (lf 1286173) (lf 864776899690758172) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029082) (lf 8264916049926136627228) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14698569883) (lf 127553684750362) (lf 14698569883) (lf 14698569883)) (node (lf 2072701) (lf 1044943978355015748) (lf 2072701) (lf 2072701))) (node (node (lf 10625756967207314882584) (lf 1116999921246863400) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 17114341567) (lf 7822194198753371848744) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 7231817312605183361044) (lf 1876069) (lf 1876069)) (lf 141304359002305))) (node (node (node (lf 4630814725) (lf 3547567) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511141) (lf 1008911878976176192) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794243) (lf 9371972920119112007752) (lf 1794243) (lf 1794243)) (node (lf 13503516619794991923246) (lf 882795691481841700) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117110136316053) (lf 3416479) (lf 117110136316053) (lf 117110136316053)) (node (lf 466967) (lf 1135032459752079460) (lf 466967) (lf 466967)) (node (lf 12618104419007622332438) (lf 15570722992) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7852564533) (lf 130857453862954) (lf 7852564533) (lf 7852564533))) (node (node (lf 51131384569877) (lf 1134992877333479452) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311925) (lf 7822257242551085383708) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709890928797) (lf 140747018862634) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067180221) (lf 8781713136357328388164) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88255274414894044026257412) (lf 1026927928967725100) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197728433) (lf 7379508371979579588652) (lf 141300197728433) (lf 141300197728433)) (node (lf 128108474179749) (lf 846773496901500948) (lf 128108474179749) (lf 128108474179749)) (lf 3449251))) (node (node (node (lf 13356032135) (lf 3424597) (lf 13356032135) (lf 13356032135)) (node (lf 97318524477583) (lf 1026930675532202056) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906480325) (lf 9372081032898448162936) (lf 15906480325) (lf 15906480325)) (node (lf 17248936113) (lf 1044938478649311268) (lf 17248936113) (lf 17248936113))) (node (node (lf 10671546503) (lf 878297595049787416) (lf 10671546503) (lf 10671546503)) (node (lf 1368215) (lf 9150359763266782461976) (lf 1368215) (lf 1368215)) (node (lf 15101239497) (lf 135805256892484) (lf 15101239497) (lf 15101239497)) (node (lf 974935) (lf 1153030368070205510) (lf 974935) (lf 974935))) (node (node (lf 122606218076311) (lf 954870333990141982) (lf 122606218076311) (lf 122606218076311)) (node (lf 139100906021037) (lf 8412670146501176623132) (lf 139100906021037) (lf 139100906021037)) (node (lf 105785658228184424664121374) (lf 1062952875682791484) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9335178535360133824700) (lf 1071986467645800556) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3154452519) (lf 1116988374428614702) (lf 3154452519) (lf 3154452519)) (node (lf 55531042054213) (lf 9371810775139363586092) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870068535266394310) (lf 8781532965983954173972) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490073))) (node (node (node (lf 113811198828687) (lf 3211615) (lf 113811198828687) (lf 113811198828687)) (node (lf 12953460911) (lf 1035944471856726100) (lf 12953460911) (lf 12953460911)) (node (lf 1008921229322191048) (lf 127555362521108) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1153052362061512880) (lf 8707863092075386617892) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 32437673615379) (lf 1116999920173121560) (lf 32437673615379) (lf 32437673615379)) (node (lf 12416622745) (lf 6862945485923151052828) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 1112518865097424988) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 7305793462074738245692) (lf 2056315) (lf 2056315))) (node (node (lf 253977) (lf 878300894658461736) (lf 253977) (lf 253977)) (node (lf 9298010295745849426076) (lf 9372062967922403770396) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15101321437) (lf 140751448162432) (lf 15101321437) (lf 15101321437)) (lf 2105473)) (node (node (lf 1333096278779019300) (lf 1008913530995081268) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 8486430125394151096454) (lf 8412724198492798189612) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638012073) (lf 6936714446720102334490) (lf 15638012073) (lf 15638012073)) (lf 3162411))))) (node (node (node (node (node (lf 286725) (lf 3359023) (lf 286725) (lf 286725)) (node (lf 11879653543) (lf 1116999922052169780) (lf 11879653543) (lf 11879653543)) (node (lf 13490512069) (lf 9371972904725949218860) (lf 13490512069) (lf 13490512069)) (node (lf 7449960491) (lf 1062934181702877210) (lf 7449960491) (lf 7449960491))) (node (node (lf 7600842271574514024582) (lf 3539301) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 864788446912544936) (lf 1135023667417153620) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1744981) (lf 1112511164086730778) (lf 1744981) (lf 1744981)) (node (lf 1007699) (lf 103365904662570) (lf 1007699) (lf 1007699))) (node (node (lf 10404369013426366930962) (lf 711654512359882780) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12416524441) (lf 8412471988117571960860) (lf 12416524441) (lf 12416524441)) (node (lf 8255168603) (lf 882786900355088404) (lf 8255168603) (lf 8255168603)) (node (lf 8523833403) (lf 936857586761252924) (lf 8523833403) (lf 8523833403))) (node (node (lf 6510092319) (lf 954855489308098600) (lf 6510092319) (lf 6510092319)) (node (lf 4362592287) (lf 7895981169550786134046) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490641) (lf 1062971567380463710) (lf 141302345490641) (lf 141302345490641)) (lf 70927023808577))) (node (node (node (lf 1597579) (lf 3391803) (lf 1597579) (lf 1597579)) (node (lf 10994736881380318609451) (lf 1116999922454822970) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 876635) (lf 8412616123096857378880) (lf 876635) (lf 876635)) (node (lf 13429788191944442740780) (lf 8117450182627737239578) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 83418980732527781374738436) (lf 3375481) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101716973625493) (lf 1035951072684589152) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443416773) (lf 135805524607018) (lf 16443416773) (lf 16443416773)) (node (lf 1859763) (lf 127556636950570) (lf 1859763) (lf 1859763))) (node (node (lf 1946378261) (lf 954870333855924252) (lf 1946378261) (lf 1946378261)) (node (lf 35738222026797) (lf 6862972507520915324956) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725987057693) (lf 114360216305700) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889492541) (lf 1062963874422947908) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 11208532131) (lf 878297596391964716) (lf 11208532131) (lf 11208532131)) (node (lf 17114325167) (lf 7084360464600666636328) (lf 17114325167) (lf 17114325167)) (node (lf 64328208785445) (lf 792723704303091732) (lf 64328208785445) (lf 64328208785445)) (lf 141304224751809))) (node (node (node (lf 13221666949) (lf 3342661) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877965025444) (lf 1035935129564659776) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8634058124478226382986) (lf 9298185950421209350228) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 17114718383) (lf 1153011673150603300) (lf 17114718383) (lf 17114718383))) (node (node (lf 7822230220957683957892) (lf 3408255) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515699) (lf 1117019164512288870) (lf 1515699) (lf 1515699)) (node (lf 9076798001593970114710) (lf 882808885621522483) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114357) (lf 127555966730300) (lf 16712114357) (lf 16712114357))) (node (node (lf 121508719730837) (lf 878296495940796446) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570810925) (lf 9371783744745506291740) (lf 68723570810925) (lf 68723570810925)) (node (lf 8265136760400524181660) (lf 120958091378780) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224653533) (lf 999920077514719324) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 125905692598437) (lf 1135014320024813612) (lf 125905692598437) (lf 125905692598437)) (node (lf 1153027620231151792) (lf 7379535393577343860780) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9003074085041039229124) (lf 127555161194516) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178765))) (node (node (node (lf 13490266265) (lf 3408215) (lf 13490266265) (lf 13490266265)) (node (lf 855780697969049742) (lf 1135017066589290568) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7449862223) (lf 13959807095) (lf 7449862223) (lf 7449862223)) (node (lf 17248919761) (lf 8707745998485074772004) (lf 17248919761) (lf 17248919761))) (node (node (lf 3825410069) (lf 878307490654584856) (lf 3825410069) (lf 3825410069)) (node (lf 4362543157) (lf 6420178592157042720796) (lf 4362543157) (lf 4362543157)) (node (lf 16711852185) (lf 135804451684444) (lf 16711852185) (lf 16711852185)) (node (lf 2039929) (lf 130855843790958) (lf 2039929) (lf 2039929))) (node (node (lf 122608365592719) (lf 1026927928028200990) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557073053) (lf 9150548916650155622428) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918371161194702) (lf 127556503322692) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 115457138711704186634747998) (lf 8781713149551467921500) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 11342766215) (lf 1144021519413788718) (lf 11342766215) (lf 11342766215)) (node (lf 7822338331541218279556) (lf 9298059827641410191404) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257893) (lf 127557308678164) (lf 15638257893) (lf 15638257893)) (lf 3293467)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391797) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11879653541) (lf 1144021519816441908) (lf 11879653541) (lf 11879653541)) (node (lf 15638012103) (lf 9150422825756193669166) (lf 15638012103) (lf 15638012103)) (node (lf 1126030764565946594) (lf 114361021710362) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10134659219) (lf 3539303) (lf 10134659219) (lf 10134659219)) (node (lf 1532083) (lf 1008923977362178134) (lf 1532083) (lf 1532083)) (node (lf 12544200348022960848916) (lf 135803646017572) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2056437) (lf 122057602613290) (lf 2056437) (lf 2056437))) (node (node (lf 102815008776339) (lf 878296495806578716) (lf 102815008776339) (lf 102815008776339)) (node (lf 33539064422427) (lf 9371702679952213475356) (lf 33539064422427) (lf 33539064422427)) (node (lf 14967087323) (lf 127553282097172) (lf 14967087323) (lf 14967087323)) (node (lf 16980598971) (lf 1062963873886076988) (lf 16980598971) (lf 16980598971))) (node (node (lf 532509) (lf 1008898684836642856) (lf 532509) (lf 532509)) (node (lf 8523341883) (lf 9297933719155262193694) (lf 8523341883) (lf 8523341883)) (node (lf 1153045214564942032) (lf 130857454125166) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 70926889394241))) (node (node (node (lf 7158066364012550996100) (lf 3277117) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403964965) (lf 1144021520219095098) (lf 59926403964965) (lf 59926403964965)) (node (lf 1794253) (lf 9371954901322555981888) (lf 1794253) (lf 1794253)) (node (lf 16980484325) (lf 1062963871604375578) (lf 16980484325) (lf 16980484325))) (node (node (lf 86321931657363) (lf 3473785) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702322458773) (lf 1135030264486920288) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206549) (lf 13960085555) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131109) (lf 129756331606058) (lf 8121131109) (lf 8121131109))) (node (node (lf 51131384569883) (lf 1008913529384468508) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064504349) (lf 8412499009715336232988) (lf 33539064504349) (lf 33539064504349)) (node (lf 105180088500219139439820828) (lf 11812323370) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 114852675792889672658419804) (lf 8707854102468317904964) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 55528894275619) (lf 864785695783780396) (lf 55528894275619) (lf 55528894275619)) (node (lf 8657575997) (lf 9298167911833444024360) (lf 8657575997) (lf 8657575997)) (node (lf 128108474425509) (lf 8117306064141126238228) (lf 128108474425509) (lf 128108474425509)) (lf 17249018081))) (node (node (node (lf 1171591) (lf 3162443) (lf 1171591) (lf 1171591)) (node (lf 1062952877965025444) (lf 1135014321366990912) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7315628109) (lf 9298185957018279116896) (lf 7315628109) (lf 7315628109)) (node (lf 17248936173) (lf 990888686051360804) (lf 17248936173) (lf 17248936173))) (node (node (lf 5838725143) (lf 3309953) (lf 5838725143) (lf 5838725143)) (node (lf 2023609) (lf 1135043458626453624) (lf 2023609) (lf 2023609)) (node (lf 14430150809) (lf 990895284127760444) (lf 14430150809) (lf 14430150809)) (node (lf 16443547861) (lf 990899681972944964) (lf 16443547861) (lf 16443547861))) (node (node (lf 120958896808084) (lf 837756401438113822) (lf 120958896808084) (lf 120958896808084)) (node (lf 95509714830349899516968988) (lf 8412580074508629049372) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9298167940976408625308) (lf 130853696028782) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 139104664527037) (lf 1153042464845594716) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6641602578041397330052) (lf 878307492130979886) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 565315) (lf 9371783753541599313964) (lf 565315) (lf 565315)) (node (lf 9003074083391570215076) (lf 8117414150532183326740) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3326221))) (node (node (node (lf 900812294652477572) (lf 3539287) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 8781505959783715618958) (lf 1144024269602144328) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448463) (lf 15570722958) (lf 14027448463) (lf 14027448463)) (node (lf 17248886961) (lf 127557308809252) (lf 17248886961) (lf 17248886961))) (node (node (lf 1253527) (lf 963877532842246168) (lf 1253527) (lf 1253527)) (node (lf 4362543145) (lf 8264852999531353325596) (lf 4362543145) (lf 4362543145)) (node (lf 16711753881) (lf 15570960563) (lf 16711753881) (lf 16711753881)) (node (lf 1693423836756623416) (lf 1153042462698111068) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 999903581552459918) (lf 1134993976845107230) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 139100905971885) (lf 9150593952646429409308) (lf 139100905971885) (lf 139100905971885)) (node (lf 9371954918370892693662) (lf 990900779202871366) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304358756543)) (node (node (lf 15503581351) (lf 900818890849321012) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 9150539918246993887276) (lf 1630279) (lf 1630279)) (node (lf 15638257833) (lf 8191345242015231868948) (lf 15638257833) (lf 15638257833)) (lf 3309861)))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 1335429) (lf 1335429)) (node (lf 12416589993) (lf 954865384912748602) (lf 12416589993) (lf 12416589993)) (node (lf 1646789) (lf 7084387492795500675124) (lf 1646789) (lf 1646789)) (node (lf 68726792478765) (lf 1153018271965904922) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14161240211) (lf 3309933) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286613) (lf 1117010368419266646) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832804051) (lf 1112518861339328548) (lf 14832804051) (lf 14832804051)) (node (lf 2056439) (lf 114361826246698) (lf 2056439) (lf 2056439))) (node (node (lf 8043618172539944263818) (lf 878300893853155356) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 138001394393243) (lf 7084324429206577840156) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967070931) (lf 84671925141530) (lf 14967070931) (lf 14967070931)) (node (lf 16846250171) (lf 1062977068025610300) (lf 16846250171) (lf 16846250171))) (node (node (lf 794649) (lf 1035920282600914984) (lf 794649) (lf 794649)) (node (lf 12953575611) (lf 6862963506918730334248) (lf 12953575611) (lf 12953575611)) (node (lf 15504023779) (lf 6051225691885624573972) (lf 15504023779) (lf 15504023779)) (lf 141304359002361))) (node (node (node (lf 565253) (lf 3408193) (lf 565253) (lf 565253)) (node (lf 4094009381) (lf 954870336271843392) (lf 4094009381) (lf 4094009381)) (node (lf 1794255) (lf 9371900862525073948744) (lf 1794255) (lf 1794255)) (node (lf 1957999) (lf 1153049058291482650) (lf 1957999) (lf 1957999))) (node (node (lf 99516339658901) (lf 3219847) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 1035953271707844708) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641372183) (lf 135804451422300) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566549) (lf 1062970465587003434) (lf 8389566549) (lf 8389566549))) (node (node (lf 761885) (lf 1035935127148740636) (lf 761885) (lf 761885)) (node (lf 68723570860061) (lf 9371729701549977747484) (lf 68723570860061) (lf 68723570860061)) (node (lf 105181121531399715324264476) (lf 15570419754) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 141304224768221) (lf 1062977068562481220) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 55528894341157) (lf 1008900883859898412) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197744829) (lf 9371729710346070769708) (lf 141300197744829) (lf 141300197744829)) (node (lf 134706081112293) (lf 114359141744660) (lf 134706081112293) (lf 134706081112293)) (lf 3318163))) (node (node (node (lf 10134610055) (lf 3342667) (lf 10134610055) (lf 10134610055)) (node (lf 1360121175480811558) (lf 963880284506996808) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 14832771277) (lf 9372081019704308629600) (lf 14832771277) (lf 14832771277)) (node (lf 16040927441) (lf 7231970443788607258660) (lf 16040927441) (lf 16040927441))) (node (node (lf 10268893319) (lf 878288798956634136) (lf 10268893319) (lf 10268893319)) (node (lf 1564839) (lf 1144052856904466556) (lf 1564839) (lf 1564839)) (node (lf 16711868617) (lf 135803646279748) (lf 16711868617) (lf 16711868617)) (node (lf 991351) (lf 1071964475265761348) (lf 991351) (lf 991351))) (node (node (lf 6375596059) (lf 900806796221415454) (lf 6375596059) (lf 6375596059)) (node (lf 139101174472891) (lf 9298059818845317169180) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825498701855) (lf 990895281644732476) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445872513900345131196) (lf 1153043564357222494) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8412526040113556504708) (lf 1008913530592428078) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 8412580083304722071596) (lf 1728707) (lf 1728707)) (node (lf 13208400242012121219110) (lf 8117450179329202356244) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3227927))) (node (node (node (lf 1269899) (lf 3293533) (lf 1269899) (lf 1269899)) (node (lf 11879702701) (lf 1008922877850550356) (lf 11879702701) (lf 11879702701)) (node (lf 16040714383) (lf 882803943187972116) (lf 16040714383) (lf 16040714383)) (node (lf 1153052362330144944) (lf 1044956070835617828) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1269787) (lf 1026927927625547800) (lf 1269787) (lf 1269787)) (node (lf 8120639513) (lf 9371657643955939688476) (lf 8120639513) (lf 8120639513)) (node (lf 1117010369560772760) (lf 135805525426284) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 17249018089) (lf 130857454403694) (lf 17249018089) (lf 17249018089))) (node (node (lf 253981) (lf 878296496611885096) (lf 253981) (lf 253981)) (node (lf 9298023808194401697964) (lf 9298185919634883772444) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6510338141) (lf 15570960526) (lf 6510338141) (lf 6510338141)) (lf 9445881521099733975230)) (node (node (lf 1333096278779019300) (lf 963869285632622644) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 98531217821735768226848834) (lf 9150548925446248644652) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136904835899561) (lf 1071984264596013076) (lf 136904835899561) (lf 136904835899561)) (lf 3457321)))) (node (node (node (node (lf 1335431) (lf 3473719) (lf 1335431) (lf 1335431)) (node (lf 8560118009301034123428) (lf 1008913531397734458) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638077641) (lf 9298167918430513791028) (lf 15638077641) (lf 15638077641)) (node (lf 13429788191944845590572) (lf 8191201130125690634266) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 46731190542357) (lf 3359091) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025198314593337364) (lf 1144031966183538774) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330785941) (lf 16577593386) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056419) (lf 990899676335603754) (lf 2056419) (lf 2056419))) (node (node (lf 1946378261) (lf 878307490923020316) (lf 1946378261) (lf 1946378261)) (node (lf 1126003273486450842) (lf 8412490002516081475612) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16846119067) (lf 1153006176532693018) (lf 16846119067) (lf 16846119067)) (node (lf 70926889607277) (lf 8707755023276515573828) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1335331) (lf 1134999474403246120) (lf 1335331) (lf 1335331)) (node (lf 12819325103) (lf 7895981175048344272936) (lf 12819325103) (lf 12819325103)) (node (lf 59930162520133) (lf 936833394820726804) (lf 59930162520133) (lf 59930162520133)) (lf 17249067233))) (node (node (node (lf 1220741) (lf 3178821) (lf 1220741) (lf 1220741)) (node (lf 130304007577765) (lf 1008913531800387648) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925315) (lf 9371981927318366765128) (lf 1925315) (lf 1925315)) (node (lf 13503584176538449985582) (lf 114360215486500) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 117110136348821) (lf 3441021) (lf 117110136348821) (lf 117110136348821)) (node (lf 417831) (lf 1135032463510175844) (lf 417831) (lf 417831)) (node (lf 12618104422856248573974) (lf 16577790128) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7852433461) (lf 882808892869345340) (lf 7852433461) (lf 7852433461))) (node (node (lf 6241624093) (lf 1135014318951071772) (lf 6241624093) (lf 6241624093)) (node (lf 35738221912093) (lf 8264979100320919928860) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103322218653) (lf 103365905334332) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067049149) (lf 999913479773864006) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 95119098552483) (lf 1035935128222482476) (lf 95119098552483) (lf 95119098552483)) (node (lf 141300197695665) (lf 8264952087519248678956) (lf 141300197695665) (lf 141300197695665)) (node (lf 134706081079493) (lf 882802293920530452) (lf 134706081079493) (lf 134706081079493)) (lf 3482023))) (node (node (node (lf 11342651527) (lf 3473749) (lf 11342651527) (lf 11342651527)) (node (lf 105015240155279) (lf 1026930679290298440) (lf 105015240155279) (lf 105015240155279)) (node (lf 15906611405) (lf 135800693047332) (lf 15906611405) (lf 15906611405)) (node (lf 16040730801) (lf 8707709969688055742500) (lf 16040730801) (lf 16040730801))) (node (node (lf 14429708439) (lf 810731505138958360) (lf 14429708439) (lf 14429708439)) (node (lf 2023591) (lf 8265006119719660945432) (lf 2023591) (lf 2023591)) (node (lf 16711950549) (lf 1071964475467087940) (lf 16711950549) (lf 16711950549)) (node (lf 2040055) (lf 120960239140956) (lf 2040055) (lf 2040055))) (node (node (lf 105014032031887) (lf 963857191004717086) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021021) (lf 9150539909450900865052) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202833862871) (lf 1153024868230365244) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445872510601273245884) (lf 1153051260938616940) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6912548903) (lf 1116999921649516590) (lf 6912548903) (lf 6912548903)) (node (lf 97926090784102505085681668) (lf 7822320301741961707564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394278) (lf 1044943975133790228) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162395))) (node (node (node (lf 783713206178758790) (lf 3318163) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106114751766697) (lf 1035944475614822484) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839167571) (lf 135805256499220) (lf 5839167571) (lf 5839167571)) (node (lf 1153051262549885104) (lf 1062977066414997540) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 50031738740763) (lf 1134990678310223896) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622837) (lf 7379454319987958022172) (lf 16711622837) (lf 16711622837)) (node (lf 6376104027) (lf 129757942800492) (lf 6376104027) (lf 6376104027)) (node (lf 8523849851) (lf 936856487249608764) (lf 8523849851) (lf 8523849851))) (node (node (lf 4362330137) (lf 837761898996252712) (lf 4362330137) (lf 4362330137)) (node (lf 9298023808193998979228) (lf 9372080982320913285148) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123710025212113) (lf 999920073085534300) (lf 123710025212113) (lf 123710025212113)) (lf 70927023841401)) (node (node (lf 162731479343142) (lf 1026919680415924276) (lf 162731479343142) (lf 162731479343142)) (node (lf 8486466157489704943750) (lf 9150593961442522431532) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150634525732254580904) (lf 936838892781600794) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3244331))))) (node (node (node (node (node (lf 155655) (lf 3440943) (lf 155655) (lf 155655)) (node (lf 128104984289447) (lf 1135006071473012788) (lf 128104984289447) (lf 128104984289447)) (node (lf 14027399367) (lf 9298276000423524368428) (lf 14027399367) (lf 14027399367)) (node (lf 16040960235) (lf 1071941381091835930) (lf 16040960235) (lf 16040960235))) (node (node (lf 1204243) (lf 3359079) (lf 1204243) (lf 1204243)) (node (lf 434227) (lf 1144030862913814612) (lf 434227) (lf 434227)) (node (lf 46734814781461) (lf 882803944261713956) (lf 46734814781461) (lf 46734814781461)) (node (lf 811091) (lf 107763951239210) (lf 811091) (lf 811091))) (node (node (lf 87421711769747) (lf 878288799225069596) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622825) (lf 8486258964412544385052) (lf 16711622825) (lf 16711622825)) (node (lf 6376087579) (lf 114359142563860) (lf 6376087579) (lf 6376087579)) (node (lf 17114833147) (lf 990906279848017980) (lf 17114833147) (lf 17114833147))) (node (node (lf 237593) (lf 954870334661230632) (lf 237593) (lf 237593)) (node (lf 8523358271) (lf 8264916051025648255006) (lf 8523358271) (lf 8523358271)) (node (lf 15101305041) (lf 1071978766635221086) (lf 15101305041) (lf 15101305041)) (lf 70927023611969))) (node (node (node (lf 1335443) (lf 3440955) (lf 1335443) (lf 1335443)) (node (lf 10994736881380184383522) (lf 1135009370007896122) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 12175328519692063703106) (lf 9371846814931498893376) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 15906726117) (lf 1044942876024799258) (lf 15906726117) (lf 15906726117))) (node (node (lf 83418980840616371656237074) (lf 3408249) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 103915996881045) (lf 1117015862219309152) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295802005) (lf 103366106939452) (lf 14295802005) (lf 14295802005)) (node (lf 9224480056518695862450) (lf 120960238452778) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51129237069845) (lf 963856091493089308) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738222026781) (lf 7822203199355556839452) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718556749) (lf 990882087505199140) (lf 68725718556749) (lf 68725718556749)) (node (lf 70926889361469) (lf 1071971073677705284) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 15235063971) (lf 810742500255236140) (lf 15235063971) (lf 15235063971)) (node (lf 17114325151) (lf 9371846801737359360040) (lf 17114325151) (lf 17114325151)) (node (lf 13134604257418382426148) (lf 6936714443421567451156) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 17249050849))) (node (node (node (lf 13221798021) (lf 3162439) (lf 13221798021) (lf 13221798021)) (node (lf 129754184655012) (lf 1116998270033264704) (lf 129754184655012) (lf 129754184655012)) (node (lf 6241755205) (lf 9372062998708729348180) (lf 6241755205) (lf 6241755205)) (node (lf 140203773452463) (lf 846773497975242788) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237015) (lf 3441023) (lf 1237015) (lf 1237015)) (node (lf 1564857) (lf 1135033563021803622) (lf 1564857) (lf 1564857)) (node (lf 15101255893) (lf 882808889044140092) (lf 15101255893) (lf 15101255893)) (node (lf 16980549861) (lf 1062952877964492860) (lf 16980549861) (lf 16980549861))) (node (node (lf 103364630364308) (lf 783713205909569566) (lf 103364630364308) (lf 103364630364308)) (node (lf 68723570810909) (lf 7379562406379015110684) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298167940976811344028) (lf 122057603006558) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224653501) (lf 127558114476124) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 125906229469349) (lf 1144008872681259052) (lf 125906229469349) (lf 125906229469349)) (node (lf 1153027620231119024) (lf 7822257251347178405932) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9003074085041039229092) (lf 1153018271563251732) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244301))) (node (node (node (lf 92369178378372) (lf 3424599) (lf 92369178378372) (lf 92369178378372)) (node (lf 1071961176731410598) (lf 1135017070347386952) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027448519) (lf 16577593486) (lf 14027448519) (lf 14027448519)) (node (lf 17248919729) (lf 8781532974780047196196) (lf 17248919729) (lf 17248919729))) (node (node (lf 1261038683667218452) (lf 900827138058944536) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 3825639465) (lf 7379409283991684235292) (lf 3825639465) (lf 3825639465)) (node (lf 16711950537) (lf 122059750793310) (lf 16711950537) (lf 16711950537)) (node (lf 1693423836756623476) (lf 140751448440960) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 855771350710796430) (lf 1035914785042776094) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139101174472877) (lf 9371909845535072895004) (lf 139101174472877) (lf 139101174472877)) (node (lf 8265145767599913156766) (lf 1062957273729302596) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 115457138711704186634747966) (lf 1062977070307311710) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15503532199) (lf 878304193998700596) (lf 15503532199) (lf 15503532199)) (node (lf 8412634141899923931268) (lf 9371846803936382615596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608659625) (lf 1062963871201722388) (lf 128108608659625) (lf 128108608659625)) (lf 3326235)))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 1106053) (lf 1106053)) (node (lf 128104984289445) (lf 864793392365174842) (lf 128104984289445) (lf 128104984289445)) (node (lf 14027399365) (lf 9371846805035894243374) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 990888685380272154) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 3178861) (lf 10403094675) (lf 10403094675)) (node (lf 1466531) (lf 1026938372113596502) (lf 1466531) (lf 1466531)) (node (lf 12544308438262509879316) (lf 127555362652196) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007267) (lf 15570698282) (lf 2007267) (lf 2007267))) (node (node (lf 120407194820755) (lf 783712106397941788) (lf 120407194820755) (lf 120407194820755)) (node (lf 94905178124558541550665770) (lf 6420241642551826022428) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832853203) (lf 1062930885450235924) (lf 14832853203) (lf 14832853203)) (node (lf 17114816747) (lf 1071971073140834364) (lf 17114816747) (lf 17114816747))) (node (node (lf 794653) (lf 1008913530189774888) (lf 794653) (lf 794653)) (node (lf 4228243487) (lf 9371720695450234617886) (lf 4228243487) (lf 4228243487)) (node (lf 1859683) (lf 140753058775168) (lf 1859683) (lf 1859683)) (lf 70926620958785))) (node (node (node (lf 1089541) (lf 3309885) (lf 1089541) (lf 1089541)) (node (lf 4094009387) (lf 900825487919087680) (lf 4094009387) (lf 4094009387)) (node (lf 1925325) (lf 9298276011418640646208) (lf 1925325) (lf 1925325)) (node (lf 15906676909) (lf 1071971070859132954) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516071190675) (lf 3506553) (lf 99516071190675) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 1144037459983581280) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 13960110256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121131093) (lf 130855843250218) (lf 8121131093) (lf 8121131093))) (node (node (lf 237589) (lf 1026906486276390940) (lf 237589) (lf 237589)) (node (lf 68723570860085) (lf 8486285986010308657180) (lf 68723570860085) (lf 68723570860085)) (node (lf 105181121531399715726983196) (lf 13959807018) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 114852675792889672658419772) (lf 8781641078763290329156) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 29140078370853) (lf 878307491996762156) (lf 29140078370853) (lf 29140078370853)) (node (lf 8657575993) (lf 9372062974519473537064) (lf 8657575993) (lf 8657575993)) (node (lf 130307497681093) (lf 1044925283435839508) (lf 130307497681093) (lf 130307497681093)) (lf 17249018049))) (node (node (node (lf 1237127) (lf 3195211) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 1144019867797536832) (lf 1433647) (lf 1433647)) (node (lf 761933) (lf 9371972933313251541088) (lf 761933) (lf 761933)) (node (lf 16040960209) (lf 127555161325604) (lf 16040960209) (lf 16040960209))) (node (node (lf 84023517438318590189256710) (lf 702645114081869848) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564851) (lf 1144050654123114616) (lf 1564851) (lf 1564851)) (node (lf 15101255881) (lf 1112510066856788028) (lf 15101255881) (lf 15101255881)) (node (lf 16443547829) (lf 999906881227702340) (lf 16443547829) (lf 16443547829))) (node (node (lf 1302559) (lf 878304192522305566) (lf 1302559) (lf 1302559)) (node (lf 106115557187765) (lf 9298023790048298139676) (lf 106115557187765) (lf 106115557187765)) (node (lf 1826911) (lf 140749300678784) (lf 1826911) (lf 1826911)) (node (lf 139104664395965) (lf 127558248693854) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8412526040113757855906) (lf 900827139535339566) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 581699) (lf 7379562415175108132908) (lf 581699) (lf 581699)) (node (lf 9003074085041038983332) (lf 1044938477575569428) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3227925))) (node (node (node (lf 109962438312070) (lf 3178845) (lf 109962438312070) (lf 109962438312070)) (node (lf 1071961176664227982) (lf 963886877818667092) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14966972615) (lf 16577790094) (lf 14966972615) (lf 14966972615)) (node (lf 15638077617) (lf 1062963872275464228) (lf 15638077617) (lf 15638077617))) (node (node (lf 12416393365) (lf 1008889888743620632) (lf 12416393365) (lf 12416393365)) (node (lf 4362543129) (lf 8412426952121298173980) (lf 4362543129) (lf 4362543129)) (node (lf 1117015867253227720) (lf 15570960503) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 17249018101) (lf 127558248431710) (lf 17249018101) (lf 17249018101))) (node (node (lf 999903581552427150) (lf 1135014319085289502) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139100905971869) (lf 9298167905236374257692) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371950412022486253726) (lf 127556637540422) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 140203773386943)) (node (node (lf 15503515783) (lf 900827139937992756) (lf 15503515783) (lf 15503515783)) (node (lf 56630151028807) (lf 9298113870836938735660) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712016101) (lf 1044956069761875988) (lf 16712016101) (lf 16712016101)) (lf 3375401)))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1597573) (lf 1597573)) (node (lf 128105521225897) (lf 954870335869190202) (lf 128105521225897) (lf 128105521225897)) (node (lf 15638012101) (lf 8264979113515059462196) (lf 15638012101) (lf 15638012101)) (node (lf 68726792429645) (lf 7231970438291049119770) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 1135024763170685014) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916741) (lf 16577331242) (lf 14295916741) (lf 14295916741)) (node (lf 2023651) (lf 127555965780010) (lf 2023651) (lf 2023651))) (node (node (lf 8043618171440365453450) (lf 837755301926486044) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 855787295844221082) (lf 7379472334386467536924) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16846151899) (lf 96767359172634) (lf 16846151899) (lf 16846151899)) (node (lf 16846119099) (lf 936857587298123844) (lf 16846119099) (lf 16846119099))) (node (node (lf 6510092313) (lf 1035935127954047016) (lf 6510092313) (lf 6510092313)) (node (lf 12953575599) (lf 7084324435803647606824) (lf 12953575599) (lf 12953575599)) (node (lf 15504007331) (lf 693635709294297108) (lf 15504007331) (lf 15504007331)) (lf 17249067261))) (node (node (node (lf 2483200005) (lf 3440961) (lf 2483200005) (lf 2483200005)) (node (lf 7315234853) (lf 963875882702389312) (lf 7315234853) (lf 7315234853)) (node (lf 1925327) (lf 9371909869724328706120) (lf 1925327) (lf 1925327)) (node (lf 69826438291503) (lf 96768029442084) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117108525703317) (lf 3375485) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857884217955877012) (lf 1117018061242564708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248672326) (lf 135804585640030) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389566517) (lf 1062971565098647594) (lf 8389566517) (lf 8389566517))) (node (node (lf 4093878293) (lf 1116978478823964700) (lf 4093878293) (lf 4093878293)) (node (lf 35738221977645) (lf 9150395794262824747036) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103053766813) (lf 129751902421034) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224768189) (lf 1071984267817238596) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 55528894275589) (lf 1008913530458210348) (lf 55528894275589) (lf 55528894275589)) (node (lf 141300197744817) (lf 6862999537914772619308) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307766132933) (lf 127553281277972) (lf 130307766132933) (lf 130307766132933)) (lf 3326211))) (node (node (node (lf 11208351879) (lf 3375445) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594852390) (lf 1008916277022687304) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15906513101) (lf 9372063007504822370404) (lf 15906513101) (lf 15906513101)) (node (lf 16040927409) (lf 936852087592419364) (lf 16040927409) (lf 16040927409))) (node (node (lf 14429659287) (lf 756688309610414104) (lf 14429659287) (lf 14429659287)) (node (lf 1564823) (lf 6641602569237720039448) (lf 1564823) (lf 1564823)) (node (lf 14430052505) (lf 990899682174271556) (lf 14430052505) (lf 14430052505)) (node (lf 1040503) (lf 1153029268558577732) (lf 1040503) (lf 1040503))) (node (node (lf 6375596055) (lf 900827138461597726) (lf 6375596055) (lf 6375596055)) (node (lf 139100906021045) (lf 9371846795140289593372) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364418591) (lf 999902480899489852) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872513900345000124) (lf 129757943038060) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8412526040113757855876) (lf 1026916381881040942) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1859779) (lf 9150449846254446313516) (lf 1859779) (lf 1859779)) (node (lf 13208400238163494748198) (lf 1044942875622146068) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375385))) (node (node (node (lf 368669) (lf 3342685) (lf 368669) (lf 368669)) (node (lf 106114751783081) (lf 1026937272601968724) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101206733) (lf 1112496870032703508) (lf 15101206733) (lf 15101206733)) (node (lf 1071986469257216176) (lf 8707854084876131860516) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 32437673631771) (lf 1035935126880305176) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526453) (lf 6346436651858344083484) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867253129368) (lf 135805659644014) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 17249018041) (lf 140753059053696) (lf 17249018041) (lf 17249018041))) (node (node (lf 4362330141) (lf 878297596123529256) (lf 4362330141) (lf 4362330141)) (node (lf 9298023808194401697948) (lf 9371972895929856196636) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8657838175) (lf 129756331884652) (lf 8657838175) (lf 8657838175)) (lf 9445881518900173848766)) (node (node (lf 1333096278779019300) (lf 963877534721294388) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 98531217785703672605851654) (lf 9298122878036193493036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016073) (lf 1153049057888829460) (lf 16712016073) (lf 16712016073)) (lf 3506473)))) (node (node (node (node (lf 1597575) (lf 3506487) (lf 1597575) (lf 1597575)) (node (lf 32438747504683) (lf 1026922978950807610) (lf 32438747504683) (lf 32438747504683)) (node (lf 1908937) (lf 8265006138411358617658) (lf 1908937) (lf 1908937)) (node (lf 13429720636300764741676) (lf 1044938477978222618) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 46732801155093) (lf 3391859) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568007182266614972436) (lf 1026943869671735392) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832804037) (lf 135804584968234) (lf 14832804037) (lf 14832804037)) (node (lf 2056403) (lf 127556502716458) (lf 2056403) (lf 2056403))) (node (node (lf 237595) (lf 900805696709787676) (lf 237595) (lf 237595)) (node (lf 1126004372998078618) (lf 9150359765465805717532) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810525) (lf 90169483280420) (lf 1810525) (lf 1810525)) (node (lf 70926889558125) (lf 990906280384888900) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 2885984291) (lf 1135014319756378152) (lf 2885984291) (lf 2885984291)) (node (lf 12819325087) (lf 9150359772062875484200) (lf 12819325087) (lf 12819325087)) (node (lf 59930162520101) (lf 8117261028144852451348) (lf 59930162520101) (lf 59930162520101)) (lf 17249067201))) (node (node (node (lf 1351813) (lf 3227973) (lf 1351813) (lf 1351813)) (node (lf 130304812916909) (lf 1026926277485690944) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925339) (lf 9372081006510169096264) (lf 1925339) (lf 1925339)) (node (lf 16040943791) (lf 990882084149346340) (lf 16040943791) (lf 16040943791))) (node (node (lf 6641530511650192507012) (lf 3539325) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516135) (lf 1144039659006836836) (lf 516135) (lf 516135)) (node (lf 14967038163) (lf 135805525164140) (lf 14967038163) (lf 14967038163)) (node (lf 16980582645) (lf 114361827196988) (lf 16980582645) (lf 16980582645))) (node (node (lf 103914386186389) (lf 1144000076588236828) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311917) (lf 8412553052910864777244) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103053717661) (lf 107763951845444) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719085) (lf 127557309087814) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 99517145063587) (lf 1116987274916986924) (lf 99517145063587) (lf 99517145063587)) (node (lf 869299194305118384) (lf 8412526040109193527340) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 134706081079461) (lf 114361021661204) (lf 134706081079461) (lf 134706081079461)) (lf 3514795))) (node (node (node (lf 13490135175) (lf 3490133) (lf 13490135175) (lf 13490135175)) (node (lf 131403519221903) (lf 1035937878545055816) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 12013928590) (lf 1695823) (lf 1695823)) (node (lf 17248919785) (lf 936856485638996004) (lf 17248919785) (lf 17248919785))) (node (node (lf 7895918115861830975622) (lf 878300893584719896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023575) (lf 8412580072309605793816) (lf 2023575) (lf 2023575)) (node (lf 15101239449) (lf 1112519962998456388) (lf 15101239449) (lf 15101239449)) (node (lf 2089207) (lf 122059750768734) (lf 2089207) (lf 2089207))) (node (node (lf 122606218076303) (lf 1008893187278503966) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557138605) (lf 9298113862040845713436) (lf 106115557138605) (lf 106115557138605)) (node (lf 123710025162911) (lf 891820487888912452) (lf 123710025162911) (lf 123710025162911)) (node (lf 2089087) (lf 1062977070173093980) (lf 2089087) (lf 2089087))) (node (node (lf 6912598055) (lf 1135002772938129454) (lf 6912598055) (lf 6912598055)) (node (lf 97926681079912863791333380) (lf 8265042159511796252716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076843046387410583718) (lf 8781541973183208931348) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195163))) (node (node (node (lf 927828394254614662) (lf 3514795) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11879686313) (lf 1117009265149542484) (lf 11879686313) (lf 11879686313)) (node (lf 14430150867) (lf 846775146571595802) (lf 14430150867) (lf 14430150867)) (node (lf 1007733) (lf 1071984265669754916) (lf 1007733) (lf 1007733))) (node (node (lf 10404224882845128286226) (lf 1135014318682636312) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12953526441) (lf 7822176177757792567324) (lf 12953526441) (lf 12953526441)) (node (lf 8255152219) (lf 738671712278970388) (lf 8255152219) (lf 8255152219)) (node (lf 8389615723) (lf 8117450201319434911804) (lf 8389615723) (lf 8389615723))) (node (node (lf 6509813785) (lf 864783496760524840) (lf 6509813785) (lf 6509813785)) (node (lf 1564735) (lf 6346436652957855711262) (lf 1564735) (lf 1564735)) (node (lf 141302345490653) (lf 127558113935452) (lf 141302345490653) (lf 141302345490653)) (lf 70927023841377)) (node (node (lf 162731479343140) (lf 1026927929504596020) (lf 162731479343140) (lf 162731479343140)) (node (lf 1646665) (lf 9298167914032467279916) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 1044925283838492698) (lf 7449976939) (lf 7449976939)) (lf 3260715))))) (node (node (node (node (node (lf 286739) (lf 3457327) (lf 286739) (lf 286739)) (node (lf 15637749927) (lf 1135014320561684532) (lf 15637749927) (lf 15637749927)) (node (lf 14027399367) (lf 9372062976718496792620) (lf 14027399367) (lf 14027399367)) (node (lf 15906726115) (lf 846773497304154138) (lf 15906726115) (lf 15906726115))) (node (node (lf 1543675923) (lf 3408231) (lf 1543675923) (lf 1543675923)) (node (lf 483379) (lf 1144030866671910996) (lf 483379) (lf 483379)) (node (lf 51132995510293) (lf 1112496871106445348) (lf 51132995510293) (lf 51132995510293)) (node (lf 111830139851395718072385586) (lf 13960085546) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102815008792731) (lf 878294296783290396) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622809) (lf 9150341751067296202780) (lf 16711622809) (lf 16711622809)) (node (lf 6107586587) (lf 990873291412176916) (lf 6107586587) (lf 6107586587)) (node (lf 16980599019) (lf 999913479102775356) (lf 16980599019) (lf 16980599019))) (node (node (lf 4362313753) (lf 963862688562855976) (lf 4362313753) (lf 4362313753)) (node (lf 4228341807) (lf 8412490003615593103390) (lf 4228341807) (lf 4228341807)) (node (lf 17248821469) (lf 1153043559928037470) (lf 17248821469) (lf 17248821469)) (lf 70926889590881))) (node (node (node (lf 1597587) (lf 3473723) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 1135014320964337722) (lf 1417261) (lf 1417261)) (node (lf 1695949) (lf 9150593972437638709312) (lf 1695949) (lf 1695949)) (node (lf 16980484331) (lf 990906277566316570) (lf 16980484331) (lf 16980484331))) (node (node (lf 83418980840616371454885892) (lf 3424633) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702859460773) (lf 1117015865977405536) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007206597) (lf 135802303938620) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007157) (lf 122059750096938) (lf 2007157) (lf 2007157))) (node (node (lf 4093878299) (lf 963877533110681628) (lf 4093878299) (lf 4093878299)) (node (lf 68723839311931) (lf 7895990175650529263644) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556701) (lf 127554355839012) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329366077) (lf 1153035866970521668) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1017911383462019235) (lf 878300894926897196) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9371810785588751483038) (lf 8265096200508301541416) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13134604253569890156580) (lf 7231862348601457147924) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 17249050817))) (node (node (node (lf 1105927) (lf 3457353) (lf 1105927) (lf 1105927)) (node (lf 129754989985965) (lf 1116999922857476160) (lf 129754989985965) (lf 129754989985965)) (node (lf 7315497029) (lf 9150621006130030886998) (lf 7315497029) (lf 7315497029)) (node (lf 9372022478413690945710) (lf 882802294994272292) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2080579607) (lf 3506559) (lf 2080579607) (lf 2080579607)) (node (lf 1515687) (lf 1144040762276560998) (lf 1515687) (lf 1515687)) (node (lf 14430150857) (lf 114361827221564) (lf 14430150857) (lf 14430150857)) (node (lf 16980549845) (lf 891820490170613828) (lf 16980549845) (lf 16980549845))) (node (node (lf 120956816408724) (lf 810734803673841694) (lf 120956816408724) (lf 120956816408724)) (node (lf 95507501207548606221221916) (lf 7822284264148849655836) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9298167940976811278492) (lf 15570698382) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224522429) (lf 1062970472298020956) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 125906229502117) (lf 1144021519279570988) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620096901296) (lf 9150422824656682041388) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 8707908163813707907236) (lf 7231970434992514236436) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3260685))) (node (node (node (lf 109961364422788) (lf 3473751) (lf 109961364422788) (lf 109961364422788)) (node (lf 1071953480082833550) (lf 1144024265844047944) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14966989007) (lf 135804451143772) (lf 14966989007) (lf 14966989007)) (node (lf 15906513073) (lf 990906278237405220) (lf 15906513073) (lf 15906513073))) (node (node (lf 10268893333) (lf 954870333587488792) (lf 10268893333) (lf 10268893333)) (node (lf 3825639449) (lf 7822131141761518780444) (lf 3825639449) (lf 3825639449)) (node (lf 15101141145) (lf 135804585902174) (lf 15101141145) (lf 15101141145)) (node (lf 13872528070710259515448) (lf 127558114213980) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 999886538786652302) (lf 1116979578335592478) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 139101174472861) (lf 8412724189696705167388) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918371161194654) (lf 1071964472984059972) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 115457138711704186634616894) (lf 1071986469256413292) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11745419427) (lf 864790093830291508) (lf 11745419427) (lf 11745419427)) (node (lf 8412670170696942895236) (lf 7896161321232462676012) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712016103) (lf 1071971070456479764) (lf 16712016103) (lf 16712016103)) (lf 3277089)))) (node (node (node (node (lf 1138821) (lf 3473717) (lf 1138821) (lf 1138821)) (node (lf 12416524453) (lf 878307492936286266) (lf 12416524453) (lf 12416524453)) (node (lf 14027399365) (lf 9298167915131978907694) (lf 14027399365) (lf 14027399365)) (node (lf 68726792478821) (lf 999895884635029530) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 14161191059) (lf 3244397) (lf 14161191059) (lf 14161191059)) (node (lf 1466515) (lf 1026938375871692886) (lf 1466515) (lf 1466515)) (node (lf 12544308434414017740820) (lf 135805256630308) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007251) (lf 129754184122410) (lf 2007251) (lf 2007251))) (node (node (lf 6862900449933387776138) (lf 878297595318222876) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 94905178124558541550665754) (lf 6641602571436743295004) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846135515) (lf 1071938084704993300) (lf 16846135515) (lf 16846135515)) (node (lf 17114816731) (lf 1044956072446230588) (lf 17114816731) (lf 17114816731))) (node (node (lf 6510092317) (lf 1026913083346157608) (lf 6510092317) (lf 6510092317)) (node (lf 8523341871) (lf 9371846796239801221150) (lf 8523341871) (lf 8523341871)) (node (lf 6913040483) (lf 1071986463216615532) (lf 6913040483) (lf 6913040483)) (lf 14167680482238421270592))) (node (node (node (lf 172037) (lf 3350935) (lf 172037) (lf 172037)) (node (lf 59927477723179) (lf 900827140743299136) (lf 59927477723179) (lf 59927477723179)) (node (lf 1679499) (lf 9372062987713613070400) (lf 1679499) (lf 1679499)) (node (lf 16980484269) (lf 1153035864151949338) (lf 16980484269) (lf 16980484269))) (node (node (lf 117108525670547) (lf 3539321) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424759972) (lf 1144037463741677664) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 13960085623) (lf 1761367) (lf 1761367)) (node (lf 8121131061) (lf 140751448047658) (lf 8121131061) (lf 8121131061))) (node (node (lf 6241361941) (lf 1026927927893983260) (lf 6241361941) (lf 6241361941)) (node (lf 33539064438813) (lf 9150368772665060474908) (lf 33539064438813) (lf 33539064438813)) (node (lf 105181121531399715726917660) (lf 120955809267754) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 114852675792889672658288700) (lf 1044957172494745668) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 55528357437477) (lf 900827139401121836) (lf 55528357437477) (lf 55528357437477)) (node (lf 11806492703664705601592) (lf 9150368781461153497132) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 130307497681061) (lf 8707601874500905631764) (lf 130307497681061) (lf 130307497681061)) (lf 17248821441))) (node (node (node (lf 1368199) (lf 3260747) (lf 1368199) (lf 1368199)) (node (lf 61026049810471) (lf 1144021520621748288) (lf 61026049810471) (lf 61026049810471)) (node (lf 893005) (lf 9298276029010826690656) (lf 893005) (lf 893005)) (node (lf 16040960177) (lf 1062946280089419812) (lf 16040960177) (lf 16040960177))) (node (node (lf 10268893331) (lf 878287699444989976) (lf 10268893331) (lf 10268893331)) (node (lf 1466535) (lf 1144050657881211000) (lf 1466535) (lf 1466535)) (node (lf 16711950551) (lf 1112511166368432188) (lf 16711950551) (lf 16711950551)) (node (lf 16443416757) (lf 127556503601220) (lf 16443416757) (lf 16443416757))) (node (node (lf 2080595991) (lf 864777999202385950) (lf 2080595991) (lf 2080595991)) (node (lf 106115557187757) (lf 7822320292945868685340) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825498701911) (lf 882808890587643964) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104127525053) (lf 1062971571809648734) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8412490009117514285188) (lf 954870335063883822) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1614019) (lf 7822284272944942678060) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 7305793440084505690132) (lf 1892455) (lf 1892455)) (lf 3277077))) (node (node (node (lf 109962438312068) (lf 3244381) (lf 109962438312068) (lf 109962438312068)) (node (lf 97318524526761) (lf 963886881576763476) (lf 97318524526761) (lf 97318524526761)) (node (lf 13893165199) (lf 1112473780288176148) (lf 13893165199) (lf 13893165199)) (node (lf 17248690353) (lf 1071971071530221604) (lf 17248690353) (lf 17248690353))) (node (node (lf 1253525) (lf 1008913529116033048) (lf 1253525) (lf 1253525)) (node (lf 8120705081) (lf 9150296715071022415900) (lf 8120705081) (lf 8120705081)) (node (lf 1008923978503880856) (lf 16577790160) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16712114409) (lf 1153043562209738846) (lf 16712114409) (lf 16712114409))) (node (node (lf 8191210140077751713934) (lf 1144001176099864606) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100905906333) (lf 9371954881531346681884) (lf 139100905906333) (lf 139100905906333)) (node (lf 1843297) (lf 120960238862428) (lf 1843297) (lf 1843297)) (lf 9445881521099734106334)) (node (node (lf 8486285992611741450374) (lf 954862086377865268) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687899719) (lf 9371900847131911159852) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638241481) (lf 1044957169273520148) (lf 15638241481) (lf 15638241481)) (lf 3408169)))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 1138823) (lf 1138823)) (node (lf 15637815465) (lf 963877535123947578) (lf 15637815465) (lf 15637815465)) (node (lf 15638077641) (lf 8265006135112823734324) (lf 15638077641) (lf 15638077641)) (node (lf 68726792429613) (lf 936852086921330714) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1220629) (lf 3309935) (lf 1220629) (lf 1220629)) (node (lf 33538661720085) (lf 1135024766928781398) (lf 33538661720085) (lf 33538661720085)) (node (lf 14295916693) (lf 107764152565802) (lf 14295916693) (lf 14295916693)) (node (lf 2023635) (lf 1062952873400696874) (lf 2023635) (lf 2023635))) (node (node (lf 8043618172539877081226) (lf 878304192388087836) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1126004373065261234) (lf 7822194192156302082076) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14967070875) (lf 114359545217050) (lf 14967070875) (lf 14967070875)) (node (lf 9372081034554964132026) (lf 8117459212916736180292) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 794689) (lf 1116985075893731368) (lf 794689) (lf 794689)) (node (lf 12953575583) (lf 7379472340983537303592) (lf 12953575583) (lf 12953575583)) (node (lf 8634112179769926238370) (lf 6936669407425293664276) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304359002337))) (node (node (node (lf 4630683653) (lf 3522881) (lf 4630683653) (lf 4630683653)) (node (lf 7315365933) (lf 963877535526600768) (lf 7315365933) (lf 7315365933)) (node (lf 1695883) (lf 9371954905720602493000) (lf 1695883) (lf 1695883)) (node (lf 13503584176538450182222) (lf 846766893926006820) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 99516071190661) (lf 3391869) (lf 99516071190661) (lf 99516071190661)) (node (lf 466983) (lf 1117018065000661092) (lf 466983) (lf 466983)) (node (lf 12618104422856248672278) (lf 15570698291) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852564565) (lf 129757942218794) (lf 7852564565) (lf 7852564565))) (node (node (lf 6241361941) (lf 1116999920441557020) (lf 6241361941) (lf 6241361941)) (node (lf 35738221977629) (lf 7379535384781250838556) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103322218709) (lf 130851414065194) (lf 139103322218709) (lf 139103322218709)) (node (lf 139105067180253) (lf 1153049061110054980) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88255274378863047984037892) (lf 1026915282369413164) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557171377) (lf 7084360466799689891884) (lf 106115557171377) (lf 106115557171377)) (node (lf 134705812644005) (lf 1062930883167993876) (lf 134705812644005) (lf 134705812644005)) (lf 3416479))) (node (node (node (lf 13355835527) (lf 3391829) (lf 13355835527) (lf 13355835527)) (node (lf 1360147564766552102) (lf 1008916280780783688) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 14832738501) (lf 9372063008604333998182) (lf 14832738501) (lf 14832738501)) (node (lf 17248936145) (lf 8117414159328276348964) (lf 17248936145) (lf 17248936145))) (node (node (lf 10671546515) (lf 878296495538143256) (lf 10671546515) (lf 10671546515)) (node (lf 2023615) (lf 8412490000317058220056) (lf 2023615) (lf 2023615)) (node (lf 16711868569) (lf 127556503625796) (lf 16711868569) (lf 16711868569)) (node (lf 974951) (lf 114362498285638) (lf 974951) (lf 974951))) (node (node (lf 87421577519247) (lf 954849991749959710) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399599773) (lf 8265096193911231774748) (lf 103916399599773) (lf 103916399599773)) (node (lf 105784551419033653416149022) (lf 127555966451772) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445872513899808129212) (lf 130857454665838) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1368103) (lf 1026927929101942830) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 9298023798844391161900) (lf 1613893) (lf 1613893)) (node (lf 13208400242012120989734) (lf 8707745989688981749780) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3408153))) (node (node (node (lf 1207006484530167812) (lf 3162463) (lf 1207006484530167812) (lf 1207006484530167812)) (node (lf 11879702697) (lf 1026937276360065108) (lf 11879702697) (lf 11879702697)) (node (lf 15101206729) (lf 135803645886484) (lf 15101206729) (lf 15101206729)) (node (lf 1153052362329948336) (lf 1044957170347261988) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 50031738724379) (lf 1116976279800709144) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416622761) (lf 6420223628153316507676) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867118911640) (lf 1062970470351863900) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 9445854497302812360888) (lf 1153051258791133292) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6509813789) (lf 810740301231980584) (lf 6509813789) (lf 6509813789)) (node (lf 9298023808194401632412) (lf 9298275991627431346204) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8657838173) (lf 130855843512430) (lf 8657838173) (lf 8657838173)) (lf 9408965512754617893054)) (node (node (lf 162730472685604) (lf 1008905281906409524) (lf 162730472685604) (lf 162730472685604)) (node (lf 7896134315035445444742) (lf 9371909854331165917228) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16712016041) (lf 8781713109969049321492) (lf 16712016041) (lf 16712016041)) (lf 3522857)))) (node (node (node (node (lf 1204363) (lf 3522871) (lf 1204363) (lf 1204363)) (node (lf 10994520702001000833058) (lf 1026927929907249210) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 745549) (lf 9371846811632964010042) (lf 745549) (lf 745549)) (node (lf 13429788191944845393964) (lf 8707709964190497603610) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 46732801187861) (lf 3539315) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447589) (lf 1026943873429831776) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443482325) (lf 16577789994) (lf 16443482325) (lf 16443482325)) (node (lf 2056371) (lf 1062957271447273514) (lf 2056371) (lf 2056371))) (node (node (lf 4093878299) (lf 900827138327379996) (lf 4093878299) (lf 4093878299)) (node (lf 1548349) (lf 9297933718055750565916) (lf 1548349) (lf 1548349)) (node (lf 68725987057749) (lf 96768030261284) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889558077) (lf 999913479639646276) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 2886000675) (lf 1144006673658003496) (lf 2886000675) (lf 2886000675)) (node (lf 17114325179) (lf 9297933724652820332584) (lf 17114325179) (lf 17114325179)) (node (lf 55531981545509) (lf 1044919785877618708) (lf 55531981545509) (lf 55531981545509)) (lf 141304358772929))) (node (node (node (lf 1613957) (lf 3260741) (lf 1613957) (lf 1613957)) (node (lf 130304812884133) (lf 1026927930309902400) (lf 130304812884133) (lf 130304812884133)) (node (lf 1794187) (lf 8412724220483030745172) (lf 1794187) (lf 1794187)) (node (lf 17114718439) (lf 127554355019812) (lf 17114718439) (lf 17114718439))) (node (node (lf 7822122132367603810436) (lf 3359103) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 516119) (lf 1144039662764933220) (lf 516119) (lf 516119)) (node (lf 14967038151) (lf 140749502283904) (lf 14967038151) (lf 14967038151)) (node (lf 16712114405) (lf 990895283926433852) (lf 16712114405) (lf 16712114405))) (node (node (lf 121506572230805) (lf 1144021518205829148) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311901) (lf 9150422815860589019164) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053652125) (lf 108863463473222) (lf 139103053652125) (lf 139103053652125)) (node (lf 141304224719069) (lf 1062963874557165638) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 125906229436579) (lf 1116999921515298860) (lf 125906229436579) (lf 125906229436579)) (node (lf 9445602264933595545776) (lf 9297969755648862617644) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130307497435301) (lf 990888684977618964) (lf 130307497435301) (lf 130307497435301)) (lf 3547567))) (node (node (node (lf 11342651525) (lf 3539285) (lf 11342651525) (lf 11342651525)) (node (lf 131403384938639) (lf 1117002668079775816) (lf 131403384938639) (lf 131403384938639)) (node (lf 6375989319) (lf 13959807027) (lf 6375989319) (lf 6375989319)) (node (lf 15906709713) (lf 8117450188125295378468) (lf 15906709713) (lf 15906709713))) (node (node (lf 1253401) (lf 878304192119652376) (lf 1253401) (lf 1253401)) (node (lf 9076653869361316282518) (lf 9371846792941266337816) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711852233) (lf 135803646296134) (lf 16711852233) (lf 16711852233)) (node (lf 2023655) (lf 15570960560) (lf 2023655) (lf 2023655))) (node (node (lf 122608365592731) (lf 1008913529518686238) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557138589) (lf 9371900838335818137628) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202833862815) (lf 114362363789380) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023824991) (lf 1071984269427851356) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 11342766243) (lf 1135014320159031342) (lf 11342766243) (lf 11342766243)) (node (lf 97926681115943859833552900) (lf 8412616112101741101100) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870068535266164902) (lf 990906277163663380) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244315))) (node (node (node (lf 927837190347636870) (lf 3391845) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12953460909) (lf 1117009268907638868) (lf 12953460909) (lf 12953460909)) (node (lf 14698586323) (lf 1112496870435356698) (lf 14698586323) (lf 14698586323)) (node (lf 958563) (lf 1153049058962571300) (lf 958563) (lf 958563))) (node (node (lf 10404368998033204142098) (lf 1143997877564981272) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953526425) (lf 7895963154052764991516) (lf 12953526425) (lf 12953526425)) (node (lf 6241869851) (lf 81373390258196) (lf 6241869851) (lf 6241869851)) (node (lf 8389615675) (lf 1044942878306500668) (lf 8389615675) (lf 8389615675))) (node (node (lf 532511) (lf 878307491728326696) (lf 532511) (lf 532511)) (node (lf 4362592315) (lf 6641602572536254922782) (lf 4362592315) (lf 4362592315)) (node (lf 15101321425) (lf 1071977667123593308) (lf 15101321425) (lf 15101321425)) (lf 70927023841345)) (node (node (lf 97318121824421) (lf 1035926879670681652) (lf 97318121824421) (lf 97318121824421)) (node (lf 22012305478) (lf 9371954890327439704108) (lf 22012305478) (lf 22012305478)) (node (lf 7315742763) (lf 8707601877799440515098) (lf 7315742763) (lf 7315742763)) (lf 3309867))))))
set_option maxRecDepth 524288 in
private def p30022 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e147ec8a0890cf261c4fb89ef095e008c00f843f09021b6c220802113f6265c27588db0192219c37b82c3058a0c044f389830f0a282438286a50ee218fc2cb48678db21b6c34586bd130628143be8a0907321dc43b986330c7e15344ff8f7503b6174c4338889913222224cbc98713f6008c217800f07d227dc4f786db087e13bc4f5830707b21bdc35e8a050a82147c79449878db61b0c17d86f691d3005c0078fef00420a4400782690db6265c37b86bf03a21b0435e86a70d221a2c06282e5050a235436c8073130e3e344748a8114ea1df40d88a8507320c743b88a130c6618fc1968a790532076c7fc881291d309a406288d50db6265c37b86a70d7e1af436080210522003c0e88f8d130e10bc21f854100460fa434582e5095e007c4748ab90efa2af41cc87731fea030447889f3134a298e13f83c491d310bc21f8541095e1b6c0d88e6111d213ac531877d14ce0e6480148e983620b94148801f001e03044f988e911f527ce14286d90192027414e8dab101215c43e089f29f1b10bc011800f07d20a4400f8a71153a06c47308a5509d60304476809d1b59261e011842f001e0fa417282851f1a261c5388a9d155206c419c829910161edc3eb8e6114aa13ac7eb80c9013a03924c3cf8d004610bc00783e90f16261c55c81b1032a3f5c2758a631cc30f647304fe391721f5a7c6c42f087e1504011800f07d20a4400f8a31147228f452481b10a3e397c1ec8a2d09d603047eb809d1b55226e3e0889b0d0d27ce4308f748fab3eec3ea499791aa12bc21f899709be1394183830105920b1406282e50db610dc03980711f1a27cc7eb88ed0f0a23fc7ecc7051fe21dca4f9c2c505ca27cc06482850db201cc23d86bb013a03943ea87d70f821edc430880b10ae3dd414d848d063e0c842b885cd14313e3636c8a311472238423d86bb013a032407287d50fae1f043db886110ae3dd42b8848c952b164c2ee45df8c7e177a544c8b9101529b6388877293e70b24162807300e205ec0b2895692ef1f0440a82c091ab1b6c1348017001e25dc37b83071fda09a436d89770dee0c1c18089f309a623524f9c2690db625dc37b8997860e3f8a3f8c8a90fe1264e4608884930f2a043c58a30930728143c589e692ef005c00786c312ee260c4f94977801e005c4bb898389a6135c035497b8042005c3b887730c8618fc2608fea92ef0084361800f0d7e074436086bd018a09a421f842f14da2a3454a81b120122a242a088e98a3e39ca46aca3511d2065454440c584d2265c36d9009131603144be8fd90d7a1bdc183819511a90316804898b0db601cc010801706021bdc34586910d4e1afc35e86c10d86263c4cd898312ee1df4142899f07321dcc3b8831d0a9a190c31f897b132607bc37f86d70b1e0b7c06284c1130e11ec7c68f74a01313a47e250078d7a1bda802c3990e0a400e7fa8772a003005c0078fff89ce01a27fec36702913fee34f82de9ff3174c3df888a9fef2a2455083ef14a93fd621f843700e601c40118021002e003c2b280cf02c93fce36682b29f8f005c0078fc69fe305942b24fef89d23fb6272806a9fd707bc16f4ddd87de37723ecc7bd0fb13fa62b0816e9fcf2a9421f8437148a3e943c586dd15921c143b78771074a15927f2c28b0dba1c443524fe3802e003c0354fdf80e2290451e8a351fbe28c27f0c2cd0d493f7e1f783d91ab926964d281af035a27ea4d2c9b7036226927eeca3d035e26aa7edc289055d0ace14482b29fb3266c4be878b13153f5e47688fb0f1623827eaced10e423b2a7e9c017001e3f46077806a9f973f2c747c229046a3a3a7e7c387043a3f3637f830d850e0c327e5ce4f046238d27e4c41d00d109a620e82689f8f10740354fc5802e003c0324fc3835e07d27e0c1fb110a23043f64fbf889e08c42ff861e9f7b13a40354fbb918221827dcc7050ee109a600b82689f6f005c1fe8269801e01a2133c26705a609a27dac1a303dd1f3e44a87ce9f671444088475b85160c5c34982de855b0a2415647578eb61a2c3ab4fb185161c2c18d4ba385de0ba45d145cd85160c522e3c6c70eb1165636f81e90b2a176a1e3c5c70d1a17321e1c3c7058a0f0a7c1c42500ee3e0c4254faf8d96170a7d6cbd10f062ffa7d5c79f07321dca1ddc3bb076a0b7a7d4c4bf07ed3e9e447883d914220f225dc6d90975201612b82c1100a22a440c43f987a20fe27d2cacd154a1e1452248079132201a7d1c1e50bbd033e06880cf0aca10fc0154fa180e201fa7cfc07100fa01fc034806701b60e841818f729f3b22c43fc4f9b8f8e3e6644a88709f2f0f2c2d083dc8fff0f2c22385a100720f723d9c7b30ffd181630284429f2b00e41e583dd03723e4e42087eb90f61faa7c8c01b00263e3e10b80689f1b1a1c4318f8b91722272422c8b110893e261608809118220527c3c20b00d13e163fc8f8391621f0a7c0c21100d102c61d2870501613dfe45887da9efb224c43d87c88fd322843f44f7b88d601fa7bcc51f0d661cba7bbc37f050e0874191830c9eeb11ec25b40b18dba157c3cb8772815702ac058802a9ee71b7c0f282de9ee30e7c38883188c8b1b743228f6f83d617827b6c1e50bb50856171828503660cd414c4205842a081416f4c478dae1b646234c0b86fe0e046054f6b85c60c841d745d38b1e174a372c6d30dc9) (q (ReplayFast.packedGroup 6 0x3924e2c9eb13893ff629d8ffca04f0a241b082f50d920ac27fec0731ff94096039801f001e02fc060836d02912a0603981470f0623fc0c3893c93df27bc5408910a04718ac3ab502185aa1c1436e8437002e1db431f858b08ee19341fc87510d1e1b1c26184f2902b0b043748815203f2304451501d8c7e0e8c1364fe785e21b4c7f3501b91321fca80cc07104e63faa80bc3c5058e098a540c09b1501405603980710abe059a809c07320230a2c388831c83e7202c3db87ef03e5403e13f82470042003c13f862d03a20902556cad1155a3fb41b2900d8c5e1d5a526ca4d0f1a2ab2805c835114f22a44534335866a27aa7eec0c504d2089c039878d12fa3f744f389eb063e0ca47d88a0c9fbb0bc438286dd0da610fc21b82890d921d44306862b1fba28f435586e9114a1edc43f85a50b1a163c3528a410c7e1dc43b79009874a12f42b24ad195a22ab43bd8aa895a31e1c3c08ad09b5724a43c0893c9b2736ac0948d929bf3089c0398021001e24f4568832f0eae18ac0e78abd035e395c0948df8a00b1e0413f89c4a0070084007878d04aa26ac36486c50e9207441244ac986ce0dbc5644ff982fa253a7fac7d911590ad614482b49fe30ca44f54fed8f021e0c51c4feb8c86099a4d2c073051626927f4c7050ea536960398da5024637e27f3c1fb0dd23f663f9889911553f5e14482f50561095612a87810f1a29344d587050c5e1d4a7c6c62b0ea539de1a08329122932761b0836b159326ac3c689b2940b0c7c21f842f0a8e09a41b1816b13360d7c502499b93161e1c4cd4a0593d627ce4fb8787140927ae17886d3050a1abc0d688e98dd20a64433ca89114909a612a8aa90f1228e212ac7870f1a29220b5c9b30f0e2702062c0730042003c13480c510ce23a4500828505ca095428e816b13e6327455289eb094214f424e814515920c7c35a878b148a0d8c1a889bd039628840d686ff053220343dc88bb0e62183430b83c7156927ae55288f7087e10bc039801f001e03042a0814506ce27aa64ec8f700e601c42bc816702f2259a4f9c16b00e627cc12a8f8d10ce23a45008ac9018a09a421f842f0042003c64e89bd039606b47e98aa50a821df43c584cb159a29141cc8ff50aea39da7e9c5851cd532760b5835706c6219c7c68ac904aa23a40628269085e008c0078a4506e61e2c552858509ba139c53e8a5f07c6327431683c7047219ea7c6c86704aa05ac03980710a762a947c68367148a3e940c189671f6f03441d281649f1b01cc0b589f381de05120c4c01f001e1284061416b90ce24d412a807300e205ac4f98aa5031205dc0c788f712ce29140688ea3872e05924f9c017001e27ca0b5c935087e10bc03980710a8615e40b3817312cd059e0b382d502d50956433807304aa367e0a38935158304b4540425584aa3f4a4ecc6dd2009095604b8255018a219c4748a0105ca0a14039801f001e138426388f7017a2a440a480c9063e27641b38ac90d6a0a6c3ebc7d71015276627088f709b227ac5524255818a219c4748d9f14020b9453e86bb1f6e025c1428073003e003c0618149063e0a6c40487c110063a8c5648367148a0dbc4de835b14420dfc06084d509ce3f9c3198fa51f1a2b040ed864313b2087412a4fb780e6051c49a809f150304cc5404f8d80e6007c00780c10186139c26a814906ce3f9c31f8fa49d47280453e86bb050a01cc00f800f1d46051c0a4809701820c7c27384d505362a9454888110a3e11ec3de885d09193a8e53e8a01003e003c49a80c3013e149c5404d9f84d2219c4748a7d14023f4c0398147126a027c08e8d9e9cc31b1431585c31b2f1a6c3a84c9d940200840078ab503a206c47304997874a265a509cd970252372a474c86700e6327449a8ea3028e3a8c4338c9d126a3edc52f88e900e60514509836d06be139c2bc8ac9148a23dc3bf8acd1f1a05ec4b34f8d80e601c41d2816a8faf1edc3eb80e49d47219c64e893501663f1241bc7bf106d3276474801f001e046464e8ccf81de02fa64ec11910ce3edc52f88e914fa10fc2178c9d0a86152427388f7013604740398187026229141b08d96950301cc5404c9d90ce3edc52f88e914fa04cc039818d154a139c47b809b150304746ce4a7987fa01a2509c43f085e01cc0a3814506da15024ffc5850a8123a600b800f11d227ce26e84d900d526961c9831491d3219c55288e91522132c47b89a513d7065452249a590ce23a454884cb11ee2a944c18ac90efa2b341cc899702fa259a4cbc07300e2036c7f4498385ea1b3c1448021001e265a474c867154a0a2421f843700e612bc47482d70d261b7418e8563159a3e94510877d0a9e2b2464e8c8306c20c2c66748e990ce2a94367828904d2008400788e905ea260c566877d1592265e1b082af056212843ab862b0c5e073a4c1cfc507320bd425786cf051210dc0118017017213847fa82b114be0fdc3ba835d069a18fc32189bd14422b044ec821d07de3a8a474c4af154a1b3c14484370046005c5228fa51fce1e2c31f864315922b041fd89d911d2260c47b80b909c20ac452f836b06aa0fbc4de8a21043a3a8a4c1c195154923a655282f911b7065447b4867802e003c43384df11ab138c035486784d2261c47488d5095e1b6c062843f086e01cc038900913ee219c35f86f7058a0b2418089e71306) (ReplayFast.packedGroup 6 0x82c15949c5818a03544ec849702d60084007821b083219ec3a7862b03a60db41528ac111b724a43c68918892f0314405807300e22a9424b8189148a27144b383a502ca034446d49d98c5e09f420c867a938b03144058aa5092e060c52248f789261a92409c6c50c561d4224bc0c5101605ac17e828106ce24d455283c5072e05dc4b340d5818a202c0b5801f001e17e424b86890d221b1c3a686c909ee13b406a881306ce030c47b8ac113d523de1818399040e0b7a409c0c50bf2202c24b86c709ee1b240b5874d00e6204c4cf425584aa23a636982e911d1125e0118441004203142f885eb0b2e202c24b82cb05fa0bdc0c489c511ed125e062880b092e0b5c36e818913a30a041e24497818a202c0b589d113b206241b389eb06ce0a0421785f1001e008c2fc83e5002e10dc2f583f9088200842cb880b087e007c1e282cd05aa0e5c2b489e113062b0424b80c2930710fc217898293d736ac49a49e18d4a130c39d84f509da03bc25649d993a2008c2208021018a17c42f5859711ee19544e28399078923de382877111ee3f824e2c0c50e0a008c22080210be217ac2cb85f9101605ac32a86490ea2271429e84931fca0dc41088244938b10fc2178021001e150c1b789c503a627647e589aa93b31e347e589bc93a3008c2208021018a17c42f58597101605ac21f842f05120d841b681890e0a1a9447b86490ea2260e249854291ef1c1421f8437206240243b842698746190c0f0826c82d703140b58269055f17dc4c34269818a05ac14482f70d920abc0e082b100e63ec403882690e0a19fc4c18755094213c44cb89b304163fac47b49b3944228343c68a1891ef26cc4e888f712ce05ec52249d18f1a06044a749b3947226cc4e88323043a3a0a0b5c0c502d6202e36d83050d7a202a4e2c00f0042074c011842f07d201c44fb8a9d136629c452a83d9036634824c5c6c51f1905ae062816b04d219fc4c5899f887e10bc00f800f0a86030c560892912321e3449a498b80e6007c0078145126303bc060467f85fa0e6414083be84d303142d58189940a3e920b5c07302d614f40a4416b8d8e01cc7d880c50042003c0b5867f0e0a1d543a98189126228845008935065618ac3178ab504d226f2498c6dd126119fe062867f1f4a25f636d8931860a202a33fc0c505fa19fc36d880b8bee1bda33fc2fd087e10dc0398aa51442280449a8acd06560a041df839712ce15a42a980f51c3505ae36380c502d616ae14083c282d728143828755031205ac12ac9f70f1a279a0b5ca050e0a1d4c0398fb10042003c12a8a19125228e4190862b0c5e074c54e816b136509560398fb10042003c3c682551232089c73b862b147a09a60e9816b83663692062c073018a1b4c7e2893102d609a43c6867f140a25f438282f10b563ec4506898313ce1abc37488a50f6e202c4cf891913160cac36389eb04a9267e357878d00e63ec4506828712fa0bc40a28149012e400c0d6829c931728c44f3843f085e007c00789190a86030c1958521013e372a4c1c43f085e0a2436482f905621d5405987bb8172150a2d5c16b018a24c433f8a050e0a1b74134878d12fa3f1421f8437085e008c0108017001e1eec4f382890d920be41b68c9d06d624647ee85430926128426584e10d4a0acc51a83f7145a073c2d5859314820fbc0968dda8f770c7c50286af13d626ac80c9029139119fe06282690f0205ac38c89311f8a10fc21780730f76267c33f902713060d840598fb10786150c5148df9200919fe3c0899f0cfe282418f8365138925ee36986ad1eea1ba43f9d01f10c11eee17f83990f760d9c1e047bb85fe10fc21786dd13b20e6438284cb132e1dc41e2897b0a86193c3a8467f80e63ec43c08021001e0bfc1e183c107320e544cf8a09145240144f0900f065206b410e81cb1c6d09a60b58931018a19fc3f98931018a3f140b5898b0cfe1eec17f843f085e008400782890d92409c4c1836101660f0c157854304d2221681181ce8fe7262c4fb87f3134a403c50c8ff113651fce18f836513d626ca3ddc2ff07320f0418f836506c226cc4f589f68cff0314498898b05e205ac7e286d3140a28e436e8705149a19fc37488ab0f761fcc0fa888513ee0cd40d889b3153a18bc362875306de062c4944885835210fc21782890d920be455682af016602e464e8543035e1d443158a9c8cff0bc4369867f0d4e1aac35686af153a29c44fb862b0996138414482f901722ab43a881a9092607d435287ed0b261f045508ff7110a1752556c6c90565293603881d703b60764550901d13a128167f68a4c93e7135423c4269844e4014556416b9f8a2814062893102d609a40778ac0933710bc011800f099613541f1426992521e1c49c416b940a03144988269133601cc0a4831f06be0d8c4f989eb02d525ee36e843f086e1a2c348877312f61592502c0c5126209a456883991f8a0bfc50283c0a0270e7c8095035850a01cc40588570536123418f851d0291204e07781468f7f1efc4095033850a0a6a818c6dd0e0a1dba817ca850f0628c2816c8b91149400645c8856926340047e244b588f61b4c25a83ef12621b7c815890301963dd42a68555127a1c1431f876ea05701cc038816701a2157c0b2893d072e1e0c48c44b580e601c425c84b5019615340b38902a05307647f34ff59fea))) (q (q (ReplayFast.packedGroup 6 0x6440cb88ec91f705fc0cb895c91a305fc0c888d090c303bc033480d91522032410c09d20651ef646088208f6f060c46841e59552065447d40d583ca26ac06a80c50f7a16142bf847710c228b47fe82810f6e2472430c07300e2059c0bf89528f7b07944d580c51016035443089190f7a2444273817f14592466039807102ce162c29d88fe922301cc2bc87bd204a05340a388fe90c3110421f84371ffa0bf414083c510c20e641cb858b0f6e15b4266891c8f7b15e4039891109ce40940a387bc922328b452f89530f0602c453347bd8af240943de8ac11232240c0588a8083cb03540628441086e01cc03881e50b0a15e429d816710c223fe4a3891902fe240a430c2fd05020f141e18399072a1d3c33d86770bd6191a14dc27d048907964d5800f085e008c1fe83e3018a202c06a84b503ca29f455a83d910c2291414d818b12690a6e53e86b700e605240a3831f06da409450084d1050a0a6a466c1291b3121864058ffd050224d43dbc01f001e0f0c56083610185079606289ab001e10bc01183fd07c612d406a801f03ca0bcc17782e90f6e3ff414083c306c2030c56089108f6f003c217802307fa0f8c21b8071002e238451884d107ee28d451e83d90f6e17ac52083ef1ab91ede0388d62896b17c473041e593560354062801f001e079426884b50f6e3ff417e8281017e409c03883c507862b044f7839507260d94490809d121a2454484821d19fd1ede06a81e509a21b844d580c5101601cc8128ac1028e24643db8a808f8317ac4cd44b581aa079426886e11356031440584b511c21e0c47f87b78e0a156c3b99021206112d600f800f1ffa02fc56088cc83cb0ff44d580c51016035421f8437003e003c27983030f6e079425a856d12ae0a041e283c3072a0e4c1b0836501862b04492893d1206243448a89090aaa087474544b587fa10dc00b802307ee007c21f8481001e1b743ae87051366271445189970f82030c4308ac1124212d449249978882008c01082890d9228a43a84957928e24643c1893c928f05cc0c5894e8f7301cc1aa8fb083cb031406a89ab10160ff42798437002e008c1fb800f085e0f8c220807300e2007c05880d102ce0594815857f072e2b0481780c303161b240f289971fbd1ede06280d51356202c1fe84f300e601c47fe8149028e0c7c1b6836f06b6025c07487b7128e02c40b2902f06fa0e8435687b9153211ec4ab47b98f06267c4f38a0d139240cc381821d101a0c343dc882492af1ab40398147012e05241b689c5137a28223dbc95702fe032c0398147012e05241b686d31462279c356847b206a1edc43188a51eea15544e2495782fe28d24a3c95b00e6051c04b814906da253c4ab89470f061ab423d89c5137b40b481a41e580e61b7c2f581e5152a26f451e49c58da6271438286e90d4e1aac35687510c5629d24e2c6d3150a1ab437449bd87b23ca40948e2493671b742f5863f1f4526ae06a84d909ba005c0078066933f26ac3c189bc933707942ee49978c5617c43a8867b0ce21a4c3828277132e191a25fc395097d265e0f28a94930704746cc45a98b521a9246dc0cb08f612e2402c86720651db636d876c8f7b01cc2bc90251b3d1db618290068bbf1b742ad877305aa130a14dca7d00e62a4423d829b10221ef442e8489091e04bc04b814712690a6e1718073042a0a6c4de809f126a0dbc0a444bf83c209d413141898db617cc37b416b8db6401a06ac16b03120d841b280c505020bf406a8021001e12fc31581d30b2f086c16983c4897f0624062828101aa19ec24bc437085e095620c84788313125c06a80c5101605ac2208437085e008c0108017001e062436e87052026265c16682d305aa0e9446d84bf0bbe1db412a8371133e18bc13e824513b21b1c3a881c307f20f944c1859713c109562ef8633018a05ac24b80d51016062480989b3132e0b4c1d288db097e0b141438705063e0dbc56482550d8a18ac3a8853d100a28844e284ec900b0c7c4058189202626cc1438ac904aa1b14382862b0ea214f40388269085e008c007880500c6082c1f183c68bbf03140b5849701aa202c0c490131366265c1d288db050e0c7c21f8437085e40c42b285df06e22b2412a862b0ce227cc4fb88e11ff228e22efc62f04fa19ca25fc6dd087e10dc31f85df206212fc2b248db86da236c4cd8a3902ee253a4cdc78d02ea25724cbc0c51016062436e87050ee61dc421f8437132e159425e8a0504fa266a502c021004610bc21f8441018a05ac06a880b03121c1436e87710c7e1dcc21b89970aca12f45028a210c5e0dbc33d899f098e11e2502c7050dba0a243648a0514531a9431585969443031440581890c7e18cc80989b3050e01c4134849701aa05ac18f8437085e0dc456482550c5619ec4f988049337031440581890c7e18cc80989b3050e01c4134849701aa05ac18f8441087e10bc01180210c9e28141b888051592266c12a820b078d281638286dd05121b241b686a50ea2165c2a1849d038a0f1a402c9f7148227240ee880493ef1e344f5c8ed02f62572402c2870da6279c4e488e1129e0ba41c380c7100909564f5878d147a09544f349eb93ee2a7412ac6af036609524cbc0c51016062438286dd0ee2404c06a816b00e601c44cb816505920b6406884f509e21b1c4ec89c50c9e1d44250853d06e2) (ReplayFast.packedGroup 6 0x1f4a417c8a910b1002e417800a900320bc40047e5905e1f923e8c82f0fa12076459881c90d321f4434485d90fa2172424c87d109121ee44c8880908f2264423487791722272428c8b9116d213e45c887e904722e441148039182200a426c87b119520b643d882c819b2284066481991622062425c8b110ed1a1e44f8686884b213c212481d909a109240dc85108492066425842485832074160481790360b023e9c81905811ed640b82c0819b1f4c066400b8f6a002a54cc07300e2059a54ac03f07c922fe1e788be93371b7c4cd47c18dbe1f02548c6dd1f71062618281888cff1e7433f4a858dba3eaa540c0731f6529f61788ba2822701cc089410f80e6043a08ac0730229045e039811687f70f441fd407b80e201ea041c07101051dbe36e876e863b0a2c18e431b85160c6a3bbc6dd0eed1dc636e8770822301cc088448187a6120237bc6db0ded0f8e1e783e28eeb1b743ba4095851e0252158c2890561177636f85dc94e31b7c7b745e18dbe17822ecc6df0bb1085635c821494db1b7c7b645db8dbe176a1fbc3d107ed0fa61e783e887cf0f3c1f343e5879e0f920d3c28d034d01f6038807c921b01c47bd44c38dc2130a03fc47300fd1a6634c890c925311ac494480b8f42202a06ac77901a903163bc80c494cf1b4c6234925824602244928076945b143c5164a5f884e10cc2a14a5584b23ed2526c25905bd225e43d8896933f00fc22b83cf093a267a524c5ff1d25291602081ce9483013402782de94731074784406f9f4e1872036c06d001a01ba0eac2c10d0e3e2c40b41cd83aa004c0e6407f80e2015412f807e946b0bd417f80bc9463055c16f4a2d8a1a1a924aec95d08be11847a84a29883a019a512c21905bd28863d987e2903f0b0441c881e8fbb22cc3ee4a0d879e11441f1496f80e2145c0ae896e941304740998e18940b332c66682de94030f4c22149f79dfa1c8478049f385163dc244aca3b149e1e04523487190e2225441f496f92de04424f3c70f0ee52786394861e92d737c42438f328ff325ac3fc49dd809600ec03249c58aee14ba18cc28b063127062bb8c28936712842a0431785160c5a44ec89d0d0d267e20983e29263120c49849978036073a4b7c01900f91f3645087cc8fb71f6c4b5c8b110752196454886492cf012c7d0408180e202024aecf4108c63cea42bcfe310ad256e013844292af1c2c18b49538886253e1ea86a492971064034494585fe0ef24a0c5710a5d20ae44a882a8f9720bc3e547e7912a1f9a49cc6c70ea524d6039808d1f6524a6038804b00f924662158427122b1b8436e8562921b0b3c35185da8fc322543f04909807e01aa481c56b10e523fe147828d005523ee7be861e912721ec449861e8ba7076c2e948ed889e00bc03b8f7d0c3915ae43d88928acf15ac219856691c31b741cf8a6c8ee71b743b948bf807e104c1f34853851202cc17c82b0862b01cc145831485430a8407680bc8b07214c2124315873a0c5224bc071097d07962748066819f125c06788bf0b0623840f2896b1392267c4d548e191c2033c1b388ed078523862c188bf019e2384476893512ba063448148ed8f4e033a470c583092e10fc21789971271160e45f80cf092e23840f2896b12b6160c49a48e1917e033c3d489350786279c1b28353128a27844a0821d129522fe4708173117d23864ab80cf092e23b447089b313cd23b64e488ed06ce1e641e148ed83022aa2470c0cf092e3ff44ee895b13c2160c1e1836306a2270410e8a24917f033c24b89390302278449487a90786279c1b28353121a242410e891483cb125c039807102ce07923cdd01f117d033e476843f00e601c43cd8167019e10dc47d8563085e28e44ad819308f2135447048ed80e601c43cd8167087e033c21b88fb0ac610bc4ad89f311d923ee4ad896f0f37125c3cd891d12a6247424b817f01aa25aa3cdc0cf087e10dc4b3856912ae23ec4a741e592ae25aa067c49700e601c406787950f362924554818303ca3edc4b540cf923a246480980cf202a27dc1d588ff092e05fc4f0896b128a252c10e853b12820dbc4e249f7923a125c4a940cf923a125c067895381aa292224bc95b12a6125a4f5c1ad1c6927660398071072e036c0b247b78f6e27ac51c47b793b21edc47049d9832a3fe24e4c43f00e610dc03885690ac6130475149ab87321e741e249978a8e27224a9c9531356255a4a9c99713b2254c4a789e7128a0f0c4ad89e113ee0f141c9894b043a25041b189030b0a27224fbc00f002e0bfc4f7c2fd00c9279e0388395202d27860388d2a93b3265c4a9895b0b06255c3d7894e939301cc08e81331c19271603981491c0e0474481430f850e03d418749bd850e0c3a4d9c58312b526ae2bf895a933f01cc03882c9058a059249ac07300e224d24a9c953132f256c4b7c07300e215fc0b3495392ce05fc38c895292cf16244ad4965918222fa4adc0711a81255e0388d4500e601c40a98d1492a724743bf88d112dd251e36d83050ded24f616a83c4926b0e5c1e282c902c9249607f8f7f0f8524863e5882f1085234646880c5123b01c46a6491980e23faa488c6d70ba523460118017086e033c80a88d109ce134427483f7136605fc4b5895b12a625944b383ef0f123b62067c073004600840078017086e01c447d81670ac20e940b280cf11db)) (q (ReplayFast.packedGroup 6 0x250627d89408fdf208c3f747438b0e1d0a783d01b101d16b62d688b89e0b0e7442c4529884a3e642944efb846a3a5a253d027039912663048607094e126435247438e8615020dbc19d036d1fe601c87f91df53c0e28b816c9df7111c7cb4ebd89f20452749cfb3088533263668cc89cef09341114e55849a3eaa70dc0ef14510c6638583189c2f03bc4ee4dc99f2606da6a8ca4d02c3058403e4ccf807216841ef4cc9838e3f6a663c4151ced2a062228a8107b5227e2378051113d327602883d1081211b2552c445090e13f4540c8711995200639085770a651dde17486e68e6f02247cf45bb8e220e7c3b845ad873a045227ec0370eed09863e885828147331c6648d51014611bc27e8261023204740998e171e0a0234540815702b6079c75e44fd9b9204b4130cd51014611bc13087371df509866a880a308de012c663803f0806227a0f3c04b149a22c413040a3814604b46e4803b023a385c04681331e0a046466740a39caa06a46a8804b00e2331c66480a30076200427e844f089211347858efb1e0a0f3c25485bb0b5a28b470d8e35011e00ac0d381e71f4113f640084fc92af15e42a048018146109c4ab844910023bea4abcd5108e63c342388f0708ba3c0c1e68e55154a3c1427d8956954b028c01d8f03154a385c046813f199d2a966a884731e1a11c4783845d079a3954282895792ae3a4a524c7cb00ed255e01882290c063e0a4a9c9571995098607689dc814709840518737889213f675e8e5509fa067474944fd9caa00c46a8804b1f423a4c11480771f0a3df2051cefb007e09840518d51198e3324209847f1d79128e27e89bc892b00fc1e78459152a0f8c2d684a31f72125223fc04b00fa01a40ab815b116109866e48d5108e23c1c1308f05089a13ec2b9847f1df6121c29588750f96254c46d447f9aa211c47838f050ae613ec2268427007e2a9429588750f9611fa130cdc9133e3bec1308736944b081c5124a3981e203ac16f47379e123c2c3308ebc88ff39540188ff084c335442398f0d1caa168411a8f8c8147372472a80311c2e051404480a308fe3bec22487371e0a13fc243895300ee22743e287c70f9a3e641304953993a395239bc44912a63c1c6a88071198e332451c87371e15254e72a850502a63fda39bc50b08b615e42a18547093e124c39b8e3512a528e622480891caa00c42d0823500ee1f243e187c50ad63dfc41e8f9f07be3c1c241850b0af2151438c8a490c4111fe0518a39011235440388cc7199200fc4cf8f05089a3f1422c83e3154a3fe478384a308fd3fe627f8f9f0ae63dfc4b74fc5889a028c72a80311e1608d403b8fc50f85028e51c80891caa35442388f070a0a054c7cf87df0f9a028c77d84491fef327444e40a39aa2109c72a8031009600fc1f184830146037c0334ff1993a01da7f6c5051fc7118c40c489f87ee227c1fc4e559fc639527f5c25b00f5293603e8a4d1f413f8e75e8d5114723f427f0c025010a074414880a084c314ac0be80a284bf097c13082de9fbf03c41584fdd80962302526c3a114993f4601e804b1f0d3f167bf84ff1aa2012c568814d00f9332e2b98cca9f73146c2214fb5827e023408a4fb3822a1c4c18b4fab829a020a7d4c1bf00553e964de88290d0d3e8e16281689f3f054c28280fe9f1b04b42fe88ec9f17161c2a04f7d849a09747868e930443180c1104a3182b628c242dc87b10b512de23d84b7091a40044314f7b873e1c4418b4f7581da29027b8c01b03a13dbe4bb87ed03f53db601d8fd09ed700f40334f418112028a79dc08d0076333e2508cce9e0317f430e4efd810a045a751c1e104c939de22c85b515292e8e01e8ba2837b06f401548b788e622da730c92107b938d630486070d49207640e88789c370f3c22c84429c0f00940e74a45948a0ac2500c45b0b7a16bc70345198a321a923a4c7490e6e28b450086a49c0f28b42a385430e6e23da3bbc4450eed11fe1e783e507c6110c2d685bb08fe14543524df988de3e82550c14d1541376e20980668eef121c1ed45b3873e1c443bb45a98b6616a26d5c5930bb5369633085c89b3f1f8421244a38c12181c24ac49509461a92665c4fb0a55200601f84a5100132761148e928eab1b1c3aa4c4788b201142df841307c92b265648ad0974708440324ad18112049407f4acd811203fa309c7190c41184624380370896184c308853110e2232a564c7db11952b0600c8066955306741104aa58906200620983e28017002c2c140478b0620040058221008e2a86126807a92df21b4295495789060f8a492ca4100c923a60d1802a919320a446448db826e00bc03b45b18b62170435248cb890e0f7a004cf7f09fe03fc0048818918300f410580649173023408844a988ae010c25483e8916f09747d048b38a0a2272458c20304260b7a454c46f00ae01f2450c4571529227e0258f9e913b00bc49248998d5e23a2440c6d911b5174e36b85d288db11b47d445d58dae17522ebc6d70bad0f6e1e583da87bf0f2c1ef43dd87960f7225bc6d9096d21fe36c8f748dd71b4c37546e78da61b9a374c6d30dd112e636c84b88ecf1b543b347638daa1d8a3b4c6d50ed11d9636a876487e70f341f943f5879a0fd214cc28505310a76142829c90fb0dfc7b548598516255a41cc47112dd20a641c88288fef20e43fb47d39152) (ReplayFast.packedGroup 6 0x3c00b8437003e01c412b80c501aa2ae41348abd0efe1dec3be8a3d156a2a7425f82fd055e17dc27484e509b6133c4ea89fb0dee23c452c8a7501822a341fb868d013a1f0455886470c6a3772134c257018a09a417e8399078a095c062828104d3404c134825701aa2ae40628a3d0f122ad446882af04fa0dca134c25701aa2ae40628441085e01c418d8a1d0b562af433f8a3d0f122ad413488d1055e275413e86311c6d19fe2d58abd04ae19fc06245ab84ae035455c80c50efe16ac51e431b81aa2ae480989a5157a1dfc51e425784ae24720bac17512c1095e69489b700e2095c11c8d5b1a5226dc12b823900e63a0468d8a1d213e42242e6831b062a2ae451e82c50d16258419f82b1125a02cc0bd88f09a3734e418590aa84af34e469489b700e6095c18f8d1b147a42d44fd908d21162874193830b064a2ae44968f091f8e38ca845c0732115346e69489b704ae34e40398071217a28741858d1a84af34a44db825704fe28f285ec34f1349095e12b837f070a42f212bcd29136e01c412b89fb031624b41b48d5aa15701cc0388d1a84af01cc03882571a35364627180bc84af047469489b704fa0b8c1d78831100620d44068d29136e095c13989d484af263c0ec892d1a7234a44db80711ab6095c11e836f0c06364455c88ed21853a06010800f13f6074485a827b1479390e3de88089a5334a469cc0711a711dde35787769a53390c03882291a51390e1138441085e390c3188021001e074c0e787b9143a08744ea82771239390e11382291c8642ac48e4e439d0208c472150b5864242d2862c1d903e9430e35a9032a1830dbc29d90bf80e605244968325141142f650e9013157942ee3578298a1730bd485bc6c91fb542d619c8a1d213e2ae277dc021001e26dc0e98fca9c6f27ec010800f136e074c10e83291df638da859c0b3028942c60bf8960a15f13fc44e50ad846a08c471d50ab8042003c854c20b039d429e37f89bca14b0e8c3ba50a38efe428637d8766a0170dd41cd831c8eef402c3bb509f80e60d647d8509d82de258210fcf9d1efe088c10f8423000e040a84dc85111492766039807102ce10fc21b89d90f521e642b1426d85b209b284cc7030ecd425e17b86cd038a0aca84ac7030aa61d9a849c39707811ede54c87b6a1230bec158508f85f61b0c7ed482b90561f1a846c1c104fa0902845c5cd06360b143458fda9faf1b3c05d8fd6a1130d344d250878462419e2278076991b0e84646486180762182768d0671da1421618182dea1070d8c1e1474d8e9a1a92840c43b0c8d11b61e8846ca0ff0be4156507d8022045283dc05100d141e60758a4ca0ef05ec1a350758bde0f1a839c43b005541c61198076a0cf419c791506f81de01b2836c6c310a5265e0068996a0d71194203805107f141a62c985d89d3f08a474f50678cda3cca832c04b1219418e3d9822482570c2c0958102a0c30a940e5505f8402068c0e5505d8116039c060505b8b7a16bc3525059850e0e2440f45d58b1e17524adc0730a360c4c4ad5057839e07340d282a70d49219e2bf8866914313fc09080fe88231044450505588b610f43138548a02b11942c290148af715ec23c50538d1a12b23a1cf891f051a0621584788923116c3a1448b89221a042455051819621fa827c51f0d661242826c6fb0ec5412e45786e8a09315d47a7504783ea41167ec86e8a08711ec2465041873240fa5a5c58f03a92d1e02b846f07ed2d165a28b4707b22d2a81fc2ff0781256e4ad81149ee300347b8486788ce11e214ec867053940f622b83e8a077115c01f83e8a07311ac03e50378e9e1d342e150358d5a1b9a817c5370d8e1d42693c55f18270e943ba45b19a4e358c2d08d88868316c402283e886770cec1a0832f18252ed65da8f13161e0c845894f13976a0c941958bb69c8308dc7204bc197823adc11b8e94978308c41168f12976b2c445da8337178140b611a82311c6d2efe5df902d1c8308b41198e40a05b08dc5dfd02d17ae2efc1908bc8a05b40b45e0832d176d40b61938339176940962a884b68c4702e4812461b8c361084311502b8dc21b6c27850258d9e0aca811c0d7005540862a7887ea03f1abc3bb4fd38f7a22d2739c04101793936520806a9bfb0574494446d80ae11b22a5c4ff0a5d15162a2842b0a95036606c80d100cd097612e8e4c991b019c03481e1147109766938e6b0096243412e8e7d1c7e180c6468dad005e3f4c7398dfd0cce19bc73d8e7f0e4208c447d4fd39fa639ac2298d2708d6095280ec1151e0a044280cc46b08f1405e3b0855891f7113c47d807695a313fc5685015880e11e2807c7e510e9323e3e18076991b39ac6478c8d1a4e393401d804b08d624a47d083a10832400a804c41900d937f68048119191e323408e81331bfa349c7358e731c9a144445c846b02b6055c0f35009825a36b2803c5ff044940162c28478a007019c03480d111613ff602588b68faf1f5c14e4ff783b607e27f8c1cb039e17b44c34fc58d561b922edc64103d6176a384c51702251c1e383870908853ee61c787649f670f3c22b84428f2f1c143cb87509f571abc3744f9f8e0626f27cbc6b30a4e1cba7c9c35f078137e602b8df89f1b1bec3b24f838d660bb419c88209efb1e541d1864315213c3631f8774952b114454a4f0b86da214a784c6c910a5)))) (q (q (q (ReplayFast.packedGroup 6 0x3d5c71486031fd9405e70087351d4d4056735901384523aa27fccda9045236ca7f1c4fb0c063f8a14fc209053d3f5e7ee80f11aa311c40258d509f8f14140a981009f1f012c01d8f8e9f6f0a3c145811481af035c0688e729f5711c4415c15d00f90d1e03b882b068d3e7e00c807c99d3083c0324cb799d232ac32f8cb69f27023409e8041054a030a28cc51b0a313e1e2158f81887a18c27bcc0150052072a14fc29f03993d0604681169e27109c21a86309e171a2c34d85c89e131b8406d82de9df70dcc083837a9d030bd48494ce98cce19846744e37809601c44588061204538ce07389dc8b030a940e64039807216023ebc2e70fad2b2601b8ac884af1aec12b433b86763c4a70dc1211ff1184621186109bbb106c7c740218d620082095c4ff0255372635586e8854300ec1504d5b846e40b269cc2f51f25232e01b88ca91330a1444c4d29872e40fa68dc03b20b9333e17490ba957b00f482f4ab98716426255ac447199d2ac61748faa954b0e2c7cf48db889a236a037c44700de0f720b1c47102c60e8c0414a9d86be3f5a54cc3612171188e17c8622952b1b2478541898d7e0622546c6030449291652281cc94fb0144203892c94eb1f24301906294db04fc79d4a598e9e263a2abc4fb0aad28f62b89016943b1b342e14a09807a42a22f2c5930bca29b24fdc04120c127662438cce926b04fc49a49d5881e2a524e4c4530b0a40624dbc45b0e9e263c0b489578a16255a4c7c511028215224b0c12f1549253e2299014925b00f47c3491d8076012c70d48f187420992474c03d1f01234601f84151f1d232623283f6906b229c4124831886601f23dcc7e90ff51ede056802a8ecb13ec297473787a6253a39ac11b0e6d1bae08d8f408cff0f3427d845f103116ae2af87728b0337241ee449789f63f8a21bc04b12523234832438f87161c0c18688c90ec90cf6046810e80b30f4402c88e8865f172422c85c4862b1bfc39742b98d7240ca00bc6b1002d09b60988a0884cf15448284257813e1484821416f8d9e02e47ef40cf85e21b9a010c34303660a6200bc6170dfe0cc4396400f80e6005c3bc80cf1572003c18f8fb1143a00844db832306520cbc51e89fb125a1e8c0b78fd71e122ad44628a7511e2229c0c7c2f320690086007831f019e2ae400b8779004228f43d18ab502de23144538175131e423480f89fa82eb0bc4375416f80e6033c55c800f063e3ec415c8a1c804301cc0678ab9001e0c7c7d88a1d064a0c8449689fb1e1223c401081951539008603980cf1572003c18f8fb1143a0c94860892c801f033c55c80170ef2008451e8257001e2af48098793143a2ad40c782ef106a229c375400f802e033c55c82570e6a008451e8073001e28741ad831d125a0e740ba400f804228f41c2801704ae1de40398071031e1c0c41887bd12ca3e7c84c87650a9a18cc00789d502a625841d0826d02dd003e38180170ef2008451e838504ae063c41887bd061a20d4453800f019e2ae410e89b70f4209f41b58ab513f629f435786e6801f033c55c801704ae1d1c0108a3d0ef201c40078a1d06fe063c41887bd12ca0c5455e87031f3e0c343b2863304ce275410e89b71a860dbc094892c862b095c0108a3d001e28740c78835114e0cf212bc021147a095c18a433d819e2ae400b87790679095e4188965106a229c03980cf15723ec450e837f002e1de485f8587153a095c55e833d8f262ad417786ea863712841584257802e1de484c854d0aa62a644b04021819e2ae400b80710f521e6454e8abd004227644e489610aa63552010c017019e2ae41dc83650e8a0d8477d400f819e2ae400b80730042003c84f87b91f6226dc0e987451f95063e0678ab9002e1de443e825713f62a741b6818f12590c5603980cf15723ec450e80170ef20dfc1d782eb05de263c4058ab48573033c55c80170ef21ea43cc89d9153a2af44b0826987164252062c0c51175033e067801704d21e7451e426984ae2a74134819511e109a612b8a9d019e01cc03881831f6e258212bc315002d033e0678a3d002e095c15c8269062b160454c90b085730cf418a89b684d3005c06787190f622a7451e8abd0df61de413482b905da23c427184d714ea2a347bc90211f7622d218ac31f067242344fd4269802e033c38c87b1153a2af451e83850ef209a453a831b075e060c18a431b957a033c51e83850df6005c3bc88311066259442890a31ef2154c18ac31f064e258418a8a1c84d310fc21b84c909c609a212bc0cf087e10dc12b86a90d662ad453a84c909c6136c134c5630f6d095e4c7831b125a033c51e82eb04ae2ad455e83850e32005c3bc807300e209a418f83af10622594851854d0f56059c54e855312c10c6e0678a3d05d6095c55a8abd070a1bec00b8779067e0ebc41988510e5e148c3d58a9c84d310fc2178073029205142c389b284af2af40678a3d070a1c6400b877900e61b8c37387b1115e161c41b83af063e0cfc0a4892c819f095c06789d484af2af437d80170ef201cc0388497072a263c3d68279156a099c13186a905e218cc16c86e7114625943b287630722153484e40cf957a0e3c37d80170ef201cc03887af0f5a2a7455a86a9019e263c17886e7114625943b3854d0aa6153c4b08a8d072e036c0b740cf8502033a06ac8c5018b229c37240178882) (ReplayFast.packedGroup 6 0x385c13d8c2300c62b72037cce50c1a0f5c1e38ffd17be2b5c0318e1700dd111e01c912d224e0c7c224803312960f7442187cb00ee04b408e84470cda32266d481b71b6501be0378de6929719b42d084471296085c01c804b1ffa449c2248033079632246458da901d204b473380770f8a20f41ed8483083a01b403480f101d600445268d5108ba109c219908d028204541ac898e929716843368449224e00e448e821700963ff41e58c89191636a4074812d1cce10740368b1501e203ac0a08a4d1aa211748464447923a00e630691270072082c2238a49047211240198d7312960f7442187cb00ee04b4685494b807a16644cb894a949308e4224803307ae447c2c081191cc1111e8938449006633fc33684470b32292267fc0390472082c2c089fb0bde3e4267ec12d00ed111e01c8239041600f40e7841d1f2100e6893831f0072111c306844900660f5c2d883dd10861f2c03b812d023a33f40db8cfe9a2704f445c4447812e18341eb8039224e0c7c22480330b620f7442187cb00ee046408e813304ba06dc6898f3b1a5d06de1ee88410f661fac0db40398cda00e20dbc7f90bfe06740db84471f2a401c35a82e520661bfc1c38e43137900e68938449006644ac893831f089200cc04b8d231a5a16843fc85ff033a111c01c8f9503b21ad417290331e0e07ea524ca4907b944ae69187ff14933414421812d1491449e893912b1fa210641188ea92256449c896c41d1fa10a36144828d039544ae1188235215a19b471f5129883241ba893c231224219b46995125883224b2891c41910cd44861188d2c9e0b1124881836d0a850ede1db8282926b24d47da8f052129439e14490e6a23f0104152858113f600940d28faf0185432675685fd2191447611c89faa2370c2c803800701f90d2e39183ab06951ee62d0908b0f7206da647cfe30276323a88cc4191fa13ae673e908b1d7142fe39190bea22f076c823c2f1208d39fe2d08e7e9243112446d89211195437600d81d1132e08e486e90da892f118c24b51158e4242fa47dc98703a120fe2fe8d7911f634123e7c83f0f9e02a22b8c5cb0bf514a67cc8530892f1c842fe8449079615c427d84970a5222341ec8618a227037c0544bc18c1a2f0230cc5fd0c3144462d0825ca21f11dc338510d846a0972739c2a51ce5442e012801301854426144828b06e139ce73989faa20f17f447dc723026a23ea2c0c2390b0141ee68580e91af9102e205907a843f0c2c093821f191d23de24f88f6a20b04cc4e2c7211389440e01985410a8e120c08c8594a2031b5436b8636a1ff14440a08546a1fb00ec21b5095827e4252730c0770b32398287dc1231fda323a3b2c5730ec93c067708f01217708c47434f01a1f6012c224803321f239242d080770f9215ac3d990bb1e023b8a85dc47321763e8287dc119025a04740998dbd1c163cec76d50f9a1463b7a87bc0ef174543267538fed1c01022e04590c8a1eb04dc879c72111f543c602588e8a1df00cc2cc8de3025a3f82713c3d5034a00aa379ce2f02d2389c37983a50e8e1ec2672c5a11cd518066738ce51471140e3008503103143b62888116a1d71b142e5447d88fa130a874c0ef094213da873c2f505bd43960d285e0959313fc564505f80ae11bc1fc8df903d6417a871c04b00f5403e092900f15a1049627f8487024a14aa870c6e10dba159a86fc79915214376219842702de2a542a050db82de0ac43648544a1b3078410d50d7872a0efa86ac48714ed3e9e36d84f4888f111c1ee8fa70c41434e2fe84969ce7009473950d18bfa118440c50cf8f5e0f0a866c3990ee9432e25e86a4823f047c1858fc6a19302340b450c7a0b221aa860c7b3155142fe2fe861ea17b21dc44385d2a17709348458e868ff31fe4845509d81da427285cc36903a142d61cb836307790246048802aa1630a2414681d0a157139c2708540a153070417b83690559083e01d80e7011602fa066c2d302d1021e107820105bd0126043804901c212cc0664f6d883a3db2851c211007a3f2284fc0d105bd42761518e729a370a9468d508b8bfe08ac554406f8bfa01ba1cdc39b04c93e7e01e820f21150fee23783fa959b11c40ae8f9f022d046e08d8acca1333dec2b4508d9cde39a46fd908d1b5120ae238804b105525be33f84fb0ae604bc243896ea12b14442a4508d8bfa4222845c2a3039542262828d9f0e69418e41187b4999704bc2438ccaa0c314440894f418a2e3d0282fc8a911e237e27dac5111f694176038804b007a23fa82ac433084e152426c85469c5f3d4c6f487351c5d389e7a18e270e6a377a7d4c12d023a04cc6ce4f7383923ea2703c0111c0d3abe7538db312c23a9271dc22d046638ea71bc14b1e82052264cc449006604a444f8f9b00ed0586029816098fb399c4b08e6898e332241148c9894eb39c41148eae913f13fc094852e8677046419d8c71024631f23edc05514990fee36f86e100ae0fea34cc45b20aa18c22cac07712420f6a27ec4490066049c1858a7500ed0fde27e87db15a103a627e892111b5037604580e901b901866fc825b115211bc7fe804b042e084c2ca806107f20fdc34c80db1ee5165610982171bf2096c12c88a908de0f447fe804b00e223fc44f8f0907f61b7c2ca8e368443067411050358266332a816c595039e08247b950239d52)) (q (ReplayFast.packedGroup 6 0xd4c2a3884907fe1fa685688c087ff1124019807716422c6458f87c70efa3e641ff46f38b1613740a0898f06770d4c08a40f787fa01e40258fa108e210cc213845d00f6085c03680eb00d2004406f8f8f1fa23ff414182270cd60cec07b811906de0d5c1d681470a3a150424184e302d20e94019844900ee1f1441e87c31efe05341e586f30fd2412455a908c8fd300cc22480770f8e1f9c13781990f121dfc62843ad8066112408c80770f8e3e643f3814d063e03cc0a0815b0eea11241ff881b01be06641d687e90f121dfc62885ed09c631341ec8c408fd32eac6078c531842076455287ef03f503de113888d02d20e9407b87e91f521c6413740f78a8e1c6407b488d844e056c08a877506b243fc3f4c7e9109304b40998dde8fd3112401980770f8e3e641ff87e9103715dc2ba8f428fd32d245b6877f16dd0ffe7a98de919963d2a19dc227029a037c22480330ade162c69384e909ba134419d8119028201dc13787c30f8e3dfc3f38e2f03320eb43c4877f18922eb46088c4503b20f640fd8c550fea178c4248c5707de0ffa19dc2270a921c641ac811501ef09bc224803307960cec84685a10c362234447856b1f3a43243f4883d0bfe067455a881b044a06e407b809f1b350cee08e8e2a84df112401983cb00ee1f243e1856b1efe09bc7158de50e6a3d3a137cfbf219101e633083fd0096085c034801100da3e3c7e88ffd01e203ac5028b4504b2096c64f866b04f201e403e842708660cec08b814510b209bc49c48598d263fea19dc28b062e1a4c51c4079968a3ff41fe821700da096c7e88661049209e43358a051f1e03c415680eb009601a40088079177e216408c8bb50b9a0cec0b48d510a1624525dac04b0a22356a42ccc9f049201c442c815d0b9a05145da80a290b3327c1248015002205a42888859020e380c29f870708861d4c70fc68d0c15216642c80a2977f0ff47e8804b0af205a42888bbf0232356e08a8fb7062e1a4c5264bbf8a22327c12480a310b214ec0838bbe90b32c3c08a8b1310b20ce458f4b4587fa085c03686611fa2012c03d866b1a520924141426f81da09ba49cc433084e297c49c854684df00cc22480770f9215ac33583fd09ba152438c898b168a028c13783ab1eb509be13785a10c35281633083fd042e01b47c78fd1089200cc0258ffd140a3e8403d847101da19ac6948283044e01dc3e487c70ad63e646ad8de51e8e332c7a74d5b814609bc2d0861d0c3617f43948f48940b0ff47c7814b1fa2085c03680f1055a03ac330825904b60924502866b04f2387c64fcd5b193d387e3ab8b0f16262c7c19c80a29c072efc0514a05826204cc5024dff9c76028a56bcf671eca3d747f18eb682032b5c73d40fd81fa04040038423044936ce7a380e91bc936c66d780e91ce934be08e81311c3d0d261d5834899ff3c0c08a4ce586d20302651cdb701d23aca64fce411d2e08a472d48c19cda08a475542098416265c0e688c10522444a0ffc20903fe0b7a644c13102663c42611c0a3045a3aaa56ec22904663a52464cc2315ba199c6b9440780a2101c4644c2395ba00e46c44add8cc22b725dcca3900d92e5e5cb81b117712f7e21e8548978309345544add8cda00e46ba4ad784523ada550c11d1c61292665182291925277675982291ce920fe70182291bfd1ffe2e781ee8ff31d3c22d8630888f399c1148ea480df1d3c34c403993ba111c7fe883f00de11240198039026201dc3e487c50ad620f41ee87ff223239f485f866f1cfd00e64ee844720ca093403780391d2a1fe488c8e5893bb00cc224883f007201bc22389dd1492355c09880770f8a20f41ee8599041600f483d845308321614496806d08f203c486e4a49888e2774105912893bb20fc0378039089200cc6ab813100ee1f1441e911107b920fe03780391781111e0378039089200cc41f89dd00e23ff402580a3026201dc3e287cd107a0f746728ceb19de00f41058fd11fba3aa470b80df088e43bc7148e27081203c42ec8a55147228c47f549dd80de35ca4a5c03b00d23dd4036483f807208dc051406f8cda01bc8968655006600e414f80a3046e35dc335883e888f00cc22480770f863dfc3e487b3043e2a8488d429f842e06de20e906e80df00e4224803300de111c14f87ff0b42210c3e58077025a047409881b71b610a7e336803900de111c14f8ffd0066028c7378da9220e19ac7384447923a0a7e037829f0cda348a14fc039089200cc3ff88430f9601dc098866d014509be336866b1cde028c85f8e7081db04c4051406f9ab600e630684490066449c01c844700de3f441058a4901da0f7442187cb00ee04b420c8de281db183403782390072111c893820b149200f41468fdd1fa2166414f81cd0832012c6778de309c203ac2738a4d01d2109c2198f051e8901be2238039224e1124019806f20ca09344a583dd1082210c3d987cb00ee04b4076825d211636d2076d127129600cc2248039088e0f7442187cb00ee062c42087b300de419412d8259049a18341eb83c7009601c401d8ad704de09c471989dd147e03b447f82df04ba422c64f4ad7888e01bc893894b006611241ee88430f9601dc0c6860d07ae0f1c5ef847717f1252e223911080df00cc22491270072111c30683d7078e0c7c67283dd10861f2c03b812d023a06140c5806f1912) (ReplayFast.packedGroup 6 0xa563a7845b076d08ee70082291bf506e66ff80ed855a00f4105823b051a19840768cef1fad03b6156820b047600f414680131c2e3f7412d8259000a01e451c80f10d120a5407681b8852b112401982b1052a07321dbc98f09b212ca156c3f5002609347fe853f03ab09dc70b4105809611c403e81610cca3ff4038845b0a1603b42bc89b700ca131c00a8563088618243b840ed8e9e116c02580eb09c242ac4db88308027004c076810504161fa2082c0ed0026089c002807900723ff4141841d0ce20ee461140ed8026089c025807b029a3e842388435084e11740028079089200cc076820b00c6041471d80a30cca07542c58a75088e04cc2bb823d1502120c1db86310e32202c3b284f1055a21b21dbc59903120f74278883b055b12bc4258556847b3a9c1148e6881db004c113804b1f4211c4218807b1bf2001403c8ffd0506199433083971c2e04147ee803d20ba034417f903f09c203b44db8a5505be06e663b860112c2338a082c227086a11240198e3b1ff2028c30587f90e9e166482a83dd028220ec7bf80e1a02e08a46fd87351cd1004e0258fa1086201e401c844900660f2c03880131fba00f410580df01c2385c6f2812d00ee1f143e6883d07ba16647f0802b034633cc0dc40e18096004c7d0820b086a109c002807904760a0c70b80e1094e18c2076d0692059004e03c803901da085c7aa800501da085c03182030426012c7d0801308e201ec224803307963ff40828665050207542c586a300ee06340c5818515b507560a1874f20a9041622480330796028c09886f281db385c009c04b1f4211c403d8ffd0026084c10182170e99004e025807b029a3e84238845d1bf2001403c8ffd07e60fd40098de3076e0b8465b8449006603b403b87c90f861f1444b883d07ba0f6c75486b71eae121430191011eae11247548033079614d479e8f4d1cd6093c12880490a06167c0ea4013800a0fd403c804b1f420fcc21a842700f6004c1418665072e0f0418f80e10c621fe41b38aad02d6212457a8b0f16362c74080c1b11131038601984490b3218ac1ee88430f9601dc08c90551091004e00283f51ffa01e40258fa108e20fcc03d823d055a03b46f180e90e760b4c332862f0eea3d140258fa108ba37e4224803300ee1f1441e8ea907ba3d5c30187c9112e4404238807b1bc61cec16982d902d20f2c3e1881903ae0b3c16d83db090a120c35b8599196e10d421984272156440c82a806509ca1334082810700261b442408717020207bc35280e301c2173c2c686390c6e094438081d4876f08f41db457181a205a21fac41d00090fce01c841d1ea900161f980051fa2012c7fe88610ae10fce0258fa108e210d403d80051fa201e443083f307ea1ee411383d71c763fe4051860b0ff21d3c785909705020dcc77d839d06391ee60028ffd07ea080c109804b10c23e84238807b0e9b378c39dc44900660f2c09686f380ee1a8e3e18cef19d63d34518902287eb0fcc02588611f4211c4219842700f63f4403c806d00d2034400883f5044e0a0c33283971a5205a437984b31ff2182e63e82291d5d12ce3a790fe87eb012c43080051bc60fcc0258069002601b407880df10c201ec7d0847108ba37e40028fd100f23ff40968101996e00cc22480771eae3aa430187c3079633b47358cef19d63cf429a8f4d04a2093c81181010ffe28c21f9c00500f200e47aa43ad9b6e08a46d74005842e3f4403c803907ae001412c825b0cc201b41d68cf1147100163308004852b16641ee88430f9603b403b40059fa21fa403c80391f1e37941eb8fd1042e0eb403c803900963e84238845d00f637e403680eb01be3e447c7844900660f2c79f81b9000a39b20dcc04b1f4211c4678807b01e23ff45188f591d563d3c715860321f500160198449025a01dc3e2883d07ba1f343e1884505a607bc0b485cf07ea0014050829103622e5c57d8249028236ca080c44900660f2c03b87c30f8a211428188190f9a20f41f983f50a020f741ed84b3000a1adc2cf80a110ee0a543da407987fa01e4336906504b6096412686671fa2012c7fe89c910c20ff40198101037237c463d8c791b6a36b43dc8a3903e201b2080d10d020106e60968449006601dc3e487c50f6620f412e81b91d723d9a0dcc2211d62276475b407980f20ff47e8804b1ffa21840dc8571849a14fe01984490a6b378c7358f57202a3aa409680771f0a08820dcc0791bf233bc675804b1f4211c4219807b07fa21847e8844900660f2c7fe8de31cd63d5c79e8f4d025a06e405190151d5201dc301819d0f921f0c33f87b320463d14112815b02820c2483e9002837301e4096804b1f4211c47a683fd1fa239ac6778ceb00f611240198233052e01dc3e487c30f8a1fac7bf87cd0e6a38a40ad8157116201b406f80a901420f6400381b887ff3d546f18e6b1d5204b48438f85211509be39d874c81ef2c4c0cb8b1880f319841fe821700da03ac0788079009601a400a8f8f1fa20f5c7fe807101ee096412d8859075a28e4144828b0d221a8c305866b04e609e4884837302321c643a881410a7e14d4221847118e209ba1d6c6db0dbe1a2434a857081ef0ff410b806d01d601e4025806900223e3c7e88ffd1f4201ec213843308e203dc1d883b902d21bcc1ff8367020e1fa41d643ff87720ec43ba8115069e))) (q (q (ReplayFast.packedGroup 6 0x10e02186188fd735540028ec08fd300fc6ed47dd80222b0212cc721193104ee09d82588f7342e40e747658c860e8c3b8474d8d8a365c2e5473b8022006403447018b422482379c3a104d51a8e1d08f088d2b1dec3c08c2881c300cc07080768c7309dc86c4619881a12945064613888a332a305c4a10b0a144409f85428c0338dc384449989323eca24ac073092915ee233857a8b1b05742b44557889a227a29fc005119114d60639059209513f63d685ed0ded07ce0f98298898f1b5c2c790bc896708cc1148e8281a70344069807c895f3e841d0807c894f04cc0968dec890b1c0c1864091807a073c17b8087148202421fcc05708de0fe223fc0051e010ede03883b688bb08fc1b942d180be016c015428b859a0b44145828f021e3c0c7db44478a2e2b321dbc04b076d109635a8314825700cc224822d00ee13f43e180071efe04aa210c22d191d104622684491e390ffe2cc86130a810fd60208239041a0a941fa43fb886615221fac0c3004a27ea1f9c5051b3e3f1a1eec2f921b50f6e0ae808281c303843e243d78b7210421d6c45b09650d263a7895681d3054c39a850501d1080e184814d1df903fe391834881b3112c88a408b8e421862030c2f103e900d67f1886d0ec9001601a8fd1082600d47e880050096449420e8f20808f00bc67e4035806a011c7fe800519ba022c67a4047806a01840458c8b007e0f3c34a82db009601c4018804719ce11c47d5896700fa32040d38c9b049a053408e802b0452088404287fd0f661f843e480ff083e01da023c03507f601840458cdf008e113406c408b8096234401a86950d12275433385c4808f153423083cd00c200fc02583cf006a1a5416d82d700e2322c01881a7193600ac301819d045202141018c770116023402385051901080e1148031079a04b403b87c31fc603664cf8ce280c300d40028cd3006a00143368cd8806b00140258ffd00e2018401a83b719b500d6025803504260a540308ffd1cde01847fe82031bce012c7fe83ad083e10847a884711f56259c03e8e2d1d5a09340a6822901b10eb6096803100963ff47a884711f56259c03e8e2d1d5a09340a6822900ee22743e484232181080e0308ffd1bce00d40308ffd040611344cf8f4884073ff410182291d59080e7fe812d006200fc03b87c30f8e3dfc7cc87351c5a104c4cf847f1e92109c4a9403580c200147fe80351bb23ff4002803b02c23c9201acffd000a018473282031ffa001401a844d04763cb201ac12d1ffa00148328ea10452093401a80770f921ecc84586671e71080e7fe80051e4a0186030800500e2012c1db820300760eb466843b7879e00fc47f4203840600146684203800a31cc1018c84875b377466b4203800a419464b824d045208843d987c911b608ec66a406180c2012c10182958826218212cc03120e1080e03081d500c2001448e8f2082c3106421b40618406084c0308161000a199c7994203840605847354203840608a40b08ea884070584735825902c20a540b0804b075a3e842388f4d00f605346f1803f1166080c71443ad80623ff41268535052b11344cf8f4484b300140b08f2080c3096410990ad00c1084e01f840f086d01860b0806104b9080e0ad8413200501860b08259075a084c6a88061040617f4306804b1e7a378c7a68031089e0f3487d8e29146201ec1268294875b00fc025841300d10a5601883fe84b3001412c825b846a08c471c4259800a058412c821304063c84494814d146208ec14a4259800a0584790906504b2096c156c41917710a566ea8f291c4a113c85741e7934e06c44dc41618096234433681e70bfa00140b08217089e39746e8812d046a01dc3e487c30f663dfc14a843308de11c478a8f1f0cfe1cd478e8e21083a01a400882ad0146050408a83091d32067454642ad9cba08d4883866b1e4d0a56002896717823a62146c237046a394a0f3c04b11a2001433686611e450586018802f1b4d046e117911a820b11c40b040e98fba21e42ac40e1907a0f7a06cc11b14422aa203cc1231c310016002804b224a0ab4074800520ca096c2358079007203640b0810501c229240f3410580f200e414682ad1ffa0014832824d0cda03646fe829508d60584074825b089200cc03b87c90f6633ec08283b681b301e401c8005055a03a406c80e11492075620c90fc81b30014494906504b603a40458ffd00f200e433682ad00760a342358449006603640ab83ad03aa01da1dbcc9303cd0eb60258119191204cc1508cf719f2293206cc1690832036214ac13315410026230800881d30a341eb80050cda4194126807900721124019804b1ffa0ab48928295194603a46d882210ff620f41ed896b1eb90a56494814d075a27744b083f7107e37f414a42ad8cce001214ace7904523ad2146c005047710644e441d587962b5c3e140e99bee03a47b141b995ba38fc1168e588027284c093813b1b390016009800500f20fca082ceb704423d9a076c11d025a3682070cca104523242009c01304b60964076822701c23f7401e820b051a19846778a3881c3004c0ea80ed00f2012c0708ff9088e182c238807d029a05741fb823a81c306e40028409083a03b4009825b1ffa31c47fc829501c211c40b0850b0af2041448a88b081c311241e5895d047a03843f08ea91eae38a430185050849) (ReplayFast.packedGroup 6 0x2ba203cc26d085604a426a8aa1084e01644c787db10b22b6c540856500ba13ac214842f00f205bc524896714ea09fc14087b7035226dc1168d308f6f0be483f8fdb0f6e069e34681a695d31edc015803d20fd2b6e136805d084e09e47d0405d80ba04a210fc22d043d2b5e1cb8168936f26dc58e485985f202b442c4ac186622c6252fcb77163e2cc40d789a494431dec5b74907921e0764483426d81de09b24dbcaf5162e1a64586426d82de0be4144907f05621a24347868b068209b2085cb5716b62bf45ae8787021509b6094800507fa1074136498fa1661f6e02c87db015a02cc19e800515011f6e09483fd02de0be415886cd0a7f22fc20e84a9800a09b629f8d6280f304a408c807904da263c253426d84da01647da87da84db01e4560401382320f740094079823209fc02c8079025217bc3358d29117209b44c784a90cc209e41fe816f207e0e645508a5f010213544db498f89ce0f7245cc33d021e381c83f489f8346073a102c4290872150a03cc119025201640b782f90512083444f907f1fb6139c344854514420812009c98f002604dc03c47db82521f6c20e84a68fb7046402c82f9051202b451088b90fb6439a550c4e7025126960ec90468d330764030c06105e2102e356904482530be40948a1285571eb44c3428d962e06e658e86ad15ad04a635386c30d9a102c34c827f01660aac140827900b20a344d28f0f025234a433780a282530cf470e812903722b5a4d2c6a70d861b34205869904fe02cc155828104f2016433586611a520cf41368ae8851b1a2435386c90d861b342058699016e09fc059816f07ce0aac056828104f2016417c8289051a288487389a50fb70cf408a87db1501269635386c90d861b34205869905560164059816f016e0f9c13f8279050209b4146caa115b62b5c146866103711a66140827f0d31102e366828104fe102c34cc9a520fd102e366816f0d861b2434686a7050209e413f8059016e02cc1558fb50d3215143d7903f05a62ba456086550bf6102c2f04ae9993e2b5a56ec42d17bd2b6e1fb83d915990a361468ed095af2c74586902915e92b3658b8b3906622d72564c55520a1252e458894a958304740988e1c8fdf2b044fb87ee95831c943918f2a95532d3c5a9851f16a11f6e21987da95432d4c59b833116292a061cb8a3094eb159c4b387ea94ab1b3417c8a128903120438b86a4949b0f3c31585c294931b741cc90e6948b0e5436f81eb21cd28c632c816494430e5c19e826c942703bc1584a058166052a4ecc14b21da05124dbc567119234bc4ec8403046e26da4ecc1310fd526de1188e90934b265c496498f826a004a4b7c1a314112166158868f01291d6e077907e8e532cec59f87811685196667f810e87ef2dcc59e83311635016617c839300b21ca47ed41ff8a4e148c539405987260be414483170d26290402c410b80c21aa44db4059931e269417c8393062e21641de896f07ee1734085868b056202dc02c82890d2607fc81f875b03de09fc335865920d229124e4c061136f3f64372498f85f20e4c13c83bc92df1ca442943f785f20e4c18b85cd0d160fdc15848b9826604c466643f7917210cc21c842b07ed259e4b3896f16c215545b7496f8aa615445b2496795d62ba42a78af292c3015481c47298d160c5a09cc7290272121c5ae495d96322c7c28f8b168eb7068c3ad47b7816e1eda0efc1e303bd084e051895d04263afc4e48d3a9003112c40042139a76257409980a3194e3294109843721fa3aec01e8db91c8a121c10c87ef0cbe3b0a4aec4190145255e321826492a72894726494f88aa448a03fc473009601fc0338069095e034c84241df83be00aa0dbc211036d08662d0821892730f2c2228fe292130784135460580e211cc30248ff8a760d9c3ab48d18b423ca2454ceff1c4a0c2c74e483198360c8461447fd8d161a6c2e5461181a2157c0b44465836209721fbc5cd062e023428d87fc80af3b946a680571b8a32fc66081d4855b1034433405780ae3b5465f8cc11a9a084c7724219846a038202bc037025a23fc775848704323bbc02b8a80843323fc77580571dca35344948dfd029a0fdc70940dd883215ea02bc05711fe3baa02bc0571dca3bbc77a865f1dee03747098dfd1a9903766a6892901ba053472885a11061015e77280571db23bd410c88d11dd5086609684490c2625bc43a87cb0cbe236c3088ef680af3b941fe8cbf198211944848eeb0c2621b46a68f7f00ae0fe439a890d115212bc70981eb14620ab410c8ef49213253c77248ff9dca234611d8d4c919701b4034804f147123060ec8fc2916707640fd489f85ee42da447cf691cfe3cda351c1e10d450c6e17d831a911b0e5c0b648799712301c2aa8bf2908b1abc402c805203d100e2018bf1170a15545ff440388062e0c2a78b8c880715442a98bf680a300fc201805100d5210e099812d1b9520fe222900e8d2b1e0c34a40e188920382212c32d0849022e225808a824b1114092404982aa012241dc44d206920c62228ac889fb0c0427e45ad811a16b2242c38b090915ee229857a90370edc10940dd883643c2026c04d01b91ffe22288ca8ffb01cc74947fba162415a3fcc0111fc11fbe6ac80051d891c3638684428b7300fc2dc821107ce07340b789088c3313442b6446d879a4342202c40508d9)) (q (ReplayFast.packedGroup 6 0xa3403a868f1fce2ddc5b88aef16c62de430b85551b051a3e5858af916122c0c57b8ae115fe087430b85551d690a36146868f0d363f9c5d0877b173d1a6e0b98b888d1f1a3c5f58be110f230041ec8f308d1f1b947f388a316fa2e645d08b9b1f762b220dec0910b0e2b5c009836106be13741fd82f9037a0f14155c04b072a020a0dec4531a8102b60b98b7c812b004c1ae809109ba0d841af83fb069a0be40de8025015a161c2bc823d0a1a044c04a868f0566282415583c48a1b0e5c4468481800a0f1211ec5110a1a02520dec09109a20be404881bd05ae08f42c383c4847b001463641bd802602440de839905f21e7c1e2823d051222c41ae842f85f203bc273875a837b004c04884dd06c20d7c1fd82f9037a161c11e83c5072e0aae1ca80811a8d08f600982a700de02441af84dd207616141ae834d000a2a04790825d202a3d542d08b1b02e62e1a0dec01306c20d7c04884dd15ba0d741a682f9051208f40de80ef0565078e21782aa837b1a6c1ea86a1007a1fec0f181bd055710fc2a4423d945a1202048c01306be0d842a2862306ba00f404882018402227a048c01306be0d842a2862301720d7424984e1012210fc21c8511012a06f4215409180260d7c1b0854501721384249849d09962924311806f06ba0d341448547084e10bc21484530ac608f408a8113004a0e5c0b68a0901223c04654423d80260d7404a842b03c710a421781bd807a016c0de406f85120be4009836106be0d740f18a491f0e3c4c11e87af09ba01bc39582ab072e28e407784e7040e1a24140875b88560aca395c66705f2004c1b0835d047a081c1cb8f13072a020432f8d4687ef054c41f423d81de0be400981e306c20d741fb83971e260e5404083b1047a19246a3442b807a0cf64cb8068847b004c1b0835d1e260be41a6835f03c6292421683f7072e0cf47c3811307620ecc33c841d198e3b24394862300de3b6c17c82b30d86188c7d4842b155225741ec823d0ae62d5a394c211132e23a2216c45504a90fde1af8a4906c20d747c38f13069a439c48a83f702da001402583c51f42192c13243f78dc2044c1fb842d0c33259c65a442d8dc201d4201811d19050fde3708661000a36044b3807508050aae30c858a83c7004c1ae842d12de004c1ae842d04f20d7c33082ab0cce078c311806f07ee02dc12e84a720260a321fbc62307ee10b433081e305a60b6c17c828914821c2603483fd095110b617c82d3085a198c1e245eb9f42351a216c42d1dbd1166214843b0c6110b617c82d30cba0f121fbc45907d10cf6789826d1f0215a2103c7af0789078e0f1801306c20d7478981e11f42081c1408d4680bb2dcc5ac851f16cd004e17c805d00260b4c1de430f81e62a920b7c389061d04e62a98391214104a61998314801f24bc007802a80f32d6c5bb851f1a8501662189080802710b409c90b3002604a41cb8a4900b205bc17c833d19920fdc3cd807908572cf45768b7516b22dc45b385530a361d6a03cc79b07ee04e4859801302520e5c524805902de055403c87290f6e10ac5108b6a86832d5c3c38b5a80f305bc009813921661e6c03c81558d561adc5ad407982de016402e8a4902520df41cb8013027242cc19e83f700f20be466487090f3617ac1e181550382086c32e824a82ab05bc0aa834103022bbc372875b11462d044b290a086832de45af8b4316f61b9428f86ff114a2144395860d048d05561a0896709aa1f6c0ec88590aa62de45a186d30dca0bc414388a302aa25da42cc16f15ce2bbc572851f0dca0f6445588a510f640048278489012e1a1483f81a90b4d1f6e585855315c117ae17c8b5716d62db45b786b70dca228c455896520363e3431a8b690bd62c0417888b28bd707042f5821a8f6f2dec1a08b6d0eb62dda3cdc2f90d86284a384cb2515c62c8c5998b3116562ca435b85530efa42843ad88c5165e219413384d7164d0fde02e90ce867b04e4859801302520e5c03c8a4900ba01641fb8213219e05bc56686b70e12151419e879b0a3e38343db8b1106163a223dbc22d1d111e6e5a08b7b06822c7c3ad821d16ee3a2c26b85668eb71e043ad43f780ba084c09c90b30026016452a83f68e132c8c59883311619146e35686b316ed10f617888c0885b03bc813442b8f0e1df45bc434196da2bc42a98b7a867b2cec5608b6c827304a41cb805d00b205bc09c842d087a044c54a83c31f16281209cc129072e01e402e805902de04e4213842b0226045c42980b300320f0c366907f0106052c24882471c0e08446a3413980ba04e41e1833d0b0e281219eca9502de28142888540827304a41cb82d700f2017402c816f05f20a2419e810f022641fc15890270022006404984330a3614441a086cd01061c24867847911d201a40e0863102711d6e372879b15711c2603c805902520e5c0898433021e006404187090026292402e84d50eb60f0c3d7865d12ce36023adc05902520e5c02e82f9067a0ac43668063048e22e209ccee11d92342c6ab81391af9004e02e90cf00250fee21383fa87bb0f74290852318850f7661f85271895004e0778129072e01e402c811907ba004c087801900f604cc68381351aa515965d38527175509b6213842b0ad104a617c805d077901e602e82f9072a0ef202ec2790eb601e413687db10b20174214842f0346) (ReplayFast.packedGroup 6 0x2b403d801306be0d341b0831f034e2ddc59f8b07070e08747e781d902e9069e009836106be01ec26e81a702ca40a20d3c1b900260d841af807b09ba0594056834d001a1ebc366831f16122be40d38b0b0dfe0874414877b071e22f402b86330c6a1cb4582860d0bc6164c6d581ed221e24b42e241b980260d841af807b09ba0594056834d063e29240eb8fe716122be41c3821d1f9e05d6413880704a5059628d86a916b9005e00b8b090ef62c2a00bc16516822d745bd821d0a36005c19e41658d521dec5a1833d106a3f3a056c01306be0d7405684dd162e01ec3d782f9025206e20aac9ab00ae1dec5904129872a09e41e240ad8f5e137403d801306ba0d8417c80ad173e30145f686ad02520e5c1e282791fce07645d8412980260d841ae807b180a13745f6834d17920a1c35686d305e22e2c1c484d117ea0cf406588a312f625dc2aa81d714923022056c07b00260d740ba80ad173a04a42688bf2825301ec009835d05f21ebc1a68bc70252301c293800d063e1a6c1cb83c504f22ebc0ec815502ca2a920aac6b3104a1fc44179043012e0c32094c2d10d3502b60ba86b300260d741a680ad172604a41468bca8253004c18f877b0df60802056c1750d66149c3d7801306ba0d3418f82f90dfe04a40568ba10ef60cbc7cb88b50f7a25940aa40ad85a202b2094c6ff0d66004c18f812902de2094453833d85e21ba2094c6ff0d66149c3d7801306ba0c7c17c828d07ba04a419e834082530e5c1e282f1104a20a43f888bd02521dec13c88b317650f7619e8b8c86830c7c5c68397078a09e45d98387137a05960798164867b1bfc3bd8201867a3e5a0bac4dd00f6004c1ae834d063e2e645f58bc505e21bfc1ee8bef0ef60d04100817510490f7626e8013069a0d745e2828700f62fac36987af063e0be452484d105a2075c5f38b81071205bc065906286831374009834d06ba2f1403d8beb0d5204a419ec8bb02eb229c0ba432f97260f745be430d9fe606a40fb42d18abe1432146ca4903ae3f9a12cc00d047b03bc84b420182422a920efc8a30dc9069e58581a715ed06f610e83870619069e10e848482ab2a9455c80f30a9a2b5a085c5c9065e0f8a05cce4b04523a2205bc3990ee501ee03d800c812300dc3ff84870f9d01ee36684fc801b0034311801306ba01ec01e820b09c20cf203dc01306ba0034311807b01721b3c04880b721ce1a5c25689d5196102de009835d001a1b3c06284e1051a351a03dc03d040101be1d8805680b71ebc33d401791461ef42424011826604b46e9400d801a005c11e806f00260d741af834d05f203bc45f807b002200f405b83b90762001432c856f00b615fc3368d811ac634641fb8d0a80b735e46ba8d5f1a2e016c691407b85f201bc009835d00f602de05b8207018b0e5c1ca90e2816f02dc3948d46816f34f468f8d491a0208d4380407b86ba0a241d8843f05661a2445888ca80b708d412c400d802e08f4048806f00260be4144800d016e0f9c02d8ecb1a86012c780846b095e081a02dc3b1000a319c4a5400d847a005c0ef82d10122004c1ae835f069a0be4144805b05661a24353800d076222c400290e70e7619640eb8fa9163a3f9c57a400d9db601ec6a1800d086d016e21f842b00b601ee76d858900f5017645286e8802f004c1af835d002e01745fc818d16350176009835f06ba0d8400b81a705a208f41a6831f00ba2f745e18bdb17c62f8437f86b70f0e0314397405d80260d7c1ae8361002e069c1688091069a01741ec810b117e3ca43368f1c8217024445f8eca80bb069c5f48bed178a2fac3c386b11f8a229c58b88bb0251005e168823d00de004c1ae835f069a0d84220805d00ea2aa408583e7002e0f640de807500ba3b4430b8154837b01d400b83d907ce14fa0aac155050209e452f81bc802f2d7459c8b5b0682005c84d8fc48a7f3b44240c2311d09042e009836106be110402e810b035e017c0de410b80260d7c1b08441047a01d455482d100ba01bc24083b1117e001401e805f18b6439c0eb810b07b23482240c03d1f95110611e81df812201bc0ef81a9046a27720efc09100de077c048801306ba0014692843f841610aa1fdc8ab114a21ec80085a70d0a12221eec6ff02de3f4c09442d18d861b6c11e801306ba0be414482d1130e0ecc07782b3010e10aa168c23d0d86004c1ae828d85f203bc39482b2847b08f41fe853e847b106420e8ede83c7106476d407b878a0e5c1ca807b1a85077e77482311d1101761ee805c834f25740ef81a717f9077e293852317d106f60ef81bd0a46147c57e41df97522eac2908b08837b159458041a78a422fb2089c44120e5025621f84390055024607781130a22142c56b8439012a004c1b0835f012213740f183fb09d208f427381a70bf6291404082f900260d7404884e7012a13a41a6836106be13740f18113087208f42c381a70b0a14442858ad70bf6291421582b30d4e143c54284d1207601bc14686df21ce0ec46a041a785f2017c10881df05a2069c15941138122004c1af834d05f206f408985870af214320dec0910af206f2217c8c91abd05961cb848102c906f60098361012213741af8549012a0d7481d806f069a2b5c27384e909a2161c0de83b1000a085c2fd82790dbe3c3421790e70d4e0a360eb828c8d1f2cfc10e8b2e851b))))) (q (q (q (ReplayFast.packedGroup 6 0x30e2089cc33011e044c3d6838e8227044c2fb8ba482271aec08981db0bce30ea089c1b103e60c7c1a1832d17ca307c1c9827f1289023e3618c190d8230cc35e8c3d0dda1bc40478113184a0c6418f832d183e0e4c1e041138d8630640478adf05ce1b04619809d050a1afc61c86bd187a05ec19c8f83101220443df8fbb10ba0f9c2678c370a3e1e2c089408f89d230dc0478b8f034e060c61241a78d8230cc3618c19011e2e3c35e8c3d0dda1bbc2748c370a3e135c61a86a70e72409404f8b5504ce218c4118a8910d215442b386d9050a1afc61c8271181a0e34149802105822f940ec81a717490a4e1728293174a1fac0d383ea811f1bb437886bf18721b0c60c86c118661af461e86a7073a0ebc61283971a520f1418f808f05ca1bda047c0210b062f940478b54875f13a4380439d89ae30d435e8c3d0dda1bbc2748c370a3e1bc435f8c390d86306434886db1012204454487bf0f7a217441988bd04ae2d541ce8a3903ae0ebc60682710b2630945d282e306721a0a1d7c39d0de21bb43618c190d7a30f422f83af05c630921cec6ed0dde1b0c60c86bd187a0e5c1ce8c25183e1cb421243af8de21bb437786c318321af461e845f184a0ce439683ae88bf34a4047831f07d70d4437e8be486331bbc1388c0d0d86306414286bf187230f4359830115be02741739033101220443df8fbb10ba22f41f58b8f072e0f9c2678c370a3e0c64398861714c62f921f3cadf0d66120c5348c3509de1b6423d80c910fe12e4821856f07ce117c27d85590a4a20721f5cfbb0d86306417386ef050a1a34340817d187630dc2678c350db2220400b83eb03ae177239cc0c701962b7c26b8c3484e3261c1ca8301071e1afc1388ba50e5f09d41e2427198720e5460c81f1036209740e6827107891cb618384e902d630dc3c58c3c8e570dbc29d87a520191c060cb8c3682ab041c1ce81548dfb3f3c60f427b85fa09ec1de43af87020eba37bc28117491b96357878110091a6e36c82c110d212ea347c2e721851a1609689828d071ae40d881f28d031b5c0ee80168cfb031c82c43bf85ea0d741df41eb8dbe07ac16f4659870207641758f6e8c4713dc27786ef219518660688ad68c1b3cac4688e5e8b8b00fc506451b8a8a146a2cbc6e11f4d10ce21986808b2707841a0450f8a1e15222c8c45300f5161e6288c530f1230aa2c1c09f206515963c3851f084913d6181830509e915162a28bd70ef62f522a2c7830efe301228dcc0917b21e24603450d99ca02fa254c5ff0456187224dc015003a01a2246c43f047e1162220c2e9108910fe39c874b0e6d10de36482b08857077431a891088071aac7f343f7816641fa1f3c6b10dfa164434343dd84e63e82047c36307810106047804102860a9424d80c2876712bc132409185220242117c5ff045e27821d8cc8d00f90d162918345013e044a1d0c6ad15921fcc373438f86021bda1adc6ad08f621da1a0c3a1213d0cbe35a833905310c6633e868309190b461af8e80859f15541c88ac92142096643488c683931b0c84841bf8d860bec15941b981660d7c3618fde834f09ec84140e5819203920b2c0c908f6027425c87d501c905561ad831882271acc81988110f7e217445e848d0d061cba087c60308c2160a076c76101d101e603c800500f231843368c6a80f301e465682cd18ba0b3c1329064819f1fdc45780ce815b148c3974079815a196c03c8cb8815b01e4675407b8832401203cc6530caa32b2027c47f076e334200cc561074a036c3b9869d0985005e1c680c712ed004e41a86e8801b004c1978019001a005c1dc90a308323b7a006c00d065e00640e481c500d1006617c8013065e0a9400681c9038a005c1d983b9015a0d7c1a6836105120064027804b1482292454086590dc2438403c8618802f005c17c8013065e0a9412c80ad001a0d741af834d06c20a240b2811305ae0e5c1cc83b100f600640878fa90a8a2804265856701da100c70781231b8101ee0e48069083201ea089c2f902ca004c1af832f002e0a9400681c904b202b41a6836105120f1403c86590032449403dc12d1a0901e67d4854509c206e4465401785f2004c197800d03920964056835f069a0a2400b84cb09c20594034873b1502013c524856712ce35141d88c69119501be0e481bf0d9a0a247b98113012a08f200bc2f9065e00340e48259015a01ec1448017072a0f1403783fd083a104c254406f89da1b84465401785f20594009832f001a07240d48259015a01ec1ae835f069a0d8418f828900de106403484ed0e76013c3708a811492069c03c8b6b1632005c59440798a8a01e41ee8155002f005c02b415582aa2c7a0b2c005018a0f12037c35d06be0d341b08d2d05a205941fb806f071e0f9a037c35f06c22cc457b806f06810e3e10e8b41071e2be21fbcb191676087459443e795ea0e3c58f43dd83022b8a1c7c1d906831e1c4e4432f801a0be40778ff2861b087469642d18d1e2c72146c129135619cc33d84690c8d08f638b8736815b003411e80ac84030a042f88596837304740968c6e81db06e411880ec837304740968d9482eb36942e540ad82ea01d405641a78762232a0bac7af05f204a4009835f02ea2bdc009835f00f62cbc1b08b310d521ebc7f3806f86c20d7c59881d703b629245968b330dbe1dec03790e682eb) (q (ReplayFast.packedGroup 6 0xdb41b784850b4a074c12d854b118a26e22a5c36d06de00a400a86bd0b4a074c1e7854b118a269a2a5c36d06de00a400a86bd0b4a074c18f83cf05c61ae42f987971352202c4b981e71cbe38e414c844b0bfe202430f87bd11222a947cc854a8f2f0f3c46245f3879e3b422d2c3d5079e170c2e585f31ef1096e35e82170ea21c141b8875706de271c01483cf002a096a242c6bd042e1d44014875706de1c142b383cf002a1e144e3825b9da2202c7f8825a86e3230410b8567123621144f0893706e21e2c3c2893b127e1af4382875086e3278449b8845042e159c1e783d112560dc4489898709ca133c48f848512763b442f387210b4a3c5a242c3711226278449b892b09d2009c00a84db017e07240df8987042e0f3c014836b121614fc1068ff086e324ac4f08937108a230448d8217087610a41e7801507a610c4013829105c6281446780bd141a24ec3ab86bd063e12b43a887971246256c385893f0d7602744108371122e375c6e98d991012089c22584ff0f7a14bc24288730bfe224a506c29113c224dc42288c11236085c2b383d5079e0f4c38c877f0fde24fc1ba8ed11fca1c843608dd3013a248a502c9e109d224da4f0c8c11236159c3c4878d0f0624ec495893f016205fc48248459182246c2b3843907aa0f3c1e9801d0862009c4f08845126e1e343c1892b127e1b747be80b10e0a01e4041811104de1cdc4f986c9122e244c1908d4e908b230448d89e1042e159c1ea83d30db621144958785127e280603c826f08bd2116460891b13c21af436d83d5079e00541e980270a6e13a405f8923119e1614668826f0e6e07243858913108a245a4f0c567087210a42a3893b0a921e2426d893693bb31cc13749c989b602fa2c6c029002a1b142c648c584b623124dbc20d1ef1263e00a801d00c925be09e813f0782424c1c98e369183230400a801d12de04a417f8a28930711dc3fe85fa92df00742188fa1118225bc1e78d3c92df00742188279050219b47d08967879e005400e806907fa10ba4aec27f078524f649d89370f0e24aa499c7211e5123061e78ecf079e2302497c55f11c123361e7868491970f3c34288c7802a009c05e84dd0185231674f8e62918309e400e84311f42358a2ecc3d507a2176245ec99d1576119450348bb87aa0f3c0148015078e170c15381ca917322e445d8aaf0ef62aaa45dc7810f0e2b4a45ccacb159e1df455348b58d8e12b2458c951003228da320c33d148d0ade1ea83d10c8229c20fec0f51c2907de0fe82b703ed079e0f381ad035e27f2453c3ef099e28da447c5ef0bda1a4210bc3cf042e3b3c32f8ec8911b21e45698785155521e63c5877f155d21ae1cf901090b31e2c3c68aca8ff71fec565878d1555215e060809d1b7521161908843813a371a41fc2f31b9120d61f78a3690672b3c3bf8aca905f0e9454848298ace1fec3c4877f1a4e2b3a413c5671496291c3bd8787149e349c51d481d87563aea403c5f108b120163c38a3a8ff71e243c58aa68fd7213c4528ab08fb71c5c82d848c8bb318fc2ec47d587aa0f44563899b13411f3e1ea83d11486266c4bf47b787aa0f44559899b13211e7e36e87050e6d0cbe171832e8c8f10ec21883e705fa04a4323479393fa29dc4798a8f05ce1e4a3cdc09d1b4d1e4e04e81128eb72984532877b14d51d561ce89ca8e771c044ce46f187aa0f3c01480151fe21afc2e44217842e1bc239cc4eb00c91cc60148015130e1cbe0c481ca8dfb1bf4562472d87fa24b2380c97f0f12266237ecac30f12290a37bc3ef1e311bc600283cf1ac51a465178a610f122992346c4390852138c3464217842e1a3e00a801d1f911a3627485408b2727e43c28a0a8acf164c2b38057003a00546ee8429079e10c420c912500f6199c23c806710c20f1c26e8df51ec2223c86a459380ae00142c9417d861603f2092c1250dd605f456845dd802a0074033450d887214322d2c93307de249a2c9c3cf1ad1163636481d087bb007421883dc8acf015c0028d7886631b3c15a432386620c8c19389c2866326b41988a4a8653159c4d6832913d1159e1918321134d0cce48d8a0f0666292a2accfcd1c861a3a2a8c0c905e63fd43734525859224f2286c02702220d5c08b44fd825a23346e944ef8262210a1c7c7a3071d13b628a905a89731b6c276448f8182143484743038606164a15dc2bb1221117e38286bd0f261d4a15fc54f12ca3eec85082bf204102b635486fb0159109629e875487d7027434743e785fa0a044d543af8ef61bec7cb439d93be1e244ed43199f3e009484e42ab8f2a2a42149c51708e21632138c0d1074a157c0b488e11f6a162a12bc397055506e635686e8822711ec0728857091d023e047817b0225069e1ca872e8307185c2d241778d6a06b414c8f072189044e03684e9186e044c60c81b9001a2d540688177171d044e3d681a703062e94172811309d230dc18084e30782135c619831f186a1aec819881110ba095c8218b550a3e0d9c61e41a783062e9417284e9186e0e541cb8393181a2e3c60f81d909c6135c39c8c33186a099c36c90c68227138c04784e9186e30cc04f8b5502261e8c1b384d7071e34a481f83c3186a2e3c1ca8393042e1b6439c8267181a307c5d2886b03b20b9482c4113987a044c1728ba50307023c0bdc7ad12f9044e047811309fa) (ReplayFast.packedGroup 6 0x44c4f481d30d720dbc11c81b5148e0d5e115897d0cf61b044ff411386da0da45258617135903ee46080f9147e06a4005851d06e2085c2b383cf01f6292c3588ed10e46185c4d68113148e1e1c51d8539146606d40e0897f07f60cf20daca3f03520f54014801507a227a40e88ccf0f82203c521887b035f163c2d3411381f603e40058439085200a400a81130a821b0418d897d03a1044e1e783d10ace230407d8a4b042e3b443918ef900160dc400a80270a7228cc089898709d227a447180c11085044e2f385f51486229c51740fb81f2002c28e8371118214ec29e8a3b1466230451f81a90052005407d8113148e1db447d41138d6e230410b81130acd06ae1fd8ab081f7230451f86b70352085c2b380fb148e044e3c08a4f07f61c1455887530d9227a207dca3f0d6e06a401480151016179c0e88a430392163c04b85a710b6122a07cc00b06e2230410b856707aa0f3c07c80fb0a761b143a98a3b0b861c1452787810bda291a07dc8c11496085c2b383d5079e0f4c1e88ed10e461c7477c8cc501f616dc44785f10bda178c4bf8a4714861dec3c382f103b60fbc5278a3b146e3f9400c84d10e62283a07dca4b079e3b443918efe81f306a41b888c1042e0f541e7831f01f20dbc1b481c3149627a44bf86b505ca0a6454488a501f6170c35f864081f708ac32040f986e2002c0a088c1042e159c1ea83cf135a03e452580fb054e07142e1897f03520f3c768822b0bc61c745239117148503ee5258567005200541b981cb0312291c3bd886b149d03e61ea83cf206e0db44db853e80170dc44608217079e00a400a81130016292c3ab836d06de03e429781ca81f323040058a4b042e1d5c1b787971359002e46082170ace0f3c2ab800b078e28fc30687211e65002e1e78567042e155c25187ef1182002c2a58a3f0bee25fc0d881af0c35002e1e78567042e155c251848f0fde23041ea83c907a2291c3bd8ed1149e1c842ef87c10bf217c45218a2f147e0fbc1f683f10c2e183c30a8a37135a00641b483570a1a25444f48a0f1c4606d40d580f901f6002a2efc8c10ace291c3c38a3b0ef6293c10b83cf0e323b44380874d147e223c2f185df14851d3630b81b10c3726b41b489e88bbf0ff44608217079e0f4c1e885cf07de17ec51b87fd0bbd155e2b38217091e0f3c3f7871911820f54014801507a60f442ab8a470da61dec3548787149e28ec30d82110f721c0444785b70bc60bc47f28a43141e076c1f78a3700321344398c9510a6a238a30dc567042e0f3c4998ed08aaf159c10b83cf1da21c843f78f29045700a400a85ed0bee1ee2089c371022608ac1e78567042e3b443908fd507ba3582251ce630e42397a247c3cf07a23c6c3908f1684e3005400e8fee8457159c10b83cf04e2123c2a584a31da217dc3908e5f11a226e41158e9a8947085c2b383cf1da21c843cb83cf1cbe085c768854b003a25cc4dc81e711a23db40df448f8ace1e2410b83cf137e3b443908e9b0456397a138c3cf0ace085c3f78719118200a400a801d04e21ee445d8a79111d09c62b38217079e082c7ea411386e2085c1e78029002a044c138875706da0dbc24784a30a5f12d40e944a3842e1d5c1b78567079e23144df878d0f0626d44e380b102fe250a247c27106e2085c3ab836f00520db418f81130ace0f3c00a81cb0e9a123c014801503961e5a247c9bf134e25cc17787830d5e079c4e382991efa203c4d1901b218909c608983711182085c2b38439079e009c42c8acb15563b443c18ad30e6221cc3f584a30472123c0a4814b1ef623f408b8d270cb609c2251c22703520f3c0148015075620741b483570f72281c513844f0b32333c1bf861b101222443de8f991d9614bc2ab84a28fd706a456583d507a207040e187c1140e2aec37e86af0b1e1fac2d34873842e0f3c4e18845041614fa42bc3a30c8609dc7514845938606a42b38acb0f062b4c36e82ef0da6230403c88591556085c1ea83cf005200541e9899d039e072c36685c30e6e3f942f186f9144e1bf4143837f0646076c0fa87ed0f7a25dc4de81bd0eaa053c32187d79a4e25b2398c217079e1cc43cdc8c513851cc62b386f715961e0c5698859155609f41e784c91a791bde2b38acb0f062b4c42c8aab091e23f4264817f12da0e94068855f02d91bbe1e78273056e190c3b28677130619ca264c01d086201f47d086431a4d123e06f898e890b0da41fb825b832223f2089c37104b61214089848f06d2423a247c113140e1324247897c8c3f02741f78dce891f0f3c00a80270d822a0c30f88fd091e02743778dd48c3f0f541e783d10dde13ac26b899b14ca2a5c37b8ac48993281c10b854b15761ae41e7899d0362397c264856709d215dc55544c9879e0f4c47e861f09921b042568a97012e03243eb461f91fa0f3c00a80271506123c3cd454b87aa0f3c2a54113842e0f541e781130be71afc2f685c28b4b3ef455541138052005455d811303a20f541e783d10bee25f43e0827d0d822b142d284eb09ae299437b8a968b4b2a0c50383cf002a009c42b88fc82270da40e081c920da267404b80bb11fa0bac54186b702260654555411391fa133c0898a96890b00a400a84850b4a074c15781ce8b4b17b4398454b8d7e172a242c25b1386085c3cb425b86e2085c1e78029002a1d5c35e87510e16))) (q (q (ReplayFast.packedGroup 6 0x2072030c1a9079e00a400a87fb1da214e40d7873b03a20bac2f186fd03b6070c3c480611505070e5018a7f15961acc39181f2835f0f541e885f10f821bf40d78883109e1efc45281c314060cbc56541c38f122ac450341af835e1e245418abb0b1e1ab42d341af956e2b2c35881ae837b071c0b180f9035201ec00583711182085c2b383d5079e07dc2e1868b0d8a3b441248a03159620cc17187230e360cbc2ec87651012203c37e839d0f7a406c0fa873b038626fc0de8a231ef60e7c0a0831c83eb07740fa4249842e0f3c2b38163118207dc1ea85c30d8a01ec34586a701f206a43c4878310e62b4c0e187650e7626941ce41f7838e03e41e78029002a07440e9827d1d9d071e07c8371042e159c1e78029002a3b4412481c703ee1c8c15387b91dfd0a9e1ea83cf143907de0e3856702c6085c1b8800b00f607dc3fd83cf15961e0c56984c91ac5071e124856700f603e41e78029002a071c36682a7039e207433683dd12cd092610b83cf0ace058c1b8800b00f607dc76880f9038a07044398789156e185c4df41c7842e0f3c2b3816311820dc4005807b03ee3b4407c81a907aa0f4c39d82eb0492071c2f188450dfa1e24391871b0dae076c41989bf1fca288c0fa828706fe1fb43de89771eee26f43aa814f0c8620a44b44249805200543dc8853003a2e8a0b1c0f9042e00a400a82490556058c0e842ab87aa0f3c2f9416386e203e40b1801d130e41b45d1424982c603e403d8567079e0abc1fd824882c7058c1b880f9042e0f541e78029002a1ee435f822b0b85058e07c8163049208e41f6800b06e2085c21c842906ad092601480150e5e074a0b1c3ed001603e400e89870d1a2e8a07cc00b06e203e40b1908f028606fa0b1c0f900f6002c1b882170ace0f3c0b1878903ee12143cd41f78ace14ec1b6824882c703e403d800b06e2085c2b381f702c614ec124c6c91fd20fc20fbc3cf06d206ae46289be82c7159c10b88c100f603e41b883f7131e0f3c7688acb03e206ac30b848881f301ec46082170ace0f3c07c81f702c61fec76882491596280c4198617137e13241e7829b0e0206c4690424983ee03e42cc816306e2002c2b3807b0ff614e436888c1042e0f541e987890f06281c5698fe5144e0c84124837305361bda124c3cf1ca606c40d9899d07f6270a0b1c56700f607dc1b8800b0a760fc436e80f907aa0f3c1e9807904de058c3c68a03055606c40d98249091326fc1fdc27d10390aae1e783ab1ca5058e03c856707e21b7438287370d4e3df44fc8aa713a6058c4c681b11349058e7be89d300f21b7438287370d4e085c1e783d507a21f0455181dd07f6058c32d86531d9d058e21c83cf003a009c1559031105e0e7c0b18117143622a422fc66d1a790fee1ea83d10f822a8c17186e9114622944c98a891222085431989b504fa19da1f8c3f1155e1e0c55343f18f1a1e145674249931a1e344cc41f780f6002c1b882170ace07dc29d86bd04920fb422f897d131a1e144d043ed8db6002c1ea83d3079301e4137424983ee1af41b8800b0a7603e42cc807b042e159c1e782490d3e32143a9836f03cd092635e86db07aa0f3c1e9826f0e6e117c38585930362394c1908a1b0f0a28aa0fbc0f90b3201ec0fb8a0705c61ae4124899d117a06c42f38ac503b6163c2d3888304e31fdc0fa42498492002a0fbc0f900f6159c3c583c904e207dc4fc427183e209c20fbc1b1065e203c80d81f6879303e4358807b0ace1e2c005851d06e2085c1e78ed10e3609244bc898d050a14e4267898513121b6423d848910aa217c44d87bf0b3a0cba124c439085225f4360854109ca044e27485dc81f301ec00583711182085c2b383d5079e005401383d1022603e40d5854b157627f44c8878b153e1f0429c84e5099e2acc2748a7714b62a3c47980c10c3d06ae1e7873b03562aec3c48ab6835717c41e3411387aa0f3c29d811321d62a7c3c68ab682270f541e986db0a962a7c3c28a01157d03e603d800b06e2159c07c8abb13fa1e243c586b5156e2a7c29c84cf09d21e4a07cc1f1042e0f3c00a801d20ea01a203dc8c1042e159c1ea83cf01f201ec2e587fd078e152c36286cd148e292c4f4877b0be20ba45588a4f12fe22ac3b2901b1166272a03dc0f9001614741b888c1042e159c1ea83d3147e01e403d8a4b0a7614f451d8a330d6e044c4bf880b148e1e0452786dd04de0f244f48ab107f606cc4d6827d0495044e4608a3f00f6292c10b83cf1da201e407c800b06e20f541e981ab06de044c13781e7190d06ae4608371001601ec525853d14661adc29d8a3b01f214741e489e9036209240d58a4684930f3c07c88c100f6292c1b8800b0a7628ec1e489e90362394c10b86bd0ea61c2c507824906510f2646082170ace1b248478753148e1c1407dc781149d01ee10b83cf1da203e400583711182159c1e886b10e461c6c30b89ad00f6291c369877b0f0e293c51d853914660f244bf86ef05e2272c0ec80fb1ca6330c2ce81b113d20fdc47186e91146229400b835b11610f2607c8217053501ee4608217079e3b4430b89ad0ace1c8c07c800b06e210a421883c912fe17dc13e807b0cf50f2607d83cf1ca6423c0d889e881f70f3c7688617135a1d3469083dd1c8d03e61b8802901f2005407d87b9063e230451f800b042e10e421483cf1da2) (ReplayFast.packedGroup 6 0x2c08c82170ace0f541e783d3030e1fbc1ba8fe50d8228cc2938060835f004435e81ab80f21e7a07dc0110016046421c8429002a009c07d81ab09c61524061820c8357002c08c801101f6005401380bd041a061e21c84290a8e058e26d85488247061c47e40fb8022002c08c843907aa00541e9801d004e1b0c4c38fe5022a03e415785e70bea01ac0058119087210a42a38011042e159c1e783d109c6135c07d8a97150629945558ac507de148478b40fb8f16123c5458a5707de2a8a07cc0110016046400a802709d2136c05f88cc8023002c0c5801080f71b243cf401181f2009c00581190872004408a807b1182085c2b383d5079e0f445238a0f0da60a1c07d8a4b1da21764354871b0e421e1c37e8a3b0552254441383a50032157c3198643146e1dcc3aa868b03ba170c51f858f12223c647978887096221da07dc8c1148e03e403c879f0d920caa07cc0270016046421c8011022a23042b383cf01f2291c527877b1496048c0b180fb09f9058e46080f9024627a45238567149e1dec525829b0016046400a80270a6e030c15341238ace230407c8a47149e1dec52581c306a903e62b388c10536009c00581190872004408a807b042e0f3c00e835701f21e0c51580790246058c0fe89710af2161433d8671116e059a0b1c3d5079e0f4c66c826e8247048c07d81f68247009c00581190872004408a83cf038613f207cc56706ae230414d80270016046421c8011022a085c1e78a23064a01e40b1812301f206ac27e40f982320f3c1e980f90d8e231c2564123801604641ea83cf002a0f4c01381230a6e09bc50180c314fe027c63a41638016046410b83cf002a009c3ab81230a6e280c0618a7f013e371a008c00b0232230410b8567079e005401380110536058c1ab870b03ea40bc06181f714fe280c04f8337035e06f46e341638ace2304008829b0016046410b83cf002a009c5238a4f0ef6292c38581f5205e27a40618a330d5e0a9c04f875710260c7c1ac81b5147e058c4d6429b87e22252008c8c10ace0f541e98fe5053600443fd8a47100a292a008c00b0232085c21c8429079e005401381f50d8e030c2a180108537002c08c811110d501ee00581191182159c03d829b148e292c3bd8787149e28ec088886b00160464460829b0ace01ec5258a470f0e28ec3bd8a4f0222085c1e78ed10e4210e421482a912a2209c32a837106d215221b8c3cf1d950da60058119118201ec14d8a4b0ace291c3bd8a4f042e0f3c76887210f0e28ec08882a912a2209c31f8a4307a2006451b84d906d21a441f7848e86d3128446642a9941e046421c8429079e03d4711854902e21374471429b801604642b3807b0ff60d5c08888cb001604642b3807b0ff60d5c08888c1042e2334154836906ee0a941b88d27053609cc37783a303c219dc494826a85370f3c00e8431010634f414d866d12cd0dc632a824486d3002c08c856700f61fec1ab8111079e0da4693865510390da61e783690f12288c0fe896886d30f3c51381fd12d90aa61ea83d313e60aa47f241118872009c08a892f02210d5e41987890f062b4a03dc00b0232085c21c83cf004e01ec19581f5022a070c3424355804e002c08c8439042e07d408a88cc8387085c0fa800b1182159c0138119087204541e7835503860dac15288c51359070e09883cf03850d5614486c90f3e009c08c8439022a0f3c3c18a2b064a070c197c2890d921e7c1e7836b054a23144e3432b8016046400a80270656030c25080fb8016046400a802701861b1c46082170ace1d44463870507e203ec51d432b8016230410b83cf07a607dc4f482e90d5e0a9c3ab831f156222945448583116a28ca153c5671182002c03c83cf054e293c3c08a3b0a6e28cc04f81bd0262371a153c7050dba046421c842907aa0f3c1e9802704de1cdc3638a330a86027c0588dc702220cac4f98a0e83ef159c1ea83cf07a61e0c0fb86c7095a14dc1f886dd0e0a092603c88f683ef07dc106c3cf0022002a0fbc00b0232159c21c8429079e150c0fb820d0756371a106c11908720f3c01381c7016204444f9820d03fa279404f8a1483fb0c940fe420d9292027c4ac41f787aa0f4c0de81c70dba0f220e3ca87013e282a0dec3d5079e0f4c63a89dc80f7002c08c88c10ace0f541e7801507a6009c523807b037a14dc53f81231406030c19b809f18ea31cc0fb41238ace002c4608a4700f614dc53f8119042e10e41ea83cf07a6009c14481f5022a288c19281c7024623e404d8c7503ef09bc6e341238d920a241ea83cf07a63f7c1378c7f024631d20fac6c90e160d543a941c7823210e41e78027022a288c19281ab0387047470a41ab879e06aa0dec56700162304523807b0232085c1e783d30eae06f436384ad118e06ae1b582a5035506f610b87570016046421d8429079e10c476881af0e16256c07c836b137e13f424083f5118903e608c8015004e030c07c41af94fe085c3ab800b02320f3c0148015004e1d4440986c9156e280c061809f01f20d640e989bf02c706cc6d340f9879e046421c8027022a13f203dc119087210a41e78015004e0fc455386dd0e0a01e439b86c70d92150c0618a7f14061484030c09f1ba5002e46082170ace0f541e783d306e2002c03d80f902c6071c0de80610a760fc436e870500f209bc39b858d041a)) (q (ReplayFast.packedGroup 6 0x294a0d7c1b105ca076c00583d90d621bec23d8271035d072636d843b0872005401384e90d861cdc38b8393069a34e405f81c8835f163c36a888b0d0e10ac1428287139a27b45088279069a435a010c00b07b2120c35881c300f21b6c2b383cf002a009c2748987099e23944f680c114a60a1404e847b0042217c34390430b3e166c392896b04ba12346e6402185ce002c1ec87bf00420fac4d7831f12b906563ae80610016159c0d784db1466061e0e184e5147e0f6451740618016159c1d480610eba1dfc0d7835709ca136c0e18a6515060f6455d406180c22b4c2b3818707522b2c177819515761aac10681bd1326228c374420d80c22b4c2b381870ff60ea456582ef032a2aec1068691099a2a5c23b86ab0da6349c2dd896d144e0e0c14380cb102a159c1ea83d103ae071c2f0873b0dfa17e40ee867904ee1d52106cacb0016159c1ec8a831b92228c45789931f7606f4693896d0b76289c10684c5152d083636980cb20b207f62b383d507a2075c2f086fd03ba0fbc3aa84bb0a9a42920dec6330c8618fc3aa86fd03ba24420cac5670752061c0308ad30ff62b2c1778195037a126a0fbc5e30bb1071e0ed81d90dfa0adc3aa41bd8ace0f541e887c10dfa06f40ee88570ea906f656585670d220f541e887c10dfa071c0fb81bd150507de35686e91146264c7dd84d1152e0fbc2eb88810c661f5a0e3cacb0da623f40de8a83037222bc27983d10ab60064470896d0cfa289a0dec5f107aa0f3c1e986cb1f5e3f942e4862d144e06a40e283231132281a0cac061030e159c3fd818989ce096a0c3c1c300c22aec00581871556139453283d909b62a0a0c3c0611576002c0c485f514ca0f6454184e3030d062603080c714ca13ac0c3c19511f9048e5038abb005200544ce81d108c9031e4c38abb001600a400a83d915061b044be81d1117901862b383d507a21e2c0c58123018e061c495888d0c8a1d940e18aa30d161c4454f897d143626340e3832705d6076c2fa8a5700c21a0c4fc82fb01760ac411582b2830f031c091800b09b6070c27282b703ea133c1d186430eca349c3ba868b0df21c442a684e912fa06240c3838303ee261453d88e714de06f450a41f787b2264455988f3151e287c0dec2eb03b603241f782870d3506264c08a5114b623945298a1114ba0bac0ed86b301921b6423d828706fe2d2a063c1230016031c0de84db031207dc27281c303e907de00584cf125e349c07c86f909d213940e1863303ee26045288a5b14a6284431f86b308f60a1c2638a5c83ef18fc0fe83d913ae264455988f3151e07dc50f41fd939e261453d88e714de28540fbc6d7019207f20c4c00b031213940fa80f90d1625f20faca6b157e0f6454341bd8ace1e2c00583d507a222344e9801907022a2c36c81bd03120abc2fb89470f822a7c4fc86c115460a141718a7303ba0f6452b84eb11de03243a141bd931a071c17581d90bce17b42fa8aa3153e295c1f78fc10ba9031e09185670f1606f44e9895f03ea263406381c783ee2a7c0e1c1c3038d031e2b3888d07aa0f4c2f385f51546295c36b806109c61b044778fe5018e286c0fec2870cb107de2cc898d005200544c381d108ca27e20fac3810ace1e2c00583d507a2062415785f7128e1f0454f89f90d822a8c14282e314e61b5c0ee83d914ae13ac4778f83018e3e220e3c1890bda1bc20dec12309ca06f20e1c62d055506f600e801502da01a4005818909b606d60bf818792c60f644ac416d82fe2552091c1230ace1e240bf89688247159c1ab87fb07521e241e883a5105224bc2af80191e1a190c5118a930dfa299c3aa8c0b050e0c9c0ee812311f20bb406487d3104a429c07981638992059a091c5670ff60d5c2af83a501a213240b640fb874a184207cc3a50b5501860058a730bda0f6454f40118d9e12b2005c567079e085c460800b0232004403080f901f6058c0c381af1da2048c56987211ba6136c0e341238ace058c0da800b0efe048c008856700c2058c46084e9035d06d600581190022058c07d818701f2230410b8567079e292c4f48ed10e42374c04c809f11c6138c51941af911a293c525877d1475058e0b180110db60f541e983c900221af407d800b0232085c21c83cf004e1d4c3858115025a371c0938d9882c7004435e80fb0016046410b843b08520f3c21887570ea2256c27e40fb81f200440058119002a009c0da40f98022002c08c88c1042e159c21c83cf004e03e40fa811501f61d5c1b584fd065e0a944628163135a1e144da4163802a009c27489c881f703e400886c305121b6c0058119087210a41ea801507a6009c13781c9063602fc274854281f30044030800b0232159c21c842901f606bc43c816301f106be2b3806101f6004415789870bea005400e8ad30f0a169207cc217079e159c03080fb1da210ec21c80110db60a2436187370e2e002c19f887913ee0c4c07c40fb80221b6c14486c30e6e018400581191182085c2b3843b087210a41e78431149e292c3be8a3b01f2136c768895b0a921c8c4fb40618022002c08c88c1042e159c21c842907aa0f3c1e9802707a206bc07d8a4b00c21b0c4c38fe5022a283c07c8a3b0a8e148c2478e2301ea17d42f38951145e290c00c883480c300440058119002a009c03081b59b22030a030c8c1035e03ec4f48a4b0022) (ReplayFast.packedGroup 6 0x1c447f285bb0eca18cc31f87550dfa0e340ee881705822224434891110fe28fc3658a3280bb018400b8a4f0ace291c3c38a3b0ab628dc2af89510196153400889e905d213744bd8a328023005c0308a4f0dba159c1ea83d30512026452386a90f0e28ec008891b00ba1cdc7f286f9141e0ccc0598a37017615342af895102de032c0b8882511c6219426e887f146502ee0308017149e026452386a90ace1e1c51d8011022202ec0b189508177018404c8a470d52159c3c38a3b002205cc48d40b3802e01845278099148e1aa42b387871476004448d83d1003213444a8817111c501760308099148e1aa42b387871476004448d8017149e002c21c84290d161b3c36680f91466152451f89510a4e0f643488477099a162c51b854d09ce032c25b809b11c500460308a470ace005c5278011146602cc34884cd146e017434586cd01f228fc4a880cb09ce238c17981b912f6228c2a68993037a1dba02eca470d22133451b86d305121b741ea83d30e6e3f9437c8a0f050e02ec44785f90bd228fc39d86fd0b1e0bc41ad805c81770f4c1ea8fe5141e0a1c36e82890e6e1be42668a37148e1b4c2ec86fd09ce238c17980bb147e163c0dc835b114902ee17983cf1e1606a40e2873b038e102c0fc40b380c200445198a470ace002c1ea801507fa0f640598a3f0d9a042c0d481c50e76071c8234011879e0f4c05d8539002102ce0308a470ace0a2400b8a4f0dba002c1ea83d307b228fc0fb86cd0be21bf439b8fe50e76283c178833d1156406c07a88e301660be415981a91fed03d62b385f10e76071c0308a4705e21b4c1e7853503f225440d488270c921ff204cc061130e17d451783fd00c2005400e806f055e01aa037c1c3147e002c2718a3307b213ac5174021802a00741408064802f01842b3875d004222e4037877b148e05d42b3877b140603d404c801681eb1ad413f8279050226fc4ed89990686076417281ad03e502661c98a030052005401383c3078a0d3c1a882fd05fe26fc49b8999039623e405e81ad0132368a00bc5670ef6280c37d86d508720f5401383d114460e2c0ca83c3022e0d8c49b8115002e266417e87c10c8e04a41e28ac313b60e5c31a896901ea384200bc525065a1ad414282e5040e276c0ec8017078a0e5c4b4816f104a20343e981710b06032c47c8a7f09962a4a00bc285058a0bfc47c80992186202400b81c912ed081e172832d050a0e5415b812915860bfc0ed88f90132430c40487bd12ee05bc0e4c0c912d22a4c2ae8168822f159c3bd8a23032a1494501832d07161ad414286fb0daa0f4c1e889bf022e276c1ca82b702522b0c16382e105fa0bfc0e48265133223e4404863303b625943b489770a9a03242618a92822f159c3bd89bf14460654501832d07161ad437d843907aa009c1e88fcf043a2094411880d118607241e2839712d2045c10387c10c8e2b0c31a876902a63812103c9bf140600a400a8999039627aa0e4c2e105fa0a640d68998832b280c0148015003a10c413f8279050226fc0e58fa113b626640d6821d1a3905d601080610ace01bc3bd8a470eba01e4014801502ea0d7c69c83c3035e09fc14086cd137e11640e78c9e82eb159c3bd8937032a0d740ba4195926e0f0c13f817580ea26fa063c2f507260d341e0406f8ace00843ae88b900de11dc0308a4b018e0bd400e84310252277c0ba835f1a720b441e18393010609fc513830d138505d60ba856700421d740308a4b018e0bd409488b900de11dc0ca84390852007421880270a92162c266856d072e424c1a68fa1146105d62b380210eba018452580c705ea22e403784e700f2005416a82dd0a4a0a04492406f832a2a0c0308a4b018e0bd42b380210eba01e445c800b07aa0f3c011801d004e1d6c1ec8abb0d9a06bc69c81c9001a081c1e082dd02ea0d3403741c9802a007401380bf212e01aa0cac75d0ace00840ca88b8835f10ec21c82d7072608f2063c0210ace1d7445c80c71506065626c8165802a0074091c4dd00cd031e5038165158a048c0ca80c7133906562b380210eba002c2f885f915760f643ad412382ca0184525856700421d7445c8123032a06ba091c165158a281c0108acb079e267409181db039206a40d683c70c5a270a0e4ca070d5e411c4ce41af80c2292c3ae8079087610e41e982fd0502086c14683c507860b5c1c987da832b0b1c16989d105a60b1c014801d03de09e4103416580422b2c50386af07aa0f443e082b7133a40a44ef40c780422b2c35781db1fcd00863ae8567087210a400a8431004e008406384eb09ca17d426f88fd09a62aac4c38a830a822a5c2b18a070182153c04e85771bd5031e0e180211576002c00a801d14ca0f640638a830bee2352010c1c300f206543ae85670efa008454f84db039213a40e189fd09ca005400e81650bee01aa0b2c4db14ee23cc1738a5b099e2a3c0d787b707de0592010c5670efa070c0ca83010eba10ec21c8429079e00542188027004213ac27285f509be23bc269898714e61504545856313f2030404e8def1bda1d842aa81ff0e4225ac6f9895f125618c432790b48043159c3be8195002a0074010811314e6138c360817b82f601aa0d7c015003a07c403540218df6159c3be8079032a0c043ae86d50016120c1ec8a570042179c2fb8a5d130207244f681af099e)))) (q (q (q (ReplayFast.packedGroup 6 0x2b4c7e288a3132610ac4ef81e10735003e0f981d905fa17c42fb83d507a21f0403c81f90ef21ebc3ce8201001e2b145658abb144e2aac7e288a3132625942158ab904d2277c2a7896d0d462a5a007c1f903b21ebc32e81f305fa07f40bd800f077a0e5c0518243038206bc056832d030227e2056c1811435003e2fb85f103b207cc3d7879d040219743bc817b0872009c18f835d06c6045410b800f015a288c4f2820d122d003e0148015003a009c55b89fd041a003a10bcaa713f224ac106c12d088102b62fb80ad040f063449b40ad87161bec7e288a3114a25944288767022e02b42a6890503de059a100c77915a62b3c5158abf155e1aa47e288a510a2080413d831f06c60c54291893e84030e5c0c0897083f3076417e817b03f107f60bd81fc83e7076417e817b03e607f633481f98022005c4d58ad283e707640bd880703de12fc2f885f907aa0f443e081f30cee1e740fbc3cf003a3b2477088e91f9626e44dd89c71346168431a8e6e83e707641ea83d10f82194432341ef803a10c47d084af1d4619443298f0100150766030865102f6007421881d91f4212bc75141e783c21bca0ecc0610cd205ec6a041bd87663e820bdc17b05020184335817b050201843378277086200740de406180c2004452541c98022005c56941c79e6a082c88841bd9f4235ca0dcc015003a1ce403441af929a0cb44a441a7802a061e00e8fff131d05ee00a801d1f9200741e780150e1105de0cb8a4a82eb076420141718746255a0b7c77d057d058e35690428273112c117412b85e61ba2087c3cd021d02660178098822f1df409c41138d5a0cf2088c7a911fd042e22882ac81f71af41c740f9881e171207ac39921bd004638c80108197113421040c7805e43d205dc413092902de20a85b88167049c0954099846e441a02dc4630a05008622591048033112c4e240118ace00a400e80110032008445c86dd07320f9c03c80b305fe04a402d863f03de28e202dc0110ace006401088b90dba02cc17f89ab00f202640948399207e0c7c02d83e707aa0f3c2dd87710d1602dc3c3898d143626d44e9821d1f9e34b441286670cda1fc42e1843d153d02de2b380190042004445c80b305fe26ac1cc903f00b626fc511819506be01d449e40b38022159c00c8021016e22e202ecfcb1369016e00885670032008445c8399087210a400a802704fe420c1df89ab078624f42a382ff069e02f408a8fa8804301742738011002e016c05d890100420f0c06383510165031e00b801100b602ec480805d08ee008406583c3063e002c515838902e224fc1af8a0b01ea0e5409480c7058e3c0413140f5938e24044f1821d0ab2136404e8a868197420c059c171127d016e0088015003a02cc02e84770032004400b8acf120225c4010839707860f1418f82fd05ea268450580cb00b617bc44c81b1157d032e00b80c7030a24fa063c01700220f1417e89a105960f0c03c843b087210a4014801507a634e4505908306a2271c0e58717035a18c42d4825c8177004405bc015003a02ce1f380648133007421882ff20f1017600c8011002e002c21d83d507a201e424d82fd05020f9c3e081a7078a2b3c56389e3072e0e4c0d786d30d5207744b88a2b013207d43678a0b05d214d402e409985020bf410085f10b7a0a3202ec4dd1201006600c84e500b9023e0f3899112f206cc4b9405d8226006600880170ace10e421480150862009c00c805d05220264557808f09d6137c48084d30a822a1c060809d0ac6147c2ba8dea8133005400e83e700d2005400e873880bb006400883010252002c00e843100ba26ac7d088c880bb005c505805d0bea261a00cc011002a00741fe801900ba0f9c034405d838601e436d8011002e002c21d843903ea282c36080c7047900661fe8011060204a40e180170016006424183d903ea275c1cc89ab07ce0f0413f8991063e01744dc401987fa004418081290386005c005801909c607d44e7839913560f9c1e0827f130a0c7c4d8805d85ca05da00cc011002e006414883fd038601e418086db00160f5401480150d161b040fa839913560f9c05b877104fe196c0e889850c46079c735401987fa004400a801d02f500460308011003228ec037819311c5006600880610027136c519818700150046030801113d21ad41428017149e159c1e983d1148e1e1c1748a3b00ba2384507832d002628dc00c84c309a2254426282d511c628cc3ba8f0d1042190c37e88090d021d52009c56700c2005c527801113d21ad452382e90f0e28ec02e88e1141e0cb437f80b30132209c07d864301e61d541c38013137902660598061148e159c00b8a4f002227a435a82e90f0e28ec02e88e1141e0cb404c86910016254426e8a3307b228fc0fb86fd07de22043f986e88167159c0308017149e00444f486b5148e0ba43c38a3b00ba2384507832d0bba026623b84cd0b1628dc28e84e709b2238c519809d1042410c42e881080bb01842b38a470f0e28ec00889e905d21ad41428017149e15342ad855f146e25440658099141e0cb402e88e301661a4407a887f017503d60308a4705d2218c54488210177136451940b380c2291c14282e90132283c0598869115a2ac2059c061148e032c3698017149e12ec1f78a430a6a18fc0fe40998196018452386d30ace005c52783d507a6) (ReplayFast.packedGroup 6 0x13ba0e1c1f1001e00a400a8757201a199c0e5808f1b4506b60f8843900520054013835306ca04540e5808f1b25069e80681cb011e242c72b822d1c7905de00787a7034e003c1b3802702ee0bfc69483c1072627620bbc177019d069e00a80271261061e00a80cf03e2061a0bdc0cf001e023c0bb82ff03e2244c48b890b126e04a4667890f120e20241c3821d1006094a0bbc1f1131d023e0f88029002a072c1ea83cf011e1b140b7c62b0b9503ae0f881b8819f03ac1ea83d10f82033c3bc8647001e033c075828105fa1de40bb816f05ae0f120bbc5f10c5619ca0b7c0cf01d61de4007817706c205ba0bbc2810ef20f0a0b7c28100f2002c0078029002a0d9421f81d30ce63f2c2fc89b907b226ba075c00f07aa0f4c07589a10dba1c1407a807902de1a944c986bd0d92228c4cc8ab112f105be31987050dba0f541e980791efa18fc3528975132a1b140ee8911132103ae00780cf01d6069c4c6410780f2002c007801d08623e8413c83c3196210fc78040eb8ef2002c3c08999038603ec4c885f507b22602068ca9f154e27e43558182819f003c3d38566815b0ef44a2806185fa263a007c015003a003c034806500c21de405684e709c213ac07584d5019e26244c68999130a06b40c4898c819f003c3478015003a01a403284eb09c2139c05680610ef203443d885d9020e29fc53d86a9019d041e007868f002a0074032806909ce13ac03080d10f62176405687790d66041c0bb8197019e290a083c0d1001e005400e806500d213ac27380d5954e065c52340d1801e005400e806500d2135407580f109d6139c05680610ef205ec3ce800d01aa072406884390862158c17886e7114622943de8851020e07644fa816f1415041e21c84310ac62a2c55782cf12be0e5c30c83bd01e60c7c55283af1436041c49541d9868a15940ec8a17124e0e4c1a8894483b33eec133816f12e228ac49f81070c3107260078015003a019403484e708721354030879d01d6003407884eb09c210a47c58419015a1de40bd8a7314de29fc54389f10a9e407c451896521422ae41be8a15077a0d4476d81ff124506b63ce800d134225e40b788a3203d06260cb897e82ef003c3478015003a019403484e709d601843d885d90ef2033c55140d1801e005400e806500d2139c21c84eb09c201842148f8b083202b40bd8aa70a3e3b6a067c2f103b6033c0fd40ad801e005400e806500d2139c55581771556003c4ce80610ef2005400e806502f61e743d682ff15a62b2c0568189077a0c7c0e480d1001a281c80f88a3114a25945448ab9199e289c0d6834f13850726555818112d9062655580610f3a2b4c056817b0872007421884af072e15a46a24061801e005400e806502f601840e482ff135502b62a685530a9e25b406d8a9680c7168477840179de216847674011954e26944e9400f801e0764031800f00220644525401187ce003c0088a9703b201e41ea83d315a6005c3bc80ad14960e140c48acb0db6139426f84eb0dda2aac54188fd0d4a153c06486f910fe09643b3418994962b4c00b86e303121ec2056c00f15a6005c0ec87af1556064c031c06311f900460ec800f09aa133447e81931555003e008800f0b1202b20c7ca3b02fe257a0c1c2e9053a407a06dc3d307a2036c261417185e60bb452340d58d6a1aa450140ad801e10a42188254801f003c0ec806301aa02b4008817b03be1eac26684d902e2060c51b41718df600443bc83d507a21f041c2819102fe23d447c88d305de1aa437388a312ca05c47c688d90c66078447841838df600443bc81f10f9e291c4718a330d52063c2a88185114622ac04b809d1236259443d89e902e20bdc8549097139618e44d68a3f0352163c0c141df83b2018c06a81ee83b3003c0bd8cbb00f2003c0bd8015003a10c46a3811787623e8206ac0d5002a00740bd806700f210c408b84bf00fa32c41814117803a05ec00784310bd503560bd82fd00221eb43d7800f00c6007421880d5095e01e47d0807d0d4618e40d484f103b2045c0bd82fd00221eb43d7800f00c6007421880d5095e01e47d0807d0d4618e40d484f103b202b40f087790d52064c475854f03be00443bc89651572413446f8633073507660088779154e23bc35482f30dce22945448185077a24ac18f8a9d053227e206ac3cf001e0f4403180110f5e1eb417e80ad0df61de41ea87c100f205ec06a8aa3154e23bc35482f30dce228c4c9896502e2274c0f0839504d618cc3258f8d057a0e44488895f153e1a8c7d784f081ab0f4403183d50f8203540c988f481ab018c056807902f6035403180110f5a045e0c988f881ab0bf40c986a900221de406a86fb00221de408b88d302e223640f386a30c6623ac2a7876282e318d47dc40ad815a003c0bd8d46815b05ec0568431003a3e8403c801519620ec2056c17b001e02b4218801d1f4207840b881d883df07bc0c88193147507be471819711dd07660318a4f0383064448040ad886200747d0807d002201e40f883d105fa1ebc3ce86a3155e1f5454d80ad14d6018c0d7c193120102b61f78f3c801f076405680110f3a194432e800f072617e417e81fd0be20f541e887c102f606bc48481f7069e0e4c1de41af815a004432e817b03dd02b60ec800f0be217dc1ea83d10f8205ec5628acb157607e43bc86510f3a)) (q (ReplayFast.packedGroup 6 0x3c3d28011804e003c00880230ace1e8452380270022008c2b380c313d21abc174800f00ba1ccc39f8a3b08720f541e9843107a201e43ca86a5149e1b8436f8915146e01d45218ce1019e1b9c1f788a3145e259427080bf040a02f45074023804e004402e800f07aa0f4c3bc808f00f209bc011829b148e1c143cf8f7d13161b1c36489cb147e28cc4f4805912fe06c434c40598022009c3bc800f00f2008c14d879f07aa017404783d304de1c144c58a3f0d9227a45238f7d139628ec1e887c11486077455888a313262444319882f0169008e3bc80270022003c405806e802303441d580d1004e023c02e800f087610a41ea8029002a0f4c011843100c214f40f7819702fe2a5403c89f912be09bc3a481550426286c008898d04fa01644da86c503a6327a068c05d001e0f541e985670e7e1ccc03c86a501a214f4030c18b00c1034602e82050ace030c007843908621b8416e82d70db61b7448a819713f229cc5578a8b154e0b8c80f83a11146257c3de8155143605a4190830e819f009c0f740c3801e0174399873f0e8e0f541e982890d4a0b2c21b80c3094240aa061c43908522a543dd40bf8e060e2c3ae82690ece03444a840bd82aa02d60c0895080bb017400780b5017a030c36286bd0d92033c05f8566819f07c4013800f0ef20a6c7be8283201a0c7c0cb8a47147e04044f440c3817a01e402e800f0f3e02fc013856701d60a6a05fc0050cd619bc6b940bd816a017401380bd0312016603c800f0f3e009c1ea83cf07a209f413b880b0f820a6c02c85670cde199433585c3041640544dc89a31376271c31a81c71ecd02f602e8027001e00a400a86c50d7a1b2405e8a47147e25fc4f4827d135a074c0d9889904ba0c7c33586610ead02f60cb80b580ba009c0078029002a00742188a3b017e07bc0c5892b02aa2a5405a8a1b13f200444c6827d04ee202c4da8fa113a602f410e86c51a5a2a7c0e9866d03660972008c0271476003c0f88011037202f60138a3b154e02f43bb887c802329cc35d86c50d7a2a7c0d88aa7066a004413989b4817f009c0c740ad87aa0f3c0b7405d804e003c02e80ad00f21e7c061829a80df005400e806f00c902b62b380ad001e1e8405f40ad80ba033c056856681a3153406d8074819f1b8c05e40ad801e02b401381ef016a2a543bc80cf032e28cc4f481810d5a0ba480f8951114a05545448a0f01a2052c04b8183206606a4120832881a3009c007831f06de1d146678e8f1359033e007802703de2a5451d89f902fe407c4af88af02aa20dc43e8a1a80bb02b4013800f0d4e1b1435e86c9017e01743bc87410e7a052c04b80cf032e2a7c4fc80d1035206cc12589b4819f28fc4f48183035206cc12589ac817f009c06a405d801e009c2b3800b0d921b1436380ad0052005405f8a3b0756084c1b7874b03a6017205fc0270f1a15dc5198a3f07b2078c51740ad804e02b451d818b125502f6013800f03560a6a056c027032e063448d408f8db61b7414d4075946e153c5274061832e24aa013c02700ea003c3d383c2804f02b416682d7002a0184047800f07aa0f3c1e9802706c20d9413780cf0d8e12b407780bc815b01d4030800f08720f541e98027015a0d4c1b28115017e0f1416582c301f603d41378fa9121502b603a80ac81f700540138a3481eb0d941b082cb05fa10fc7bc8fca80eb003c03a87a907721e64030808f087210c401380fb125629cc0c2817311de03d44af40fb831a023c030892300ea0ee400787a90f3210e4218802703260604467890501eb132c2b1901d0c3101d6030800f00f203d4363879f00ea03ec0c6893e81f701d414085670f0206e403a8061040d01d6030827f01f624ac03a89b481f7018400783cf005200541e9827f050203d429b86c7095a231c1b08885153103d6030827f011e033e4918075136101860078015003a0d9c05f807900c20444083903f019d018605f807900c2003c1b3808f002a0074539853d016a1d5c08380cf93de0f0205fc7a7001d01860078367019e03ec03080bf0785018607d800f06ce023c03086670cb61e9c07a812880c3018407d80cf001e02fe3cc81ae80c3003c03c80bf020e033c1b380610781041e1b3843b087210a41ea802308620b5c1c983970e9238da05fc0fb001e0d9c0478107017e0ed41cc81298eae14f45434107819e018205fc0fb019e003c1b3808f003a10c41e08799131e2a1c13a86c7017e3e8409440fb801e0d9c07d853d02921e9c0834129853e35ca083c6c7017e2a741b384390ace0f0c212896f0f021c2c1808195144503ee04780cf0326239a067c00f06ce023c54a80b513e2033c54380fb1a52041a067c799208102d605a80ce81f71de43d18a7f203e228c4b280fb020f06044ac40fb82aa285455c854d0a9e036c53740cf8d8e02fa061c80b037102fe1e783d30a7a12b2047c0cf03e2005400e808f001e02fc54a8064817f003c04790270906005401380bf01ce0032047c187019e120c0078439002a009c0bb8205018603ec0478fa9067613ba047c7a70016121c0f88029002a244c04e88cf05fe04a448781a703e200a400a835306ca245c0e5808f1216087471e40fb801e1e9c00a8483004e05dc0618187040a10a40678431035a041c23c81c3063e0d4c1b2817b0bea03ea083c00f0f4e041c68241ad835a) (ReplayFast.packedGroup 6 0x884546810f00b6094405240038fc61f843d987c70006401a09acd05090e357a080c5fd08da20641e58d5c819f02d411d857b019e015c076c6691a8d033e6a2846308a618cc3bc87610b0a15d406781671a2a054c0768b911a0212840be40cf8b0a114c0d58d01025a033c81887750b661dbc86690ff058a1a2c10982b10201033e5b781410786027c61540b5816a350c76d8cb310363b2c03c841902c243f401e8dbf1c9604b40678ee90bfa08d42d088ec819f3b6c32f8ee6816b00146b7866d016900461e58010819305fc03a8e1e8117022c400409382de061a026c0ef0b2e00ec046804d0126062409e80ce8127057c28b8d130269007e147801f0126146406441af845a3a1a0c7d1290832161425090e90866202c0c740bf88b6050c05f874f0a1d06b627d8a3c8357114c30540ed8aea03b20d3c4971191065624387ff10e205ea0c7c4530a8102462cc80910395063608883fd02a903fe09880fe831304f414541878eae0f0c02b809f138106161e187571699056637a84f6829311a42c840e780e6144403740c18616028a020c14301820a9411c8e7309560c6455e80e70081011603a8044826b145c84c8f40808b01140a44127824e04d2005c1590015060e32680ea824b121c092417f80ea1d420bed0310ede1c3c2a0408b9206022a09dc44d027505ee299841f0a59056622a80ea809b13040ac804c819f0a844a94041854a01040a180ce82df084c0b7805681af04f406b4177815a05040ae817120c1025e238809681b303640bac66b1af105ce49c886d0c2505c61848e76819b0b6406640038006419a07dc3170e2603ea06bc2a50632344c2d68abd01ae0b7a043c5170c01019601e808700c905be39187251dd105b633d80eb0cf105a609b872111b6031c3e384230a51059622b83ff2079058e21381559962025a0a4c7590b8e17041f44135845a05f2028c13711b63e6c02840fb81f61734039806e80a31114028412b85d21b92088c4490221049601b812482532ffc5e8877f17f9045e28984ec822b00f41de894519d1044e1d28014822300cc2ca41078b0e1a54627877f184d04060808831184104060808339065a3072080cc15064e305a07ac12f01e903ee38a831681eb11143ff887100a103ae07586491dbd03ae00286491ae5039617f806c81b72e8c7b68fde81ab00c40178da881a31a7434584ac819f09bc35282df06220de2064ce3500dd030611c80c08187116c52c40c193f6050c152910a817f1d3c0a1823f054a0de41bd8393063902f62858498816318240584019824213fc00c40b7852e04d401440b5800a35f2058c51500dd02b623883da8157331c12380b68153066c01540a58a023e9204fc0570756084a04ec50b08e201ba04dcd33000a3a3204bc04b022d023e209803f094a03bc45f806d0fba0714060400b8016181203dc00b20b901d6005870680df002c2214061801602aa015c00b0055017627185fa80b3012c87b4051890e14aa01ac40720d6275407c85e509960142014c0a900020292013c45b126a1d3c84a402387b200e200ec00b03d207b401540158016279c386877280271b8425c4011888a00d2007c2e50d05002e00980230ace0044007800b002a139426c8028802b004400a801d03ca002c00980230ace00440078027005329fc3c18a87016205fc4ac402782ca0042005c4830026008c00585670022009c01484e900b201740fa878314c20f6455b405d804e003c0088013016205b4008800f0162120c011800b004e01640da801280b3003c3628059003a23a405640298bba009e009801109ca139c01382ed05de23e2013c013001e009c01486c5032223ca014c0130046159c00783d5079e00a43c18ab70c5617bc2e1402980f2003c3cf80290bde2afa014c079001e1e7c02c8abe804f1adc0098011001e009c014809f013a233c47c872b0dd2235c4528a89042900a601380970b3200440078029002a017450188f90d92026c49b872b06da10dc15a82f7039d017600980230ace1e0c02e81910025017603c800f11ba01ec4804027802601e4007802700ba01843cf86c903222372030c0230ace004c3c181c080bb017400940278026009c02ec19111f1009e35b80130046159c37488a515120eac15c40138046002c0088027001e004c523805d0d4e1b1c36286c9146628fc4f483d905d228bc23b84cd09ce1ba451b88e3114a032404e900112f6058c2a6851d0b15017601380230022004c523805d00c217bc51f86ab0bf225fc17885e9148601e4007879f149e159c26c84cd09ce1ba45198a3711c6228c064899312f61d842e9406180ba009c01180110026291c005800f079e0f4c517806112fe17c451f83d9146614dc25684c509ba025c51b88e3019205c47fa883e80c3009c02e80611486008c0088013148e003c1e783d303e20bc42fd80ad03523fdc3fa87f70fb222bc0898a330a6e12b426284dd012e28dc07288e280c3009c01180110026291c1ea83d1056e1f042f189cb12fe05d451f405d804e01e4007879f149e016451f805d004e008c0088013148e1aac3698567002a007426c8a33099a139c51b88e300ca11ec0648171025607c44bd88a30f9e1d843af89930b1e0aec44d405d804e016451f80230016004400783cf07a6007451783d9146614dc43084ac80b3003c1ea8a4c8047))) (q (q (ReplayFast.packedGroup 6 0x9a020c13100ca0c7c02e804102890176001831f035200141208003000a017418f81a9004e0cc40308b0e80cb000c002805d026201cc0328eda80e7009c241800300960a54430803907fa0442032c027090604ec3e38f9910761f143e68011004e120c001804b007e0edc20987e901be02dc63b80971bc101060988003000a29b40208061852e36f202ec31f096501060d4831f04660904013849f056a2c3c29c8bbb032606040cb8ad516fe2edc0ad89448023000c0208039000a36f40088edd02e63a1a008c82b0021016e108805d174501060208038802300e400880418006001423f80eb1dc500460088d17000a382a008c003000a36f4001800500723a1c31980110906000c23f80050082057c76b40418c0600dc27f84450796118408780410fca05e45684049889611b2020c4ff04c21baa01ccec9000a357a013c0390006001400880eb08fe3b22008c003000a3a1c01c8003000a00447648ee3079611fc22480330c06010476e8463004e030c705811d1fda42243e18dbd00ee02fc1148e48804f000c00280411dc60044001800500723b2423f84490796180c76e8033014604c411680770f863fb470580271b7a118c40c850109f21f1c3f387c50f9a016c3e4884d112e32bc655849100ae027c2ba876102da18ec31b878f0f221074128824f0b9e1c7c1fc8ed70092174444d887711461ed455880e3068e028410181988083000c01c80051d9200cc224804b08e20104051822d026201dc3e487c30f663dfc0308fab1c15018610f8e55024d0106008800300720014764847f08b60d22008c039082204f400880098006012c0028ec91dc604cc01982290c0601dc3e487c30f6624e41108edd049a11c464e80831dae05340048040802304f400180050072104403c8ec91c923b8c09983cb08fe180c0398e0b0166028c0328edd08c605cc00883f31b7a1c641848d1b054a03bc22e80c500c1019627f86030796000c0028cb100f2012c2388c9d1dae118408788190fa21f944368125020a12bc6de80ef00c901ce00180051dc6180c01c8ec900660f2c09e81330822012c0798073014608b406580771dba01043e480ad010e1ecc0b84073800600e40028ec91dc6392409e804b1f2636f40b98fab1db901ae415800280c3000c002804b19620192020c003000a3b740ae8e0a8073000c1db803f000a104c0b183e28053000c0028cb0804b04b408e8d9a800735040018d750cc235ca003c76108c615d40744003889e036469180d700061f248908077000e00cc6af400781b2348c00187c9089e011c0478d048007036469180d7041620b489080410b32000c4cb8f7104720a44051834b02e9000e03980d91a46000c89080410b3234b4682844f008e1f1c7cc87c50f9a00bc3d9806101ae082c003802503360894184806b0dd600a468b8291039a08e4051832d011a02146af872d0071023628e853102963af2042cd231ade0f5c6b94073a24201042cc8483004622fc6af406b81b2348c01e820b01be05dc035400781b2348c0019121008216646968d05089e011c3e287cd0f863dfc017882d0f66035c01e820b1412074411c82910146001c01580731a2e0224185811b20ee0282003c0031a0a113c89080470f8a1f340208599005e036469180d7007a082c04287f9014e037c003806b1ade104c09a40418006341406c8d2300c2035c476400781b2348c06f8f6b07fa23240b340038ad6036469180610416113c8908003014616042cc861c800715ac89080031ade04e469640038f66023468b882d01b2348c03080d704163194630800705aa0b4c0578d2d008202a488e8d7101460c2c001822301fe03f41268d79029a0eec2be876b074e09b47d889b2815f142c6b88d2d0153023468b80d91a46018406b820b0082447405780a2800f1ecc0468d1701b2348c03080d70152001c0a1850b014635c469680af823e0c2c00140618bfe34b2003c7b3011a345c06c8d23000e010469640078152050c05187b3011a345c416856b01b2348c06b820b089e31946318c5f18c234b42e6830b00063f1c11280ff01fa35c4003819f034235e40a781510afa040c28385090182018452082e10546207c7b886870b321c9c310406181b2348c01e844f00c200ac7b580af07fa059421740c183022862054c7b3011a345c41680d91a46035c1058d2d0bfe010488e80a30b9a0c2c0018fc701fe03f46b88d790afa060459d404184163194630819b034a089402080c0811b0364691803d18ca31840398511027e3ed404685ad1a5a0c2484e8a410bfe08c4054822481af3194630812d023a04c40998d051a2e028c6b785110472035a06cc17d01b2357c0bb8031046a113c6328c610f9221040238077156a341408c811d0266120c1078d171ade252c28885ac82fb03646af844f1a5a15ac2d084a881b303644cf8d6e82eb05d46b940d9846a00c409990670f9215ac6b9817d01b235da0bec6551ae505de1fe88c90826357a0b3c99f1abd057e2048c9d01d605cc6b8800520bd04f605a8f48814b030c7438229014a1ecc3e4849d1d9211240238a6d1b7902967438229033a180c6a0804b0186120c1d6831f01e62a340bb83091f6a36f426280a5093a3b22052c12d1d0e08a46a08cab079611240708111008e167c2d183fd0f861f2c5a38e871dae32bc76e819d0452) (ReplayFast.packedGroup 6 0xfe616877d185d00de00d8244806b000c01f804b08a203e4091901880670b247d14031800615fc020402f821a0252011c00300a6055c03e400580060014001857f008e000c01788390046042c2bf8079020a11c47d48033078e012c494906522461064257891900620c0c0f0821b05ee0bf427a8305097a158427b88b501a2402c3d8816f013e0612018c0030832419403c806d01e228e412f81d71f960914018867315ea03dc20187ad08ca003459a4033800600bc41c8fa90046000c2bf841710ce24643348079020a11c402584af144a01b407883c51f96091407b40319f96091458d402f828e37f40014023800615fc03c804b12524194891803d08322464646401b800a000a008c23b0005001e0388003800e00440118031053e000c39080371a91000e0088133006e001c0018023053e00c43bc841700221474019802f08ce15fc00d804d0125006e01b800700460a7c6a48035000e008c14f8031002234542bb8c99036e006a019c037006a00cc0038023053e00c4008844d128221d43e581b700ee006c6a440378006197c01140358006001c011829f006d00c60118007053e00c402b40239a8e000c01186671b11008e0018011006a363439080070086358c01981330aee351c0118d32806f010c69e4035800619bc6a3401b846a347a008c01b000e063c0014007800e004400dc003006a016a008c01b00ba004200dc01b006301cc001401b806201ec00d80370036362400d87211b1900de03f85b11b1a358c2bb8137090e05ec43787cd1b12121c01b84450b3204dc0b48d47044e082203fc07f0aee363203fc137032a358a03dc01b1a1500c6008810b0005006e00d8003006219b46a440318cbe000a00dc01b000604dc018866901f2275433684830b32000c32980570116352a018c00300f6000c22f801b0006106c09b8487043220044378875107a1f2c3ff88db0b32089c33687291a3d006e680866d0005004600d80030cb6004200dc0110006194c6a34011800e016c0178011006201fc00d80030cde35a46b3846309f611340418d650bfa0084063886d046a040453e8d208037020c09b84fb11920ff4042803d041624b403680df0036089c2b98050810b000c27d857301ea19b42d8407f806200bc0088d03000619bc6888d0f0cce069c6864031805e00446808d3d1a9605cc695402f9a8a000c3368d808023001c00180111af634240178d8501f227542418599025e35143378d870116199c6c1402f8022000c32d8d448023001c01780110062001c03f40358cb6350a018c003006a35aa008c02f0006004401a80031a7e19b46b6402f800e00c4017807f9a86196c001402f8062004603f84830006196c0c18d49002200ba018c07f0906001c018805b079a113441d886d0cfe02146c785ff1a6d021641d886d089a434c7f18d348063000c228840d007e0f9400385bf0b6a016c12e844d0b6a120c0188133107621d43e580770452026a03fc0f90005001e0038d010006001c3368d0a800f01fc0018585010e0214337866d0cb604b400184531b1636246c08d8d0aea001c3b080991a32355c0a090ff20622dba042c003083214740a48084810f000c28e818301061064042c003019e352a041c667000501fe06e800280b308c402c407b80e6015c3368d8c80e719bc076402f9a82010c680802f11b501ae164847d09e9008e2ff8231210e1f243e3856b1f32008a032c46303590186038846b00dd008e225817b0046188202ec94f0005016e05a8d7e80b317fc879404f8d7a1d42023c46b0859010622385bb052500be1188d2a805304a45eb8785181100561d180148037006c0488996804f1b1c0bf40258d42414a004c02500d6011c02080270906000c002800908fe3f2c01c899f094a04f442480d5089a01dc76e80118f8e3e6441d4009804a011c0208011014600a401c8449000600147718e491d0e0294004813c8053009402080270906000c00283b7133e04f42268029017611bc76e8e871dae20ec4368ee30c0619fa012c0470082009c017813d133e128401c80250066013c4cf8039004e12842418003000a11247058e491b7a3b74044850502a61cd444e87df0f9a20f405381b307bd013e020802f027a000c4cf803908fe116c013807108e215e402e850b0162181c48a8248805f000c00280791c16013c76e8471005e000c0028041008e392422680091d0d013e0018005089a009c2418e1b011236f448e8ede808f000c025800521f10106001800501d611cc23f804f007200be01f841302a9007685d8ee0802301040088061004e12840228003000a04c4658803d00f6009c2418071003a11c405e81af031a00e200ec003000a36f40018005063e011476e8059007211241e580eb1dc6118c017845b026232c401e807b004e120c038804b035e3a1c301811101c242241fe8599008e382c3e287cd0926127c71a80e708de3b7c5d1821100b6036c06f81d10ff200748724059893a009a022c003004e11fc24e80388023010403080110006001402c8ede80230104030806500060c7c098814b008a00e423f80eb002204f2022c00300960014013831f0156311c1238cb10cea00f403d80710096001418f847300fe12bc1f08115008a03ec5898b1f064e2c42032c003000a06ba030c003000a392202ec0710139010603280410942)) (q (ReplayFast.packedGroup 6 0x3c601400b801e002a011c00f1801005600a800f17f100660098009006d005e0788002801f004c004801b0031000e00980090006007c00d8015001e005a009c00f0026001a00fc025000d006e0138006802b006c0034005802a0012001c003000b001c01380290056007c011800f000a00ca004c009000d00a60258028803f012c00f40098cc6002200bc0170011004e009800880230044033402b814a0022011c4190011005600a80228053005405340278cd20022012c6570011002e0058bd2803300641e3401f802a017200dc5890011005602680088017002400580070cc6005200bc0110832029401a90090c720c1401284f720d601aa00ac015000e16243348035078e065c00e803717f2005c12e4015800e004e0088079006a162420c80530d121a5c2568012800f015c0088009000e005400e865f003602cc000800f0306025c04d809502e6021a00dc009000e253c00e4015807a005400382270012013400e81830086010400d4015807a00240268007003a060c00a8009009a001c00e84550b5e16f402a82db034600ac00f8009015e0b6c22a8079009a033408b862500dd006e0c1801580960302007c00b0011001e0048007001710640144007800e002403c804d0ef2003c002804b014a106402e80a7002a00b400d805300c600f416d86db0072012401f81bb004e11d4005402d80d200b407240278096017c0178570803700440048007009a00dc22a865f030600c42b7862900de13e4033800100a2021a00ac079009a1b7400a805308aa00da007c7790012001c03c862f001e014c01b400f80221a243498750800b00440028008800f00240268779004e0044004804d00961de4003805b083200a400286430035001e00780071642062c5ec400780121064003802981de00ec024400780220024026804b00ba052c0a38109008a00440048779001e00a45ff804b00b611d403086270c7a001a022c0790a363bec36d8053037d00a60cb8bd8801f003c004804d0ef2009e03482ff005a4022007c0090ef2003c02280470a8a013c3c18029004e01e4026804b014a017402c80b106050166023819115b1009e0088475006a12d40238c0117c2013432f802717d60f64000404f8022003c00480350ef2011c2a284b5008a1d740268bcd17aa1e045e98fad08ea013c32f8027017a2f3c36483d9176e2ac445588470801013e23a80410afe004403c804d0096029402e80a7001600cc0848b13016201642534047808201e436d85f7060a014c03b40458ef217e423b802917a21e043be8bd50eda2f5a014c77f0f0a1e0c5fe880b17f5003e0048419001e1e143bf800900da1de401484e3060e13a45fe8bdd17d205ac2f6800107b22fe2014c0110f061e14026877917c215145fd8475000201d426e881317d60f64600400f80220024026806d01521d7403c8779172a012c0528039014e00ec01e800f0a8a2f543c08fad08ea01d4078881303d62ab45e985fb08ca2eda007c01100120134025805d014a1d7403c80350ef2011c0df81d7176e13a45e880a30efa1154014804f0eae1ff418f800f17a50046008806500890086010800080cb116c0328008806715c4019804900da00f431c4069816e0202016c0b7005900962ed8099004a0562033c0b51ebd007600e80b900ce01e4048805280cf01e4118809300a7013402580a5083200f4029805c80cb1614018400b80c2002c31e809880c700f4108841b00710166025803b00ba0274029c03906060122003c435000d011e36d80468093012c0334039809601a2016c2fd01010086888806300e5006e60990a500e100060008019806a0022000c0390002004404540018072006c00080ab00f5000601c801900360084029808309fe0004042804901123b42000c0191efe006c0a68053010622840008121005a015c0c18ed100b201f2016c6570071008605080388037023401c80a1029a0064425802d00ae0194010808510ea1f2c00d402d805a00e2010c4fb0032212c01080651da2060c04240318832028a00cc0390032015c016c66900fd0066016886d00721de40478ed10032020c018808d09f60082047c0390113197c03f402d8f86006e047803900f202fc05d8089030600b403e812f210e3b42005c04d0016030200bc01b002d000e41580028183006c0de800280c3018400140bf83aa000a003c0070191007600d801c817b001c0bf40638036018a05dc161000502e600d8fca816f095c00140b3803602e2058c01b1975002e0058002815f258400140ad8036251202bc01b00ad02ae20280028153034c00140a7895e000a052d0650005028e80c800280eb001c03a40a19252000a04fc01b135502767d080028133006c339405580aa000a04bc01b1dd9025600d8ef28127006c64a4091803632f2047c01b1951023600d8ecc8117006c7654089803636ea037c00700dd021e00d8dc2810b006c769408380363822040c01b078901fe00d8ece80fb006c742407b80363b1a03bc01b0435012e025800280e7006c727402b800e00aa038c0810005017603e800280b72434001405382ba000a026c46b000500d62078034804f001c01340438006006c0214047860e0d02021c89f132e06f2020c00300aa07844864015800e000c0898015010100fe083803f0f0e1e043c68c30807f00fc3c2878b18b1) (ReplayFast.packedGroup 2 0x900320014005800300020064004800b001e00540138017000e003418f802500462484095400d803e006c008400980120072002c0090026006c0104003800600140064027805202b40014017802e027a003c7ad000d003e0078bbc804b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30022 : (runProg 6 (evenMask 217) (s30022,get4 s30022 0) p30022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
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
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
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
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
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
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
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
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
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
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h16 h52 h68 h70 h80 h85 h108 h120
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u7 := (R u16 (R u8 (R u6 Z355 6) 8) 16)
  have u24 := (R u16 (R u8 (R u6 Z367 6) 8) 16)
  have u40 := (R u16 (R u8 (R u6 Z368 6) 8) 16)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s30022 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3525,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1018 68),Z4458,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R (R (R (R Z1844 u4 4) u40 40) u44 44) u52 52),Z5496,(R (R (R (R Z1844 u4 4) u40 40) u44 44) u52 52),(R (R (R (R Z1844 u4 4) u40 40) u44 44) u52 52)⟩,⟨(R u37 Z2714 37),(R (R Z7324 u40 40) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z350 u72 72),Z3780,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u120 Z1245 120),Z4614,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2112,(R Z6264 u40 40),Z2112,Z2112⟩,⟨(R u57 Z2917 57),Z7565,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4120,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1427 91),Z5081,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2287 37),(R (R Z7041 u7 7) u24 24),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z3117 57),Z7696,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4276,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u27 Z1558 27),Z5213,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 Z2467 108),(R (R Z7163 u7 7) u52 52),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1065 u5 5),Z4502,(R Z1065 u5 5),(R Z1065 u5 5)⟩,⟨(R u37 Z1876 37),Z5691,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2778,(R Z7354 u40 40),Z2778,Z2778⟩⟩,⟨⟨Z480,Z3854,Z480,Z480⟩,⟨Z1345,Z4654,Z1345,Z1345⟩,⟨(R u108 Z2156 108),(R Z6438 u85 85),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2942 121),(R Z7595 u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4154,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1501,Z5101,Z1501,Z1501⟩,⟨Z2342,(R Z7085 u7 7),Z2342,Z2342⟩,⟨Z3172,(R (R Z7744 u40 40) u52 52),Z3172,Z3172⟩⟩,⟨⟨(R u1 Z849 1),Z4312,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u91 Z1596 91),Z5326,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2560,Z7185,Z2560,Z2560⟩,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1142 u70 70) u85 85),Z4534,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u101 Z1903 101),Z5801,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2839 120),(R Z7498 u85 85),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z509,Z3881,Z509,Z509⟩,⟨(R u27 Z1377 27),Z4698,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2203 108),(R Z6492 u24 24),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2975 121),(R Z7638 u24 24),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z707,Z4194,Z707,Z707⟩,⟨Z1517,Z5136,Z1517,Z1517⟩,⟨Z2376,(R (R (R Z7110 u7 7) u24 24) u40 40),Z2376,Z2376⟩,⟨Z3197,(R Z7774 u40 40),Z3197,Z3197⟩⟩,⟨⟨Z920,Z4362,Z920,Z920⟩,⟨(R Z1655 u80 80),Z5443,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2587,(R Z7233 u24 24),Z2587,Z2587⟩,Z3341⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3716,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨Z1194,Z4580,Z1194,Z1194⟩,⟨(R u37 Z1970 37),(R (R Z6138 u7 7) u40 40),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2898 120),(R Z7527 u52 52),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u16 Z566 16),Z4078,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1394,Z5057,Z1394,Z1394⟩,⟨(R u108 Z2264 108),Z6584,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7664 u24 24) u40 40),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z768,Z4230,Z768,Z768⟩,⟨Z1539,Z5165,Z1539,Z1539⟩,⟨Z2427,(R Z7131 u7 7),Z2427,Z2427⟩,⟨Z3219,(R Z7839 u52 52),Z3219,Z3219⟩⟩,⟨⟨(R u91 Z967 91),Z4418,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1749,Z5470,Z1749,Z1749⟩,⟨Z2646,(R Z7267 u40 40),Z2646,Z2646⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3563,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1026,Z4466,Z1026,Z1026⟩,⟨(R u108 (R u68 Z1853 68) 108),Z5508,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R u101 Z2734 101),(R Z7333 u24 24),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u1 Z411 1),Z3789,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4622,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2138 u44 44),(R Z6370 u40 40),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2930 121),(R (R Z7572 u24 24) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z648,Z4130,Z648,Z648⟩,⟨Z1447,Z5086,Z1447,Z1447⟩,⟨(R u37 Z2296 37),(R Z7048 u7 7),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3137 121),(R (R Z7708 u40 40) u52 52),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z790 16),Z4284,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u27 Z1565 27),Z5219,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u108 Z2478 108),(R (R Z7167 u7 7) u52 52),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3277⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3596,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u6 Z1101 6),Z4510,(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨(R u101 Z1890 101),Z5736,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2783 120),(R (R Z7373 u40 40) u52 52),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨Z485,Z3861,Z485,Z485⟩,⟨Z1352,Z4666,Z1352,Z1352⟩,⟨Z2161,(R Z6456 u24 24),Z2161,Z2161⟩,⟨(R u57 Z2947 57),(R (R (R Z7608 u40 40) u52 52) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u6 Z680 6),Z4162,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1505,Z5108,Z1505,Z1505⟩,⟨Z2350,(R Z7094 u7 7),Z2350,Z2350⟩,⟨Z3178,(R Z7755 u52 52),Z3178,Z3178⟩⟩,⟨⟨Z883,Z4324,Z883,Z883⟩,⟨Z1606,Z5388,Z1606,Z1606⟩,⟨Z2568,(R Z7207 u40 40),Z2568,Z2568⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3658,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4546,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u37 (R u6 Z1912 6) 37),Z5836,(R u37 (R u6 Z1912 6) 37),(R u37 (R u6 Z1912 6) 37)⟩,⟨(R u120 Z2886 120),(R (R Z7504 u24 24) u40 40),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3886,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1381 91),Z4722,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2252 108),(R Z6504 u40 40),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2979 121),(R (R Z7644 u24 24) u40 40),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4204,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨Z1524,Z5141,Z1524,Z1524⟩,⟨Z2380,(R (R Z7115 u7 7) u24 24),Z2380,Z2380⟩,⟨Z3201,(R Z7806 u40 40),Z3201,Z3201⟩⟩,⟨⟨Z929,Z4378,Z929,Z929⟩,⟨Z1659,Z5452,Z1659,Z1659⟩,⟨Z2591,(R Z7240 u40 40),Z2591,Z2591⟩,Z3378⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3722,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨(R Z1198 u85 85),Z4587,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1987 101),(R Z6152 u7 7),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u120 Z2902 120),(R Z7541 u40 40),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u108 Z595 108),Z4090,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1398 27),Z5065,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2268 108),(R (R Z6613 u40 40) u52 52),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7675 u24 24),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R Z773 u80 80),Z4244,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1543,Z5173,Z1543,Z1543⟩,⟨Z2432,(R Z7136 u7 7),Z2432,Z2432⟩,⟨Z3237,(R Z7850 u52 52),Z3237,Z3237⟩⟩,⟨⟨(R u91 Z977 91),Z4428,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1763,Z5474,Z1763,Z1763⟩,⟨(R u120 Z2679 120),(R Z7271 u40 40),(R u120 Z2679 120),(R u120 Z2679 120)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3569,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1031 68),Z4476,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u108 Z1858 108),Z5585,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2760,(R Z7341 u24 24),Z2760,Z2760⟩⟩,⟨⟨(R u65 Z443 65),Z3814,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1307,Z4638,Z1307,Z1307⟩,⟨(R Z2143 u44 44),Z6390,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2934 121),(R Z7578 u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z666,Z4138,Z666,Z666⟩,⟨Z1477,Z5090,Z1477,Z1477⟩,⟨(R u101 Z2311 101),(R Z7052 u7 7),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3144 121),Z7720,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4292,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u27 Z1572 27),Z5297,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u57 Z2493 57),(R Z7171 u7 7),(R u57 Z2493 57),(R u57 Z2493 57)⟩,(R Z3289 u56 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3614,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1105 6),Z4518,(R u6 Z1105 6),(R u6 Z1105 6)⟩,⟨(R u101 Z1894 101),Z5752,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2804,Z7385,Z2804,Z2804⟩⟩,⟨⟨Z496,Z3866,Z496,Z496⟩,⟨Z1356,Z4674,Z1356,Z1356⟩,⟨Z2181,(R (R Z6464 u24 24) u40 40),Z2181,Z2181⟩,⟨(R u57 Z2951 57),(R (R Z7619 u52 52) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 (R u6 Z685 6) 16),Z4170,(R u16 (R u6 Z685 6) 16),(R u16 (R u6 Z685 6) 16)⟩,⟨Z1509,Z5113,Z1509,Z1509⟩,⟨Z2354,(R (R Z7102 u7 7) u85 85),Z2354,Z2354⟩,⟨Z3183,Z7762,Z3183,Z3183⟩⟩,⟨⟨Z898,Z4336,Z898,Z898⟩,⟨Z1634,Z5429,Z1634,Z1634⟩,⟨Z2577,(R Z7216 u85 85),Z2577,Z2577⟩,Z3313⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3668,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1163,Z4556,Z1163,Z1163⟩,⟨(R u101 Z1932 101),Z5851,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u120 Z2890 120),(R Z7511 u24 24),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u91 Z544 91),Z4054,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1385 91),Z4730,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2256 108),(R Z6538 u40 40),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z2998,(R Z7649 u24 24),Z2998,Z2998⟩⟩,⟨⟨(R u16 Z727 16),Z4212,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1529,Z5150,Z1529,Z1529⟩,⟨Z2389,(R (R Z7120 u7 7) u40 40),Z2389,Z2389⟩,⟨Z3205,(R Z7810 u40 40),Z3205,Z3205⟩⟩,⟨⟨Z933,Z4394,Z933,Z933⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5457,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2606,(R Z7249 u40 40),Z2606,Z2606⟩,Z3420⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3746,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1229,Z4594,Z1229,Z1229⟩,⟨(R u101 Z1999 101),Z6190,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 Z2906 120),(R Z7545 u40 40),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z4098,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u27 Z1403 27),Z5071,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2272 108),(R Z6618 u40 40),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u108 Z3094 108),(R (R Z7682 u24 24) u52 52),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u16 Z778 16),Z4252,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1547,Z5180,Z1547,Z1547⟩,⟨Z2438,(R (R Z7147 u7 7) u40 40),Z2438,Z2438⟩,Z3259⟩,⟨⟨Z989,Z4436,Z989,Z989⟩,⟨Z1775,Z5481,Z1775,Z1775⟩,⟨(R u120 Z2686 120),(R Z7287 u52 52),(R u120 Z2686 120),(R u120 Z2686 120)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1035 68),Z4486,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u108 (R u68 Z1862 68) 108),Z5616,(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨(R Z2774 u56 56),Z7347,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨Z471,Z3830,Z471,Z471⟩,⟨Z1329,Z4646,Z1329,Z1329⟩,⟨Z2148,(R (R Z6418 u40 40) u85 85),Z2148,Z2148⟩,⟨(R u121 Z2938 121),(R (R Z7589 u40 40) u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z671,Z4146,Z671,Z671⟩,⟨Z1496,Z5095,Z1496,Z1496⟩,⟨(R u101 Z2320 101),(R (R Z7064 u7 7) u52 52),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3158,(R Z7737 u52 52),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z800 16),Z4304,(R u16 Z800 16),(R u16 Z800 16)⟩,⟨(R u91 Z1586 91),Z5318,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2541,Z7178,Z2541,Z2541⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1132,Z4526,Z1132,Z1132⟩,⟨(R u101 Z1898 101),Z5778,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2829 u56 56),(R Z7491 u85 85),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z501,Z3875,Z501,Z501⟩,⟨(R u27 Z1365 27),Z4686,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2194 u44 44),(R (R Z6478 u24 24) u52 52),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2955 57),(R (R Z7628 u52 52) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z690,Z4182,Z690,Z690⟩,⟨Z1513,Z5129,Z1513,Z1513⟩,⟨Z2368,(R (R Z7106 u7 7) u85 85),Z2368,Z2368⟩,⟨Z3193,Z7766,Z3193,Z3193⟩⟩,⟨⟨Z908,Z4348,Z908,Z908⟩,⟨Z1647,Z5433,Z1647,Z1647⟩,⟨Z2583,(R Z7227 u24 24),Z2583,Z2583⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3710,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1180,Z4566,Z1180,Z1180⟩,⟨(R u101 Z1937 101),Z5872,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u120 Z2894 120),(R Z7518 u52 52),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u91 Z555 91),Z4068,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1390 91),Z4963,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2260 108),(R Z6556 u52 52),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7659 u24 24),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z763,Z4220,Z763,Z763⟩,⟨Z1535,Z5159,Z1535,Z1535⟩,⟨Z2406,(R Z7125 u7 7),Z2406,Z2406⟩,⟨Z3209,(R Z7815 u40 40),Z3209,Z3209⟩⟩,⟨⟨(R u27 Z941 27),Z4410,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1726,Z5463,Z1726,Z1726⟩,⟨Z2641,Z7255,Z2641,Z2641⟩,Z3437⟩⟩,⟨⟨⟨Z346,Z3752,Z346,Z346⟩,⟨(R u120 Z1236 120),Z4602,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R Z2059 u72 72),(R Z6218 u52 52),(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u120 Z2910 120),Z7558,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z630,Z4112,Z630,Z630⟩,⟨(R u91 Z1423 91),Z5076,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2276,Z6664,Z2276,Z2276⟩,⟨Z3105,Z7688,Z3105,Z3105⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4264,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1551,Z5191,Z1551,Z1551⟩,⟨(R u108 Z2462 108),(R (R Z7151 u7 7) u40 40),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3264⟩,⟨⟨(R (R Z1013 u4 4) u52 52),Z4444,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨Z1814,Z5488,Z1814,Z1814⟩,⟨(R u120 Z2692 120),Z7309,(R u120 Z2692 120),(R u120 Z2692 120)⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3536,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u68 Z1021 68),Z4460,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u68 Z1848 68),Z5498,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u37 Z2716 37),(R Z7329 u85 85),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z352,Z3783,Z352,Z352⟩,⟨(R Z1248 u72 72),Z4616,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2117,Z6276,Z2117,Z2117⟩,⟨(R u57 Z2924 57),(R (R Z7567 u24 24) u85 85),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4122,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1428 91),Z5082,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2290 37),(R Z7043 u7 7),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3118 57),(R Z7697 u40 40),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z787 16),Z4278,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u27 Z1559 27),Z5214,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2469,(R Z7164 u7 7),Z2469,Z2469⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1066 u5 5),Z4504,(R Z1066 u5 5),(R Z1066 u5 5)⟩,⟨(R u37 Z1885 37),Z5711,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2779 u56 56),Z7356,(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z481,Z3858,Z481,Z481⟩,⟨Z1347,Z4656,Z1347,Z1347⟩,⟨(R u108 Z2157 108),(R Z6440 u85 85),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2943 121),(R (R Z7601 u52 52) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u6 Z676 6),Z4156,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1502,Z5103,Z1502,Z1502⟩,⟨Z2345,(R (R Z7087 u7 7) u40 40),Z2345,Z2345⟩,⟨Z3173,(R Z7745 u40 40),Z3173,Z3173⟩⟩,⟨⟨(R u65 Z859 65),Z4316,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1597 91),Z5341,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2561,(R Z7203 u24 24),Z2561,Z2561⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1143 u85 85),Z4536,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1904 101),Z5805,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u120 Z2841 120),(R Z7500 u85 85),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z510,Z3882,Z510,Z510⟩,⟨(R u91 Z1378 91),Z4700,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2222,Z6493,Z2222,Z2222⟩,⟨(R u121 Z2976 121),(R (R Z7639 u24 24) u52 52),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z716,Z4196,Z716,Z716⟩,⟨Z1518,Z5137,Z1518,Z1518⟩,⟨Z2377,(R (R Z7112 u7 7) u24 24),Z2377,Z2377⟩,⟨Z3198,(R Z7803 u40 40),Z3198,Z3198⟩⟩,⟨⟨Z922,Z4364,Z922,Z922⟩,⟨(R Z1656 u80 80),Z5444,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2588,(R (R Z7234 u24 24) u52 52),Z2588,Z2588⟩,Z3372⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3718,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R Z1195 u85 85),Z4582,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1972 37),(R (R Z6139 u7 7) u40 40),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2899 120),Z7528,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u16 Z577 16),Z4080,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u27 Z1395 27),Z5059,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2265 108),(R Z6608 u40 40),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3052,(R (R Z7665 u24 24) u40 40),Z3052,Z3052⟩⟩,⟨⟨Z770,Z4232,Z770,Z770⟩,⟨Z1540,Z5169,Z1540,Z1540⟩,⟨Z2429,(R (R Z7133 u7 7) u52 52),Z2429,Z2429⟩,⟨Z3232,Z7840,Z3232,Z3232⟩⟩,⟨⟨(R u91 Z970 91),Z4420,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1760,Z5471,Z1760,Z1760⟩,⟨(R u120 Z2674 120),(R (R Z7268 u40 40) u52 52),(R u120 Z2674 120),(R u120 Z2674 120)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3564,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u68 Z1027 68),Z4468,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u68 Z1854 68),Z5529,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2748 u85 85),(R (R Z7335 u24 24) u40 40),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u65 Z434 65),Z3792,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4624,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2139 u44 44),(R Z6372 u40 40),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u121 Z2931 121),(R (R Z7573 u24 24) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z656,Z4132,Z656,Z656⟩,⟨Z1455,Z5087,Z1455,Z1455⟩,⟨(R u101 Z2304 101),(R (R Z7049 u7 7) u52 52),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3138 121),(R Z7709 u40 40),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4286,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u27 Z1566 27),Z5220,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2485 u80 80),(R (R Z7168 u7 7) u52 52),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3602,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1102,Z4512,Z1102,Z1102⟩,⟨(R u101 Z1891 101),Z5737,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2790 120),(R Z7374 u40 40),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z486,Z3862,Z486,Z486⟩,⟨Z1353,Z4668,Z1353,Z1353⟩,⟨Z2162,(R (R Z6461 u24 24) u40 40),Z2162,Z2162⟩,⟨(R u57 Z2948 57),(R (R Z7609 u40 40) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z681,Z4164,Z681,Z681⟩,⟨Z1506,Z5109,Z1506,Z1506⟩,⟨Z2351,(R (R (R Z7095 u7 7) u24 24) u85 85),Z2351,Z2351⟩,⟨Z3179,Z7756,Z3179,Z3179⟩⟩,⟨⟨Z892,Z4326,Z892,Z892⟩,⟨(R u16 Z1622 16),Z5401,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2571,Z7209,Z2571,Z2571⟩,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3661,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1147 u70 70),Z4548,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u37 Z1913 37),Z5841,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u120 Z2887 120),(R Z7506 u24 24),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3891,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1382 91),Z4724,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2253 108),Z6510,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2980 121),(R Z7646 u24 24),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z4206,(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨Z1526,Z5142,Z1526,Z1526⟩,⟨Z2381,(R (R Z7116 u7 7) u24 24),Z2381,Z2381⟩,⟨Z3202,(R Z7807 u40 40),Z3202,Z3202⟩⟩,⟨⟨Z930,Z4380,Z930,Z930⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5453,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2592,Z7242,Z2592,Z2592⟩,Z3380⟩⟩,⟨⟨⟨(R u68 Z191 68),Z3724,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨Z1199,Z4588,Z1199,Z1199⟩,⟨(R u101 Z1988 101),(R (R Z6154 u7 7) u52 52),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u120 Z2903 120),(R (R Z7542 u40 40) u52 52),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z4092,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u27 Z1399 27),Z5066,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2269 108),(R (R Z6614 u40 40) u52 52),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7677 u24 24),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R Z774 u80 80),Z4246,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1544,Z5175,Z1544,Z1544⟩,⟨Z2433,(R Z7139 u7 7),Z2433,Z2433⟩,Z3247⟩,⟨⟨(R u91 Z980 91),Z4430,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1765,Z5478,Z1765,Z1765⟩,⟨(R u120 Z2680 120),Z7278,(R u120 Z2680 120),(R u120 Z2680 120)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1032 68),Z4478,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5587,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨Z2762,(R Z7342 u24 24),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z450 65),Z3816,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1319,Z4640,Z1319,Z1319⟩,⟨(R u108 Z2144 108),Z6392,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2935 121),(R (R Z7580 u40 40) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z668,Z4140,Z668,Z668⟩,⟨Z1483,Z5091,Z1483,Z1483⟩,⟨(R u101 Z2313 101),(R (R Z7055 u7 7) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3149 121),(R Z7727 u52 52),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4294,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u91 Z1580 91),Z5315,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2516 121),Z7174,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3291⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3615,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1112 6),Z4520,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R u101 Z1895 101),Z5760,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2806,(R Z7394 u52 52),Z2806,Z2806⟩⟩,⟨⟨Z497,Z3868,Z497,Z497⟩,⟨Z1357,Z4676,Z1357,Z1357⟩,⟨Z2188,(R Z6472 u24 24),Z2188,Z2188⟩,⟨(R u57 Z2952 57),(R Z7620 u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u16 (R u6 Z686 6) 16),Z4172,(R u16 (R u6 Z686 6) 16),(R u16 (R u6 Z686 6) 16)⟩,⟨Z1510,Z5114,Z1510,Z1510⟩,⟨Z2355,(R (R (R Z7103 u7 7) u52 52) u85 85),Z2355,Z2355⟩,⟨Z3187,(R Z7763 u52 52),Z3187,Z3187⟩⟩,⟨⟨Z901,Z4342,Z901,Z901⟩,⟨Z1636,Z5430,Z1636,Z1636⟩,⟨Z2578,(R (R Z7219 u40 40) u85 85),Z2578,Z2578⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3670,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1169 u7 7) u24 24),Z4560,(R (R Z1169 u7 7) u24 24),(R (R Z1169 u7 7) u24 24)⟩,⟨(R u101 Z1933 101),Z5852,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u120 Z2891 120),Z7512,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u91 Z546 91),Z4056,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1387 91),Z4732,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2257 108),(R Z6540 u40 40),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7650 u24 24),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u16 Z728 16),Z4214,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1530,Z5155,Z1530,Z1530⟩,⟨Z2392,(R Z7122 u7 7),Z2392,Z2392⟩,⟨Z3206,(R Z7811 u40 40),Z3206,Z3206⟩⟩,⟨⟨Z934,Z4396,Z934,Z934⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5458,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2616 u52 52),Z7251,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3425⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3747,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u120 Z1231 120),Z4596,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u101 Z2000 101),Z6194,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 Z2907 120),(R Z7553 u52 52),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z618,Z4100,Z618,Z618⟩,⟨(R u27 Z1404 27),Z5072,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2273 108),(R Z6620 u40 40),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u108 Z3095 108),(R (R Z7683 u24 24) u52 52),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4256,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨Z1548,Z5181,Z1548,Z1548⟩,⟨(R u16 Z2439 16),(R (R (R Z7148 u7 7) u40 40) u52 52),(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3260⟩,⟨⟨(R (R Z1010 u4 4) u24 24),Z4438,(R (R Z1010 u4 4) u24 24),(R (R Z1010 u4 4) u24 24)⟩,⟨Z1786,Z5485,Z1786,Z1786⟩,⟨Z2688,(R Z7288 u52 52),Z2688,Z2688⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3577,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1037,Z4488,Z1037,Z1037⟩,⟨(R u68 Z1863 68),Z5636,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2775 u56 56),Z7348,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z472,Z3833,Z472,Z472⟩,⟨Z1330,Z4648,Z1330,Z1330⟩,⟨Z2150,(R (R Z6420 u40 40) u85 85),Z2150,Z2150⟩,⟨(R u121 Z2939 121),(R Z7591 u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u16 Z672 16),Z4148,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R Z1498 u85 85),Z5096,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2322 101),(R Z7067 u7 7),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3160,Z7738,Z3160,Z3160⟩⟩,⟨⟨Z830,Z4306,Z830,Z830⟩,⟨(R u91 Z1590 91),Z5319,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2547,(R Z7180 u40 40),Z2547,Z2547⟩,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3632,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1134,Z4528,Z1134,Z1134⟩,⟨(R u101 Z1899 101),Z5782,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2830 u56 56),(R (R Z7493 u40 40) u85 85),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z504,Z3876,Z504,Z504⟩,⟨(R u27 Z1368 27),Z4688,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2195 u44 44),(R (R Z6480 u24 24) u52 52),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2956 57),(R Z7633 u24 24),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u6 Z691 6),Z4184,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1514,Z5131,Z1514,Z1514⟩,⟨Z2371,(R (R Z7107 u7 7) u24 24),Z2371,Z2371⟩,⟨Z3194,(R Z7771 u40 40),Z3194,Z3194⟩⟩,⟨⟨Z910,Z4352,Z910,Z910⟩,⟨Z1650,Z5436,Z1650,Z1650⟩,⟨Z2584,(R Z7228 u24 24),Z2584,Z2584⟩,Z3335⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3712,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1182,Z4568,Z1182,Z1182⟩,⟨(R u101 Z1939 101),(R Z6116 u7 7),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2895 120),Z7519,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u91 Z557 91),Z4070,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1391 91),Z5005,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2261 108),Z6562,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7661 u24 24) u40 40),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z764,Z4222,Z764,Z764⟩,⟨Z1536,Z5162,Z1536,Z1536⟩,⟨Z2414,(R Z7127 u7 7),Z2414,Z2414⟩,⟨Z3210,(R Z7816 u40 40),Z3210,Z3210⟩⟩,⟨⟨(R u27 Z945 27),Z4412,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1734,Z5464,Z1734,Z1734⟩,⟨Z2642,(R Z7261 u52 52),Z2642,Z2642⟩,Z3441⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3756,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1238,Z4604,Z1238,Z1238⟩,⟨(R u57 Z2067 57),(R Z6220 u52 52),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 Z2911 120),(R Z7561 u52 52),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z634,Z4114,Z634,Z634⟩,⟨(R u91 Z1424 91),Z5078,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2278 37),(R Z6690 u52 52),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3106 57),(R Z7689 u40 40),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 Z783 16),Z4266,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1552,Z5192,Z1552,Z1552⟩,⟨Z2463,(R Z7158 u7 7),Z2463,Z2463⟩,Z3265⟩,⟨⟨(R (R (R Z1014 u4 4) u24 24) u52 52),Z4446,(R (R (R Z1014 u4 4) u24 24) u52 52),(R (R (R Z1014 u4 4) u24 24) u52 52)⟩,⟨Z1817,Z5491,Z1817,Z1817⟩,⟨Z2697,(R Z7312 u40 40),Z2697,Z2697⟩,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3539,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1022,Z4462,Z1022,Z1022⟩,⟨(R u108 Z1849 108),Z5506,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u101 Z2729 101),(R Z7330 u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z406,Z3784,Z406,Z406⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4618,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2126,Z6362,Z2126,Z2126⟩,⟨(R u57 Z2926 57),(R (R Z7568 u24 24) u85 85),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z645,Z4124,Z645,Z645⟩,⟨(R u91 Z1429 91),Z5083,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2291 37),(R (R Z7045 u7 7) u40 40),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3132 121),(R Z7706 u40 40),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4280,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u27 Z1560 27),Z5215,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2472 108),(R Z7165 u7 7),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1067 u5 5),Z4506,(R Z1067 u5 5),(R Z1067 u5 5)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5716,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R u120 Z2780 120),(R Z7358 u52 52),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z482,Z3859,Z482,Z482⟩,⟨Z1350,Z4662,Z1350,Z1350⟩,⟨(R u108 Z2158 108),(R Z6450 u24 24),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2945 121),(R (R Z7606 u40 40) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z678,Z4158,Z678,Z678⟩,⟨Z1503,Z5106,Z1503,Z1503⟩,⟨Z2346,(R Z7089 u7 7),Z2346,Z2346⟩,⟨Z3174,(R Z7746 u40 40),Z3174,Z3174⟩⟩,⟨⟨(R u65 Z866 65),Z4318,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1598 91),Z5381,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2563 u52 52),Z7204,(R Z2563 u52 52),(R Z2563 u52 52)⟩,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1144 u70 70) u85 85),Z4542,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u37 Z1910 37),Z5815,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2850,(R Z7501 u24 24),Z2850,Z2850⟩⟩,⟨⟨Z512,Z3883,Z512,Z512⟩,⟨(R u91 Z1379 91),Z4704,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2250 108),Z6495,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2977 121),(R Z7640 u24 24),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4198,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1519,Z5138,Z1519,Z1519⟩,⟨Z2378,(R (R Z7113 u7 7) u24 24),Z2378,Z2378⟩,⟨Z3199,(R (R Z7804 u40 40) u52 52),Z3199,Z3199⟩⟩,⟨⟨Z924,Z4366,Z924,Z924⟩,⟨(R Z1657 u80 80),Z5445,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2589,(R Z7237 u24 24),Z2589,Z2589⟩,Z3375⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z3719,(R (R u68 Z188 68) u72 72),(R (R u68 Z188 68) u72 72)⟩,⟨(R Z1196 u85 85),Z4584,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1985 101),(R (R Z6140 u7 7) u40 40),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u120 Z2900 120),Z7529,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4084,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u27 Z1396 27),Z5063,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2266 108),(R Z6610 u40 40),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7666 u24 24) u40 40),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R Z771 u80 80),Z4234,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1541,Z5171,Z1541,Z1541⟩,⟨Z2430,(R Z7134 u7 7),Z2430,Z2430⟩,⟨Z3233,(R Z7843 u52 52),Z3233,Z3233⟩⟩,⟨⟨(R u91 Z971 91),Z4424,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1761,Z5472,Z1761,Z1761⟩,⟨Z2677,(R Z7269 u40 40),Z2677,Z2677⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1028,Z4470,Z1028,Z1028⟩,⟨(R u108 Z1855 108),Z5550,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2753,(R Z7337 u24 24),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z437 65),Z3810,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4626,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2140 u44 44),(R Z6386 u52 52),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2932 121),(R (R (R Z7574 u24 24) u52 52) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z657,Z4134,Z657,Z657⟩,⟨Z1469,Z5088,Z1469,Z1469⟩,⟨(R u101 Z2307 101),(R Z7050 u7 7),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3142 121),(R Z7710 u40 40),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4288,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u27 Z1570 27),Z5221,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2488,(R (R Z7169 u7 7) u52 52),Z2488,Z2488⟩,Z3283⟩⟩,⟨⟨⟨Z35,Z3603,Z35,Z35⟩,⟨(R u6 Z1103 6),Z4514,(R u6 Z1103 6),(R u6 Z1103 6)⟩,⟨(R u101 Z1892 101),Z5750,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2792 120),(R Z7375 u40 40),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z488,Z3863,Z488,Z488⟩,⟨Z1354,Z4670,Z1354,Z1354⟩,⟨Z2168,(R (R Z6462 u24 24) u40 40),Z2168,Z2168⟩,⟨(R u57 Z2949 57),(R (R Z7610 u40 40) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u16 (R u6 Z682 6) 16),Z4166,(R u16 (R u6 Z682 6) 16),(R u16 (R u6 Z682 6) 16)⟩,⟨Z1507,Z5110,Z1507,Z1507⟩,⟨Z2352,(R (R (R Z7099 u7 7) u40 40) u85 85),Z2352,Z2352⟩,⟨Z3180,Z7757,Z3180,Z3180⟩⟩,⟨⟨Z894,Z4328,Z894,Z894⟩,⟨(R u16 Z1625 16),Z5416,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2573,(R Z7211 u52 52),Z2573,Z2573⟩,(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3663,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1148,Z4550,Z1148,Z1148⟩,⟨(R u37 (R u6 Z1914 6) 37),Z5842,(R u37 (R u6 Z1914 6) 37),(R u37 (R u6 Z1914 6) 37)⟩,⟨(R u120 Z2888 120),(R (R Z7508 u24 24) u52 52),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z534,Z4050,Z534,Z534⟩,⟨(R u91 Z1383 91),Z4726,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2254 108),Z6512,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2981 121),(R Z7647 u24 24),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z724,Z4208,Z724,Z724⟩,⟨Z1527,Z5146,Z1527,Z1527⟩,⟨Z2382,(R (R Z7117 u7 7) u24 24),Z2382,Z2382⟩,⟨Z3203,(R (R Z7808 u40 40) u52 52),Z3203,Z3203⟩⟩,⟨⟨Z931,Z4384,Z931,Z931⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5454,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2593,(R Z7244 u52 52),Z2593,Z2593⟩,Z3415⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u72 72),Z3742,(R (R u68 Z192 68) u72 72),(R (R u68 Z192 68) u72 72)⟩,⟨(R Z1200 u85 85),Z4590,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1995 101),(R (R Z6156 u7 7) u52 52),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2904 120),(R Z7543 u40 40),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u68 Z605 68),Z4094,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u27 Z1400 27),Z5067,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2270 108),(R (R Z6615 u40 40) u52 52),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u108 Z3090 108),(R (R Z7678 u24 24) u52 52),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z775 u80 80),Z4248,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1545,Z5176,Z1545,Z1545⟩,⟨Z2434,(R (R Z7141 u7 7) u52 52),Z2434,Z2434⟩,Z3257⟩,⟨⟨(R u91 Z982 91),Z4432,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1771,Z5479,Z1771,Z1771⟩,⟨(R u120 Z2684 120),(R Z7279 u52 52),(R u120 Z2684 120),(R u120 Z2684 120)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1033,Z4480,Z1033,Z1033⟩,⟨(R u68 Z1860 68),Z5591,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2770,Z7343,Z2770,Z2770⟩⟩,⟨⟨Z455,Z3823,Z455,Z455⟩,⟨Z1321,Z4642,Z1321,Z1321⟩,⟨(R u108 Z2145 108),(R (R Z6404 u24 24) u85 85),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2936 121),(R (R Z7584 u52 52) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z669,Z4142,Z669,Z669⟩,⟨(R Z1494 u85 85),Z5092,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2316 101),(R (R Z7056 u7 7) u24 24),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3150 121),(R Z7733 u40 40),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u16 Z796 16),Z4296,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u91 Z1584 91),Z5316,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2529 121),(R Z7175 u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u6 Z1114 6),Z4522,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u101 Z1896 101),Z5767,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2824,(R (R Z7489 u24 24) u85 85),Z2824,Z2824⟩⟩,⟨⟨Z498,Z3873,Z498,Z498⟩,⟨Z1358,Z4682,Z1358,Z1358⟩,⟨(R Z2191 u44 44),(R Z6476 u24 24),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u57 Z2953 57),(R Z7624 u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u6 Z688 6),Z4178,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1511,Z5124,Z1511,Z1511⟩,⟨Z2365,(R (R Z7104 u7 7) u85 85),Z2365,Z2365⟩,⟨Z3188,(R Z7764 u52 52),Z3188,Z3188⟩⟩,⟨⟨Z903,Z4344,Z903,Z903⟩,⟨Z1641,Z5431,Z1641,Z1641⟩,⟨Z2579,(R (R Z7223 u52 52) u85 85),Z2579,Z2579⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3707,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1170 u24 24),Z4562,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u101 Z1934 101),Z5861,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u120 Z2892 120),(R Z7514 u40 40),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u91 Z548 91),Z4058,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1388 91),Z4953,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2258 108),Z6546,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7651 u24 24),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u16 Z731 16),Z4216,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1533,Z5156,Z1533,Z1533⟩,⟨Z2401,(R Z7123 u7 7),Z2401,Z2401⟩,⟨Z3207,(R (R Z7812 u40 40) u52 52),Z3207,Z3207⟩⟩,⟨⟨Z935,Z4398,Z935,Z935⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5461,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2618 u52 52),(R Z7253 u52 52),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3432⟩⟩,⟨⟨⟨(R u8 (R u6 Z261 6) 8),Z3749,(R u8 (R u6 Z261 6) 8),(R u8 (R u6 Z261 6) 8)⟩,⟨Z1232,Z4598,Z1232,Z1232⟩,⟨(R u120 Z2051 120),Z6196,(R u120 Z2051 120),(R u120 Z2051 120)⟩,⟨(R u120 Z2908 120),Z7554,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z621,Z4104,Z621,Z621⟩,⟨(R u91 Z1421 91),Z5073,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2274 108),(R Z6624 u40 40),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3097 108),(R (R Z7684 u24 24) u52 52),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u16 Z780 16),Z4260,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1549,Z5182,Z1549,Z1549⟩,⟨(R u16 Z2445 16),(R (R Z7149 u7 7) u40 40),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3262⟩,⟨⟨(R (R Z1011 u24 24) u52 52),Z4440,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨Z1788,Z5486,Z1788,Z1788⟩,⟨(R u120 Z2690 120),(R Z7289 u52 52),(R u120 Z2690 120),(R u120 Z2690 120)⟩,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3578,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1044,Z4490,Z1044,Z1044⟩,⟨(R u108 (R u68 Z1864 68) 108),Z5656,(R u108 (R u68 Z1864 68) 108),(R u108 (R u68 Z1864 68) 108)⟩,⟨(R Z2776 u56 56),(R Z7349 u52 52),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z475,Z3835,Z475,Z475⟩,⟨Z1331,Z4650,Z1331,Z1331⟩,⟨(R u108 Z2154 108),(R Z6432 u85 85),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2940 121),(R (R Z7593 u52 52) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u16 (R u6 Z673 6) 16),Z4150,(R u16 (R u6 Z673 6) 16),(R u16 (R u6 Z673 6) 16)⟩,⟨(R Z1499 u85 85),Z5099,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2329,(R (R Z7082 u7 7) u85 85),Z2329,Z2329⟩,⟨Z3169,(R Z7742 u40 40),Z3169,Z3169⟩⟩,⟨⟨(R u1 Z836 1),Z4308,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u91 Z1591 91),Z5324,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2548,Z7182,Z2548,Z2548⟩,(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3635,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1136,Z4530,Z1136,Z1136⟩,⟨(R u101 Z1901 101),Z5788,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2836 120),(R Z7495 u85 85),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z506,Z3879,Z506,Z506⟩,⟨(R u27 Z1371 27),Z4690,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2197 108),(R Z6484 u24 24),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2973 121),(R (R Z7635 u24 24) u40 40),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z703,Z4186,Z703,Z703⟩,⟨Z1515,Z5132,Z1515,Z1515⟩,⟨Z2374,(R (R Z7108 u7 7) u24 24),Z2374,Z2374⟩,⟨Z3195,(R (R Z7772 u40 40) u52 52),Z3195,Z3195⟩⟩,⟨⟨Z911,Z4358,Z911,Z911⟩,⟨(R Z1653 u80 80),Z5437,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2585,(R (R Z7230 u24 24) u40 40),Z2585,Z2585⟩,Z3337⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3713,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1184,Z4572,Z1184,Z1184⟩,⟨Z1958,(R (R Z6122 u7 7) u24 24),Z1958,Z1958⟩,⟨(R u120 Z2896 120),(R Z7523 u40 40),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z560,Z4072,Z560,Z560⟩,⟨(R u91 Z1392 91),Z5006,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2262 108),Z6564,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7662 u24 24) u40 40),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z765,Z4226,Z765,Z765⟩,⟨Z1537,Z5163,Z1537,Z1537⟩,⟨Z2415,(R Z7128 u7 7),Z2415,Z2415⟩,⟨Z3211,(R Z7837 u52 52),Z3211,Z3211⟩⟩,⟨⟨(R u27 Z954 27),Z4414,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1735,Z5466,Z1735,Z1735⟩,⟨Z2644,Z7263,Z2644,Z2644⟩,Z3443⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3763,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u120 Z1240 120),Z4610,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u121 Z2093 121),Z6250,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2915 57),(R Z7562 u52 52),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4116,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1425 91),Z5079,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2284 37),(R Z7039 u7 7),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3110 57),Z7691,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u16 Z784 16),Z4270,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1553,Z5193,Z1553,Z1553⟩,⟨Z2464,(R (R Z7159 u7 7) u52 52),Z2464,Z2464⟩,Z3267⟩,⟨⟨(R (R (R Z1015 u4 4) u24 24) u52 52),Z4448,(R (R (R Z1015 u4 4) u24 24) u52 52),(R (R (R Z1015 u4 4) u24 24) u52 52)⟩,⟨Z1818,Z5492,Z1818,Z1818⟩,⟨(R u37 Z2703 37),(R Z7316 u52 52),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3540,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1025 68),Z4464,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u68 Z1851 68),Z5507,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u101 Z2732 101),(R Z7332 u24 24),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u1 Z408 1),Z3786,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4620,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2135,Z6364,Z2135,Z2135⟩,⟨(R u57 Z2929 57),(R (R (R Z7570 u24 24) u40 40) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z647,Z4128,Z647,Z647⟩,⟨(R u91 Z1430 91),Z5085,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2294 37),(R Z7047 u7 7),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3136 121),(R Z7707 u40 40),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z789 16),Z4282,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u27 Z1564 27),Z5216,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u108 Z2473 108),(R Z7166 u7 7),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3276⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,Z4508,Z1095,Z1095⟩,⟨(R u101 Z1889 101),Z5735,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u120 Z2781 120),(R Z7371 u40 40),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z484,Z3860,Z484,Z484⟩,⟨Z1351,Z4664,Z1351,Z1351⟩,⟨Z2160,(R Z6452 u24 24),Z2160,Z2160⟩,⟨Z2946,(R (R Z7607 u40 40) u85 85),Z2946,Z2946⟩⟩,⟨⟨(R u6 Z679 6),Z4160,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1504,Z5107,Z1504,Z1504⟩,⟨Z2348,(R (R Z7091 u7 7) u52 52),Z2348,Z2348⟩,⟨Z3176,(R Z7747 u40 40),Z3176,Z3176⟩⟩,⟨⟨(R Z878 u85 85),Z4320,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1603,Z5383,Z1603,Z1603⟩,⟨(R Z2565 u52 52),Z7205,(R Z2565 u52 52),(R Z2565 u52 52)⟩,(R u120 Z3305 120)⟩⟩,⟨⟨⟨Z88,Z3656,Z88,Z88⟩,⟨(R (R Z1145 u70 70) u85 85),Z4544,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u37 Z1911 37),Z5829,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2858,(R Z7502 u24 24),Z2858,Z2858⟩⟩,⟨⟨(R u27 Z518 27),Z3885,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1380 91),Z4708,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2251 108),(R Z6502 u40 40),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2978 121),(R Z7643 u24 24),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4202,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z1521,Z5139,Z1521,Z1521⟩,⟨Z2379,(R (R (R Z7114 u7 7) u24 24) u52 52),Z2379,Z2379⟩,⟨Z3200,(R Z7805 u40 40),Z3200,Z3200⟩⟩,⟨⟨Z927,Z4368,Z927,Z927⟩,⟨(R Z1658 u80 80),Z5451,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2590,Z7238,Z2590,Z2590⟩,Z3376⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3721,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨(R Z1197 u85 85),Z4586,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1986 101),(R Z6148 u7 7),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u120 Z2901 120),(R Z7540 u40 40),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u68 Z593 68),Z4088,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u27 Z1397 27),Z5064,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2267 108),(R Z6612 u40 40),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R Z3074 u52 52),(R (R Z7674 u24 24) u52 52),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R Z772 u80 80),Z4242,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1542,Z5172,Z1542,Z1542⟩,⟨Z2431,(R Z7135 u7 7),Z2431,Z2431⟩,⟨Z3234,(R Z7849 u52 52),Z3234,Z3234⟩⟩,⟨⟨(R u91 Z973 91),Z4426,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1762,Z5473,Z1762,Z1762⟩,⟨(R u120 Z2678 120),(R Z7270 u40 40),(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3568,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1029 68),Z4472,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u68 Z1857 68),Z5570,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2758,(R Z7338 u24 24),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z441 65),Z3813,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4628,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2141 u44 44),(R Z6388 u52 52),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2933 121),(R (R Z7575 u24 24) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z665,Z4136,Z665,Z665⟩,⟨Z1470,Z5089,Z1470,Z1470⟩,⟨(R u101 Z2310 101),(R Z7051 u7 7),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3143 121),(R Z7719 u52 52),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z793 16),Z4290,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u27 Z1571 27),Z5276,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 Z2490 57),(R Z7170 u7 7),(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R Z3288 u56 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3613,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1104,Z4516,Z1104,Z1104⟩,⟨(R u101 Z1893 101),Z5751,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u120 Z2794 120),(R Z7376 u40 40),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z492,Z3864,Z492,Z492⟩,⟨Z1355,Z4672,Z1355,Z1355⟩,⟨Z2170,(R (R Z6463 u24 24) u40 40),Z2170,Z2170⟩,⟨(R u57 Z2950 57),(R (R Z7611 u40 40) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 Z684 16),Z4168,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1508,Z5112,Z1508,Z1508⟩,⟨Z2353,(R (R Z7101 u7 7) u85 85),Z2353,Z2353⟩,⟨Z3181,(R Z7759 u52 52),Z3181,Z3181⟩⟩,⟨⟨Z896,Z4332,Z896,Z896⟩,⟨(R Z1628 u24 24),Z5428,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2574,Z7212,Z2574,Z2574⟩,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3666,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1161,Z4552,Z1161,Z1161⟩,⟨(R u37 (R u6 Z1915 6) 37),Z5850,(R u37 (R u6 Z1915 6) 37),(R u37 (R u6 Z1915 6) 37)⟩,⟨(R u120 Z2889 120),(R Z7509 u24 24),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u91 Z541 91),Z4052,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1384 91),Z4728,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2255 108),Z6516,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2982 121),(R (R Z7648 u24 24) u52 52),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 Z725 16),Z4210,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1528,Z5148,Z1528,Z1528⟩,⟨Z2388,(R Z7118 u7 7),Z2388,Z2388⟩,⟨Z3204,(R Z7809 u40 40),Z3204,Z3204⟩⟩,⟨⟨Z932,Z4388,Z932,Z932⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5455,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2594,Z7248,Z2594,Z2594⟩,Z3417⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u72 72),Z3745,(R (R u68 Z193 68) u72 72),(R (R u68 Z193 68) u72 72)⟩,⟨Z1228,Z4592,Z1228,Z1228⟩,⟨(R u101 Z1997 101),Z6172,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 Z2905 120),(R Z7544 u40 40),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4096,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R u27 Z1401 27),Z5070,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2271 108),(R (R Z6616 u40 40) u52 52),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3092 108),(R Z7681 u24 24),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z776,Z4250,Z776,Z776⟩,⟨Z1546,Z5177,Z1546,Z1546⟩,⟨Z2435,(R (R Z7146 u7 7) u40 40),Z2435,Z2435⟩,Z3258⟩,⟨⟨Z985,Z4434,Z985,Z985⟩,⟨Z1773,Z5480,Z1773,Z1773⟩,⟨(R u120 Z2685 120),(R Z7283 u52 52),(R u120 Z2685 120),(R u120 Z2685 120)⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1034 68),Z4484,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u108 Z1861 108),Z5601,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2771,(R Z7345 u40 40),Z2771,Z2771⟩⟩,⟨⟨Z459,Z3824,Z459,Z459⟩,⟨Z1324,Z4644,Z1324,Z1324⟩,⟨(R u108 Z2147 108),(R Z6410 u85 85),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2937 121),(R Z7585 u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z670,Z4144,Z670,Z670⟩,⟨(R Z1495 u85 85),Z5093,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2317 101),(R (R Z7060 u7 7) u40 40),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3155,Z7735,Z3155,Z3155⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4302,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u91 Z1585 91),Z5317,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2537,Z7177,Z2537,Z2537⟩,Z3293⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u6 Z1115 6),Z4524,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u101 Z1897 101),Z5773,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2827 u56 56),(R Z7490 u85 85),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z499,Z3874,Z499,Z499⟩,⟨(R u27 Z1364 27),Z4684,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2193 u44 44),(R (R Z6477 u24 24) u52 52),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2954 57),(R (R Z7627 u52 52) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u6 Z689 6),Z4180,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨Z1512,Z5128,Z1512,Z1512⟩,⟨Z2367,(R (R Z7105 u7 7) u85 85),Z2367,Z2367⟩,⟨Z3192,(R Z7765 u52 52),Z3192,Z3192⟩⟩,⟨⟨Z906,Z4346,Z906,Z906⟩,⟨Z1643,Z5432,Z1643,Z1643⟩,⟨Z2582,(R Z7224 u85 85),Z2582,Z2582⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3708,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1173 u7 7) u24 24),Z4564,(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,⟨(R u101 Z1936 101),Z5867,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u120 Z2893 120),Z7516,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u91 Z550 91),Z4064,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1389 91),Z4960,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2259 108),(R Z6554 u52 52),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7652 u24 24) u40 40),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z761,Z4218,Z761,Z761⟩,⟨Z1534,Z5158,Z1534,Z1534⟩,⟨Z2404,(R (R Z7124 u7 7) u52 52),Z2404,Z2404⟩,⟨Z3208,(R (R Z7813 u40 40) u52 52),Z3208,Z3208⟩⟩,⟨⟨Z936,Z4400,Z936,Z936⟩,⟨Z1712,Z5462,Z1712,Z1712⟩,⟨(R Z2619 u52 52),Z7254,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3433⟩⟩,⟨⟨⟨(R u6 (R Z272 u5 5) 6),Z3750,(R u6 (R Z272 u5 5) 6),(R u6 (R Z272 u5 5) 6)⟩,⟨(R u120 Z1234 120),Z4600,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u120 Z2054 120),(R Z6204 u40 40),(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u120 Z2909 120),(R Z7557 u52 52),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z628,Z4110,Z628,Z628⟩,⟨(R u91 Z1422 91),Z5074,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2275 108),Z6662,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3100,(R Z7686 u24 24),Z3100,Z3100⟩⟩,⟨⟨(R u16 Z781 16),Z4262,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1550,Z5190,Z1550,Z1550⟩,⟨(R u16 Z2451 16),(R (R Z7150 u7 7) u40 40),(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3263⟩,⟨⟨(R (R (R Z1012 u4 4) u24 24) u52 52),Z4442,(R (R (R Z1012 u4 4) u24 24) u52 52),(R (R (R Z1012 u4 4) u24 24) u52 52)⟩,⟨Z1813,Z5487,Z1813,Z1813⟩,⟨(R u120 Z2691 120),Z7290,(R u120 Z2691 120),(R u120 Z2691 120)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3579,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1063 u5 5),Z4492,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R u37 Z1875 37),Z5671,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R Z2777 u56 56),Z7350,(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z478,Z3841,Z478,Z478⟩,⟨Z1344,Z4652,Z1344,Z1344⟩,⟨(R u108 Z2155 108),(R (R Z6436 u52 52) u85 85),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2941 121),(R Z7594 u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4152,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1500,Z5100,Z1500,Z1500⟩,⟨Z2341,(R (R Z7083 u7 7) u24 24),Z2341,Z2341⟩,⟨Z3171,(R Z7743 u40 40),Z3171,Z3171⟩⟩,⟨⟨(R u1 Z842 1),Z4310,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u91 Z1592 91),Z5325,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2551,(R Z7184 u52 52),Z2551,Z2551⟩,Z3300⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3637,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1139,Z4532,Z1139,Z1139⟩,⟨(R u101 Z1902 101),Z5796,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 Z2837 120),(R (R Z7497 u52 52) u85 85),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z507,Z3880,Z507,Z507⟩,⟨(R u27 Z1372 27),Z4692,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2201 108),(R Z6490 u24 24),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2974 121),(R Z7637 u24 24),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z704,Z4188,Z704,Z704⟩,⟨Z1516,Z5135,Z1516,Z1516⟩,⟨Z2375,(R (R Z7109 u7 7) u24 24),Z2375,Z2375⟩,⟨Z3196,(R Z7773 u40 40),Z3196,Z3196⟩⟩,⟨⟨Z918,Z4360,Z918,Z918⟩,⟨Z1654,Z5441,Z1654,Z1654⟩,⟨Z2586,(R Z7232 u24 24),Z2586,Z2586⟩,Z3339⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3715,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨Z1193,Z4578,Z1193,Z1193⟩,⟨(R u37 Z1969 37),(R (R Z6137 u7 7) u40 40),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2897 120),Z7525,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z565,Z4076,Z565,Z565⟩,⟨(R u91 Z1393 91),Z5020,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2263 108),(R Z6572 u40 40),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7663 u24 24) u40 40) u52 52),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z766,Z4228,Z766,Z766⟩,⟨Z1538,Z5164,Z1538,Z1538⟩,⟨Z2418,(R (R Z7129 u7 7) u40 40),Z2418,Z2418⟩,⟨Z3214,(R Z7838 u52 52),Z3214,Z3214⟩⟩,⟨⟨(R u91 Z964 91),Z4416,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1737,Z5467,Z1737,Z1737⟩,⟨Z2645,(R Z7266 u40 40),Z2645,Z2645⟩,Z3445⟩⟩,⟨⟨⟨(R Z349 u72 72),Z3776,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u120 Z1242 120),Z4612,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u121 Z2096 121),Z6256,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2916 57),(R Z7563 u52 52),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4118,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1426 91),Z5080,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2285 37),(R (R Z7040 u7 7) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3112 57),(R Z7693 u52 52),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4272,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u27 Z1554 27),Z5209,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u108 Z2466 108),(R Z7161 u7 7),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3268⟩,⟨⟨Z1016,Z4450,Z1016,Z1016⟩,⟨(R (R (R (R Z1843 u4 4) u40 40) u44 44) u52 52),Z5493,(R (R (R (R Z1843 u4 4) u40 40) u44 44) u52 52),(R (R (R (R Z1843 u4 4) u40 40) u44 44) u52 52)⟩,⟨(R u37 Z2710 37),Z7317,(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3524⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30022 ok30022)
