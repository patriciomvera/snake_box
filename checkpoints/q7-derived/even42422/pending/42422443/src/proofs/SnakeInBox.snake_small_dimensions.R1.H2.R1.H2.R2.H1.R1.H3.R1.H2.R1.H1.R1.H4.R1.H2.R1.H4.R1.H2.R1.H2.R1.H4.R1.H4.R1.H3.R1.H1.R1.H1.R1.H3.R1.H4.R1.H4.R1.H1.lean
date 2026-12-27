import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s21324 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855401009271242670104) (lf 57349) (lf 57349)) (node (lf 3154452519) (lf 78070694395916) (lf 3154452519) (lf 3154452519)) (lf 141300197695649) (lf 16443416757)) (node (node (lf 1206988890263601156) (lf 9372062976718496792620) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12684992677) (lf 1044913186124136462) (lf 12684992677) (lf 12684992677)) (lf 8120885333) (lf 70927023743041)) (node (node (lf 7895918115861830975622) (lf 1112519958971924488) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916265447573) (lf 7305703376888051138596) (lf 103916265447573) (lf 103916265447573)) (lf 59930430971941) (lf 3424565)) (node (node (lf 122606352326799) (lf 13288128563) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738221912093) (lf 14898937936) (lf 35738221912093) (lf 35738221912093)) (lf 132507192058031) (lf 3309953))) (node (node (node (lf 1335431) (lf 7084360458003596869660) (lf 1335431) (lf 1335431)) (node (lf 57727112224777) (lf 96762392346636) (lf 57727112224777) (lf 57727112224777)) (lf 14362927238) (lf 1153058410315284664)) (node (node (lf 97317584773257) (lf 8855446067257749012544) (lf 97317584773257) (lf 97317584773257)) (node (lf 131403519221903) (lf 1071938082557263892) (lf 131403519221903) (lf 131403519221903)) (lf 991257) (lf 141303419248833)) (node (node (lf 828750302635278484) (lf 806234502782550030) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1466519) (lf 127554355527716) (lf 1466519) (lf 1466519)) (lf 131407277777063) (lf 3408193)) (node (node (lf 53330676293657) (lf 130853897093200) (lf 53330676293657) (lf 53330676293657)) (node (lf 7084401006900703232156) (lf 15570141288) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 70926084202545) (lf 963857191340261406))) (node (node (node (lf 1105927) (lf 9298239962830412316700) (lf 1105927) (lf 1105927)) (node (lf 128104447385737) (lf 140746078945292) (lf 128104447385737) (lf 128104447385737)) (lf 647179) (lf 140754468946164)) (node (node (lf 83417800140907063963435012) (lf 9150593983432754987092) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124826914795126824) (lf 108861986488346) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 140202833862871) (lf 3178765)) (node (node (lf 18143888236565) (lf 891811142845382682) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526441) (lf 127555160834096) (lf 12953526441) (lf 12953526441)) (lf 132506789404901) (lf 3342691)) (node (node (lf 123705863905425) (lf 78074452492296) (lf 123705863905425) (lf 123705863905425)) (lf 12953575599) (lf 132507124957360) (lf 1080966174814896186))) (node (node (node (lf 2751668233) (lf 8855464068462118993960) (lf 2751668233) (lf 2751668233)) (node (lf 12483674284) (lf 96766553096206) (lf 12483674284) (lf 12483674284)) (lf 14430134419) (lf 140204578824383)) (node (node (lf 117110136316053) (lf 98415417589768) (lf 117110136316053) (lf 117110136316053)) (node (lf 8855301943827497320592) (lf 7305757417884556427296) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6510223393) (lf 3178785)) (node (node (lf 103364630364308) (lf 135800692539428) (lf 103364630364308) (lf 103364630364308)) (node (lf 16845856923) (lf 140750105870396) (lf 16845856923) (lf 16845856923)) (lf 8255299691) (lf 3482023)) (node (node (lf 88253503491431971867082756) (lf 8781496930589865377800) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 96718788228421268288241712) (lf 1859763) (lf 7084252369413516525592)))) (node (node (node (node (lf 90119) (lf 9298239960631389061144) (lf 90119) (lf 90119)) (node (lf 11745435815) (lf 891797393312530444) (lf 11745435815) (lf 11745435815)) (lf 9445602264933595545760) (lf 974951)) (node (node (lf 9961593097067773902854) (lf 8265006135112823734324) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 61027123601455) (lf 7305631310497920057364) (lf 61027123601455) (lf 61027123601455)) (lf 6510272537) (lf 70926889590849)) (node (node (lf 1677893641) (lf 98417028366348) (lf 1677893641) (lf 1677893641)) (node (lf 6936804533563976614036) (lf 7305757420083579682852) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 15638241507) (lf 3408183)) (node (node (lf 122606218076303) (lf 1044943977214443590) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570810909) (lf 17180917840) (lf 68723570810909) (lf 68723570810909)) (lf 131957436235950) (lf 1008889889079164952))) (node (node (node (lf 872488965) (lf 9297996768450533867548) (lf 872488965) (lf 872488965)) (node (lf 89464347826477860678582280) (lf 103361341259788) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 7047094343) (lf 8523849851)) (node (node (lf 96767761850504) (lf 8855464081656258527296) (lf 96767761850504) (lf 96767761850504)) (node (lf 16040583343) (lf 130851816718356) (lf 16040583343) (lf 16040583343)) (lf 6107586587) (lf 9482770506746634698944)) (node (node (lf 1269787) (lf 98415820800014) (lf 1269787) (lf 1269787)) (node (lf 1368215) (lf 103365904662576) (lf 1368215) (lf 1368215)) (lf 127008828350631) (lf 3162439)) (node (node (lf 10625756967207516225560) (lf 2023532) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9298023808193998979228) (lf 17180917868) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 62129722695729) (lf 963862688898400296))) (node (node (node (lf 4764852231) (lf 9372080982320913285148) (lf 4764852231) (lf 4764852231)) (node (lf 128105521160329) (lf 15972810764) (lf 128105521160329) (lf 128105521160329)) (lf 6376005711) (lf 2089087)) (node (node (lf 83418980840616371454885892) (lf 9298239994716249522262) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 97318524493969) (lf 10335420442) (lf 97318524493969) (lf 97318524493969)) (lf 123160269340830) (lf 3293453)) (node (node (lf 33537051025429) (lf 16577151002) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711622825) (lf 1044931877821808688) (lf 16711622825) (lf 16711622825)) (lf 132506789404841) (lf 3539303)) (node (node (lf 8265006124671624741008) (lf 8781316786604770230280) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 17114325179) (lf 2023669) (lf 1144031962760986710))) (node (node (node (lf 92919001325701) (lf 7084360466799689891884) (lf 92919001325701) (lf 92919001325701)) (node (lf 33538393350181) (lf 891790796914212878) (lf 33538393350181) (lf 33538393350181)) (lf 16443416725) (lf 9445881521099733975230)) (node (node (lf 7822230218758660702340) (lf 806232303356608520) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 483379) (lf 8191246169420499304480) (lf 483379) (lf 483379)) (lf 17181712606) (lf 3195173)) (node (node (lf 52229017165851) (lf 891811144321777712) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738222026797) (lf 108858899562566) (lf 35738222026797) (lf 35738222026797)) (lf 13429788193594314407980) (lf 3449251)) (node (node (lf 88255274414894044227608580) (lf 891787500258377736) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 106115691421857) (lf 8121131061) (lf 9371648634557661675544)))) (node (node (node (node (lf 286739) (lf 6420241642551826022428) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 87966299193356) (lf 15503515811) (lf 15503515811)) (lf 581699) (lf 2023639)) (node (node (lf 783713206245908614) (lf 8265006138411358617658) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11142112670088899641358) (lf 90169885884436) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 794709) (lf 70926621089889)) (node (node (lf 84122774184073) (lf 108863664209932) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104730989123072213014) (lf 108862657576996) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 16443547813) (lf 3359035)) (node (node (lf 7010483411371519295630) (lf 655411) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 95509714830349899516968988) (lf 127550597431376) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1974385) (lf 810733704497758236))) (node (node (node (lf 2483134469) (lf 9298023790048298139676) (lf 2483134469) (lf 2483134469)) (node (lf 97318121824393) (lf 999907975236206604) (lf 97318121824393) (lf 97318121824393)) (lf 7047012361) (lf 16980598971)) (node (node (lf 5570207763) (lf 9298239982621621616704) (lf 5570207763) (lf 5570207763)) (node (lf 8781505959783715618958) (lf 87971265249306) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 53332690001951) (lf 3227907)) (node (node (lf 85232590957988797898440714) (lf 98415821029390) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3825639465) (lf 8191246178216592326704) (lf 3825639465) (lf 3825639465)) (lf 9076843046387410583718) (lf 3178833)) (node (node (lf 123705863954585) (lf 17181892736) (lf 123705863954585) (lf 123705863954585)) (lf 4362592287) (lf 70926084153393) (lf 963864887921655852))) (node (node (node (lf 13355786375) (lf 7896161319033439420456) (lf 13355786375) (lf 13355786375)) (node (lf 8560118009301034123400) (lf 693632413309550606) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7449731143) (lf 115457138711701987074490430)) (node (node (lf 117108257235091) (lf 9298276029010826690656) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030833321) (lf 1153006175592775706) (lf 132503030833321) (lf 132503030833321)) (lf 1843297) (lf 3260687)) (node (node (lf 33537319477261) (lf 12013797408) (lf 33537319477261) (lf 33537319477261)) (node (lf 11585104751532957909018) (lf 891816087560699964) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 136905372803241) (lf 3260781)) (node (node (lf 1351843) (lf 8191075019440519381000) (lf 1351843) (lf 1351843)) (lf 9371810785588751483038) (lf 2007219) (lf 1135033559599251558))) (node (node (node (lf 756683911430455428) (lf 8265006130714777223212) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59927477755949) (lf 9530114062) (lf 59927477755949) (lf 59927477755949)) (lf 122609976631495) (lf 70927023841401)) (node (node (lf 10671562903) (lf 891811141637423112) (lf 10671562903) (lf 10671562903)) (node (lf 1466531) (lf 1153009474127659040) (lf 1466531) (lf 1466531)) (lf 17181712544) (lf 3424553)) (node (node (lf 52228882915343) (lf 1044933531652653104) (lf 52228882915343) (lf 52228882915343)) (node (lf 33539064504349) (lf 127556637229126) (lf 33539064504349) (lf 33539064504349)) (lf 69826572574827) (lf 3391869)) (node (node (lf 95119098552453) (lf 1044909887320621064) (lf 95119098552453) (lf 95119098552453)) (lf 141300197744801) (lf 16980582645) (lf 7084360455804573614104)))) (node (node (node (node (lf 1106053) (lf 8264916049926136627228) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 11006148620) (lf 1384489) (lf 1384489)) (lf 1630279) (lf 141303956283625)) (node (node (lf 95668115988614) (lf 9298167921729048674362) (lf 95668115988614) (lf 95668115988614)) (node (lf 11879702671) (lf 891794095449096212) (lf 11879702671) (lf 11879702671)) (lf 8120868889) (lf 116061638510497148659564608)) (node (node (lf 101715094446217) (lf 2023436) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515671) (lf 999889283538616356) (lf 1515671) (lf 1515671)) (lf 108203214755541699262988326) (lf 3277117)) (node (node (lf 35736342749213) (lf 122057803939920) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557073053) (lf 127558247841886) (lf 106115557073053) (lf 106115557073053)) (lf 62129856946225) (lf 1116978479159509020))) (node (node (node (lf 1122437) (lf 9150593952646429409308) (lf 1122437) (lf 1122437)) (node (lf 97318121808009) (lf 655372) (lf 97318121808009) (lf 97318121808009)) (lf 860169) (lf 70926889492541)) (node (node (lf 14161191059) (lf 9372081002112122585152) (lf 14161191059) (lf 14161191059)) (node (lf 62125695688745) (lf 96767358402586) (lf 62125695688745) (lf 62125695688745)) (lf 105785658228184424664186958) (lf 3547567)) (node (node (lf 102265185861787) (lf 98416223682580) (lf 102265185861787) (lf 102265185861787)) (node (lf 3825541145) (lf 1044931877553176624) (lf 3825541145) (lf 3825541145)) (lf 7047274537) (lf 3342673)) (node (node (lf 123705863938201) (lf 74772159496200) (lf 123705863938201) (lf 123705863938201)) (lf 8523341883) (lf 132507192074417) (lf 1080958478233501740))) (node (node (node (lf 13355901063) (lf 8855401018067335692328) (lf 13355901063) (lf 13355901063)) (node (lf 12550774947) (lf 7305649321597894688782) (lf 12550774947) (lf 12550774947)) (lf 7449731087) (lf 141304358887647)) (node (node (lf 86321931657349) (lf 9372063014101892137072) (lf 86321931657349) (lf 86321931657349)) (node (lf 132503030800529) (lf 140747824168986) (lf 132503030800529) (lf 132503030800529)) (lf 70925010329681) (lf 3424537)) (node (node (lf 103914386186389) (lf 891802890870874148) (lf 103914386186389) (lf 103914386186389)) (node (lf 16845873339) (lf 122058407919676) (lf 16845873339) (lf 16845873339)) (lf 1117024664621465768) (lf 3211631)) (node (node (lf 1859747) (lf 792708306576998408) (lf 1859747) (lf 1859747)) (lf 70922862567473) (lf 2056419) (lf 1144050654458658936))) (node (node (node (lf 106507) (lf 9150593961442522431532) (lf 106507) (lf 106507)) (node (lf 59926403915789) (lf 9530343438) (lf 59926403915789) (lf 59926403915789)) (lf 1108003719927611542) (lf 70927023808625)) (node (node (lf 14429642899) (lf 1044933528968298504) (lf 14429642899) (lf 14429642899)) (node (lf 64324987297813) (lf 130852622024736) (lf 64324987297813) (lf 64324987297813)) (lf 15504007331) (lf 3178801)) (node (node (lf 122606352326811) (lf 108857020432435) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570860061) (lf 999907976175927366) (lf 68723570860061) (lf 68723570860061)) (lf 110621361578709332567638062) (lf 3383707)) (node (node (lf 8412490009117514285188) (lf 127552476479496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557105825) (lf 16980549861) (lf 8265096191712208519192))))) (node (node (node (node (node (lf 155653) (lf 9150548914451132366872) (lf 155653) (lf 155653)) (node (lf 6912548903) (lf 9529573388) (lf 6912548903) (lf 6912548903)) (lf 141300197630113) (lf 2023543)) (node (node (lf 1206988891270258698) (lf 8855446057362144362542) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 103915728511141) (lf 1071934784022609934) (lf 103915728511141) (lf 103915728511141)) (lf 5839167513) (lf 70927023611969)) (node (node (lf 1253401) (lf 1153019920025387016) (lf 1253401) (lf 1253401)) (node (lf 101716973625493) (lf 792723699739787300) (lf 101716973625493) (lf 101716973625493)) (lf 64328745918501) (lf 3473717)) (node (node (lf 122608365609119) (lf 13289021510) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723839311917) (lf 15570108496) (lf 68723839311917) (lf 68723839311917)) (lf 140203907735727) (lf 702645114417414168))) (node (node (node (lf 1335443) (lf 9297969746852769595420) (lf 1335443) (lf 1335443)) (node (lf 57728186064937) (lf 11811553292) (lf 57728186064937) (lf 57728186064937)) (lf 15436669062) (lf 1121531563521933496)) (node (node (lf 87970662170760) (lf 9150593972437638709312) (lf 87970662170760) (lf 87970662170760)) (node (lf 11745419407) (lf 122055723565076) (lf 11745419407) (lf 11745419407)) (lf 12691900407449786155032) (lf 9482770506747171700960)) (node (node (lf 828746454143238280) (lf 806241099852414990) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564839) (lf 11006738468) (lf 1564839) (lf 1564839)) (lf 128108608413863) (lf 3440961)) (node (node (lf 10625612834976808796184) (lf 135805658841168) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9298023808194401697964) (lf 130857453863016) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 62129856716849) (lf 1008893187614048286))) (node (node (node (lf 1006706695) (lf 9372026939125384740892) (lf 1006706695) (lf 1006706695)) (node (lf 101716705222793) (lf 14898937868) (lf 101716705222793) (lf 101716705222793)) (lf 876635) (lf 140754468946108)) (node (node (lf 83418980732527781374738436) (lf 8855446079352376918102) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124835161333678124) (lf 8191246166121964421146) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 123710025162911) (lf 3195149)) (node (node (lf 18143888236557) (lf 98416626106394) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526425) (lf 11812044848) (lf 12953526425) (lf 12953526425)) (lf 136904835916005) (lf 3391845)) (node (node (lf 123708011454609) (lf 8781289765007005958152) (lf 123708011454609) (lf 123708011454609)) (lf 12953575583) (lf 140753663541424) (lf 1080969473349779520))) (node (node (node (lf 9740061028098481635332) (lf 9150666016837537234984) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12483657890) (lf 7305757407988951777294) (lf 12483657890) (lf 12483657890)) (lf 117661972979858) (lf 140203773386943)) (node (node (lf 117110136348821) (lf 806222407751811080) (lf 117110136348821) (lf 117110136348821)) (node (lf 8855301943827497287824) (lf 103364830920736) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8657838113) (lf 3211553)) (node (node (lf 103364831715476) (lf 12013830180) (lf 103364831715476) (lf 103364831715476)) (node (lf 9224227824150620029082) (lf 13288210502) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 68726792429613) (lf 3359091)) (node (node (lf 88255274414894044227608610) (lf 891787498379329544) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 96718788228421268288241696) (lf 1728691) (lf 8264843990133075312664)))) (node (node (node (node (lf 155655) (lf 7084306414808068325404) (lf 155655) (lf 155655)) (node (lf 11342766215) (lf 10334978060) (lf 11342766215) (lf 11342766215)) (lf 9445602264933595480224) (lf 2040055)) (node (node (lf 9961593105863866925062) (lf 9298023803242437673012) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 61026184060943) (lf 87970862596116) (lf 61026184060943) (lf 61026184060943)) (lf 991319) (lf 70926889525345)) (node (node (lf 2214797321) (lf 98417296834572) (lf 2214797321) (lf 2214797321)) (node (lf 9002857885867424759972) (lf 103365099356196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15369789605) (lf 3424567)) (node (node (lf 122608365592731) (lf 1112516664597741638) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570745373) (lf 1044957166320730192) (lf 68723570745373) (lf 68723570745373)) (lf 139654084812974) (lf 1080947483117223960))) (node (node (node (lf 1409359877) (lf 8265006121918684200988) (lf 1409359877) (lf 1409359877)) (node (lf 97318121824421) (lf 1071960072789655564) (lf 97318121824421) (lf 97318121824421)) (lf 5436399625) (lf 8389615675)) (node (node (lf 1204243) (lf 9298185939426093072448) (lf 1204243) (lf 1204243)) (node (lf 16040452239) (lf 140747421515796) (lf 16040452239) (lf 16040452239)) (lf 8255135771) (lf 9482770504547611443392)) (node (node (lf 85231410240267290920763402) (lf 135799216144398) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 2023575) (lf 846773494217146416) (lf 2023575) (lf 2023575)) (lf 131407143297191) (lf 3375433)) (node (node (lf 10625756967207516209176) (lf 15972810803) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1564735) (lf 140753461313646) (lf 1564735) (lf 1564735)) (lf 70926084186193) (lf 1008898685172187176))) (node (node (node (lf 9597689991) (lf 9298023791147809767454) (lf 9597689991) (lf 9597689991)) (node (lf 6789194545579406164104) (lf 17180917772) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7449747535) (lf 70927023726687)) (node (node (lf 83418980840616371656237060) (lf 9150666047623862812768) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 106114751783057) (lf 999883785980477466) (lf 106114751783057) (lf 106114751783057)) (lf 139653010940062) (lf 3326221)) (node (node (lf 33537051025421) (lf 98416626335770) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711622809) (lf 8781695110963702595632) (lf 16711622809) (lf 16711622809)) (lf 136904835915945) (lf 3309929)) (node (node (lf 1335331) (lf 84671522357256) (lf 1335331) (lf 1335331)) (lf 12819226783) (lf 2056437) (lf 1080987065535823968))) (node (node (node (lf 92919001391241) (lf 9297969755648862617644) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941055082509) (lf 108861181181966) (lf 26941055082509) (lf 26941055082509)) (lf 134154714497172) (lf 9445881518900173848766)) (node (node (lf 7822230220957683957892) (lf 806234502379896840) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 417811) (lf 891800694397911072) (lf 417811) (lf 417811)) (lf 15101313184) (lf 3227941)) (node (node (lf 18144022421519) (lf 98418102501424) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738222026781) (lf 1071965570347958342) (lf 35738222026781) (lf 35738222026781)) (lf 13429788191944845590572) (lf 3187075)) (node (node (lf 95119098552483) (lf 8781541966586139164680) (lf 95119098552483) (lf 95119098552483)) (lf 141300197744829) (lf 8389566565) (lf 8855148807692109463576)))) (node (node (node (node (lf 548883) (lf 6641602571436743295004) (lf 548883) (lf 548883)) (node (lf 15503581351) (lf 10737680396) (lf 15503581351) (lf 15503581351)) (lf 811075) (lf 2039929)) (node (node (lf 86871083442310) (lf 9298023806540972556346) (lf 86871083442310) (lf 86871083442310)) (node (lf 11142328850567594819598) (lf 792714903646765076) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 8120967253) (lf 70926621089857)) (node (node (lf 88520954929289) (lf 12013142028) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515699) (lf 891802893421166628) (lf 1515699) (lf 1515699)) (lf 1099005867797004452) (lf 3391803)) (node (node (lf 8191210140627843104918) (lf 1466448) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557187757) (lf 1071984262045827152) (lf 106115557187757) (lf 106115557187757)) (lf 62129856946281) (lf 864776900026302492))) (node (node (node (lf 2483200005) (lf 9371810766343270563868) (lf 2483200005) (lf 2483200005)) (node (lf 128104984289447) (lf 108858899480588) (lf 128104984289447) (lf 128104984289447)) (lf 860241) (lf 17114816699)) (node (node (lf 1812127763) (lf 9372026958916594040896) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 738675006653104154) (lf 1450033) (lf 1450033)) (lf 69825498701855) (lf 3318163)) (node (node (lf 102815008776339) (lf 806234503185203220) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639541) (lf 891809490490933296) (lf 8120639541) (lf 8120639541)) (lf 9076870067985174806694) (lf 3211601)) (node (node (lf 106113677910161) (lf 127555362193512) (lf 106113677910161) (lf 106113677910161)) (lf 8523358271) (lf 62129454063665) (lf 1008900884195442732))) (node (node (node (lf 10134610055) (lf 8265096200508301541416) (lf 10134610055) (lf 10134610055)) (node (lf 8560118009301034107016) (lf 84671925010446) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5302181903) (lf 141304358985967)) (node (node (lf 99516339626131) (lf 9372063005305799114848) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751766673) (lf 127553684439066) (lf 106114751766673) (lf 106114751766673)) (lf 6510338129) (lf 3293455)) (node (node (lf 33537050976269) (lf 98417028988960) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819341499) (lf 8781541995173441486908) (lf 12819341499) (lf 12819341499)) (lf 9150666052579048063144) (lf 3309933)) (node (node (lf 15235063971) (lf 738665111048454152) (lf 15235063971) (lf 15235063971)) (lf 1581121) (lf 2056439) (lf 1117024658647875696))) (node (node (node (lf 756688309476966532) (lf 9298023798844391161900) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59926672416781) (lf 1152999578523009038) (lf 59926672416781) (lf 59926672416781)) (lf 122609976533143) (lf 70927023841393)) (node (node (lf 10268893319) (lf 98415418146824) (lf 10268893319) (lf 10268893319)) (node (lf 1466515) (lf 122056528871456) (lf 1466515) (lf 1466515)) (lf 6913040483) (lf 3457321)) (node (node (lf 88521357615255) (lf 12617932860) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570860085) (lf 13288439878) (lf 68723570860085) (lf 68723570860085)) (lf 69826572574799) (lf 3416479)) (node (node (lf 125905692598437) (lf 74774039101448) (lf 125905692598437) (lf 125905692598437)) (lf 106115557171377) (lf 16712114405) (lf 8855301930079440338968)))) (node (node (node (node (lf 1204357) (lf 9297933718055750565916) (lf 1204357) (lf 1204357)) (node (lf 31339370061861) (lf 90167201529868) (lf 31339370061861) (lf 31339370061861)) (lf 98531217821735768159698950) (lf 141303956185273)) (node (node (lf 88520417992841) (lf 8265105220901695832128) (lf 88520417992841) (lf 88520417992841)) (node (lf 16040468655) (lf 108861583835156) (lf 16040468655) (lf 16040468655)) (lf 991329) (lf 141304359002361)) (node (node (lf 101715631349897) (lf 127555362160652) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023609) (lf 90167201890340) (lf 2023609) (lf 2023609)) (lf 131407277777123) (lf 3309885)) (node (node (lf 35736342749209) (lf 127555362160720) (lf 35736342749209) (lf 35736342749209)) (node (lf 103915996946589) (lf 14899052638) (lf 103915996946589) (lf 103915996946589)) (lf 62129856913489) (lf 1134992877669023772))) (node (node (node (lf 11074183301) (lf 9298167905236374257692) (lf 11074183301) (lf 11074183301)) (node (lf 128104984289445) (lf 122052099571724) (lf 128104984289445) (lf 128104984289445)) (lf 1477237857751449608) (lf 14020102025499227619388)) (node (node (lf 10403111059) (lf 8265105231896812109908) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446959) (lf 7305757414586021543962) (lf 62126769446959) (lf 62126769446959)) (lf 105784551419033653416149022) (lf 3383707)) (node (node (lf 102265051635858) (lf 135799619026964) (lf 102265051635858) (lf 102265051635858)) (node (lf 12416622761) (lf 96764271657008) (lf 12416622761) (lf 12416622761)) (lf 66527500738601) (lf 3227993)) (node (node (lf 106113677893777) (lf 9126903816) (lf 106113677893777) (lf 106113677893777)) (lf 8523341871) (lf 141303419363505) (lf 1116987275252531244))) (node (node (node (lf 13356032135) (lf 9150548923247225389096) (lf 13356032135) (lf 13356032135)) (node (lf 12550791331) (lf 738668409583337486) (lf 12550791331) (lf 12550791331)) (lf 1513271053890756686) (lf 141304358887615)) (node (node (lf 117108525703317) (lf 9372081028500401651824) (lf 117108525703317) (lf 117108525703317)) (node (lf 7084346957107568115856) (lf 90170691190816) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 53332689952801) (lf 3162395)) (node (node (lf 103914654638229) (lf 891811143516471332) (lf 103914654638229) (lf 103914654638229)) (node (lf 138001394393243) (lf 127555966140476) (lf 138001394393243) (lf 138001394393243)) (lf 1117024664621449384) (lf 3285391)) (node (node (lf 1351717) (lf 96766150443016) (lf 1351717) (lf 1351717)) (lf 70922862567457) (lf 2056403) (lf 6198808653873847435288))) (node (node (node (lf 122891) (lf 9298167914032467279916) (lf 122891) (lf 122891)) (node (lf 59927477723149) (lf 130851414065166) (lf 59927477723149) (lf 59927477723149)) (lf 1108007568553853078) (lf 70927023808609)) (node (node (lf 10671546503) (lf 1112516660436992008) (lf 10671546503) (lf 10671546503)) (node (lf 93091568025198314593337380) (lf 140748226822176) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 126459139874978) (lf 3211569)) (node (node (lf 88521357582479) (lf 108863664291910) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738221977645) (lf 8781650087062056714310) (lf 35738221977645) (lf 35738221977645)) (lf 110621361578709332299202606) (lf 3408255)) (node (node (lf 8412526037914533249156) (lf 9127690248) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 141300197728433) (lf 16980549845) (lf 8855392002071987912728))))) (node (node (node (node (node (lf 286725) (lf 8855446045267516456984) (lf 286725) (lf 286725)) (node (lf 6912598055) (lf 1044913185854963724) (lf 6912598055) (lf 6912598055)) (lf 7121298999747529801888) (lf 991351)) (node (node (lf 9887652997285959254020) (lf 7084387492795500675124) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103365905588388) (lf 7305604288900155785236) (lf 103365905588388) (lf 103365905588388)) (lf 794711) (lf 70926889590897)) (node (node (lf 18143619751945) (lf 98415820259340) (lf 18143619751945) (lf 18143619751945)) (node (lf 103915996881045) (lf 96768029491236) (lf 103915996881045) (lf 103915996881045)) (lf 107598678076773038304280612) (lf 3522869)) (node (node (lf 87421577519247) (lf 13288529990) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723839311901) (lf 884816) (lf 68723839311901) (lf 68723839311901)) (lf 140203773452463) (lf 756688309945958424))) (node (node (node (lf 89070240841860) (lf 7084387479601361141788) (lf 89070240841860) (lf 89070240841860)) (node (lf 57727649128457) (lf 891816085010481164) (lf 57727649128457) (lf 57727649128457)) (lf 126458200121478) (lf 1153058410315186360)) (node (node (lf 96766755192968) (lf 9298167925027583557696) (lf 96766755192968) (lf 96766755192968)) (node (lf 16040452263) (lf 127553281785876) (lf 16040452263) (lf 16040452263)) (lf 8255168603) (lf 9482770506747171700928)) (node (node (lf 828750302635278472) (lf 891811142040076302) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564823) (lf 130852890460196) (lf 1564823) (lf 1564823)) (lf 131407143526599) (lf 3473729)) (node (node (lf 10625756950164884652056) (lf 140749501890640) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298023808194401697948) (lf 140753058660456) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 70926084186217) (lf 1144001176435408926))) (node (node (node (lf 1543626759) (lf 9298275991627431346204) (lf 1543626759) (lf 1543626759)) (node (lf 128105521225897) (lf 15570108428) (lf 128105521225897) (lf 128105521225897)) (lf 12175328519692063621130) (lf 139105000128700)) (node (node (lf 83418980840616371656237074) (lf 9150593984532266614870) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11216124835161333661736) (lf 891797395863027738) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 140202699579551) (lf 3244301)) (node (node (lf 33537319477275) (lf 10335182874) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711688377) (lf 130853695766576) (lf 16711688377) (lf 16711688377)) (lf 128108608659625) (lf 3408231)) (node (node (lf 8265006124671624773784) (lf 666607517010395144) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 17114341567) (lf 140753663492272) (lf 1008923973939626070))) (node (node (node (lf 84122371432583) (lf 9372026945722454507560) (lf 84122371432583) (lf 84122371432583)) (node (lf 12483674274) (lf 846754800640425998) (lf 12483674274) (lf 12483674274)) (lf 1744981) (lf 9445881521099734106334)) (node (node (lf 6641530511650192507012) (lf 806225706286743560) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8855301943827363070096) (lf 891800692518862880) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 70925010214945) (lf 3277089)) (node (node (lf 1302559) (lf 98417297424420) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 999907975236288582) (lf 1548349) (lf 1548349)) (lf 13429788193594314408036) (lf 3252619)) (node (node (lf 88255274378863047984037892) (lf 108860778528776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 96718788228421268019740704) (lf 9224480056518695862450) (lf 8855139800492854706200)))) (node (node (node (node (lf 286727) (lf 8264898035527627112476) (lf 286727) (lf 286727)) (node (lf 15503532199) (lf 846764694902669324) (lf 15503532199) (lf 15503532199)) (lf 9445602264933327044768) (lf 2089207)) (node (node (lf 9961593105864873598986) (lf 8855446060660679245876) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 61026049777679) (lf 7305649324896429572116) (lf 61026049777679) (lf 61026049777679)) (lf 712729) (lf 70926889525313)) (node (node (lf 84626873552489231146975240) (lf 98418102239244) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9002857885867424759956) (lf 846766897147379748) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 16443580645) (lf 3473719)) (node (node (lf 122606218043535) (lf 108863664521286) (lf 122606218043535) (lf 122606218043535)) (node (lf 95507501207548606221221916) (lf 1071978764487606352) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1144046262788341934) (lf 711654512695427100))) (node (node (node (lf 2483101701) (lf 8855301932278463594524) (lf 2483101701) (lf 2483101701)) (node (lf 92919941079177) (lf 108857020432396) (lf 92919941079177) (lf 92919941079177)) (lf 860231) (lf 8523833403)) (node (node (lf 1543675923) (lf 9298194946625347829824) (lf 1543675923) (lf 1543675923)) (node (lf 131403384938639) (lf 9445804903823055896596) (lf 131403384938639) (lf 131403384938639)) (lf 1826911) (lf 9482761497348356702400)) (node (node (lf 85232590831888008332066826) (lf 12013649934) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361316282518) (lf 891809488611885104) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 9076870068535266394310) (lf 3162443)) (node (node (lf 88521357631633) (lf 15973376110) (lf 88521357631633) (lf 88521357631633)) (node (lf 4362592315) (lf 1071984262045859944) (lf 4362592315) (lf 4362592315)) (lf 70926084186161) (lf 810742500590780460))) (node (node (node (lf 10134560903) (lf 8855401012569777553438) (lf 10134560903) (lf 10134560903)) (node (lf 8560118009301034123428) (lf 127550597431308) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5436465167) (lf 115457138711704186634747966)) (node (node (lf 86321931657363) (lf 9298240000213807661152) (lf 86321931657363) (lf 86321931657363)) (node (lf 132504104607919) (lf 1044919782925271066) (lf 132504104607919) (lf 132504104607919)) (lf 1144037465621446814) (lf 3162383)) (node (node (lf 18143888187405) (lf 891811143248035872) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 108864268189756) (lf 1531963) (lf 1531963)) (lf 132506789388457) (lf 3178861)) (node (node (lf 6644080675) (lf 7305631303900850290696) (lf 6644080675) (lf 6644080675)) (lf 17114325167) (lf 2007267) (lf 1144037460319125600))) (node (node (node (lf 6198790635083801870468) (lf 7084387488397454164012) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926672416805) (lf 8191246159524894654478) (lf 59926672416805) (lf 59926672416805)) (lf 1761367) (lf 9408965512754617893054)) (node (node (lf 2080579607) (lf 806241099449761800) (lf 2080579607) (lf 2080579607)) (node (lf 1482931) (lf 8781541979780278698016) (lf 1482931) (lf 1482931)) (lf 140752589668512) (lf 3309861)) (node (node (lf 52229017165847) (lf 12013928496) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723839311931) (lf 1153030364848586822) (lf 68723839311931) (lf 68723839311931)) (lf 13429788193594314358828) (lf 3219847)) (node (node (lf 99517145063587) (lf 9445624753240890982408) (lf 99517145063587) (lf 99517145063587)) (lf 106115691323553) (lf 8389566517) (lf 8855211858086892765208)))) (node (node (node (node (lf 548899) (lf 6862963500321660567580) (lf 548899) (lf 548899)) (node (lf 15503515783) (lf 846766893925957644) (lf 15503515783) (lf 15503515783)) (lf 1876181) (lf 8658034793)) (node (node (lf 95667176464518) (lf 8855401027962940342330) (lf 95667176464518) (lf 95667176464518)) (node (lf 11879702695) (lf 96766955749396) (lf 11879702695) (lf 11879702695)) (lf 6510256153) (lf 70926620958785)) (node (node (lf 88520954912905) (lf 16576544780) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564857) (lf 8781541981979301953572) (lf 1564857) (lf 1564857)) (lf 1892455) (lf 3440955)) (node (node (lf 8191210140627843072142) (lf 974928) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103916399599773) (lf 130849266565200) (lf 103916399599773) (lf 103916399599773)) (lf 70926084202605) (lf 1008892088102420508))) (node (node (node (lf 10000343173) (lf 8855401011470265925660) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402121) (lf 1071965570347876364) (lf 128104447402121) (lf 128104447402121)) (lf 663561) (lf 139654890217658)) (node (node (lf 10134659219) (lf 9298276011418640646208) (lf 10134659219) (lf 10134659219)) (node (lf 26941189365801) (lf 90170288537626) (lf 26941189365801) (lf 26941189365801)) (lf 69825364451359) (lf 3416479)) (node (node (lf 837756402579759250) (lf 98416223453204) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362543145) (lf 11811815472) (lf 4362543145) (lf 4362543145)) (lf 1908841) (lf 3244369)) (node (node (lf 123705863954577) (lf 1071984266676387944) (lf 123705863954577) (lf 123705863954577)) (lf 4228341807) (lf 70926083956785) (lf 1026915282704957484))) (node (node (node (lf 11208351879) (lf 9150539916047970631720) (lf 11208351879) (lf 11208351879)) (node (lf 11745468579) (lf 720654011073822734) (lf 11745468579) (lf 11745468579)) (lf 7449862223) (lf 141304358985951)) (node (node (lf 117108525670547) (lf 9372081019704308629600) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833297) (lf 10335649818) (lf 132503030833297) (lf 132503030833297)) (lf 8657838175) (lf 3326223)) (node (node (lf 88521223397525) (lf 806241101328810020) (lf 88521223397525) (lf 88521223397525)) (node (lf 105016045559963) (lf 12617121852) (lf 105016045559963) (lf 105016045559963)) (lf 1080992019110461608) (lf 3342701)) (node (node (lf 1368227) (lf 90169080578056) (lf 1368227) (lf 1368227)) (lf 35738356162593) (lf 2023635) (lf 1135039057157390448))) (node (node (node (lf 756688309946753158) (lf 8855401020266358947884) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 33538124849165) (lf 122055320911886) (lf 33538124849165) (lf 33538124849165)) (lf 1108007568553951430) (lf 70927023841377)) (node (node (lf 14429659287) (lf 12013600776) (lf 14429659287) (lf 14429659287)) (node (lf 33538930286629) (lf 127554087092256) (lf 33538930286629) (lf 33538930286629)) (lf 106993846205060452603936802) (lf 3440943)) (node (node (lf 88521357615247) (lf 16577429564) (lf 88521357615247) (lf 88521357615247)) (node (lf 33539064438813) (lf 130855172161606) (lf 33539064438813) (lf 33539064438813)) (lf 110621361578709332567834702) (lf 3539325)) (node (node (lf 6641602578041397330052) (lf 1152996279988125704) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557171361) (lf 16712114389) (lf 9298023787849274884120)))) (node (node (node (node (lf 1335429) (lf 9371720694350722990108) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 1071946878649925644) (lf 26940786647049) (lf 26940786647049)) (lf 127008023044231) (lf 1153058410315284712)) (node (node (lf 97316511015049) (lf 8855401031261475225664) (lf 97316511015049) (lf 97316511015049)) (node (lf 105015240155279) (lf 9932767252) (lf 105015240155279) (lf 105015240155279)) (lf 794649) (lf 141304224751841)) (node (node (lf 6789122479188201341064) (lf 12013371404) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564851) (lf 1153011673150914596) (lf 1564851) (lf 1564851)) (lf 128108608643271) (lf 3350935)) (node (node (lf 53330676293663) (lf 135805256138832) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100905971885) (lf 130856782774366) (lf 139100905971885) (lf 139100905971885)) (lf 62129856913457) (lf 1144000076923781148))) (node (node (node (lf 1220741) (lf 9371954881531346681884) (lf 1220741) (lf 1220741)) (node (lf 101716168319113) (lf 127550328799244) (lf 101716168319113) (lf 101716168319113)) (lf 745551) (lf 141304224768189)) (node (node (lf 7748434236364146507923) (lf 9150548947436481200212) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446953) (lf 103364428267546) (lf 62126769446953) (lf 62126769446953)) (lf 105785658228184424664121374) (lf 3178761)) (node (node (lf 102265185853586) (lf 806234503587856410) (lf 102265185853586) (lf 102265185853586)) (node (lf 12416622745) (lf 1071953475720052784) (lf 12416622745) (lf 12416622745)) (lf 7047258153) (lf 3162463)) (node (node (lf 123705863938193) (lf 1044909887320064008) (lf 123705863938193) (lf 123705863938193)) (lf 8523341855) (lf 141303419314353) (lf 1080959577745129518))) (node (node (node (lf 1122313) (lf 8855446054063609479208) (lf 1122313) (lf 1122313)) (node (lf 102266259734690) (lf 90169483231246) (lf 102266259734690) (lf 102266259734690)) (lf 14430150867) (lf 141304358756543)) (node (node (lf 99516071190661) (lf 9372081032898448162936) (lf 99516071190661) (lf 99516071190661)) (node (lf 8855301943827497320616) (lf 792721500716531744) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 70925010329633) (lf 3195163)) (node (node (lf 87971467575444) (lf 891802894159364132) (lf 87971467575444) (lf 87971467575444)) (node (lf 12819325083) (lf 12617351228) (lf 12819325083) (lf 12819325083)) (lf 7449976939) (lf 3309935)) (node (node (lf 55528894275619) (lf 846751502105542664) (lf 55528894275619) (lf 55528894275619)) (lf 35737953509409) (lf 2056371) (lf 6346382606463792283672))) (node (node (node (lf 221195) (lf 9150666019036560490540) (lf 221195) (lf 221195)) (node (lf 11879686309) (lf 140747018862606) (lf 11879686309) (lf 11879686309)) (lf 6510272597) (lf 70927023808577)) (node (node (lf 14429708439) (lf 98415418376200) (lf 14429708439) (lf 14429708439)) (node (lf 93091568025198314593337364) (lf 1044923081728786464) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1876069) (lf 3309873)) (node (node (lf 122606352326807) (lf 108859637760070) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738221977629) (lf 1071965570348187718) (lf 35738221977629) (lf 35738221977629)) (lf 110621361574202983892762670) (lf 3441023)) (node (node (lf 8412526040113556504708) (lf 130851011411976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197728417) (lf 16980549813) (lf 9150539907251877609496))))) (node (node (node (node (node (lf 548869) (lf 9150593950447406153752) (lf 548869) (lf 548869)) (node (lf 11342766243) (lf 9932275724) (lf 11342766243) (lf 11342766243)) (lf 9445602264933595545776) (lf 1040503)) (node (node (lf 1171471) (lf 8264979113515059462196) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 84672327663636) (lf 1433647) (lf 1433647)) (lf 8120967255) (lf 70926889590881)) (node (node (lf 2214797333) (lf 98416625664012) (lf 2214797333) (lf 2214797333)) (node (lf 134702859460773) (lf 792723701618835492) (lf 134702859460773) (lf 134702859460773)) (lf 13134604255219359170596) (lf 3359031)) (node (node (lf 105014032031887) (lf 16577511494) (lf 105014032031887) (lf 105014032031887)) (node (lf 33538661785629) (lf 15972810832) (lf 33538661785629) (lf 33538661785629)) (lf 139654084813030) (lf 774702708455473176))) (node (node (node (lf 1089541) (lf 8264979100320919928860) (lf 1089541) (lf 1089541)) (node (lf 89464347826477860678582308) (lf 12616957964) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 663623) (lf 2056315)) (node (node (lf 96767761850510) (lf 9371954901322555981888) (lf 96767761850510) (lf 96767761850510)) (node (lf 12819226767) (lf 9932996628) (lf 12819226767) (lf 12819226767)) (lf 6376087579) (lf 9482770506747171569856)) (node (node (lf 828750302635262088) (lf 1112497969141694478) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 2023615) (lf 140748495257636) (lf 2023615) (lf 2023615)) (lf 131407143526567) (lf 3547567)) (node (node (lf 10625756967207516225564) (lf 1466476) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298023808194401632412) (lf 15972810860) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 62129722695761) (lf 774711504548495400))) (node (node (node (lf 2617368583) (lf 9372062967922403770396) (lf 2617368583) (lf 2617368583)) (node (lf 128104984289417) (lf 884748) (lf 128104984289417) (lf 128104984289417)) (lf 5436465223) (lf 140754468896956)) (node (node (lf 83418980840614172431630340) (lf 9150666042126304673878) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318524526737) (lf 8781541976481743814682) (lf 97318524526737) (lf 97318524526737)) (lf 139653010940118) (lf 3260685)) (node (node (lf 15944730714125) (lf 12013748250) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416524441) (lf 140749300564016) (lf 12416524441) (lf 12416524441)) (lf 136905372803303) (lf 3457383)) (node (node (lf 8265006124671624773776) (lf 81372987424776) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 12819325087) (lf 111830139851395718072385586) (lf 1080981567977685078))) (node (node (node (lf 92919001325703) (lf 6862999537914772619308) (lf 92919001325703) (lf 92919001325703)) (node (lf 1417261) (lf 103363622961166) (lf 1417261) (lf 1417261)) (lf 14295916693) (lf 9445881521099734106302)) (node (node (lf 7822122132367603810436) (lf 806229004821676040) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 434227) (lf 108862389141536) (lf 434227) (lf 434227)) (lf 141302345490593) (lf 3326241)) (node (node (lf 18144022454287) (lf 1071955128611618852) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738222026805) (lf 1044943972181082182) (lf 35738222026805) (lf 35738222026805)) (lf 13429734148749317144620) (lf 3408249)) (node (node (lf 88255274414894044026257412) (lf 8191246156226359771144) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115691421873) (lf 8121131109) (lf 9297861658262689251352)))) (node (node (node (node (lf 548871) (lf 9297915703657241051164) (lf 548871) (lf 548871)) (node (lf 11745419427) (lf 891800691847462924) (lf 11745419427) (lf 11745419427)) (lf 9445602263833815416992) (lf 2023655)) (node (node (lf 96217938927759) (lf 9298167918430513791028) (lf 96217938927759) (lf 96217938927759)) (node (lf 61027123585039) (lf 738671708118220820) (lf 61027123585039) (lf 61027123585039)) (lf 8120885273) (lf 70926889394241)) (node (node (lf 88520954929301) (lf 103366105989132) (lf 88520954929301) (lf 88520954929301)) (node (lf 9002857884217955877012) (lf 891802891542118436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15638241445) (lf 3522871)) (node (node (lf 122608365592719) (lf 1071965574978715718) (lf 122608365592719) (lf 122608365592719)) (node (lf 95509714830349899919622172) (lf 1153043558988234832) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 139654017630382) (lf 774704907478728732))) (node (node (node (lf 1409392645) (lf 9150449837458353291292) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402149) (lf 13288128524) (lf 128104447402149) (lf 128104447402149)) (lf 581641) (lf 17114833147)) (node (node (lf 1812111379) (lf 9150666030031676768320) (lf 1812111379) (lf 1812111379)) (node (lf 131404458745999) (lf 7305631313796454940698) (lf 131404458745999) (lf 131404458745999)) (lf 69825498701911) (lf 3162371)) (node (node (lf 85232590957989897477251082) (lf 1044933529370951694) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362543157) (lf 108863462883376) (lf 4362543157) (lf 4362543157)) (lf 9076870068535266394278) (lf 3342667)) (node (node (lf 88521357598865) (lf 15972884590) (lf 88521357598865) (lf 88521357598865)) (lf 4362592303) (lf 62129722499121) (lf 864785696119324716))) (node (node (node (lf 11208302727) (lf 7896071247040891846696) (lf 11208302727) (lf 11208302727)) (node (lf 8560081976655523119240) (lf 666610815545278478) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6375989319) (lf 115457138711704186634616894)) (node (node (lf 99516071190675) (lf 9372026976508780085344) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318390276241) (lf 1071941381092147226) (lf 97318390276241) (lf 97318390276241)) (lf 139652943757470) (lf 3211535)) (node (node (lf 33537319477269) (lf 98417028759584) (lf 33537319477269) (lf 33537319477269)) (node (lf 11585104751533025091634) (lf 8191246184813662093372) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 136904835899561) (lf 3195245)) (node (node (lf 11208532131) (lf 87970057289736) (lf 11208532131) (lf 11208532131)) (lf 17114325151) (lf 2007251) (lf 1080989264559079524))) (node (node (node (lf 684626317392527492) (lf 9297996777246626889772) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 33538393350157) (lf 891790798793261070) (lf 33538393350157) (lf 33538393350157)) (lf 6376054855) (lf 2105473)) (node (node (lf 10268893331) (lf 846775145363636232) (lf 10268893331) (lf 10268893331)) (node (lf 1532083) (lf 10738073632) (lf 1532083) (lf 1532083)) (lf 140752589668512) (lf 3375401)) (node (node (lf 52229017165839) (lf 16577331248) (lf 52229017165839) (lf 52229017165839)) (node (lf 33539064504365) (lf 122059079008326) (lf 33539064504365) (lf 33539064504365)) (lf 1957999) (lf 3375485)) (node (node (lf 99517413531813) (lf 9127460872) (lf 99517413531813) (lf 99517413531813)) (lf 141300197744817) (lf 7852564533) (lf 8855220865286147522584)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7084324429206577840156) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 90165322481676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 15302557828) (lf 113643749955258445950943288)) (node (node (lf 95668115996815) (lf 8855446063959214129210) (lf 95668115996815) (lf 95668115996815)) (node (lf 12819243183) (lf 103364025614356) (lf 12819243183) (lf 12819243183)) (lf 991317) (lf 70926084087873)) (node (node (lf 101715631349909) (lf 1466380) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515687) (lf 11006509092) (lf 1515687) (lf 1515687)) (lf 108203214782563847118798886) (lf 3522875)) (node (node (lf 1318945) (lf 2023504) (lf 1318945) (lf 1318945)) (node (lf 139100906021037) (lf 140746079174736) (lf 139100906021037) (lf 139100906021037)) (lf 62129856946257) (lf 1080949682140479516))) (node (node (node (lf 11074084997) (lf 8855446047466539712540) (lf 11074084997) (lf 11074084997)) (node (lf 101716705222821) (lf 1153030364848504844) (lf 101716705222821) (lf 101716705222821)) (lf 7047094281) (lf 2072701)) (node (node (lf 10403094675) (lf 9372062987713613070400) (lf 10403094675) (lf 10403094675)) (node (lf 35737416622121) (lf 792718202181648410) (lf 35737416622121) (lf 35737416622121)) (lf 69825364418591) (lf 3449251)) (node (node (lf 86871888846994) (lf 12013699092) (lf 86871888846994) (lf 86871888846994)) (node (lf 4362543129) (lf 999895880608383024) (lf 4362543129) (lf 4362543129)) (lf 57731273498665) (lf 3293521)) (node (node (lf 88521223381137) (lf 130853897093228) (lf 88521223381137) (lf 88521223381137)) (lf 4228341791) (lf 141303419363561) (lf 1035922481959714860))) (node (node (node (lf 13355835527) (lf 8265105207707556298792) (lf 13355835527) (lf 13355835527)) (node (lf 12550791341) (lf 87970459942926) (lf 12550791341) (lf 12550791341)) (lf 6375989263) (lf 141304358985919)) (node (node (lf 117110136283283) (lf 9298276037806919712880) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751733905) (lf 130852219371546) (lf 106114751733905) (lf 106114751733905)) (lf 6510338081) (lf 3227925)) (node (node (lf 103914654638235) (lf 846775147242684452) (lf 103914654638235) (lf 103914654638235)) (node (lf 12685107355) (lf 999902477678149692) (lf 12685107355) (lf 12685107355)) (lf 1117020816129425576) (lf 3162479)) (node (node (lf 15235080355) (lf 8781388844198808289288) (lf 15235080355) (lf 15235080355)) (lf 35738221944865) (lf 2023603) (lf 1144046256412147824))) (node (node (node (lf 756688309946753156) (lf 8855446056262632734764) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 59927477723173) (lf 127552879132686) (lf 59927477723173) (lf 59927477723173)) (lf 1108007568553951382) (lf 70927023841345)) (node (node (lf 10671546515) (lf 16577003528) (lf 10671546515) (lf 10671546515)) (node (lf 33538661720085) (lf 10738303008) (lf 33538661720085) (lf 33538661720085)) (lf 15504023779) (lf 3457327)) (node (node (lf 105014166282395) (lf 1044938479656304700) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570860077) (lf 140750776959046) (lf 68723570860077) (lf 68723570860077)) (lf 110620845065368920025317422) (lf 3359103)) (node (node (lf 8412526040113757855906) (lf 122054918258696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 141300197728441) (lf 16712114357) (lf 7896161310237346398232)))) (node (node (node (node (lf 1204359) (lf 6862999529118679597084) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 891809487940616204) (lf 57727649128485) (lf 57727649128485)) (lf 15436792007) (lf 9445854497302812360888)) (node (node (lf 97317584773263) (lf 9150548936441364922432) (lf 97317584773263) (lf 97317584773263)) (node (lf 131404458762415) (lf 1044916484390387732) (lf 131404458762415) (lf 131404458762415)) (lf 8120967193) (lf 141304224686305)) (node (node (lf 720660063086346376) (lf 130853897093132) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1466535) (lf 122056797306916) (lf 1466535) (lf 1466535)) (lf 131407277777095) (lf 3375425)) (node (node (lf 53330676293661) (lf 16576774224) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100905906333) (lf 140752387571806) (lf 139100905906333) (lf 139100905906333)) (lf 70926084202577) (lf 756691608480841758))) (node (node (node (lf 1351813) (lf 9150666010240467468316) (lf 1351813) (lf 1351813)) (node (lf 128105521160357) (lf 7248412684) (lf 128105521160357) (lf 128105521160357)) (lf 876623) (lf 141304224719037)) (node (node (lf 1220629) (lf 8855446078252865290324) (lf 1220629) (lf 1220629)) (node (lf 11215908654132681343016) (lf 891797393983979546) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 105785658228184424395685918) (lf 3227913)) (node (node (lf 1286173) (lf 846775146571595802) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 122057602613296) (lf 16711622837) (lf 16711622837)) (lf 108807751488355205487820840) (lf 3318163)) (node (node (lf 106113677861009) (lf 639585919246123016) (lf 106113677861009) (lf 106113677861009)) (lf 12953575611) (lf 140753663541480) (lf 1080962876280012852))) (node (node (node (lf 22541666164743) (lf 9150593959243499175976) (lf 22541666164743) (lf 22541666164743)) (node (lf 11678351522) (lf 7305703364793423233038) (lf 11678351522) (lf 11678351522)) (lf 14295916691) (lf 140204578824415)) (node (node (lf 117108257235077) (lf 16576544819) (lf 117108257235077) (lf 117108257235077)) (node (lf 8855234388183685070992) (lf 96767761055776) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8657838161) (lf 3277083)) (node (node (lf 103364831715482) (lf 98417297195044) (lf 103364831715482) (lf 103364831715482)) (node (lf 16845889723) (lf 130854501072956) (lf 16845889723) (lf 16845889723)) (lf 8255283307) (lf 3342703)) (node (node (lf 55528894308389) (lf 103363220307976) (lf 55528894308389) (lf 55528894308389)) (lf 70922862469153) (lf 1859795) (lf 6420169582758764707864))) (node (node (node (lf 1206980094170578948) (lf 9298239971626505338924) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12685025453) (lf 8781650056275731136526) (lf 12685025453) (lf 12685025453)) (lf 712789) (lf 70927023743073)) (node (node (lf 14429642887) (lf 1071955126732570632) (lf 14429642887) (lf 14429642887)) (node (lf 103916265447589) (lf 6936768495413189017636) (lf 103916265447589) (lf 103916265447589)) (lf 59930162520101) (lf 3391797)) (node (node (lf 105014166282383) (lf 135802974240838) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311925) (lf 1153030364848816198) (lf 68723839311925) (lf 68723839311925)) (lf 140203907735783) (lf 3539327)) (node (node (lf 8412526040113757855876) (lf 140746616209416) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 141300197695665) (lf 16443547861) (lf 8265105198911463276568))))))
set_option maxRecDepth 524288 in
private def p21324 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27a2531c2c3034e0a1c0b2809893d30acc05380a9009611044f48a2d15ca2d9404183d70d921b0c39f876d0dfa1b8c16182870132059453149e9809611042248ae913d228c25a8cb4f16d611545b24b4f889611245bd49e987ae020c36486c30e7e1db437e86e305860a1c4f48098880310045b14ae18cc6132a563c6590b152b160e881f495870d0c20244078682101a55dc441087a3032531c4d7034d28d63ad8718946709c41378a3293db143c0fd46cb8e3a1b2a200c401089a29aa4f4c16513d91d4e2208c60880327a40b28449088210f4200818102ea2d3c62e8ac316a628c2200c9e902ca11342258a63089210fc2008b4f16a22b840c4856915762894220843d02861d4a200c40108922dba507c5b70ca6162a504c10b03451b963ad86e4880311342258a6313d205940c48ac7141e0f5c4f48165089a112c53182b3080205440a28a088803110421f8a35141210045624a35888210fc61e85691466020c51a86c2987b110421e874d16ff1dac36d812f05562df61a68b7984ca310c1304a0f93d20594220843d18be311c5078b5382961d4a576c02118c52b1e225843f16fa2bb4563856907ae05143a78a358eda1b8c4f6c4e1034d27a62268a6b169a11342258a6318ca11244f48c67146a279c4f589ed146f139c61e4a35889a112c5318449146e28d45bc8c69146128de225844d14c6319451b4a358896113453189e909ce112c61e8a34946f2dfc6348a36946b2df46348a3493d311342258a6305662b9c1eb89e90eda1bec161828714df025c04c804b015127a621f874f0ad227a2531cb5314de09c45314b5384ce31b45a88b5304da31ac5844c6d84ce09a41388b1316fa31ae155864698cb1134535843f16e615a43a7876d0df610d463289e518cf012c04d809298cb319c0258c65013131a60148c5898cf0acc054809718cb0a1c16183d907be2b82631c38f15d70d3413249e99466110436189e90106012c0a8809301362baa630c1510105317621f8b7918ba2d3a62fc43f15d62b8462ec2710ad127a6361874f087e15a44f48a3318b700a40404c59887e30d262bc6110c1a133a62ac6110c1a131a629c18f079a0262628c1d10049313e18f85e10a5d31362dc8588989708f40394c49830230a2623c18103122aba622c143183602bc60446df8eb61b7a621c1d1050931062dd858a987f07441324c3d8cb2132a61dc03900e530e631e863f0bc930de10f8bea8e3f1c7c1f14c0b850207440fc47538e9a1d4c3b5873f0db61b246054c35985a0202619c4fd1863119420b44018ad22efc04143f187e210041964c2f85e60bc40124c2d977e15a2615c4e115e52fa6014822517d130a61558098984f040c0d0807304320b12612c2ab0129308e39f86fc984305d409b44d589aa30842698b9e98432e2426ac4d509be2e0260fcbbb08453076124811900e5306e03c802f029a01fa60cc07100de0d1c0904c17805e02145df8566982b1cfc3a94c13807e105a5fdc0f908ed1b3630683c917f519a630686688d7b1b343b586bc8e5f1cbc2224bfd8d961c7439c46bf8eca1afa312c60b0c491de63b6874e8eef2ff417e419186320c540c8471f8e3e1de43bb461f8c160d2430f4c11894e05c40964c0f864a1032606c0af0259302e03f8003025930260968c0797821b02602c45d08f11c463bc87108e0315242c746b78e020d3c35b8714980708342984b958c16153c30f47678b6a16b42d08b948ec30f0c2064705879a162235cc6b90e090bf617382fc8d6b1ad4389834e8de71d84379430f85da0c3a37fc6ff0ecd30060d287638d861db4371474795a629140a18af48db31da436c46bb8ec21d1a2e3c6bb0ec6171a5ffc4f70a612ff639086ff8ee61bfa5fdc6330cd11c1e35d870706211bc639187690de12fe62ee832c97ef18bc2f24bf58a420cb25f9c14315152fc6177860d0c661792185c2ed06152fbe18281fa869f0ba41a7464783a2097a184c2ed0611190e32385cb0c852fb630880f508ba11da5e9c60b0be61fe246cc5d90a25215e305885690bf17ec322485b875e0f941888bd30e3d124e3058492881f183c10884f90a5d049e2e585db08d5047e0938319023d102e20783150815215e1a485f50c45215645788d70cee2362429c1790e9702dc09b43ff87fe0fbc19646b38d661d2a37ac6f50ed21c2a3fec60b0692189237bc7610ded094e1a380f50249093e127831704a51fe61a4862288fb1fe43fe880308fa201a428c34b0c49124e1a586228903120442d885f08fa2152240c49310ae12044294493890e124c42847f98fee1ffc24087f88fef121c24987f68c3b17cc30e4beb806209ac5f4c08117cf0b045f2c6c30eda1bea5f1c093012a01c403780fd07960d1c5dd4be1853616225efc11501c91bb639f86ec97bb0a2c0454bbd80622ef4040c0790101022e03d808a97b70a6404a4bd980420074123807097af0d1c12647298ed61ca25eac5990acd2f4e3bc870697a308e40384bcf80422f3628f8422979701240454bc9848201c25e3c6c1178b1dac3664bc382260cb25e0c76b0db52efe3a9873f0d912ef60f286eb8d8a1d9437540d98a02159a066c0cd01b200925ddc60f041a0cb25dcc3c90c660d8a5dbc05108452ed6106852e976706dc0b1424581ea11da119c24504660cb25d8c32f06ce0f825d7c4f30a2d) (ReplayFast.packedGroup 6 0x1412666c1471969332e0b8808899932f1c5e54cbd807232f2663c6cf0d86020a662c6ad0d56330e317866c998302540d680988d7713dc29743118d760c4265fc45d08ed32ae22c8caa9787046c5e14cbd80a201ba65dc32d197303dc07d8024996f2f140444cb5815e0232659c51f083d32c6143808a995f01440124cad97da1082036cc5d00d932ae0218bdc99531964653c29b0b1532965e68019082d328e0508247022a01d2650c0a1193f091c01c8070993b184c08184a29937028412382e28e431454211471387c61c4c3904c998096026c63644cd8b1e133428a846d0261325e02b8c95850e02623bfc4670bc91c5e38b877e97e705545f9451182aa1d2a285c50b0a221792649c5f30a8613dc2894c918cb21aa2647c1130461323628a813098f700ec63d4c8b807232260288070990f02bc0964c85805201fa639c51f0b1131162538756983b09cc62d4117821e045c19641dd83ba1aba60bc0430115304602b8c249813015c04c487d8c2a21f25f9c0b701cd2f8e290821697630204000808a975f0a2c5e5474182e21d04005808896a315741458578969f015c5e6424380ea08c6118824306591fde02b80928f03010c3608bc501151dce0288c728ee30d3419c476d853202623b5c04b17c517662e985d88ed301f4622476580f2305a3abc02f18111d0e01a8c1c8e8301f46084651828e2fca24fc49f0fed185e3048bae8a33182428c45178c12145a1a8c2e906a1181630286168c9f181c327464d8c0e194220dc6070c9904c6208841a825701f4095412d80fa04c2046c07d025901ee03d808c85f70b9c17d408980f60222393c3ad176101fe03c807e810701e4041408580f2021238ecb51088e2d3a38bc7270e2d1c263b487088dab1c7436a46e98eda1ba239fc7730ee11cf63b987428e271dcc389473b8e7e1e0238dc73f0e35005e3b280168e5b1d9439d44458ed61112357c76b0d5d1c363b587568e171dac39e44f58e8213d2222c72d08890c4638683108e131c2c18846b18e120c4200bc6b1002d1abe35780169797114c03d8bca9807183c6014bfb88c22fea5cac34917292ffe3078bfe90a3182c428461d8c1618723fcc60b0ff1199630686648cdb183433646678c1a199a311c60b0c4519ae306866a817b0bcc05e46218c161882186c2ed061914c630785308a5b183c2964bb58c1e2ed2297c60f0a5d0916308824488eb184423a44778c2211da23dc61108f5313e2eb8c4e97a7153c5e94c83813e320602b8bda981301e40a380af1812021263fc0a117a3014401b8bd098fb09f43234c7b865a045c18180e498f309f40fc4c77847607e263ac6150fa531ce01b8c5098e3090c118817702e60cb2637c0a100a231b608a803500dd1d7639f875c98d3142428685e498cb192c2bc4c638a0215b2630c03b03f131760268c5c98bf0fb414f82e298bb013c1964077848e01d603a801900ed30fe14d825e83ff08fc19641f783fe00740fb4bb980aa0ab404a4b8d830a0cb25a8cb51089e11445c64b9782be1e3a5bfc24906591c3e18887270e1d2d5e40d81bb10e51b763b686dc8a67156c2ac84f70a6529060c48a4095db289c574cae302862af2361c76d0d8525d64b98975065929961778bb8948304dc51dc01f012527a65f282c493bb2f94161475b854e0cb23a8c34316ca04923a7c65b055e162a38cc34316ca04721b1c2ef078e0d8a37ec6fd02a2051450546fd9426052c55845d98bb214c42c746db85de0d8a23cc2ab04bd10063088478825f0f5c16140b3880204bc059844708a629942278b570302319c4ee412f8802114c223812f14e10e3e1ec838e88830744131412f81661004227844713d21b6c0b2818102ea2b2c0978a3b02960acc220843d01062dfc36046db8802111c36d8a39027e052c0a986fc8db71004223844f170210042238b85080202cc36d844713d204bc21f8719088e18e45748b888e3315a43a787510eda1d6c37d871905860a1c57680988db702cc6338401088e27bc2008447089e2e0420080b313d2111c09783d907a61b6c5208ae9172d29060598401088e31a45748a408db718dc2238b8909ce196436d86a8825f09c409749e988a2111c5c349dd885e2772059c401088e02cc5aa4753850a0aac61f46fd95921d2c54e46f5885e27ba371c02103f11b6e2db843117050ce615589e881671004227844717021004229844714e21004223845315de114419c8165031226544c88a3901662b2219cc401088e11445c382b305270aac537412f84ce09a46358b1a816705141eb8441087a09bc3a986c90d821b0c39f876b0eda1bf436d86e305860b14096812f034608041da80b306720c4437a8292988f138c0d34c4381e2306261ec169181b135c08581a4980b06243a54b7d8e9e1db4399440188022d325bdc28717d12d9619284048daf1d9436b4b5383a207ea518c2ab0b151b9e38e86e693cf1844602440188022d8c226844b0892279c5358b7514622ddc5b78ae9830228da518c63916e5279e5178a330566110421e844d15ce0f5c0a887530d921b0439f876b0dfa1b6c161828714d6279c537816503122b045be812e94130f5c0d349e984ca008404c49e7946611342248ae914da28c41eb875302a21b24361873f0eda1bf437182c3050e27a404a80970096059450489e693d311245748a3102a2)) (q (ReplayFast.packedGroup 6 0x18b41a7871708350bee17d86ff0c0936a605b81349b4f054c4ef4c7d853631f26d2c147148d2bb637e8aec99ff18040708cfe8ffb17b417e45e98aa21ff217dc5e905f5368e2fe830a996f113465b8c849aeb11646ba46eb8dd6079a21ec43d0119368602280470e110c3619f830c9b3f0cfc2fb830a946b28d4363443d887a02226cec6bf00c5310e1e5806f00e203ec621811904120cb25f2c2c317ca02126cdc2c517ca020a6ccc5f50925365e10982b09b2b19740c184ca90a321443fe80749b270d1c1964d9189a6116a6c7c03705fe08f40fa4d8d89a2132a6c5c35d027136261608335058533960188ce49b0f099c6354d85865a1d6c1a9825c9b07087413582c48de305643784d8180ae009211fc2ff047e07d268bcd17058135fe1a3824a9afb0ca41254d7b867a0c226bcc1070349312e01b8c4a8af7015c39b857b0eba110c2ba4d759aea022a6bbc35d04b905ae022816b01111b8e00c86e29aeb1b4c3ae85789ae70084207842298f300dc63c452d89ee14b26b8c13d004609726b7c28b1adb2f9c0414173817605cc09b4d6b86760c226b4c30503e9191e14086469acf05646024d65845a073c0fa40e9816a0444074457b8e6e1cc43ae870b097a12e40b2846d0132109414385150af5358e04c81b501291c3e224845a876f00e420b42e985d20edc3874d61840614662798518989b0a846264d5f8896165c22d477d86ae0982327c77d0c9d35765be85669ab707446acc35704c5159631b85649aaf09cc040488587be22126aacc0700fd354e39f819499db0164676440780d60d1c08e42d785ae101a595c14b0e8123160e881fc910b138c0d5486f80ae1082204c343081121b619283150249219e00c8706902b09d404240df88461002068c0df01a200921bac381070e0dd44424371902a0dac4098367102d0dae40a836b06e221a236fc0af005e1b7c096437985da21bc462886b06f2204a40ac81510ce0df443648c590de0dcc1b8881a90df0bbc176886f10ce0e2440a4775918a1dd2586cb0d10e621ac1b3886e961b2c34436837310d12c361b6837f10cd1c96532858a8def1bdc3924b0781e603bc0124aff889a022a514c2a505520cb2430c21f10c1286e284851b03b92316139877a8e832f045e284570e81201e07c80249007074401b81fa8dbf1b7c36380848f77183c306858e8f6309ec13c8afe8ef71dec5958275160d1dee137826b16191dd63ba8a2904d2286a243c7b30f62121c3dd473f87960f1c13243e38c520f8c31d873f0ef508a61d782b7040208a23ffc807118a1ffc24d8802918b128424e88c4900f1214245848d100d216e15b820110b52856226807a8eeb09cc1368271142918162f486048d731ae43ba49e380a230ea460c42d086625ea45ec60f0c1a161a45dc14b0105127e02c842289331bec3618d18892b00ec072448f816a0392244c42d086610e44f144838586345c5e5447d88fa123c24a84890906230224ac8bd092a2312247c499093e123c45d4d5192622f2c4c64d4f98ba01ca6a6c55d089611126a5c5af08b532de0218cb70d8135262b38d4789fa105a620c6591881351633784f09a87059423684be9a8309cc2cc85689a7f12740614d3d80a2108269dc14304e6020a699c6c3178a34cc03f40fb81f603c40374c2d985a021269cc17909911dae01c876a9a6f2ff422d4d3582320c0618080e49a6700040444d318046098a114c33504511bc605b835702750f962c082130a5d083e0128c2f041e0cb2114c2290de20f92697c0511799215e5e98857082d1fe635586a90be21fe268dc0310a02346a696c05701290f8e314841a87630ec41f14d2b8c5e19a263bc03f03a2143c63b4d29806209e404047038a022ef2379c3cf0cd9089e0ef82fb044e1bcc3814d079a0e1d2a693c28717951dfe234877e90a7055442945538c16154a692c1090185348e36a87389a43059c0444d1f97fa01fa68ec0291a37159c5df80809a3300bc0404d17978a1be2625c11918953456291832c9a272f146864d11803e01ca069c02501a607f2687c33b01d13436024845301111b4608586d09a1710842398c189a130a2c03d476b80a2108c3b5842097bb11645ee460586661812683c3c7027517fe2ff845d08d5341632a86349887310c03746d180861b42681c1650e95340607e847a97ab15745ea409d809602725bfc23516fd33fe19e830c855b0ab4157832c8eb70a8c3ad4cfd831a063c1964bdb88c2100204ec09d17b5118e05c847108c533ee0b484a701192e3602980550659061e0c38b8c99f3046462e4cf783aa0cb2383c02103f51bbe38386ef045133d62c585410b1d33ce32c84f08da305bc26b8ce9034a1b943684cf1806e01bc0398239014d33be088832c99db016c1964ce988ae33a255dc16715760222675c0af018533a60b7808899cf0124229816702862f1e0448bc700fd3236646858898f3074463c4ce584d602020eec1d909f503260ee80c899a317dc668475782e21d5a03bc0a100ed338e1a0824c83db02dc07281ed00490d8e318836299c3117c2354c678302319a66fc09b0096309266ec33b0615336e07280e70c020c2a66cc2870a2a1622397c6cb0e5d335e155826499ab0d8409d4cd388ae305a35eccab0d7a018a665c4571995334619f862098c307446304ccf82ea0262282c7450e7a) (q (ReplayFast.packedGroup 6 0x10bc2138e84897b136c25e4e85813a27ba741c4e50b3e116a209c1891b8507360e684129d0309fc3be4dd586ae058a40ac039185d15c60a58814897b129c0b4814300f211542b0807f00261b04361870b1baa1ccc25e85710e1d205601888149cff10b451e4e7d89ca116a73dc033029e0bdc0604e5f81ea11ea6cac4e11abd2df617b81e68dd7054c17b86eb010924ee5be8e2a927324ec49c832c9af700dc72f4bf99af601d255ec14715792a1e54b814b150d2abe0a18ac8951302bc6ca4a85951205340a18a8495132abc0a38a888ba7174c5fc4e7986fe206a73bcd37010139d64e7814313951e763cb87930d021e72623c3db188d35de14b8d769ce72d740a88af69ce3072c3574e6f86520c5c090405f83c2002c02f80c094a305a45284927924a249c2f24a7f889629fa736c14315a939ae05b815501c939a60b78d0c99f300d40388cf900e9399e1ff84089ccb16f45c44e6399a218842f981fa9b67164417142e5809e091c730827f187e36cc172853318ba0fec2e886209cc3183c30585589cbf0bb417881f487cf0a5c1f382da9cbb08e46fc4e5b829a271a72cc15113bd1ad60e88db31bf208ac0e8803b1bf208dc1968ced0d69395e14d82648ec71d8c03f42998532302272ac61b19f90b862de83fb05c1394e16d84030b7d326e20185bd193539460a58ac898f7055463d4e4f8c6e0e8a726c6391c05392e28f8cb3093e161c38284770bb619a2724c29b04fe0b72723c27f187d3916010801d00dd390e2ed864083bb14740ee4c79847231e247dc8fb11f20cb2416c82d0d1220fa720c22b052a0b6a71fc15316b538f6306858c98f702dc63d4e3b84fa098a71bc5950aba38da71cc853159136d613f85b91b6938de31c81531859380e2ca8e0297630a0c5d84e358c1618343554e3382f2055c718c357027138be31b8e138c921aa26fdc5bd0a3e384c24f8dfb046538b62ae85970ad138ae2ae85970acd15f635585590c9215f2709c5bd1c2501b65e1806c9c27147c5e68559093e016c30d832d1bf70a7c32d858c8dff147c37f457d8a2a15f2303c6070c1215d223ac4fd0482302a185ce1308ed03a623a85cf08ba37ec074815b0615374e26b8dd29c53050c0d24e278096026c5e44e2587fa055c0e24e23815230426aac5990b522e4a2b0c1431aaa3882252c1d3004911162b084a5088938860a18cfa97cf2f9c6ab4e158896385270fc4ab0952171a3a7c74f065938761358b129c3715242e04e1985de0bc41324bc9806e2f2203ec45500f9385e0c080989c2b15742bb4e1388ba039a708c401099d383e5bf8bc300e9383615585889c17045c0734e0983020aac6044aeb83a22baa532ca6516f11ad605a80248d631ad435844518aba1144222477182ca1dc26f7c1071bdd381e1e2866a9c0b02d46c24e038aba15a2700ca0f0bc9145e32f86348a0b13cc282851685ff074414082ff03f937fe306860f1bfb0aac2c7430382320c0a17dc37f05f502ee05d802486130bb417881fa83df07bc19d839b061137ee01a8111016a039a11ec04b185108b611e822d065904ee0ac813a9ba711bc6e9430386061252097c271025d37e60e88df88267044405a810081ef03dc0994df985020baa6fbc28118d52d2e2d38597169534562d185b3175928263a18d150845231614088c4828b05145044a3b831228ec09e4df597f6009265ac141196937ce32c85b7146137b61578d8d831e02625f1c1d517c508be0e88dec83ff08bc0ff45798aba1ccc3ac8d5f1b1a15e26f8c0bb027936363248d8c9bdf053c0d54ded86ae0a0412e4dd382d2129c25d407d80fa374a1e3c357074d064e1e1840482670f1c09981929bd70f7c1624d5d9aba1c3a6f4c70d0df1379e0a881a69bcb012c01b8c2e8ca319446f2814d156137963288a869bc708dc18181f695d31bf45744de182a22bba6efc1631b86057a6eec60f0c22015c2124ddb827e05440a68ae916b2301454b4ae395c6054c5454dd9889611245ce4dd78c1e10926eac4491ba7129c2224dd18896111c5ba4dcf85e60bbc09d4dcd88962aa26e5c4db09ca2e7a51ac085146a0e326e4c0b702b200ec18280ea8e1f136c3874dc7804604d2462c03b060a23126e2cd3700fd370e05b813c9b83184407e832c8aa7183c2a94d95828e04aa632c45518c92ec618281f684870284121485b866a216a55dc14115750dd62268bb086d70dd41b54757894e1d5a36fc1470dbd346e13c8d1a96a316645a842fb86660bea69ac4e71b2922ee13d88ba8f6309cc3d844f5806a34d2209c41309e903a601a80e89acb00dc6b24d618a6e35826adc2811ab531de13e8c769b7f05e451b4bfb8c222fea5cac5f317290c1e2f2830703f9301e603812a9b7b16642bb4dbb9ae600926dcc24100e936de0b2813c9b6b0a6c17041ed806a02dc636811502aa028403980e5067607b41264d6985361df25f9c035022a2fca382c7050b0d323e27b854517690c0608b830085d700ec6b442e78a1e304a063c2eb05ce127424880c68487090c0378c8f00e1090e027804d1786090a6d8c1791b6136ce13f8353052e09726d8c157026d36be1a586209b5b05fc5bf4dab89c235e2675c0f508413186270845a97c3115c1438c168edf08ec63040cf819e00922e3c5c70ede18ea38bc14119d51bfe2dc8be08c0b117423a441b8772) (ReplayFast.packedGroup 6 0x116a0cfc6cf0da62f143618c230e62020c161819f08b5239611b85af1212241422688e500f62f143988c6091cb24140b389068cdb19b4351406980d2019c01247e9828236aa3efc2f105de098a3cac8ff043a259a11bc2370f2a1f7c3f485e10bc617442ee88e50dc2109c49348e58fd210d447147e9922e239c0b38143196e239421388f504ce1fa4370898d04f2256a49ec7331a661cc2472c91711ce050c04188e5089a059c3608bc5137923964738167122e050c360844d178a022402086c70dca32dc17882f3004a36ac01e88e491cf109c49e88e7127a245c6e7813f11ea0bbc1798db7196d24f648b89410d8224f46e7813f00fe020c013803104ce1dbc3f4895a927b252c694893d0fd20a0c133893f02a2020a4dec9bd011125065e2844d05de0bcc4de808902ca1b8409e8940955f00cc5be48e7886a239a4f6c427122126f6020881493331cc46af494d85e20bbc72b490782ca0bbc179813d120d23a668986c090bb059c0d247df90ba1f7a446c27d0fd1217601c84270ede25323f9c28704c91fae17882ed13d91fa611c8d7a8f2b08dc3ca809d0fbf10d44744795846e027417882f30f2a015c012803d086a2384472814d18361b1c27081070fd11e5621a87948fb710d44784795813a3a1c4784777886a23823b7c2f105e632ba397c04b10291c9e19783670eee1c9a37bc83106e62092370c051102908de11b865d886a23b211bc81500a2109c4b4422b9d0e08dc115809d0afb10d44f242c982862b0214cc2791a520a465df8e2a845708dc04e82c904560a642be422b8dc20b2402b8237052215bc04e803d185e10d46ca87330d8634a432e8e75010609ec4ef822b13a91b8616482910ade00f42b2c05710de35cc6fa42c9846e0a4404e82c9073710d44dd42eb8b7a292a164c09d086a365439986c31d2634a43b789d4853310d411b40098012003c6a642379d0e2d8c14c8e8484570a0c1158d7305d508ae02b8ddd045608dc164429d8dc2069214cc299147104ee05b835b02750a6614886f705320a72164ccfd05910a7621c8b82853300a402b803d185e37742ae886f084611cc291865d155e01fc3648c1505320e6c27884c3098216f41ff8c0905920a74196861b0ab61594352439b80521974557807f0d8e1b94362872d0d92305402b84230a3a148c437847108e611b401e8c2f0aba1cbc747839b0b7a15043ed841708ca2e2458b8279185a042c251868903550e6e0148aaf00fe1b2460a8ddd0f2a1f6c41b87cb162e09e42b38877059e0e6c42e81df11191f6e2718b888e5f15745aa85731cca1cba14cc86f0aba16543ed84c305311f6e2c880290cba2abc03f86c9182a015c211851d0a4621bc2388473007a30bc6ee872f17121e561fd876d987216fa397cb5504f62e2402b84230a4621bc2398c2f1bba0ffc2df86370ad613f420b885f0caa395426546f7852200a401e80570aba15bc27587f30e5e1db455786f700fe164c68d86c117821e543ed8425081e009405587df156633ec58c47df85060c141758c8f03f91f6e02b8bfb004a074458b479596aa057c13d88370f2a0b5440c476d80ae15bc05b8dba8e5f0a4401487f309d61cbc557876c8e5f1bc45aa815100fe1bc45aa856f0d9230542b98e651712015c01e84230a4621bc61787eb1d311bde03c8acd1716050c253856108aa01fc009872e8cbb062414c45bf8d5a1aa430d865d065915ce13d8e4c85b31b0c3998d9485230b64148809d0ae626ea2bec433137915ce04e8d950e661b0c60d89c687c310cc52242d9886a0a462b98291153e027421c89c4852302744f78e8716c628e4082814d18361b1c372857d0532027408f85730ade0acc04381650312068c0ae8783011e1f7c1d78b830b261f942df82d905aa19bc3ed87dd066a080413d83e10dee0a422becc1b0d8e1b940a681050afa1fce26b8b808fd703f414c4573813a27bc2b98a9c8fd31b942be476d80fe1b1c372810b0afb15f40d245738ae628e22bec165053115ce2b98e8716c515ce60d86c70dca0534082856f00ae15f422a85731d2e053401581050eda138c04e811f020a2e242de87e502c605741fd81890fe606743f5476d89c626642de8b8e8ae704140a68c1b0d8e1b942be845500ae15bc2c885950ae63a5c04e811f00ae21bc0a6802b020a26643b684c5031205743f4499989a2306c36286d7029a26645c78c0d159602bc24880c2981b015c21185231d3515f602b84230a4614544378ddd18361b1c37286c50dae1b243ae814d020a157474685750aee0a1c604816501fa06940d18683181a39942be4c0d98361b1c372814d0056041474e85bd181a2e3a746c0570846148c4378ddd029a306c36286d70d8e1b94364875d005604142ae85910b2a3a742398e970afb00ac08284d10922264c5c480c31d1a0ffc0c48e9501320b2430d82870af93a7602b8c1b0d8e1b9436286d7029a15bc74e8b8f1d2e266402b84230a46134424880c3015e3a6c5654e9d98361b1c372814d00ae135c74b4e9b9d3206143b64e9980ae37741ff8e950c363314355829d079e302272ace550d553a5e0d281650ed93a560c3832d053a02623b7c2670a1e1dba749c081010600c472c8e8f13a93a4605c80ea9d1f08ec2878bb09d1b02bc5644e8b83120262744c1890991159627e85648593026416480929d0f)))) (q (q (ReplayFast.packedGroup 6 0x238c0fe85910e42266c0cf8be911e51c860fe890511c60bc4177843311f224bc60e80430e421b02471c1fd11c625344b58971086e23b2490c4371a3623aa471c1fd129a25ac4b886e1085225a232ec03f061107f62c885b903fa16dc32e4721978a1fca32ec90513261ddc390865c8fe71fcc57f472185e20bbc13282870e42238c481844d11ca24fa390cc5b0d921b046118bc50582086410e87210c5a2482215c969085623b20fec1fd107f090431641fd8b7200e469789a705e20bbc1328905050e1f144f6883f03f92a1e5e58968907f1b045e282f105e620fc4928aff008200920fec11d05da0bcc69481fc907f1b045e28bcb12591f164b5891312f6257c4db892884171f1441c820b106d1f163e288450d1620fa3e2c6910f890b2657382c9145d19461e28668828319445058a070282284a2eac5ad0b562cd2235c5d508d526667368af6927b2a9c6d28ad491031a1c33a8880909326cc523826d14311f260b3893c8f4b00dc3718070842b084410a80248123012c04847a18d0e19d442344b789a630aa259c9cb1376052c4ef44af896e12cc3d284af0f4112ce25884b30f9120ee33d88488f9b20e441d867110791f16343884084171a14105414982921f1455e8a868f8b052451347a3846233e225bc7cd0f8a12dc3d1420b908a1a4441d41498416281c0a48a0a8417054c54340dd8b2e2e8a067c0dd019d081e10582068e830d1c203806b1af90a760b38741053924ee65e8071068e33ac09048d980a21084239818b141103ce0258bb900de01c449880f31b25223e738826485230a6c1304207840e00920f4cd0117f604f20f1c291010500160f4800503c5222e2e588d890e7223c1b388a4883b2fec012841d01fe11ea435c17d030608b2434cd4d13310ee638883b88a7724ec6af438b82de25921c4c1070e2d0e1e132802302790abe157809887030344039437d86fa0e041c5838711150e061be8873071221a21bec381070a0df443542fb8a76077c17d4d5185da0cec1964cc3879a330a4c1c68111a9215633c8855130622ca194c31706520492691cce91a461c3a6a0c0571a5a385c0544d3380a201ca68bc21d044a2c8254bc14d152d19e6324867892ef19f44bb436f866e0dba1f3c27f07cd345613e8e409a0f16bc6aa4be38b5e34525a5c5af16950a961528be296a311645a847eb816e341a316c03f0fd50ee61dc862c8ed71cbc3b54bdb83a238ea099c04d026503e607c8bda929f04744a740c98066032260fcced183d15ee22a857a81a700ec0694d138d9e1b0c6724d09843a00a46728bbd0d8a00346ce4cfb8072143c120841703ee33fc61d4cc98b4635ba3dac5010f6932de2cb8e14941301445044cb18aba11546de4451882211420c5c18b06ba370a657c2ab031213e2648c0510482143c61d8c85995a0eda05cc0b90a1531862ef8512981b09b40f24bdf8aba35025c7c5b11bd52e2e2ef85cd08d52df622c8d089633107c24fc49f197d2b2e13f8d68956709cc70e4441850211024dece630ab51ec601880808ef71ec43bd401d8042007403849b7999233924d9c26b04e62c8a4c6c98310aa26264c1898c8cf319e442a8983131119e633c86810ce622d24c6c68d11b9260e349867d1305262633c86711161260e34488da92ef19c433d88a48bc70c842f1847692e7345c045496589ae35e24adc14d1802306a1edc3db0355254e2c785890cb217124a8cddf0271252e0288423191e01c24a0cc23058524fe26f845a92730624265493389ce3242412c5a30896116a298c029010913e602580988763084427c853086e3059c68640e981d211ea17dc68905f50dbe0cd83b086d70dc41b5836f103e0da4410436f86f60dbc41240f381e203cc0494931812a0f2c0494707806e1c1c039462d8c5a0d3a484c46101f202f247ec5f50c41083e4848433126208ec226831f063a0c4c19088fb0086083c3608bc511fa022a107c029134e04740408c8504f604fc1078976926308ec08e80a117a2249e460891d884e2622484c23b086624ba47ec28705e20bbc13e825c847700fc11d87ea8f0b015c2114721889a305a386c03517bd1be617882ed007607ea2ebc041196108de17882f31b01083e17782ed07f20a0c1d041fd9a32020c499813f17bd017e006805e833b10dc48d411d863e0c741898321046e0acc0ce81fd12a61cbc05488fd041e30bc01f803d12ca092c49c811d043a04143c2420f83fa067439788fd00ae10bc4c641fd833a1cbc11b82b3015207f413985af033a083c02b8d2d084630bc1438515004e02043648c230eba0b0470a8905007e1e52107c983085623d20fec237033a24742d785d7123e1cbc4708909050e07f4107890b043a0b0421586f912221c3402b87211c29083e107890883fb0acc18f831305e20bb4133826d121600fc0fe81f50a1e0942484c19d0e5e08dc159819d015223846968907885624422ebc9050339083e0ce831d0626175c19082f31bca00fc470820f0856015c488490585e20bbc66b48e7884e24920cec19d033f0a1c70c419d846e1f7c133819f123a254c498844d033a168c2d989b71366239c36786c319ca020c4b28151050225ca473c9311aa2305c69788fc91cb1ccc39886c3178a0dd20cfc951046e1f7c13385af11ca24b40cec44d033e0dd403d86c90d86308c39982c3033a) (ReplayFast.packedGroup 6 0x6440c942138b0e084c2c543af80a201c407d8c1e866b0ebc10083350ddd1d361eb81511b351d161fe818103891d062268e768e7b232c466868911411c8669b8ce48e1b15fc35346eb88921364327cd570c0f2ff46a5414782f636b2004c1471592181c55c80090b5e2b52303c1470c9e2b4c0a68ab1017e052430389cb1292251c370c0a1048e00e41f382428013051c3278ad3029a2ac405f860713962b24017893d04e6355c36486c10d863054611875d0e6600242138ac080132514697850b15ae294c7168b51104a19d4004467d8482143c605464f828e10cc564462d850e191a20fc6110c1e107a314c63717bd181e21a8147159117de1358d088bc3234c46a8689114d17461df83c104c9164e2dc82470142317c11d42ef8aba0bba295c27317aa1d343aa8bc50d962f740008d568a17026c3b54307807e142c183450788662bf2279cdf9016a08b225ac359088110a6214882f106619ec41544298852211c3418838885319f434a883c880f074420e432180b614ac211430d960e0482178c27918b50bbe2c98d1a85cb310c04942d1879632ea12ec5f51b5d081e01c8207187507c62fb830c83d706dc3a0840703d607c458340ff81fe201a06fc45d01bd08ee11d804f009a383a11dc06f00e208d45e1420f844a0b440cec19d132604743708ca3124d067601c876f033a083c460899a841f09740ce8935005e00e411d824712be269c13c82e500ea083c0818b5505ee054c04286c50dae0304065801108ca351c37542e584ba269c0ce823b12be09e41238935013a24a401c831306420bbc17980a10f62253c09086c113c601cc5e28bc112f601046868abb0851083e04f831305e2327c37082e4833b027c18982f1023a1b8405088c1123a3284172825d013a269c370820f033a13cc25a44299b6e250a176c515196d0b464c9843511e90b360dd88b084bb244c21389110dc21dda112c22504ba2554179877312d625a4166842912e10b3612e883f12a90976112872f124600e448680310fbe099c17882ef01021b045e282650ede0a1c543422591da10d44b541fd8cf2263445c409f813e099c3ef419d833a09e413d8956833b242c13b890e813f269c112819d013a264c0fe809f0fb507f62138992813f0894168819d1902027c115894e833b0674489819d03fa089412e888d12bd09761688225134e15742c882f105de0bb4018850716aa09fc12e82cd11f1141e01882d10aba08942c88d1b0ba230d20fec19d05a208942c8892911e6244c22c802903fa257c28389a704fe157461a8d1b16aa17464cd86390b7a2692283c2f105de0974143831f8f02316a0fec22505de2f6a0cec507044a07f40ce823b086a23aa0cec1fd0a0e0b444d3855d044a16440ce89a7041e248459041fd8a0e0b444d3855d0b220c7c18e83130642076c2f0892103fa10d447d41fd85a2269c2f085070f621b0c3998d5f0b2200c42ae8c35044a07f42ee85d1063a0c4c2de86670c42181c21a89028c0f1a1c33a888105aa1f622f0c7770a0f089425a86e109e61b844f644f391ce00c401c82f105de02043608bc5185e01043f944b5896a083c4b144b5911a242a168c22503fa17842e889a1023a269c28388ff0e5e028427984b5048e0b444b389b50a261ed2283c1fd086a2682279c1fd1342089408e80a1007201c42138051131d12d6107891e88570b0c33b8b5087670a2c22c8972844b07f411284b508560eca25ac549189d0ece1d9896b03fa268411282190b2224a4145845912e60b0400086fb0d860204489442b87661e144bd872f085e23ca1d9c225043207f470d84b507661e1447a859105e20bbc2158265050e0b0437d86c318b6241a112c1fd044a12d639783b3863e0c742794009889615743038bc505162d445ee807b0586362431483b3001212d46d0864e844b07f418f831d044a13ce1588e18874b35841bcc4f30e8a1cf4283422583fa08942e085c306f225b4471862d0f2a10d44d3855d089604742c888eb11c200cc6728c350d921b0c31b875d0e66357c26883a50f0a14542a38575196e192414386a7181206cc69643a5884e23c2112c96d11c60e9411288f2874b1c840fe89a112da170401c828b010e18b43b787c486f325b447181fd06f2268449a822511e600d42e0872f0c5a0e9464489e3022a029a1d2c92905161f12112c225043a266c316895e86f325b447181fd0b86170449b811d063e0c74189832106f20e940ad8974874b0de408e862d0df20e943ca46f985da0bcc38643a5934e047437c83a50c6e38b43aa86cb122e33944b146f992ae087447743a585de0bb41fe83a486f326b42ee85d1134e0d94322811d05de0bb448b8379027e078c27e86f912c60a140ef8b0d03761eb21bcc3650bba1744322890506f1238e4b681fd0b22238c2e049058c5a0a12471c19f11c523e67278c3491c7238c316896291c72fac48b47218e5e24a20fec1fd120a1c844718929125e10a4370892491c716440fe88e30e4223e4179891b1336067c3ef893f12f61dcc61b895e927f164417882ed0092114c5e589730d9e1b4c10c821f0d861de461189a712be0b0c01b828103f6020c5aa84fd070a15b248dc1fd0e420bc4177891b04ca16045db891c92371c8417882ef04ca16045db88c091f3244c219891a8e4307f43908913033b06744704721934e)) (q (ReplayFast.packedGroup 6 0x2d5234bc321123d0f761ee8a448d23242401246858d221a5c45a467f8e7a19fc4688693114919fe346868b0d0a228a339c6970cfe22e21c1c6730d16229a0d8c1b1103e208c1b6882086ef0ddc1c188908cf321ec43c868910e117863e687a1107621121bfc5e112ee234433b88a286e718446eb430989be2e92181c30310e62262181c30306fe0dcc4484303910e0db444441fb8cf22d520e7c03b061207ec01181cf01ca0c0c67743cb879e0f2c2c5492196c2292c0a58ad890ab17ec5fb48279472054c54e46799ca228e221ec65909ce1aaa1b4c82710320da441541fd8cf207f442a843d0d0a22da48fcdc119da108248ecdcb15f5246e26f8b46922705d46144911879e34aa407c66f09d12036407868f10190c060ad8300921f015c6968ccf0151243626084ec8973110c25c490b88da12e2483c3d3057d24160178a8c92070f4c70948e39a5e238a47dc12b0016348247cc00b178d23ce135874091e300d43ad48e787ae379a07dc03501f604ca13ac27511cd23be269874091db278c126831908ed23ae2198b7091cf09ac59448e3997a322c1908bd68e2b10cc590448f88921134536410f80760c140ad810f091d1c26018802f151d05c60b781708c57109c471438d96fe33e21a8c18315c1086e10d82b70e120e341c887150c560d42471c42f13b1238621388d5885a2e0a469c3df14c51d6e05b80248c5f16c4317422184421d6c4f848c1884e39fa3adc22113b2087c4e942219a2e2ce41108b0281bb169c06e42ff85fe1d6c32347a584f609cc59444a58a1e1e9224ac30502b61252220c0b7094a11021c7c639071d1b8e28786e28ea7053455345d99a4e162a279c14d1551110609d877f1b910f7671f8aa485a305445af40ff860a00ec0e8828108821eb43238d6506a628a41688c5d09e62c1c07f81008173074425a88c501720092111c65f0bb107e611183dd058903de04e804b006e074411e8df718d6009407b875280ef328401081f900ed0d6e0ab835b0271227e72982de8827104c12d84f8855f0f3c157474589d21f2a2c9c5b90566083c12380391cc2164a08bc1170e890b961b682e48ee300e40bfc09b04760a9c0bf80908dbf129c36f87711889226e2d58e7c905f28c44178c28911f1b7c057834d111d22361b0877e899b01245e2872901161334686488b84f22c12440c18b0659211e3318183099d05ce0b98c7a9073143c1db8241006e012c41c483d806e143c41e422f886a27ea05dc03703a21eb411780bb0eb520fe1ab8a3a907b09041db883980e620ce6058cff16a520be0b28649097d20a62a5870516fd204e1eb8dee900f09fc1ab8d708e1b012c38647fd820630ea3f9c16509f1025602580948023004455747db803634423ecc2f701891f162d584df0e811b8e3718cfa8f6b0edc2aa846708d2146c70047b1884e2b9a3cac287158d174667984ce853f0a7c2e882e283f3091c01c850f03f20edc0fd828319fd155e307860b0aad13360b2828709991e3e2c5808f09951e061068e0c8e2700e42878241179236e41db801d10ce038419e830c8e1b086411a82490582061c64a46f79ad62fe235ccaed172d03662d380d88d0316ec654466788662bd2300c501043e180231dc60f1c7918ce67e87548c5f0f6416246018ada00141bf82c48b0b028c3c741d383f207dc0e986010bc9151605b803d0049126e2c28cc282ab05546d44091813602421cec39d1b450836106854517fd032e06588a3090a227a065c49b0916226a062c0cb0006031230cc4e11b8917e668f83cc844f17bc29e82268a87150c5ff45f18286331c1b845df8e1a1ab22dfc35702ae371c132457982a209ec04145338c761ae43fe452986322d921d6c3ad1672341c5c843ad97c62d2c5a442e5875a1c4c294409585ca0252294c62b075a0db41a745138c321792264c1971bb504360a1810c887b1a0421e44c7889e374a1e4c02f079111862cb857888bf38d42df405f8002017a222ce610a6510f62c88988879b112c741422b832e08aa1e4c27b1c6d0f0622a844482e305c455843af8be218bc3204367812a06cc04c430f8c020c3a086c011001a2f045e2843c81db03b40cd810c837301440268400836f0c6460741b18dee0d9c1bf88288237045408d81b903621e040118d8b121206dc26742f3902639e440b411b8046046c0c184cb036f0f241e6411b98aa0bcc00f8115023600e45e18243075e117c0db81af037e132407c890908c2108c1908523027214a42e0863317e2199c1e084171b3217ec35643c1878217e4356445f98aa0bcc00f81150226046c01c80710476307c11680f91a7202f42e785df08be144c20b43af98aa0bcc08d84cb098e06bc1d780f88f030bcc00f8113023600e40e0807117761e042678bb701f11e0608982f3023600e400f81c100e22eec27381150c1a13045e18243047608b410489530f02199c44584168f03132426784e7024e199a1e6c3cd04c910f60b3843c829f1e543c08151029e281a311c59904e60ecc145800117cd17ce154826504be0d4c14243c18be631a431142cb87820b2c0df8ac28f5b07441408d8e8f2b2b8c50946318c6219123c0c781152e289a3c0cae3141902ee02680ba87870f0c1e0809682470d1c583806902451dde2248d908eab2e3404c46ef868201ca174c3450c41064e07682e88323) (q (ReplayFast.packedGroup 6 0x2440f4807501f62dfc07e83b710521c143ff851b09d21dfc1548a0e81fb153c10687ff09d2196c43840fb849200e407d8133016a06b40d981b501ce336c23387ff0a9616242c38cb904aa096c50d84a5074d01d600e81ff012207a43848d570d8201d45b140ef889e2dfc538846f00922f2c09882870a2a163432d8b8881970d741e840758e522f1466f8a7108ae11bc0248bcb19b204c2033c04b013601ba00ec1ff012201d40f480671cc2397c01c84eb01de029c038801d009a03f415e85f3132633e406540fd8f521eac2588d530f3d03be0ff809100ea07a40338e611cbe1cbc02580ef032a03f415e8171019713ac09083430696032a0cace610aaa0edc2ad85210bea0d2c3a7862081fb01d40ff809100ce07a402580ef0e5e398407e81718e860ab4537858907962fd207ec1e9009603bc2758e5f02420d2c20a848081df03c4614406783d2019c0358e5f007213ac6128c2f01de0cac07e40ef876a397c035806709d63094124819501de04845bf87050796146c25786610efd03be08880ef01e205c46f88dd5026d05c60b8815d02821e320cac06b049208d401c84170a9e08342c48705065a2c1c12a848680eb024411d81e90072029c037804d08f601d41248e4509d6264c3ff860b032908ee39781e90072012c037807309d608ec30287ff0c16152c2fa88290b12023c080813319c108ee01c804b00e61e0420b41e98b322e1a0cac5f318b903f6193860d032a12ba071c0fd047902460f480910a1e0edc12080391066143c1db8c910c0a09042ad865d0aa6389c01c87070fb6081c19f88730476125407187eb03f620d4172c48d0fc908ee60581f08123024451c422981da278c0df8bed1a7906fe01c841719262eda076c0510a96108a048c0ed1a7a03b469783b503d200e4048811517da1c2420b84fd1aae1b2460a8bd5170d02460768d2f012200e4699821914e2188c5c340ed947207fc1da814701da0b943e340ed83d203b408a87091aae1b045e281ff076a02440a38197037e01ac5b1805d0a6a11bc44e885904522f2c53840ed876a051c076878b091a1f1a076c1ff03d208ec1da814700ba03b4172c46f16c503b60cb887510020a1424e8365118613a40da81c30d3a06f4426889d119220d41b7833705ca1c8c44a86d906ae002407641478bc6051a11dca39007208ec1a78e5f06190d3e037804d08f60c3211dc1ff069e178c4bd846f0476019440a434f876a07a41a78115038206fc03587090ab6355c27e86c9182a15b431b86ad17110d3e0ff83b5028e2d8c237823b9002128446341478072184472f860508f62fec20b8319064a013427e8d4f004a08640e58bbd162d02460f480390136012c038872f132e08ec0a382a701210c361a787c683d300e40f4850f04820edc2ad8839014e2f246dc801d10ce0d2c070830c869f122c3e941e9876a28e458b8ce50d821c2c577803900ba14d40ff84eb09ae1f2c43b80a7050a0d940f4834f16c507a626b841908de131c4618ac906ae07a21dcc6570d550d3e697886f0f0a10ec20e834f0e550ed61368273142d0d3e388825904aa225c6048883076a0ee41a788cf0c4e1bca0ffcb8103fe229a451c0511145229e2198b98872711342d78855186e339438184d1050e1b0400681cb04be09945e28089050a0e540b283930389228e3b98bfb08411d7e0a8874d0a7a078a3acc8910acb00e42b2470384e6087c381449f97da0eda0ffc1ff167d0c2e5fd830a85db147c24f8cb283ff2e040ff82ec880f0b046f48cb6862300fc20342ed886a27da0ffcb9b170207fc17683108dab188c10c828b04e614ac27e85550a2a32dc3ac875f0d861b541ba42ed8a1632446978a75163e2e741458a4319ca14ac31186c909fa08643ae82ed0aa90c461888b809143004473d4899851632da20dc4eb096e1f2a0ffcb3f173e2e6c5c085af11222e0420d8427015216bc08e889916de377402b886f0f0a1fdc498852301fa370430d88a1163e143c0ff855a9143076c13687b9050a0fdc2758cc491332d3c188441b97020c446488b1f0b5e106c448c4eb096e224220dcb8100720c444378c911a5e16bc13683bd8f0a13ac25b841d10ee095412c82851812225c1b280fd08ee176c22e86f3082e233c27e853b08350c462138b6e808b09cc2cc855d05161164295862317ba2d445d78b7d1b1215dc1018d61008a0ef418848878be62dfa2bdcd7308390e26017838887070e0c4c188a4884b015c325844909b21cc4443857b0e160a1c28a8c091a861092448c0a70f9522262538ac8910f015c2cf84d908aa192c39b87310af61d74385851518ca1094221890a90f716d443cc4df10ab00c4479413982ae04e2371ca2f00122a6a1c7c271071d0cc66d389c6844f0cc4113429d82860a72168c2d115f119ce345867287071a341c144a58c1a2152247c2410949118612086e281db0cdc0764447888e123a19ac44b08c10ade15b83348e9b09bc3a641eb859e07aa103c04f040d21ce12080371a9e31745e180a7179121c6154858c908b13645b7483b8f622b9240fc1f1067e04546a744dd903e139426e8b8082e305c45288a54904301441b98321178601ca3d0c8cb0f422332342c68b0d09207e48e8b8889bb137457744e589ca136457947cd95be136c59f4677919e233433b88a08f4319c4467473d904e) (ReplayFast.packedGroup 6 0x16640248baf1aea1b3c32487790c521aa2243c28b0b3209bc36786d30ef2308c5ef8385058511ee3928b7888df109c5ba445d889a29fa22ac01d0cd910de474808281d703ac0018b42877b2cec2138b3283ff109c58040eb8006288c23d800308d603ac23d800303fe120421b8d2f077a165c5a243bd800611ec07581ff090200e421b8d2f192221bc44583bc886f159420dc56f072710cc22a41ff814e120420d859708dd03ae075847b000611aa075c1ff08f610dc0018b4701d6288a0f9c427143d03ae075848103e60ca665e8051007234bc194842081d7026c075848114c22a5401784d303e614d46488455160a165c13c874081d7026c1fe811502b612040758c911a5e08a41c98b4509a22984582827900621172075c051007207a418280eb084112062138b2e88f7000c59a4437800607fc21b8b350f9a288c2358b29084e2cbc56f85790d861ccc3878d5f08df169c22a443794462cd421b846b886a276a21bc437166a1e9429a8427165e1154648850b0b2e2c14530803111dd10de59a8b41086e276c21381f3165d11762cb874088ab2d046978b44889f14543c2444198461d745e2804488770aac5328a3088470c14025803703a20a043d680251aca381220ec2731a310f2e1168820874f2cac36088ba84ab090469941c18b52070200ec6ad078a1a8a001c01d000609541aac42716e50d3e26d8af684ab0d3c1aa801d000607fc5238d2f192209542d18ba687271aac66283cf03890956224825516450dbe2198ba086ab07cc1a7c01d000608ba15ec5ed0a6507061388600828f1724235413394ba140453b405996422a9417b8b5a80070074001833f038200742d7889100b221bc09981c1007200742d7884903d234bc1de413380b2070400e85af02662242001c1c1003a16bc0ff8449084e000c0a387b109b60c420a3c273003a070402c85af00a20af4053814719790af602c886f08da07fc00e81c1000616bc13980510072112415e86c319ca2b6c26d870f0e621c2c41783bc857b16bc3998776800700740e080590b5e07fc15e88910f6216bc38787330d8615e436e844909b6193c0018e21005e109c08e80390096261c54d8ac108822d3215ec273003a070402c85af00a20af40538cf1028f32b40a342bd80b200740e08c910b5e03dc3ac41c180b200740ff82bd03820cfe2138a2e8663087c2808c0c8383228c42481c08653252c24f41c1914616bc0f482291a5e0af426984491a961cdc611833102260ca40e08147197e34f2194c11506510cc628589e304320b04501828b14910ca63e588cb00d6125c245855b117e17fc461430d900a128446542bd8b5e112421382bd061a134c188c72116210c3621382e91c4e29ac36a807516e90ba621388ea857b16bc224850b1146134c39081e91a5e297436a8b2485770e4c5d242b989b6284a02cc01d00b216bc054841a84ab134c3904059803a07fc02c839b086a16bc22484d30e42275202cc255003a07fc02c8173884e15f202cc50f00b2304c052839b0b5e107c22482730f7210d42698d4b0e662c643618523010604fc14084b30662373c3f5817284ab007421a8253886627e2124c6ad09361aaa11dc637120508d622e8d3c8267324407b8564803b00745c240eb97f604cc07540b9807e02e2077c1d11ab61a4200ec01d01de2e0c21c89ee842b2c5c17b8a9c81d311ec18c80e881df007407781f3914607a6028803908422edc5fd821503d211740bb83b683d3091447641778b9e318209cc17706aa04e20cfc50110c1051e01c841719161ee44a581f311c503f62448b8281df0074027cb83085a2d8a00ec01d03fe03bc0278a3913de3074360814700b321bc1888784809f28e402780ef003a07fc02c8c1d0d8203f40a3c147183a1b045e28b8718e60a1c6698a70828f2f146558a7081fb3074360870b0d921d7460a886f0f0a2d3c236851501fa2e1a099cbed01c903f602b859908aa15745ef8cb10aea18dc14386491812243c1b38d6302ca222435484d50975016600e89ee809f03bc00e81ff015203f40278af109de27d458e84d70216087402c40fd8152285c4dc8a11043a135c08584eb00b31e243d583291afd013e05484eb13de013c01e80fd19662f34176851f0c22178c5fd805918e628a430d855904a6343a07ecb870b321f2c26b8aee809f30743608bc509d6047c07e8b87169e0bb465284fd009e2f8463940fd8b321f2c24e878a81df007407740fb885e20ea077c6f516c5024626e87ca809f28044df8a5514b6293c08285f6803b00740488599009e2e1c03ac50f0482156c32e85530072200c6058cd103e2207c15487b4809f07a438980f7014d0076048801d0b3234bc5c3401d947203bc00e8075022a044c0ff809103d2337c5b18a71009204cc02782a481df07fc048801d03d2337c07d8075022604543848d570d821ca45e280fd01de2d8a03ac1ff012200740f48cdf01f603f403a803900e60134027804102662d8c039802108de051c2f98d4e828f01cc0208147032b1b040b8cce5162d051e2278bc50e5204c428a85590c360cfc5398e6b19962b42099c3b519be03f40a380fb0e122d8c6ab844f0d822f14394846f14e204c4045851505760ae42ac8555109e14341f882e881fb18ec4b0892b12fe0a1c4db40fb9252257c4bd819f136d01d61da801d028e))))) (q (q (q (ReplayFast.packedGroup 6 0xc4375842704e6019c28580f91a5e01aa07ccce50d861ccc018827309be1f144128a7a80d700c413987c5086629da033cb6f0f8a0c22022ca3901f20ed403a85ad09622c5c0338103162e26444ca80750b5a0ed4258866f19ca1b2436086c518461d745e287290dae04c42858a71008a2e1c4718d2f00d6067c5c14131932e26444ca8993005e2d8c2168b830ee229c4022804908a62f2c6868b87050e05942df8ac9001202bc061847f1919019e4c88995005e01d42d6803900ce29c46ab86c90d823054611875d0d662f140228b8702621374697856d0a022e0a098c729178a29c4017807916c6104402484531796343414381650b7e2b2400480af0d5e072c2c4826504be14541ca82e5026103e651c83b500ea16b401c866f0962264c4ca8991132e2c5c54e8031022a056c64c8a711aae1b243608c230eba1acc5e28045170e03e431b84dd16c610b40248bcb1a1a2e0c1438165092a286c2df80e70efe2b241ac8ccb0a2e2e0207cc9950062355c3648c2313221d743608bc5008a2e1c60a8993007215b427e8501082e2e0c2338d2f14362d8c07c84a50bb1067e30a821f033e187443140ed807203b207cc8090942123446b88c919a203e407244dd8b5a01444f18bcd176e08645c18515058a1404344853e896319bc5aa8639050a12c226cca290c8d133601787c4897721ec38a44b18c8621fa257c4d91a9512765c08ac90eae2a7224dcb79069a0e3a24ac023016a221c3ed4493908206f446642cd859a21021c2c42714d508962d985af1741022e14585a319ca2fac3608219178a01cc0208bdc80eb01d404580eb168e1204112805106e610842398bb71a6a125c15d4075811603ac03a89a70709101e2198a4c870b0d545d48051084211cc5db837318ce0e1469a8d97092e35cc53c8be309ce00e42498433175901d604580eb00ea0cfc5258c6709ce34d42038a03176e319c6cb8051102a0144210847306e62edc2d78039092e35cc52484938516220c012849d02361fba063c433140901d6045807501d6319c0638a7d01d6022c03a80c7092634d40288039185e10cc028842108e60dcc5db8c67092e29da249c4270613319c53540c784e616bc063849500a22edc28a830909261074364875d11322eaa249c49315590c265e68aab005e1d042198308892b109c5bb40c78072031c0288bb70a2a34d424a841d0d921d742038899086630bc028842108e60dcc5db8ba3092f148c5bf8bc313c512562038aa9092714ac31186d50a7a2a92203c05106e600e46178384818f113413984270b5e2a6c017841d0e821b2436086c518461d745e286d7092212740638407090b26142494407805e36fc51b800902ca23e406143f59c6a1db203ac08b01d601d45a3822512de109c5978051084211cc69a8a09057710cc5a0413388662d2203ac115011603ac633807502b61be4099842716ee2ea45258a7d136201444f182190c4602e45d58b27179a0aea109c3f507d20cb2099c15b0df2045427383fd1c6a07140be8183084e084c0998b728427109c08a84e702b60ff40e2818302fa38d437c81330b5e05f408a8c67145e29ac226821316221c84248849d090a1fec4f388008427056c37c886b1bf104ce02889e31412108426287f880eb03ac42981150116319c03a8b611242109c5bb8ba9149629f402889e30b5e09c410c8d6f08662eac5e68ba480eb022c0758853022a319c2138075134e2d745b98ad5148e26a453c89e3029609bc1c2821919922e9a03ac08b084e03ac08a8c670b5e01d448c8a27122e280c5178271176e278c1c2851504322924145840680eb022c0758853022a319c139807500a2278c210837308e6084c4968a53070a29ec69a822d16fe299c0a5813303c5084e08a89e304320144210847306e6188c10989ad086634d45bf8ba2842701441b98115006a30bc109407581d6022c21382730b5e214c08a8c67169a2b044c0898514d602cc45d86c90d821b0c2198c230eba2f143998b71008a116c5ba849500ea0a1224ac49d0fd9124e0228b74891710846b9869089131474289408b81162cd223dc4e71b6205e408d8e24870b139c109832106a22f0a045c08b147108ee0fd88530e79084e697865900a2139c4f1842106421fe423983f081172e245c280eb18ce29c4075821308f6022c11d8b870c4608647198009153a00d408a8d3284770ff413984e701061b2460a875d09122e1a045c27316aa08ec0a58153091616642ae828b08b2121c04580011aae30d436483851281122e5678853154108ee13984e701061b2460a8c230eba2e1c2cc828b17be2d4411d82c2838f055c0e3448997be38bc5a840ed81da215a23dcc6708f62d5453883fd09ce2e1c2448b6288f7319c538847b029638e40a98aa11532121c5d7447b84e6020c3608bc5055210f65d78b8685531b045e286c90eba308c5b5897912fa0112109cb8501d61964273843d1a5e0aa407582731b7e084c36481fb0105084e075843d04e636fc32c84e718aa308c028881504250f2e01b83ca887b09cc6df865909ce3154633843d13262d8c5388453091600242668a9d0d8203fc6948b16887b319c5388dbf03f609cc2458b6285530ff421e89330ff218fc24989e2842734bc23d8213050e0aa45e189e30432241c3fc448b886e059451b43ad8b3a0eb2244c28b0aba) (ReplayFast.packedGroup 6 0xe461d87db037213d44238d4e80cf07a402780390cfa019c0f480e9028d019e0f48113008a1644033871d028e120421381ed09a62dba0a3ca39008a07a40a381951669051e01c809f0136012c0a3419583d2019c089819516d22c3c53482a919c906565388195178a10f2072c6031346267c4b088df060d019e03380e502ff07a4074c113067d019e0f48cdf0226039422380450b6e03a403383bc81d3164418240e5947201140f485b719be044c0278b35026203945388b6302fe1272072c4e9007204540ad80e90ffe17a466887db01c907a602281e90b8107b6213831083d307a402781ff03d907a602780450b8a07b4028837303d107b617480450b8207b402788d5145a01142e2891503fe07a65db85250afe014421083fd0072027c0f484e708e2132c61c83510d2e177c1a4882083db2cd402285c103da235402780450c8e16045db8b6283db013c0f68b81008a171432c84e711aa0ff401c809f049a258411d8b0e849b07b45c0824d008a171432c84e711aa013c1fe8039013e164461b828712a61eec51b818316c601442108525104211c461c83b4849b01142e2865909ce235402783fd0072027c5b3899d047701442108bb708e214941a88c39076a20820f6c8d5095a07a45b1417f82e21b045e28d0d1796059414385be809f013c025809b0072011404f81ed028f3264038854d082e051c0bf41ed808a170466f804f83da013c089cd2f0225013e02285c1008a17140f6804f1652027c5db857f08562edc2bf8b29013e0932033cb47084e287c0338b0083db013c59a8481009f013c0f681138072011404f85c10b860b344f18113176e183c2a08497082e34f469a8bec83db013c022809f1a5e17145db857f0b0211040f6823b0cde01441b98421064234bc2b7819711c607a43ba8285095a139c6df8473099605240b083f1035e207440888170fba0eec32683370e3d07b619d8051022a30ec07683211a5e07b45db81e919c6139c26585df06c62de2220c24d085708ec5db805106e610841908d2f007207a414284e71b7e11cc26581611a6a0fc44108d5101da0dac1b185de849b093419dc8a300a2045461d837309ce21ac265424d80a2045461d80ed064234bc0f68c6d176e07a41428ce3049a139c26585df067606b41b1836a876b03b435342cd8a922eda11dc8a300a210842398d350769013e027842b070a109c11d8355169a109c517842705ca2dd416680010106121c5ee442b94e22d8c0278a39170a0f2c5aa899513222e1c5d7819f090e020a027c04f070a10aa027c42b009e01142db809f0b2202cc220833f084e0f2c5b9842716ee133454d4441884e2d342138b73084e08ec19f8b77130e137c50d8d4b0e662394361828711762de42298ac0885729c451c844116aa209c022804f16c60f2c04186c1178a1b2438d8b550b6e10aa220cb63088228e2229c88d17e511060278b55008a16dc01c83cb088207ec04186c90d821c6c5e2842b97960a1c2154441822a214c5f98e6b0c0a13a466887fe88572e1424d8b88809f0ba4027408b884e022a203c44908b90f2e137827316b90ed6028837307950ea617b815301810c366988cd4861325744ac8a591626067c58a4307833e3392098c3b5026228fa182c42716ee2c44422872085cb2dcc6ab82cd8d822f14364875d184626042428b72857709cc0cf8080811729ac2138b7501162c4211dca3316ba09cc512419f8d9211043604131876a09ac58d407584de2774041406b84de00bc0a98be4808b01145a18075008a04c4035866f033e07cc1b7419f8b6a142c26f823b1a5e067c523423b880e142c25d84331501067e59188550e42112c541413180d601141aa406b970a011603580750cde04c402281f3057504c659a806b808a01d4337813103e601ac31c823b03fe067a11dc0750cde07cc17441ff80a200e445187730ede38cc1b98421017224220cfc43316b501ae03a804500d607fc2d680750cde067a035c1ff00ea19bc02285ad059a01ac11d42cd8262109c0ff80750cde01142d684df050201ac466849309d206f40e18e3307520c1437141ff80ea16b433786430faa01d42d6866f0c8604c402281ff04771dcc451811b1012278c07684a111ad07fe213866f0c8616b426f88cd038622c41ec8b4c833f01ac3ea413180ea16b402281310cde07cc4288c75170504c603a8131033e01120f9c2410a1e0b9c2ad8cd104ba1c1a0cfc5ad0cde07443d68281147209cc0cf866f0c4a21f45c1419f8072090428789bc826316b4337864316aa18e41ec88b1059a070c11d84d5119901ae25a806b0b921902035c1d105021f7c25a86410b9e17341834067806209e42d584271a521b0c3e2873314be1ddc6338b30808b01145118067008a01d4337891b00d62c1428585ab04f200c43a08a6081f300c413c8d2918b234da035c067008a07cc033804503fe019c02280750cde246c2d5827900621d0403a866f1236109c52f809b18ce1d12033cb35008b019c50c8067008a01d4035850b04da16b4501844d09be116c39987370ef2308c3ae8433148a34bc524828b085638b2063cd2f018d01ae033833f0089019e03a80450b5a09cc033806b00a2142c52e844d0f8a137c22d802f11ca2a44143828b022a2c944f184211a5e162c07681e909820c32035c075008a019c2138b1080cf)) (q (ReplayFast.packedGroup 6 0x34407080db0756062c2f381d90f7e1e5c3bf833315da1bf4313835905fa1adc3e04091800e0474028842106e6024413982711092289c08bc773017202ec4844091800e04742d7809109a2009c08b8af90aba137c57d8131027e051402781891c62053a0a2c051084211cc1b9814115d202e456d8d1b15ea28240c782a718a60fac1a983d0826315740038051084211cc5db85150b5e04741b980830d9210cc60a875d15ea38b42ba85230c6e1924265818f19fa2dfc30d8c3b06861a9a08bc4e10123001c08e85af00a20dcc6a587330d8602443908d190106045c56d8a8b0172013c5764117800e01442d78bb70a2a00e408e8d4b0e661b0c39b875d0122020c68c8721084211cc25683731a76132408b855d0a7615dc27e82871d160bfc55a4117823a001c0288373164a02e45544091800e04746a587390dce1cdc3ae87330ef201442108473176e14542d783731492284c2ae853b0aee13f414384f91d1605940c78a0b0fd205145038a27118a282450c80d91489020617d84a2804f1384509400782e6009c224843513ee0204013844d000e10d470489c08103024415980a9004e1134003843518222702013c435084e27940138007086a024415984df086627fc18289f8804f0244117839b04e6352c39986c3010604fc3988bc50c9e00bc00085af0e42009c21a8081138204c44e34081812208bc1cd82730e661b0c0418435096627044ea862d11c9009e213843513ca009c188800700ae10d4624824c804f0204048822f073609cc6a587330d86020c3278027046e00bc2d787211bba015c0038435022e12cc4e380b913a9045e02b89128103024418680078736045c003823b012208bc1398435049a0cec311852b0516086427e82331a5202040418375004e121c4ea8c0b13bd08ce048828b045e1b043618bc504a62df208bc427086a2794003823b086a0934048839b05ca0acc11781811a820a1c1198117083a1b0c19a411781220acc6a08ddd027e134421a89c711ea137c60282a3054e27fc08b84b285cb109c21a833705ca13844e642e58736024415980a9086a34b412b82871cea08ce048822f04e608cc041423b886a27f2003c00701220e6c1178273086a16bc17287330e621b0c5e28081000227f45ee89c0800f10d41a780910736109c1178273086a16bc15987211a961ccc39b877918461d7400384430ace15a42f589e506a20a1c11d89fc86a335044fb890f094e272a11dc091084e08bc13985af058232dc29b83a4800f0244117839b04e6352c39986c30106193c0178027000e16bc390842700f210d4434890113d623fc4eb89c900ae074405c875b047627821a7c44b13f90cee21a89c0866f10d426984e113a10c4621a84e1139d0c361598e2281df00fc05c80ee861716dc075430986f21462183c44b0b5e109425743058a3e16dc0ff80ea85cb024422d8825089a270a166c14102ba1e0a15cc4c10d490aa61ec806a84af06243fb425382ca0cd211dc14b139507fe32c85b70b0d0246048846a81cf060c0754091886a024421389e481cb059c3f44091886a083c04840d382861f22048c0910192094a048c9fb13fa26ec04880d3138e00bc4fe8597089603944e78e5b0c3103964fe89c7047600bc2cb82ef1a5209e44fc86c90d8a1d0460a86d703fe039407389ff0ae6277a072c8f701ca093626989f683ff00bc4e58009015e124469f409193fa0244069c9c10456320c4e7409191ee26ec04381ff0146273c12689d504fa1ad40e889df1cb209ec0f185850d7213f40698d77012109364e78597006209e4270874083ff26ec0ff823b93aa31dc12941ff807a165c2ae88f700620bbc694827913f21b243a08c35182a134431b8e2b09fa105c0ee84d30efe1f144fb81ff13fd08ce364875d089e32da0ffc4030b7a195435441ed84f209ec58441e984f209ec58541c5869e2e6a0dcc2b9148506562c8859f01d5060e1e6859f084905fe02b8d2d181233040bd81af02fd019e2e080eb0cde019a0bfc03d061505c612d8544828f16442d580ea81cf055c1fc827f06ae039c1d085fd061a1902098cd030111044e0ec825e81d3119c23140e582f20392073c157078d039627385bd1a7234d4265847308e208cc32a8c690ab612242aa40c981ca107c06440e58b7232cc28f841f08e611c42c387050cbe08cc6348554819316e46fd8e4a813f186c22240919bc633b2045c357016e05646d484f5030d019e2e284ed0121013e0258189082623c2024c18912a2095c27c404584de09c451f4017808a005c0bf40459472005e00b81e90226120459a801783d2013c01c867d002e109c0f4804f00ce319c0898045156601242e1847b01161b8c041830900620b94535408b98ce00e408a808a809307a4089801700ce319c02285910b6e109c5888a6b10f22dda00bc1e902262d8c0f4804f007219f40338c6714e2027c0b886c1178a2f2c14386c50dae2f043648c150e1201240278131082201e40338039008a16445c28b17153a38cc0048ac9015e005c0e58265069a321c221856709fa30c4064409f80ce319c538804f02b604540f480670072011404f80e5132e2c5c6728a1b092a1b040738bc508ce1dfc5e580e90cbe0a1c38040e5809e056c08a81e90072011404f85c301ca0ff427381c502fa060c5bf8d4f0fb613d2074c15b022a) (q (ReplayFast.packedGroup 6 0x1de5978b73145e09cc00380170f6201b403b8b4d107a0f5c3a6815116220a1403a81e30062077c1438a35069a098203bc0070072138413980070e4214ec23a8b1080db168c2cb8b3280cf003c237800f070a01b400780b901a2109c5a68b73084e001c00b80a1001e37442cb827b00ce2c4403b823918f209f45b8852d0f4e14e43db406784f615741778d2900622dc43608c35178a18e40338b7681a3003c19f40b980da003c3d88427169a28bc5b982d90af101b621380b9001e2dd45b98007145e261c00b80a1033a0fe401c86e116e20bbc58882390f5a34541f3806c8173003c1c2846f001e109c4c0898516e602e45978a2f033e3394311841d162208646fc8a9a8173003c3d8842716e628bc16c8427000e34a460d8b111cba2a6a048c2970485019e65085d71935010614b8c9a804f069402087fc801f009c05c80d1001e2e9c5cd8af700ce02440734067804e034405c800f174e065403340d18172009c007811d000e01441b98ba7148e2bdc5a1844b09c2168c22d87210e662c8c3618c1b154e0344027842313320f2c04140b9804e003c57b80b9000e034c013800f174e0364003809d14f22e6c0b781c5023a01441b980391922091c5918c3b0062040c04084bd12b62b5455388f10e86044406e81d509d608a45db85f91752007619685410a1a14241ff801d04920ee416e839d0efe31a4322839f1d2103b61228d3c81a7009c0078ba7004e003c07680d315ed03b6003809d004e053a069c0b9000e0274013800f01a635cc2258b23174229e4018859b09c21d046e282671ce635644cc40d38896001c028842108e62edc04e811d06e6091c2918b2314f230ec01884e1020603746e285f900fe16445d486c707fe034c372885d15a9037673989990de21d4a05cc027001e291a013c00700a20dcc01c801719420674050824318da322c1918bb70d762ed45c583b6801f02e4013800f028e019e0538067000d003e05c800700a2003c06e80ed16490376013800f173a2be405c8a7b02de136c4d78007149226ac203805100ba34a401882790d821b1c3a08bc50dca169c06e816b19d22854123800d1876040c04081a909fa0adc5de400f800e02e4028800f01db33c4072c27d019d003e2cb80270172003c0728a5715b600c413c84b70e81039600780270172001c06c85970aba001c02882471876040c04084fd0532297458f84db02de0a746ae895b156a07a43788a90801f165c2ae8007004e02e40288a431426280c0dc8a1902de1c3c6918731001e2f1403e8a1514160a1c0728c3b197a091c1678d7304bd0396003808109fa14ec13382770efa289a067c23900a200e40e88ac5160e0cf406740d980a200e45db857b084102060288c84804f001c028842108da02e40408027168a292457c84e101b22f4408b82d505062d7c2bc86c50e5a03b42198ba281b3009c57c800709c202e453d811d149202045a28051084211c4239846d176e0dcc5928d29006209e436286c70e821f1439686e50b2203745d58523048e0ffc61d810301b2156c2868c690caa1aac35284c30c7a18c41688951034a059c56b40d98c2606fc23284a281a7014461d8373084211c423988d90242186c2ad8c6906c2195431a86ab0c7a130c4a840278172165c01380d1029e112c06c827903d2297456d84e11abe1ccc3618c1b15221bc40698ab481a3029c06840d98b2e15740038051084211cc5db811d06e6036452b8adb1a3600c457a8741186a1f1429184d10c6e2bec1ff85bd08bd03662708d5f0e661b0c69480831a3215e4548814316161bc455a40278b2e112c2ae800700a210842368bb70a2a047405c808106e6288c0138a131406357c39b87390eba1b9c2bb8575050e053c50c80d904ce09dc0a28a27076e097c1308e8103b20d64505877f01ca281a06ccd5f0e6a1cb439987790aba001c028853b1c5a036427e8a45076e091c2328c3b0206128c309867105d6156a0a7c27d022d0516028842108e211cc5db8373191e30ec12f826103aa103c2a08c6905ba0d641af8e66822f001c028842108e62edc08e8039047233c408b84f70a1e35cc29781f5062e033e0678120822f0144210847106e600e41db81d303ee038409340b9800e027408e808100a20dcc08b8adf144613846af87330d8615e46948c1b16522c1405c8a94822f001c04e8081168903b601c82410a1e0b9c12a855b08ca3272040c007056616bc04080ed014e019e194806681db02046ec808105660244075866f09da1394003811d0b5e01441b98d4b0e661b0c3bc80ed04e61c8468c808310ee045c1838e4d15462d6405c8b1e822f2c9414082d081db0204159809101d62924509818314850246003878510de01442e08e1b0a82127c61d40818b5e0acc08e800700a20dcc21080d1014e0244225808104da09cc1388a1d022e28aa040c007056604742d780d1014e04c4048844b087e0144210847308da03b457c84e1028a2b5c0278e8b1b9a13cc143802f083a041c3b28d6d18b21b2436284fd18461b5c39683b70586119404080c4828b112c21f85af000e01441b980391a761b243628c150dae35242198465174628241c48dcc8263063c1538c0881db0acc2d780d1014e02442258a4881a3001c01c811d00a210842398bb706e632f4645894b183204640768e1b076e1f3c05f8bbb0fa6) (ReplayFast.packedGroup 6 0x2b405784030b7a156c42d81a705c6367c09b8bb30fe10106050824704da00e412183e7044a09541e4804103d900ce034801700662c8411d8199005a0652034c0d300d1053e21c8122823710b40a440d38202089417781f480d3034c21c806881b30a743ec825480d30924050856f1182053c6458cbd1ae6036408d8068805b04240164235885e08d2008c0110591088631b8e028067088401942c980620ea2161c42d02f90b0613d8084805b00b4021821d0d790a9e2168146824b2c1c092427784ee009a151c42f0245011631581468003000402240fd800203f210ac001042907ee00081fa853b000439e42218002088214cc0010e110a460008de0850700045c9426d8002265a12ac00116a9094e0008994849b00044c84249800226e211dc001153d08de0008b90846b00045b4423380022cea118c001167908be0008b34844b00045c241f78002264a0fac001170507b60008b8883d300045c041e380022a820e9c0011539072600089c4838b000454941bf80022e1a0dcc001166d06c60008adc8357000456641a980022bba0d3c0011591067e0008abe833b000455b419980022ce20cac00113e1063e000899c830700045b5417d80022a620b9c00116cd053e0008a2c829300045b1414780022cb20a2c00112fd04ce0008b6c824700044f7411d8002276208bc001160504060008b1681f3000454740f580022882069c001147902ce0008a70806710e400089d913a627cc136800113b227144e989f30516167401983b30582003405986fa81a3000451c40b983aa02e205ec3ef052e0b7205cc523052a085a059c6e90661009e08388a0801f0fe4159820f1b6a034a003c47118720fdc35386a5098603d2000c001000e003c05c842716e600060038027002e003c00080bd01ee001c059800f000202f4062c051084234bc06380d0817b001c0138017023a02cc028800f084211cc1b98321000237b41968471017a001c01380170166003c69780c5022e048c33385af08662c8467280f90d8e18dc37280070166003c6978bb7004e005c08e8051084211cc1b98321000237b419681010ed608f46578165098613143a381a70f1e0f4c2ef85c48247001c01380b30836003a080c03910ae040208bc027000e003c00b80b31a5e138433340bd989602f207ac3e5181102f63b98caf017903460718476818f05dc11a83b6818b001c00781170165000600380b300a20dcc0078421004e005c000811d01a2029c6788c8b068e03d410c80c50b5e031c091874d09b2299a091c007004e005c0008a56818f0004003800f018e02ca062c02700022982059c0070246012c174883d000e003c0138017023a1ec419f8427028e16bc139812305d2138402580391622339439080f90d921b14363843f089202cc60a8c230dae1b942b38b6f06ca35242818465018a2a6c6b382c911a637cc5bb40c58062261c025856f020e053406281ab0e2e234c0ef83d515822ddc1f1870d0b6e19644324123884e000453540e7831217447444001800e039c00781231a5e089400380e7004e005c0288087001e047406880a7084233c407a813319160d1c10c814502460dcc000874d09b22d720a2c001148d04ce0008007004e005c00780e71a5e141a091c00701ce003c0138d2f000204ca073c3550003001c0138017010e048c053814519160864073844d09c205242d782730c9e352c00087330e6e1cc43618c23178a020c1628199011105260a28027001e15bc1c98006828b051409180e7084e11340038027002e047400784e1028e16bc3278855130e00bc58880ff1535051e2138027165d051622680e70246009c2708427169a2cbc303857882470cfc003800f022f34bc1f040e7800e009c00b87b1001e34bc33340d1801e001c0138017014e238a033c03901cd009e0338027000e003c05ccd2f06dd019e213802716e501660b38e28804f009c0688007033a0274007803904fe2b2c72380dd052200841a6843300b234bc1b9824314ee001c697874718fa2c84018807f0d822f045e2844d15a62bd40b388fa80b310cc013842700b22dc43d88427001e391c0ea802101ba2b2c63e80d1000e067412385b91cc230ec72484e102060f4c1f9832d02222a140338763035501662138433001e009c06e8007033a00e42c9898b0485009e0138007001e34bc04e843314ee03442268433001e009c0038051084211b4697819d18fa0a6c5908d290d821b0c385873300b22bd444d8ba50b761a0408b8ca7173219240b784be80b301441b980390142090c6368c8b07ba016437b80b902c21e4208bc00f0d0212da013c427000e0274535843301a2045c3d88427001e31f40f6800716e22c445a68247006234a427087c502a21b043638b77178a1b943408b6f02de009c6744117800e003c2c982e882030d2c4f140d385361eec06940e78486037613f83530521034e1fc80a104fe0a6c723829105b6008c01083b103aa0d4c118858f178605f408084c103910346003819d001e0f84064833e817331c41ae838680ef05840a48909036220c4411812304b20dec40d406d9c3e1142033c0311209003e007846f084e003c0038067013a005c3d88b2f16e601b46e8804b145e09cc03b8b7101721d7c5a640b9800e027400b87b1145e1cbc2708007013a2cbc1778b11130e193c01784231535)))) (q (q (ReplayFast.packedGroup 6 0x7a434081ec80cb09b408081f5023601442108321018e15140e58bbd0432278c088811911020912026c2250046083c0018087009a090404f850f014e2ec42ab846105aa0b1c0f987b5037d01361178023041e000c0268065019a091c01a81031a6601cc03d85b900421b045e286c90e760a6c12f8e4704ce09540a880bd02921a046538d0d017e07b4324819b094218e434c40658146019405181190222083c03d82470b72398469782a5065a037412a815104f602f43318ca68147028c066cd290201028e01a824700e6008403d8d2f0d8e1b947238c3f04aa099c0a880bd0d0202fc1ed81ec80f7000c0df404d848e327c5ec804d037e16e414f8e610f45016e06481be804702241178003037e048c008c6ff001710bc0a4400381a6033403d828b0016021c00880a700b615bc09180030b82028c3de80e501d239bc1588325062a0482001c08701a2002c02d81230022029c00180db0045000e008800b010e029c02d807b024600e40688003019e0a2c07685990449000e145856f00060ca407680db0016008a076c25507960f5c035848302f903a63c58107058608ea072c039176e03e464540db8502123a067c0511a15033603d800b010e0044053805b0246034411280230c46027c10c81f50183322c08d4023804600c408040a38ade0eb204fc50f05ce09045e48db901c2219a03dc00b045d016e06880290016008a00ec14d183605bc36386e512c9002e02d843903ea31dc112807b013e004404380d1003a028c159820f01a6002c0858029008611640608287019a09540a8827b05821b445e386c502ca059c21786bf00c6086406781a701b603940a440db8052010c22c8bc702ca09ec04380a30aba00f405b874b027a036c12c8417024a13f41a18db31a3903963c1815f1bbe0d8420f802d18d203a40f440cf8f0e0b7c16d886d0b7a1022060c0c1063d033613f8011010e034400e80a301a60b8427880bf0f66030613c8100817f138c0f6409f81a204540fa407b8022021c068801d0146034c005810b08b2047c014804302b601ec5e38783050e05940ae880702c501ee60b831f0d9e09e43618c1b1521007602e801d0015016e005801d0245011e11c80e513c5007663b81f504fa08e4008842d0292033c4f1400b8246089401c80c10202091c159820f01a200442ae8d2904f21b2460a8047013e01441b9805b13c61d0c0888bb7001613ac114808109fa00742b3859503d9002e12389e3020601441b980bf01a2034c159820f028a116446c8d290d822f140b586c70dca2f0436486ed04f200c41268253034e050c0b3810d1a42016403d81a30016138c15b812b03ca07842818726813f03440698d290d822f143648c1504f2053c04f81491cd207a204fc0d1002215bc0c586f104aa0a442b980b7048e0acc107826d029207b467c84370b7a05943a5809f022204640328cf70199027e01c8207013e353a023c0d1020234a43648c1504f2157412380110ade011c275813713c608a404080ed09fa176c2b3856b0b22165431b845503d904de06880d302b609e405ec14903d205bc21b40478022034406981011a521b1436b86c90dda305413c8247026e278c0818d3d08e604841a1833d008e074c028837300720acc107856f01b209fc1ab80bd074608840f640d984aa03646198276808f040c06880d31a52074c1268253008e069a09bc01101a2034c0ad8137029d056e0a681d2826f074c69486c50dae1b045e28279020e052421b8bcb02ca0a1c403825502c639ec0558136829f03440698d290d822f140d38371029103060a281f4808f053422c86c1178a05ac36386e50d8a1b5c5e0803102ce02bc6908cb500f6068c5448e7b0182011c255828f065e1ac20a2c0d1044a0456177810081f32ed46478b8b082d034e00881a8817b01441fd827f00722edc210847308e2034c12385bd0a46147469980bd065a0fd461c834b0571034e02880391ae6356424540038b221d9c0014011832e0042048c2b50121001e3078006805700ac69240bb86fa0bca05ccde5017502b66f2842280b7016c05c40038566000a048c201043501a63d28c5a8023034400880330052008a019c017024500460088c7700d20acc1078011006602260a781f4806702845e88145006501a60088c7708320acc107801101fa10b40c780338ade08e4050803f04fa024444f40118352040406880110062008e1268253045e0aec112401181a20404008826d0566083c22c803300d207d4651822502460bc402186c1178a1bc413f8c17034e0a1c66581e9085e0524074802304c210541ac802c80d3053c08a80a1197a046a019c2550066048c112804304da0acc107845905e20bbc36486c103ea30545e28573011207b40b2842f029201040f483a70a22069a020c0e909ce132c32a8c69005900ce08a80a1197a052465188e0804709fc01e815b082e31a41ac826104c60a5414b80231c1500b601e81dd0efe105a008c1a901a2004400b802d01f207140e48d13195500b600b8101045e00b4091401183a600cc06882990566083c08084590082048c0218109044a157413c82f10d921b0436286ed178a1afc36b8c170112018c143828d02ca0864008836507f209fc40382dd0012069c2c880af0eca089c060401184320a1c13c8253049a095417b83c900220b240f684fd0156) (q (ReplayFast.packedGroup 6 0x94c0df81f7034e050c016804b006a08942ae859904e634ec36486c10d8e305461186e517be159c27e85eb00b20d94056810100620bbc27f81f50e86019c469806900be07a2034c561002601f2033c04b0e8609b4126825303ee138c02d805f80be01b40a4405981a206a411781a7044a34ec36386e50d92308c13981bf0b32050c12a812f050e01643f988e680b30f5c02584f902ca309c0d1402d835203440d38143045e09b40df81f70246042c0148059044a15742cc82731a7630b436486c70c6e30543728bd5085e10e461e888509fa05240fa81e903da00b41ac8d0480b302a412a815f07ae1e0c3a88792808702a402c883f0085018e0ea808a80bf21bc3c2802d026211cc29185d280b302a4166404381520192020c3951476057201fc0a9008500ae01580d1002e048c11781bf007e074c112859904e610bc0a48017024608bc13681f700ae21bc0778101043a2fac1438c09121e35040b281a7188a07a201fc017024606fc112800b045e09cc00b8123183a1b2460a8bd509fa166413681f7118a040410e82ef17d607d4143802d181235042ed886f02f611da015c05f044a034401f822f037e166412a82710aba005c0918c1d00521b2436086c5186a30545e086d700222f5427e842f0292015c02081d3053a304c232802b01563142020c04100b2069a020c03f03a2005c091822f04da07dc02b80250156018c25381e9030201046a08b7b03e9018e0a5812d011a0db40b28c9700e9017e03380d104aa005c3bd829d053208bc091810103a60854042821d02121b2436286ed0d7e1b5c02f806280cf03440df8017044a08bc09181010b3208745f58287085e05246a0817f10dd016602b801702ea243c0b8815480a31e5c1cf87d4808709540b183d70f261c643c1403b871e0a1c575400f81d600ec02c40038006003c0df403b8b2216b407540238cde0c2a008c63903d9003e11280110146003c005401d885e04ca007c0d10046003c008801d0146010c5e6851f179e0c8420f806703fe01a428f8419010e005c0528535045e07dc0f68273183a16b43648c1518461c6c01d82550c8618e41ec87d10ada360c1628203061217bc0fd8390807700ec2f9805080d300a411781a703a630740848009015e1b1435f86d700c6030c10e846505ce0402033cbcd003e214c0bc8dbf1b6204f412a8069053a0d34364871b045e0e3c0f640518032007c1808cec8023003c008801d0b26048a019c5cf1c85003e0fa8439003a00cc040803301a2048c0fa80230d020144007825504f6069c63e810100ce2efc2b8400f803a02840074051803a008c340885300a2095414e827b18fa0a6416086c9182a07d4033c1ed0202169431c8c6280a305e462b80390566083c09c824280670074019801d004601ec09180a1083e0acc1078123007231bc6458cbd00a231fc033824308421a0412a86430dee0fb40f6863900ed01ee091817918ae0acc107803904860a6c1f686630195008e112802300f6002a011c023014700cc00e409f802e0472040c01701f901ee068802300f607a41768ca509fa32cc236851f003a005c22b822f04e6048c60e831f0d820a1c3858c730b1e16442db86491a3a135425c407b8046007400b808880470074159820f004603242c982a30291008e04481f5003a0284011811a808f00bc447403b8076043c0e88281047e136200ec01d0351008e0288bd1197a108404081770489007600181bf00460074023825505660344112812302a201a408586c7085e10e4372814903ea221418281ec803b011c00e8023007a034411281230086042c60e80290d8a10bc21c86bf029207d40318bcf04320874080850f17dd011e03d809f15da008c1598087014e057c023878d02ce069a04fc07b003a008c1598087014e0acc06881f704da08940d382730be2052407f88e280f7008c03d825500020f5c1598087014e007406881f704da08940a8809f1a5e1c4c05e828503161ebc294838c813f054404186c918460f5c0fa85a9058a0864060407b8de20072023c2b304aa2bb40c883d70f2500760e982250046011c00e81070246034403d814d083a10e436381f50dca147c44281ff03d9011e00e80230566021c053804700f7041c0688149029a107436086c7178a1b945e58885050e07b456385b711c10196275878900b7135c0f4401d83d20074068404d89c619fa011c02301a1011e01c80511275009e600808280470894013804d004608bc02d814d18361b0436386e50716011c63e8bc500ca000c0df81e9029216e45e5879503e5016e0018c7d03c5009e013822e80b316940cc40278046013414c820f00f6016c013814919ce027a013c29902b604040d381f5049a094c0e98bb700fe09e40b38501020e145436486c10d8a1b1c3658769182a1bb408686d70dca110c25484ab004e079c02c856b039a0be427185c6813f027c0d5405b8532000c02d814919ce069a03dc04d004600e414c800302b606fc08081d300fe041c36486c50dda1b5c56580d880cb000c141842d03050136112804d045e31f403d404d809a008c001808700ca08c4053819911c60a9a032c20f00ca01ea04fc42d033d01960fa810104f234a428086c10d8e1b94080803104da01940d38ce7021a05245de83210432027c4f182550222046406e832c813f059c0a88b2b188e) (ReplayFast.packedGroup 6 0x21e01881b8810b00c40d8408380620672040c2ab007901f6018840a80f700c420640778062066203ac031050901ce018814680db00c4128406b8062092a025c04b0079017e018824e80b700c408b4057813600f2029c0930079013e0ba803c809b00c407a404980ae00f2023cdfd007900fe6c3803c807700c418b8323081900de23c803c806b0dfc01a86870cf61a5445c4035806a1a0c34788dc806b22d433a88b6806301640188149007a02745a78088806707a425381a680633a1c01e402f8cfe1a14017868f0d0e22ba017c68511621a5446b402d870619da015c86f0079009e01e8053030a024a00ec00502ba00f40028a3b1baa2902009c03d002600140c48292802700f40138057013a03f401e802700a6015c002801301ce10040c482a1012e279c02a80210032027409185b9082e33d46268c41121a150c019825f05a603ec026801c804f00f474582a100b1009621d803c802f16b40a9803b055100560ba81c6801b11e41cb8cd6800b00f402c8c67000a048a004c5c500ce20b4420400781a200240e940059c12002a001c03f002d0006091800101a201640e9815b0006001401e80070d8e1b94083800d02ca062402d81a4801b08f401e4003800a074c0cb814100061194083802f000e1b1436b8717034d001e0188048800b00f404e822e8003034402c803d000209541368df7001a048c0018197007a119c0258035185e02740008255000a1dfc32f8095002a0c5c08c874300e6215c012808f0b1e088c2c5886f000e1712012c319099e384426580df000e13c200ac03d0556000c01e804b006a30bc3bf865f1bda0274537858f0c661a5c2908c0304220e02002c123007a012c01a8c2f001a37b40ec8025016a08f40028cfd055a149c5db84fb00be085a002c123007a012c04e8743055608bc080800503e900360918003007a012c01a8c2f00020954006802702b202dc478813b09ea00546ff818703ae1dfa00ac04b11e2026412d8da8801b0004006803c8003048c00a8101000200d401e804b03a2009405a800301aa035c61780591bfe08f439f822d082a073a000c03d009600046128058800300f404e802b000208cc13d80f48057034401e809d045e0054080802b007a065c07b8058805700ac02486c918460f5c1b2819702c600540808047006e00f401688168093021401781d2808f00f4025800300b2049c6f681d100921b6c66b402d80960274016807305963634561402d84320d0415f804708090056091802d032e013c275803d013a076c1b2802b002a0a140b1805b103100b6027803d00b21cbc001809d03b60d942348467050a37fc1558261005a0d84013404f80b2065c03684f10cb200f403a804f0d3e28c2027c1db007a02741b28285002a012c0cb8039000601ac234804f02be02ec0708cdd00e501d632c86a1146101b602c803d009637b40cb8039013a0d94036840515861bba036c197007a016404e800303b60d9403a86430bf6217c3298631024e24e45768015050a057c1b4881700da0daa03ac197007a0274001806b009e0d940cb8aed03b60054142815f0176205c40c806d81c206843ee406b807a027400181db06ca0c3c0b18015050a02ea023c2871b1900ae0a880d0802b0d9413a826901e900366fb825480070164001803901a200f404e822f002e00c402580f71bee0744155823d195e2de4576802502ca069c1a680830156301a001c003007a1cbc01c809d002e012c0d480d1045e01641368101055608f411281651a521b1c372800503ea105c01583cf16fe01cc1528103065a04640e9815b12ca22140f4865903d900161128d290d921bb46118c150d8209ac03c85a90a021c0c68d81c1043e07e42b6800d002a072c221855f04aa00145c782bd04ca011c034c357034d00ae3978039009633d404780f3005601c202fc03d013a2dfc10689528057153445e4003800600f40158069000600f4015806b0072027400b84eb01c611f402f8003007a00ac195832506321cbc01c8d4f00d703c411e4069831a08f2033c063046e16b40cc40638b621694119405f97a6105a013c0030056016c05981a701a207a40808225028605a413c8d29004e1b04085870b0246131c062814880b3000c01540438042335a01fc003013a02ca01ec003016500c6112827301a100b608985e4805702cc009c01300563a1c0a4402b837e08941158c830351004e01581a9045e06fc068802d03a6056c083802f006208942ae859904e6107461a87650d821b1436386d70dca221401e803f06ca13f42f58039005e01e4136824d04a60d5c05c810109fe105c23280c30156004c058813d0b8e06241e081e8807f08bc0d480d103a6089420e86c50dae06fc2ae859902b609cc3b284fd007200bc0d38c310e2d00f611781a901a200b40e98225083a1b1c3728031007206fc2cc804b04aa01641eb806b10260a1c745805a806306a401681d3020e03440ad822f023e010c01f402d845e034413681bf03ee00b4018804b11e2089401e806304a900f61398599009623c409481a9049a094c1eb82910e9a01d404182890d921b1c02781d1182a1c6c37281e900b604045ea88e703be05b40484031805a08bc06881bf0152048c1128273183a00f43648c1517aa10bc27e814904ae1fdc4378185197e105a016c22f0352034403c826d049a))) (q (ReplayFast.packedGroup 6 0x2f40318091014a02840038911006e10a2005c00500590026008800900160d0400a80570366005c03580550412024200bc0150022002c0d9805700120d0400b806d011601540484017802a004400580170376070c00c801b0bc2356c003401b802a002c00b83e9002206ec0e181b3000a00241a0866f0c1a381c328801f0bba001c05a8583041500663378015000a002400b800b0aa2152c00c8e07003e009200cc58700b1005e33780150022002c0dd81c300120b5c03883bf078a01dc01840158cde002c03d803b00fa00241a080b7010e00ac00b806a8017013400d866f0032023400580090022001402b801f002a001c021401b8cde0064046803d00920f7c004801103fa0d245ca88fd0352304c02f8056803319bc068803d00920f7c0058009003202242a480a90352011c0088057005200143378032803319bc01e804907be0024008802f06922e542a581a9000a015c01a8c13082e01ac00d80190412028401c8589004e0294018403580120d2433788fc8067007c3668045044a001c03f86c1178200cc03c8149034e114466681bf02ca0252017c035005d0126004821900a216440248224806b19bc01a4049807a01140688273009101463378035007a002410c866f005e2e5402888b1115203441128563008a12641624051807a16b4112404993d2107201ac4f1000a13a2005c00b000600f412a83d900e2058441886390449002e01a880f001500d600580051a89002e005804c804f0c8c10485890cd500561a4861f00da172c1918668801700243378005009e002c36680350bd20052005c07104aa00f400580d104de03440088057007a0f640018009043219bc29886c918461c6c31782bf058a019c2d685a10d0a1a2c2a58b9516ae224c4258831115a22ac1c881eb0c12081430b85ef0a0a0bd43fa81930e91002e01e825507b201c4001800910562294181837703de07c433c4009802219bc013804d000a015c02c84e9001200bc005808c803f013c0028157003d0026008804d000a19bc26a84e9004e06cc0dd8051001e023400487a100e2001c00fc049003d0146008804d00ae0164005c0a90015007e36686650cd204d400f80be80130044026866f011a009c02881bd03860022028c04d004e004401781bb0415010e00481bd005d00e609f80c1000d009e008866f0072010c0d980268087004401c804d00ae06bc0da81ad009e001c0218061101a202a021c7e70fc21a3c3f140398cde00e402186cd012a0162026c01100ba0102021c00500b2020405740418022015c01540398cde016401bc099008e151c04640318cde01bc0448837108219d4421402d80ba0042013c345018d005e0e88281014d005604785910ce600b2008c01100b200dc01080ac8023011400b80030cde089405880d10022095400a8089037e1e5c003815b012e06a40f480490c9619943eb40158cde005c022822501a2004412a826d03ee000c04d8031000e056c04b80270352084c27480148063013400b8045007a19bc01c800503520f7c082879300621e0a01cc045044a0344008825504ce07a40228041019201a2008c36502a60044321879a802f0134133803d027e034402285310d921c6c112803904aa005c03a4039808601340688267027e14c43648225182a011401e866f011206fc5ef83c90c6e00e412a4043872a010602180ac80730e6409f80410071013602580ca8083010431b839f00a21e4c3ce869300e61e62020c003101e01043cb87930d1a1e6a01cc66f005e024c01c804d00b62e5412e8416808300140204093807a024c03780670b5a02a411a40938f86014434787ca80f70c6c193807a811f023c016868f0d06236a047c02d116619d4458408b841201b2012c0bb0049021e189831d00f5017602e8092810b017408f406d80ba01b2035c05d00d5017e02e805e80b7016c091404d809a048a01cc0390245015e02b81228097012c09140418082058a041cbe9007901de040809c80e71a6c1d7407180060a72003c003000d01be3b3803c80b7012c037404d809601c2024c04f06b5011600181d2807b0164001808b008a02140028087007a020c02680c9009a023c01f827900b500f60228085013e00f40228085009e012405c4045800201640598073015210e403b403d80ba0112001c003007a0522031c04f0b7d000e00180a900b1000e001803d00c605cc41d84390001018e001804900b2018c02e80930159018e001802b800206a2007c591001e08dc2c880630185000e00180fd00b2020400280c50055032e0568058807b00f40d480b3885e000201ec003054500c6059834300f500960188024802b005401e400980620022021c0430079032636f803c801b003401e40638062018a020c0410079003e018800e804700c4011409f8062027a063c0310ec101160188044818b05fc01e40c3806203aa033c03100cd0306610803c817f0abc01e40bd86ce00f205dcdf7007902e6614803c816f00c40db40b58eaa00f2059c3c3007902c601885d4815f00f40188a6e815b309401e40ab981200f2054cb4f0079029e6c2803c814b358c01e40a38fee00f2050ccc1007902760188b7881372ee401e4099946200f204bca410079025619c803c812700c40544091813200f202ac0550079023e0188232811b00c42e2408b80620712044c0310b85) (q (ReplayFast.packedGroup 2 0x65c0018001010a042c032400581a206a40068009000a002c0f6400d8352001402c800f001a07d40088015029210c4025805700a5005605580a3050e020c02b4011808a00140f48165009e31140d3400d807a00fc4d9400b80460162004c00b001219bc321400b80b20104005804d001219bc00680810042) (ReplayFast.packedGroup 1 0x5032e000402e80050002000c0cb805902160214004801d0026001c3c14009800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21324 : (runProg 6 (evenMask 217) (s21324,get4 s21324 0) p21324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h36 h38 h44 h46 h85 h98 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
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
  have good : Claims4 f s21324 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5032,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z941 27),(R (R Z6893 u70 70) u104 104),(R u27 Z941 27),(R u27 Z941 27)⟩,Z1651,(R u121 Z2982 121)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z5507,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1126 85),(R Z7167 u118 118),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u44 Z2226 44),Z3273⟩,⟨⟨Z560,Z6024,Z560,Z560⟩,⟨Z1345,Z7503,Z1345,Z1345⟩,Z2554,Z3566⟩,⟨⟨Z759,(R (R Z6577 u46 46) u110 110),Z759,Z759⟩,⟨Z1514,(R (R (R Z7803 u46 46) u104 104) u110 110),Z1514,Z1514⟩,Z2839,Z3891⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5116,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1005,(R (R Z6974 u70 70) u104 104),Z1005,Z1005⟩,(R (R (R Z1813 u97 97) u100 100) u103 103),(R Z3101 u108 108)⟩,⟨⟨Z396,Z5734,Z396,Z396⟩,⟨Z1184,(R Z7270 u104 104),Z1184,Z1184⟩,(R u44 (R u36 Z2243 36) 44),Z3310⟩,⟨⟨(R Z614 u108 108),Z6114,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1385 91),(R (R Z7553 u46 46) u110 110),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2627,Z3615⟩,⟨⟨Z796,(R Z6622 u104 104),Z796,Z796⟩,⟨Z1547,(R (R (R Z7837 u46 46) u110 110) u118 118),Z1547,Z1547⟩,Z2868,(R Z4776 u8 8)⟩⟩,⟨⟨⟨Z88,Z5188,Z88,Z88⟩,⟨Z1031,(R (R Z7015 u70 70) u104 104),Z1031,Z1031⟩,(R u37 Z1881 37),(R (R Z3205 u110 110) u118 118)⟩,⟨⟨Z480,Z5799,Z480,Z480⟩,⟨(R Z1224 u8 8),(R (R Z7364 u46 46) u110 110),(R Z1224 u8 8),(R Z1224 u8 8)⟩,Z2414,Z3372⟩,⟨⟨Z672,Z6258,Z672,Z672⟩,⟨(R u91 Z1425 91),(R (R Z7674 u46 46) u110 110),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2674,Z3774⟩,⟨⟨Z821,(R (R Z6742 u46 46) u110 110),Z821,Z821⟩,(R u91 Z1584 91),(R (R Z2908 u104 104) u118 118),(R Z4845 u8 8)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z5404,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R Z7112 u46 46) u110 110),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,(R u121 Z2106 121),Z3252⟩,⟨⟨Z501,(R Z5954 u70 70),Z501,Z501⟩,⟨Z1251,Z7435,Z1251,Z1251⟩,(R u44 Z2453 44),Z3469⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z6372 u104 104),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R u85 Z1493 85),(R (R Z7722 u46 46) u110 110),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u37 Z2714 37),Z3830⟩,⟨⟨Z904,Z6837,Z904,Z904⟩,Z1628,(R u121 Z2943 121),Z4910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z5052,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z967 91),(R Z6923 u70 70),(R u91 Z967 91),(R u91 Z967 91)⟩,Z1655,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z322 u8 8),Z5601,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1157,Z7193,Z1157,Z1157⟩,(R u44 Z2230 44),Z3277⟩,⟨⟨(R u44 Z580 44),(R Z6042 u70 70),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1354,Z7513,Z1354,Z1354⟩,(R u98 Z2570 98),Z3574⟩,⟨⟨Z765,Z6586,Z765,Z765⟩,⟨Z1519,(R (R (R Z7807 u46 46) u104 104) u110 110),Z1519,Z1519⟩,(R (R Z2855 u103 103) u117 117),(R Z4744 u8 8)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5136,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1014,(R (R Z6989 u70 70) u118 118),Z1014,Z1014⟩,(R u36 Z1824 36),(R u57 Z3106 57)⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z5739,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R u85 Z1189 85),(R (R Z7281 u46 46) u110 110),(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R u37 Z2294 37),Z3314⟩,⟨⟨Z618,(R Z6138 u104 104),Z618,Z618⟩,⟨(R u91 Z1390 91),(R (R Z7637 u46 46) u110 110),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2636,Z3642⟩,⟨⟨(R Z802 u8 8),(R (R (R Z6664 u46 46) u110 110) u118 118),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1552,(R (R (R Z7841 u46 46) u110 110) u118 118),Z1552,Z1552⟩,Z2872,(R Z4791 u8 8)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5192,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1035,(R (R (R Z7025 u46 46) u70 70) u110 110),Z1035,Z1035⟩,(R u37 Z1960 37),Z3211⟩,⟨⟨Z484,Z5833,Z484,Z484⟩,⟨Z1233,(R (R (R Z7371 u46 46) u104 104) u110 110),Z1233,Z1233⟩,(R (R Z2430 u103 103) u109 109),Z3378⟩,⟨⟨Z677,(R (R Z6272 u46 46) u110 110),Z677,Z677⟩,⟨(R u91 Z1429 91),(R Z7682 u118 118),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2680,Z3792⟩,⟨⟨Z828,Z6762,Z828,Z828⟩,(R u91 Z1592 91),(R u121 Z2930 121),(R Z4882 u8 8)⟩⟩,⟨⟨⟨Z181,Z5432,Z181,Z181⟩,⟨Z1106,(R Z7137 u104 104),Z1106,Z1106⟩,(R u98 Z2163 98),Z3260⟩,⟨⟨Z509,Z5970,Z509,Z509⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7456,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R (R (R Z2482 u104 104) u108 108) u110 110),Z3489⟩,⟨⟨Z728,Z6458,Z728,Z728⟩,⟨Z1502,(R (R Z7773 u104 104) u118 118),Z1502,Z1502⟩,(R Z2777 u38 38),Z3861⟩,⟨⟨Z909,(R Z6853 u118 118),Z909,Z909⟩,Z1635,(R u57 Z2950 57),Z4920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5088,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z977 91),(R (R Z6938 u70 70) u104 104),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z347 u69 69),Z5656,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1169 u21 21),(R (R Z7209 u46 46) u110 110),(R Z1169 u21 21),(R Z1169 u21 21)⟩,(R u44 (R u36 Z2234 36) 44),Z3281⟩,⟨⟨Z593,(R Z6066 u70 70),Z593,Z593⟩,⟨(R u27 Z1377 27),(R (R Z7533 u46 46) u110 110),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u98 Z2587 98),Z3589⟩,⟨⟨Z771,(R (R (R Z6605 u46 46) u104 104) u110 110),Z771,Z771⟩,⟨Z1526,(R (R Z7812 u104 104) u118 118),Z1526,Z1526⟩,Z2859,(R Z4755 u8 8)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5146,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1021,(R Z7004 u70 70),Z1021,Z1021⟩,(R u36 Z1828 36),(R u121 Z3138 121)⟩,⟨⟨(R u1 Z415 1),Z5748,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1199,(R (R Z7301 u46 46) u110 110),Z1199,Z1199⟩,Z2389,Z3321⟩,⟨⟨Z643,(R Z6158 u118 118),Z643,Z643⟩,⟨(R u27 Z1396 27),Z7655,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2644,Z3689⟩,⟨⟨Z810,(R (R Z6672 u46 46) u110 110),Z810,Z810⟩,(R u27 Z1559 27),Z2877,(R Z4805 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5382,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1040,(R Z7060 u104 104),Z1040,Z1040⟩,(R u37 Z1970 37),Z3236⟩,⟨⟨Z489,Z5850,Z489,Z489⟩,⟨Z1240,(R Z7376 u104 104),Z1240,Z1240⟩,Z2435,Z3386⟩,⟨⟨Z685,(R (R Z6326 u46 46) u110 110),Z685,Z685⟩,⟨(R Z1473 u21 21),(R Z7702 u118 118),(R Z1473 u21 21),(R Z1473 u21 21)⟩,Z2691,Z3814⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z6788,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1603,(R u121 Z2934 121),(R Z4896 u8 8)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5457,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1110,(R (R (R Z7146 u46 46) u104 104) u110 110),Z1110,Z1110⟩,Z2207,Z3265⟩,⟨⟨(R u91 Z544 91),Z5994,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z7467 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R (R (R Z2487 u104 104) u108 108) u110 110),Z3510⟩,⟨⟨Z739,Z6478,Z739,Z739⟩,⟨Z1506,(R (R Z7783 u46 46) u110 110),Z1506,Z1506⟩,Z2808,Z3874⟩,⟨⟨Z921,(R Z6859 u104 104),Z921,Z921⟩,Z1642,(R u121 Z2973 121),Z4980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5095,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,(R (R (R Z6953 u46 46) u70 70) u110 110),Z989,Z989⟩,Z1765,Z3089⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5691,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u85 Z1177 85),(R Z7257 u104 104),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u44 Z2239 44),Z3287⟩,⟨⟨Z605,(R (R (R Z6080 u46 46) u70 70) u110 110),Z605,Z605⟩,⟨(R u91 Z1381 91),(R Z7541 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2618,Z3602⟩,⟨⟨Z780,(R Z6610 u104 104),Z780,Z780⟩,⟨Z1540,(R (R Z7833 u46 46) u110 110),Z1540,Z1540⟩,Z2863,(R Z4765 u8 8)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5175,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1027,(R (R (R (R Z7010 u46 46) u70 70) u104 104) u110 110),Z1027,Z1027⟩,(R u44 (R u36 Z1838 36) 44),Z3173⟩,⟨⟨(R u65 Z441 65),Z5752,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1208,(R (R Z7337 u46 46) u110 110),Z1208,Z1208⟩,Z2403,Z3339⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z6222 u118 118),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u27 Z1402 27),(R Z7663 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u36 Z2657 36),Z3696⟩,⟨⟨Z816,(R (R Z6723 u70 70) u104 104),Z816,Z816⟩,(R u27 Z1566 27),Z2892,(R Z4809 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5393,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1073 85),Z7086,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u37 Z1974 37),Z3245⟩,⟨⟨Z496,Z5870,Z496,Z496⟩,⟨Z1246,(R (R Z7387 u46 46) u110 110),Z1246,Z1246⟩,Z2443,Z3434⟩,⟨⟨Z703,Z6365,Z703,Z703⟩,⟨(R u85 Z1482 85),(R (R Z7718 u46 46) u110 110),(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R Z2698 u100 100),Z3820⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z6821 u104 104),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1621,(R u121 Z2939 121),(R Z4902 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5491,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1114,(R (R (R Z7160 u46 46) u110 110) u118 118),Z1114,Z1114⟩,(R Z2220 u108 108),Z3269⟩,⟨⟨(R u91 Z554 91),Z6014,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1327,(R (R Z7477 u46 46) u110 110),Z1327,Z1327⟩,(R u121 Z2529 121),Z3545⟩,⟨⟨Z754,(R Z6569 u104 104),Z754,Z754⟩,⟨Z1510,(R Z7788 u118 118),Z1510,Z1510⟩,Z2830,Z3881⟩,⟨⟨Z932,(R (R Z6870 u46 46) u110 110),Z932,Z932⟩,Z1646,(R u121 Z2977 121),Z5022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5033,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z945 27),(R (R (R Z6895 u46 46) u70 70) u110 110),(R u27 Z945 27),(R u27 Z945 27)⟩,Z1652,Z2999⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z5568,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1132,(R Z7170 u118 118),Z1132,Z1132⟩,(R u44 Z2227 44),Z3274⟩,⟨⟨Z565,Z6026,Z565,Z565⟩,⟨Z1347,(R Z7504 u104 104),Z1347,Z1347⟩,Z2559,Z3568⟩,⟨⟨Z760,(R (R Z6578 u46 46) u110 110),Z760,Z760⟩,⟨Z1515,(R (R (R Z7804 u46 46) u104 104) u110 110),Z1515,Z1515⟩,Z2841,(R Z4733 u8 8)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5125,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1007,(R (R (R Z6976 u46 46) u70 70) u110 110),Z1007,Z1007⟩,(R (R (R Z1814 u97 97) u100 100) u103 103),(R Z3102 u108 108)⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z5735,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u85 Z1186 85),(R (R Z7278 u46 46) u110 110),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u44 Z2246 44),Z3311⟩,⟨⟨(R Z615 u108 108),Z6122,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1387 91),(R (R (R Z7554 u46 46) u110 110) u118 118),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2630,Z3616⟩,⟨⟨(R Z798 u8 8),(R Z6624 u104 104),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1548,(R (R Z7838 u46 46) u110 110),Z1548,Z1548⟩,Z2869,(R Z4777 u8 8)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5189,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1032,(R (R (R Z7022 u46 46) u70 70) u110 110),Z1032,Z1032⟩,(R u37 Z1885 37),(R (R Z3208 u110 110) u118 118)⟩,⟨⟨Z481,Z5819,Z481,Z481⟩,⟨(R Z1225 u8 8),Z7365,(R Z1225 u8 8),(R Z1225 u8 8)⟩,Z2415,Z3373⟩,⟨⟨Z673,(R Z6262 u104 104),Z673,Z673⟩,⟨(R u91 Z1426 91),(R (R (R Z7675 u46 46) u110 110) u118 118),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2675,Z3776⟩,⟨⟨Z823,Z6746,Z823,Z823⟩,(R u91 Z1585 91),(R (R Z2909 u104 104) u118 118),(R Z4855 u8 8)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5412,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z7119,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,(R (R Z2112 u97 97) u109 109),Z3257⟩,⟨⟨Z504,Z5958,Z504,Z504⟩,⟨Z1252,(R (R Z7438 u46 46) u110 110),Z1252,Z1252⟩,(R u44 Z2454 44),Z3470⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R (R Z6378 u46 46) u110 110),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨Z1496,(R (R (R Z7770 u46 46) u104 104) u110 110),Z1496,Z1496⟩,Z2771,Z3833⟩,⟨⟨Z905,(R Z6848 u104 104),Z905,Z905⟩,Z1629,(R u121 Z2944 121),Z4914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5077,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z970 91),(R (R (R Z6926 u46 46) u70 70) u110 110),(R u91 Z970 91),(R u91 Z970 91)⟩,Z1656,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z323 u8 8),Z5606,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1158,(R (R Z7196 u46 46) u110 110),Z1158,Z1158⟩,(R u44 (R u36 Z2231 36) 44),Z3278⟩,⟨⟨(R u44 Z583 44),(R Z6046 u70 70),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1355,(R (R Z7516 u46 46) u110 110),Z1355,Z1355⟩,(R u98 Z2577 98),Z3575⟩,⟨⟨Z766,Z6588,Z766,Z766⟩,⟨Z1520,(R Z7808 u104 104),Z1520,Z1520⟩,(R (R Z2856 u103 103) u117 117),(R Z4747 u8 8)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5141,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1016,(R Z6990 u70 70),Z1016,Z1016⟩,(R u36 Z1825 36),(R u57 Z3112 57)⟩,⟨⟨Z406,Z5741,Z406,Z406⟩,⟨(R u85 Z1190 85),(R (R Z7282 u46 46) u110 110),(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u37 Z2296 37),Z3315⟩,⟨⟨Z639,(R Z6140 u104 104),Z639,Z639⟩,⟨(R u91 Z1392 91),(R Z7640 u118 118),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2639,Z3652⟩,⟨⟨(R Z803 u8 8),(R (R Z6665 u46 46) u110 110),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1553,(R (R Z7842 u46 46) u110 110),Z1553,Z1553⟩,Z2873,(R Z4792 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5266,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1036,(R (R (R Z7026 u46 46) u70 70) u110 110),Z1036,Z1036⟩,(R u37 Z1961 37),Z3219⟩,⟨⟨Z485,Z5847,Z485,Z485⟩,⟨Z1235,(R Z7372 u104 104),Z1235,Z1235⟩,(R (R Z2432 u103 103) u109 109),Z3380⟩,⟨⟨Z679,(R Z6282 u118 118),Z679,Z679⟩,⟨(R u91 Z1430 91),Z7683,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2682,Z3799⟩,⟨⟨Z830,(R (R Z6773 u46 46) u110 110),Z830,Z830⟩,(R u91 Z1596 91),(R u121 Z2931 121),(R Z4885 u8 8)⟩⟩,⟨⟨⟨Z184,Z5441,Z184,Z184⟩,⟨Z1107,(R (R Z7139 u46 46) u110 110),Z1107,Z1107⟩,(R (R Z2166 u108 108) u110 110),Z3262⟩,⟨⟨Z510,Z5974,Z510,Z510⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7458 u118 118),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R (R (R Z2483 u104 104) u108 108) u110 110),Z3491⟩,⟨⟨Z729,(R Z6462 u104 104),Z729,Z729⟩,⟨Z1503,(R Z7774 u104 104),Z1503,Z1503⟩,(R Z2778 u38 38),Z3866⟩,⟨⟨Z910,Z6854,Z910,Z910⟩,Z1636,(R u57 Z2951 57),Z4933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5089,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z980 91),(R (R (R Z6940 u46 46) u70 70) u110 110),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u37 (R u1 Z1678 1) 37),Z3052⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z5661,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨(R Z1174 u21 21),(R Z7230 u104 104),(R Z1174 u21 21),(R Z1174 u21 21)⟩,(R u44 Z2235 44),Z3282⟩,⟨⟨Z596,(R (R Z6070 u70 70) u104 104),Z596,Z596⟩,⟨(R u91 Z1378 91),(R Z7536 u118 118),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R Z2589 u118 118),Z3591⟩,⟨⟨Z773,(R (R (R Z6606 u46 46) u104 104) u110 110),Z773,Z773⟩,⟨Z1528,(R Z7813 u104 104),Z1528,Z1528⟩,Z2860,(R Z4757 u8 8)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5147,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1022,(R (R Z7006 u70 70) u118 118),Z1022,Z1022⟩,(R u44 (R u36 Z1835 36) 44),(R u121 Z3144 121)⟩,⟨⟨(R u1 Z417 1),Z5749,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1201,(R Z7312 u104 104),Z1201,Z1201⟩,Z2392,Z3326⟩,⟨⟨Z656,Z6178,Z656,Z656⟩,⟨(R u27 Z1398 27),(R Z7657 u118 118),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2646,Z3690⟩,⟨⟨Z811,(R Z6690 u118 118),Z811,Z811⟩,(R u27 Z1560 27),Z2878,(R Z4806 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5383,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1041,(R (R Z7062 u46 46) u110 110),Z1041,Z1041⟩,(R u37 Z1971 37),Z3239⟩,⟨⟨Z491,Z5851,Z491,Z491⟩,⟨Z1241,(R (R Z7384 u46 46) u110 110),Z1241,Z1241⟩,(R u44 Z2440 44),Z3388⟩,⟨⟨Z688,(R Z6338 u118 118),Z688,Z688⟩,⟨(R u85 Z1475 85),Z7703,(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2695,Z3816⟩,⟨⟨(R u65 Z866 65),(R Z6798 u104 104),(R u65 Z866 65),(R u65 Z866 65)⟩,Z1606,(R u121 Z2935 121),(R Z4898 u8 8)⟩⟩,⟨⟨⟨(R Z191 u100 100),Z5462,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1111,(R Z7151 u104 104),Z1111,Z1111⟩,Z2214,Z3266⟩,⟨⟨(R u91 Z546 91),(R Z5998 u104 104),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7474 u46 46) u110 110),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u57 Z2490 57),Z3512⟩,⟨⟨Z751,(R (R Z6510 u46 46) u110 110),Z751,Z751⟩,⟨Z1507,(R (R (R Z7784 u46 46) u110 110) u118 118),Z1507,Z1507⟩,Z2814,Z3875⟩,⟨⟨Z922,(R (R Z6860 u104 104) u118 118),Z922,Z922⟩,Z1643,(R u121 Z2974 121),Z5008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5100,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1000,(R (R Z6956 u70 70) u118 118),Z1000,Z1000⟩,Z1791,Z3096⟩,⟨⟨Z384,Z5725,Z384,Z384⟩,⟨(R u85 Z1178 85),(R (R Z7259 u46 46) u110 110),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u44 (R u36 Z2240 36) 44),Z3291⟩,⟨⟨Z608,(R Z6086 u70 70),Z608,Z608⟩,⟨(R u91 Z1382 91),(R (R Z7543 u104 104) u118 118),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2621,Z3603⟩,⟨⟨Z783,(R Z6614 u104 104),Z783,Z783⟩,⟨Z1543,(R (R (R Z7834 u46 46) u110 110) u118 118),Z1543,Z1543⟩,Z2865,(R Z4766 u8 8)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5176,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1028,(R (R Z7011 u70 70) u104 104),Z1028,Z1028⟩,(R u36 (R Z1841 u34 34) 36),(R Z3181 u46 46)⟩,⟨⟨(R u65 Z443 65),Z5789,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1210,Z7344,Z1210,Z1210⟩,Z2404,Z3341⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z6224 u118 118),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1422 91),(R (R Z7664 u104 104) u118 118),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2662,Z3727⟩,⟨⟨Z817,(R (R (R Z6725 u46 46) u70 70) u110 110),Z817,Z817⟩,(R u27 Z1571 27),Z2894,(R Z4810 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5394,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1079 85),(R Z7087 u104 104),(R u85 Z1079 85),(R u85 Z1079 85)⟩,(R (R Z2035 u8 8) u38 38),Z3246⟩,⟨⟨Z498,Z5871,Z498,Z498⟩,⟨Z1248,(R (R Z7405 u46 46) u110 110),Z1248,Z1248⟩,Z2444,Z3441⟩,⟨⟨Z709,Z6366,Z709,Z709⟩,⟨Z1483,(R (R Z7719 u46 46) u110 110),Z1483,Z1483⟩,(R Z2699 u100 100),Z3823⟩,⟨⟨Z883,(R (R Z6823 u46 46) u110 110),Z883,Z883⟩,Z1622,(R u121 Z2940 121),Z4905⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5492,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1115,(R (R Z7161 u46 46) u110 110),Z1115,Z1115⟩,(R Z2221 u108 108),Z3270⟩,⟨⟨(R u91 Z555 91),Z6016,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1329,(R (R Z7478 u46 46) u110 110),Z1329,Z1329⟩,(R (R Z2537 u97 97) u117 117),Z3546⟩,⟨⟨Z755,(R Z6570 u104 104),Z755,Z755⟩,⟨Z1511,Z7789,Z1511,Z1511⟩,Z2831,Z3882⟩,⟨⟨Z933,(R (R (R Z6871 u46 46) u110 110) u118 118),Z933,Z933⟩,Z1647,(R u121 Z2978 121),Z5025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5038,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z954 27),(R Z6897 u70 70),(R u27 Z954 27),(R u27 Z954 27)⟩,Z1653,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z272 u38 38),Z5587,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1147 u70 70) u118 118),Z7179,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,(R u44 (R u36 Z2228 36) 44),Z3275⟩,⟨⟨Z576,(R Z6030 u70 70),Z576,Z576⟩,⟨Z1350,(R (R Z7506 u46 46) u110 110),Z1350,Z1350⟩,Z2563,Z3570⟩,⟨⟨Z761,(R (R Z6579 u46 46) u110 110),Z761,Z761⟩,⟨Z1516,(R (R (R (R Z7805 u46 46) u104 104) u110 110) u118 118),Z1516,Z1516⟩,Z2850,(R Z4735 u8 8)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5127,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1008,(R Z6983 u70 70),Z1008,Z1008⟩,(R (R Z1817 u97 97) u103 103),(R Z3103 u108 108)⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z5736,(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨(R u85 Z1187 85),(R (R Z7279 u46 46) u110 110),(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u37 Z2290 37),Z3312⟩,⟨⟨(R Z616 u108 108),Z6134,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1388 91),(R (R Z7555 u46 46) u110 110),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2632,Z3617⟩,⟨⟨(R Z799 u8 8),(R Z6626 u104 104),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1549,(R (R Z7839 u46 46) u110 110),Z1549,Z1549⟩,Z2870,(R Z4783 u8 8)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5190,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1033,(R (R (R Z7023 u46 46) u70 70) u110 110),Z1033,Z1033⟩,(R (R u37 Z1888 37) u38 38),(R (R Z3209 u110 110) u118 118)⟩,⟨⟨Z482,Z5820,Z482,Z482⟩,⟨(R Z1227 u8 8),(R Z7367 u118 118),(R Z1227 u8 8),(R Z1227 u8 8)⟩,Z2427,Z3375⟩,⟨⟨Z674,(R (R Z6269 u46 46) u110 110),Z674,Z674⟩,⟨(R u91 Z1427 91),(R (R Z7676 u46 46) u110 110),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2677,Z3786⟩,⟨⟨Z826,(R Z6756 u104 104),Z826,Z826⟩,(R u91 Z1586 91),(R (R Z2911 u104 104) u118 118),(R Z4876 u8 8)⟩⟩,⟨⟨⟨Z172,Z5414,Z172,Z172⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R Z7120 u104 104),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,Z2117,Z3258⟩,⟨⟨Z506,Z5962,Z506,Z506⟩,⟨Z1253,(R Z7453 u104 104),Z1253,Z1253⟩,Z2455,Z3472⟩,⟨⟨Z724,(R Z6390 u118 118),Z724,Z724⟩,⟨Z1500,(R Z7771 u104 104),Z1500,Z1500⟩,(R Z2774 u38 38),Z3854⟩,⟨⟨Z906,(R (R Z6850 u46 46) u110 110),Z906,Z906⟩,Z1631,(R u121 Z2945 121),Z4917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5081,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z971 91),(R Z6935 u70 70),(R u91 Z971 91),(R u91 Z971 91)⟩,Z1657,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z324 u8 8),Z5634,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1167,Z7206,Z1167,Z1167⟩,(R u44 (R u36 Z2232 36) 44),Z3279⟩,⟨⟨Z586,(R Z6054 u70 70),Z586,Z586⟩,⟨Z1356,(R Z7519 u118 118),Z1356,Z1356⟩,(R u98 Z2581 98),Z3577⟩,⟨⟨Z768,(R Z6590 u118 118),Z768,Z768⟩,⟨Z1521,(R Z7810 u104 104),Z1521,Z1521⟩,(R Z2857 u103 103),(R Z4751 u8 8)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5144,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1018,(R (R Z7001 u70 70) u104 104),Z1018,Z1018⟩,(R u44 (R u36 Z1826 36) 44),(R u57 Z3118 57)⟩,⟨⟨(R u1 Z408 1),Z5745,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1193,Z7292,Z1193,Z1193⟩,Z2382,Z3316⟩,⟨⟨Z640,(R (R Z6146 u46 46) u110 110),Z640,Z640⟩,⟨(R u91 Z1393 91),(R Z7652 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2641,Z3661⟩,⟨⟨Z805,(R (R Z6666 u46 46) u110 110),Z805,Z805⟩,⟨(R u27 Z1554 27),(R Z7849 u118 118),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2874,(R Z4800 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5288,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1037,(R (R Z7031 u70 70) u118 118),Z1037,Z1037⟩,(R u37 Z1962 37),Z3233⟩,⟨⟨Z486,Z5848,Z486,Z486⟩,⟨Z1236,(R Z7373 u104 104),Z1236,Z1236⟩,(R Z2433 u103 103),Z3382⟩,⟨⟨Z682,Z6314,Z682,Z682⟩,⟨Z1447,(R (R Z7699 u46 46) u110 110),Z1447,Z1447⟩,Z2686,Z3810⟩,⟨⟨(R u1 Z840 1),Z6784,(R u1 Z840 1),(R u1 Z840 1)⟩,(R u91 Z1597 91),(R u121 Z2932 121),(R Z4888 u8 8)⟩⟩,⟨⟨⟨Z188,Z5443,Z188,Z188⟩,⟨Z1108,Z7140,Z1108,Z1108⟩,Z2170,Z3263⟩,⟨⟨(R u27 Z518 27),Z5982,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7459,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R (R Z2485 u104 104) u110 110),Z3495⟩,⟨⟨Z731,(R (R Z6470 u46 46) u110 110),Z731,Z731⟩,⟨Z1504,(R Z7775 u104 104),Z1504,Z1504⟩,(R Z2779 u38 38),Z3868⟩,⟨⟨Z911,Z6855,Z911,Z911⟩,Z1640,(R u57 Z2953 57),Z4962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5090,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z982 91),(R Z6948 u70 70),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u102 (R u98 Z1755 98) 102),(R u44 Z3069 44)⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z5683,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨(R u85 Z1175 85),(R (R Z7232 u46 46) u110 110),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u44 Z2236 44),Z3283⟩,⟨⟨Z602,(R (R Z6072 u70 70) u104 104),Z602,Z602⟩,⟨(R u91 Z1379 91),Z7537,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2594,Z3593⟩,⟨⟨Z775,(R (R (R Z6607 u46 46) u104 104) u110 110),Z775,Z775⟩,⟨Z1534,(R (R Z7815 u104 104) u118 118),Z1534,Z1534⟩,Z2861,(R Z4761 u8 8)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5168,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1025,(R Z7007 u70 70),Z1025,Z1025⟩,(R u44 (R u36 Z1836 36) 44),(R (R Z3155 u109 109) u117 117)⟩,⟨⟨(R u65 Z434 65),Z5750,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1202,(R (R Z7314 u46 46) u110 110),Z1202,Z1202⟩,Z2398,Z3331⟩,⟨⟨(R Z665 u69 69),(R Z6202 u104 104),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1399 27),(R (R (R Z7661 u46 46) u104 104) u110 110),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2647,Z3691⟩,⟨⟨Z812,Z6694,Z812,Z812⟩,(R u27 Z1564 27),Z2879,(R Z4807 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5387,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1069 85),(R Z7074 u104 104),(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u37 Z1972 37),Z3240⟩,⟨⟨Z492,Z5852,Z492,Z492⟩,⟨Z1243,(R (R (R Z7385 u46 46) u110 110) u118 118),Z1243,Z1243⟩,(R u44 Z2441 44),Z3390⟩,⟨⟨Z698,Z6354,Z698,Z698⟩,⟨Z1476,(R (R (R Z7706 u46 46) u104 104) u110 110),Z1476,Z1476⟩,(R Z2696 u100 100),Z3817⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z6800 u46 46) u110 110),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1614,(R u121 Z2937 121),(R Z4899 u8 8)⟩⟩,⟨⟨⟨(R Z192 u100 100),Z5484,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1112,(R (R Z7158 u46 46) u110 110),Z1112,Z1112⟩,(R Z2217 u108 108),Z3267⟩,⟨⟨(R u91 Z548 91),(R (R Z6006 u46 46) u110 110),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1318,(R (R Z7475 u46 46) u110 110),Z1318,Z1318⟩,Z2511,Z3539⟩,⟨⟨Z752,(R (R Z6512 u46 46) u110 110),Z752,Z752⟩,⟨Z1508,(R (R Z7785 u46 46) u110 110),Z1508,Z1508⟩,Z2827,Z3879⟩,⟨⟨Z930,(R Z6862 u104 104),Z930,Z930⟩,Z1644,(R u121 Z2975 121),Z5010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5101,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1001,(R Z6957 u70 70),Z1001,Z1001⟩,Z1811,(R Z3099 u108 108)⟩,⟨⟨Z385,Z5728,Z385,Z385⟩,⟨Z1182,(R (R (R Z7266 u46 46) u104 104) u110 110),Z1182,Z1182⟩,(R u44 (R u36 Z2241 36) 44),Z3302⟩,⟨⟨Z612,(R (R Z6090 u70 70) u118 118),Z612,Z612⟩,⟨(R u91 Z1383 91),(R Z7545 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2623,Z3613⟩,⟨⟨Z787,(R Z6616 u104 104),Z787,Z787⟩,⟨Z1544,(R (R Z7835 u46 46) u110 110),Z1544,Z1544⟩,Z2866,(R Z4767 u8 8)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5177,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1029,(R (R Z7012 u70 70) u104 104),Z1029,Z1029⟩,(R u37 Z1879 37),Z3188⟩,⟨⟨Z455,Z5793,Z455,Z455⟩,⟨Z1219,(R (R Z7347 u46 46) u110 110),Z1219,Z1219⟩,Z2406,Z3351⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z6238,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1423 91),(R Z7665 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u36 Z2663 36),Z3750⟩,⟨⟨Z818,(R Z6727 u70 70),Z818,Z818⟩,(R u27 Z1572 27),Z2903,(R Z4822 u8 8)⟩⟩,⟨⟨⟨Z141,Z5399,Z141,Z141⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z7089 u46 46) u110 110),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u121 Z2093 121),Z3247⟩,⟨⟨Z499,Z5872,Z499,Z499⟩,⟨Z1249,(R Z7426 u104 104),Z1249,Z1249⟩,Z2445,Z3443⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z6367,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u85 Z1487 85),(R (R (R Z7720 u46 46) u110 110) u118 118),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u37 Z2703 37),Z3824⟩,⟨⟨Z892,(R Z6831 u104 104),Z892,Z892⟩,Z1623,(R u121 Z2941 121),Z4906⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5503,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1122 85),(R (R Z7162 u46 46) u110 110),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u44 Z2224 44),Z3271⟩,⟨⟨(R u91 Z557 91),(R Z6018 u118 118),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1330,(R Z7483 u118 118),Z1330,Z1330⟩,Z2541,Z3550⟩,⟨⟨Z757,(R Z6571 u104 104),Z757,Z757⟩,⟨Z1512,(R Z7794 u118 118),Z1512,Z1512⟩,Z2832,Z3883⟩,⟨⟨Z934,(R (R Z6872 u46 46) u110 110),Z934,Z934⟩,Z1648,(R u121 Z2979 121),Z5026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5039,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z964 91),(R (R (R Z6911 u46 46) u70 70) u110 110),(R u91 Z964 91),(R u91 Z964 91)⟩,Z1654,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z300,Z5591,Z300,Z300⟩,⟨Z1148,(R (R Z7182 u46 46) u110 110),Z1148,Z1148⟩,(R u44 Z2229 44),Z3276⟩,⟨⟨(R u44 Z578 44),(R Z6038 u70 70),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1351,(R Z7509 u118 118),Z1351,Z1351⟩,(R Z2565 u34 34),Z3572⟩,⟨⟨Z764,(R (R Z6580 u46 46) u110 110),Z764,Z764⟩,⟨Z1517,(R (R (R Z7806 u46 46) u104 104) u110 110),Z1517,Z1517⟩,(R (R Z2853 u103 103) u117 117),(R Z4736 u8 8)⟩⟩,⟨⟨⟨Z35,Z5131,Z35,Z35⟩,⟨Z1011,(R (R (R Z6986 u46 46) u70 70) u110 110),Z1011,Z1011⟩,(R u44 (R u36 Z1823 36) 44),Z3105⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z5737,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨(R u85 Z1188 85),(R (R (R Z7280 u46 46) u110 110) u118 118),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u37 Z2291 37),Z3313⟩,⟨⟨(R Z617 u108 108),Z6136,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1389 91),(R (R Z7556 u46 46) u110 110),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2633,Z3620⟩,⟨⟨(R Z801 u8 8),(R (R (R Z6662 u46 46) u110 110) u118 118),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1550,(R (R (R Z7840 u46 46) u110 110) u118 118),Z1550,Z1550⟩,Z2871,(R Z4784 u8 8)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5191,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1034,(R (R (R (R Z7024 u46 46) u70 70) u110 110) u118 118),Z1034,Z1034⟩,(R u37 Z1959 37),(R (R Z3210 u110 110) u118 118)⟩,⟨⟨Z483,Z5832,Z483,Z483⟩,⟨Z1230,Z7368,Z1230,Z1230⟩,(R (R Z2429 u103 103) u109 109),Z3376⟩,⟨⟨Z676,(R (R Z6270 u46 46) u110 110),Z676,Z676⟩,⟨(R u91 Z1428 91),(R (R Z7677 u46 46) u110 110),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2678,Z3789⟩,⟨⟨Z827,(R (R Z6758 u46 46) u110 110),Z827,Z827⟩,(R u91 Z1591 91),(R u57 Z2929 57),(R Z4879 u8 8)⟩⟩,⟨⟨⟨Z175,Z5431,Z175,Z175⟩,⟨Z1095,(R (R Z7122 u46 46) u110 110),Z1095,Z1095⟩,(R u98 Z2152 98),Z3259⟩,⟨⟨Z507,Z5966,Z507,Z507⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7455 u46 46) u110 110),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2471,Z3475⟩,⟨⟨Z726,Z6394,Z726,Z726⟩,⟨Z1501,(R Z7772 u104 104),Z1501,Z1501⟩,(R Z2776 u38 38),Z3859⟩,⟨⟨Z908,Z6851,Z908,Z908⟩,Z1634,(R u57 Z2948 57),Z4919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5086,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z973 91),(R Z6937 u70 70),(R u91 Z973 91),(R u91 Z973 91)⟩,Z1658,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z334,Z5636,Z334,Z334⟩,⟨Z1168,(R Z7207 u104 104),Z1168,Z1168⟩,(R u44 Z2233 44),Z3280⟩,⟨⟨Z592,(R Z6058 u70 70),Z592,Z592⟩,⟨Z1358,(R Z7531 u104 104),Z1358,Z1358⟩,(R u98 Z2583 98),Z3579⟩,⟨⟨Z770,Z6594,Z770,Z770⟩,⟨Z1524,(R Z7811 u104 104),Z1524,Z1524⟩,(R (R Z2858 u103 103) u117 117),(R Z4753 u8 8)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5145,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1019,(R (R (R Z7003 u46 46) u70 70) u110 110),Z1019,Z1019⟩,(R u44 (R u36 Z1827 36) 44),(R u121 Z3132 121)⟩,⟨⟨(R u1 Z411 1),Z5747,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1194,Z7298,Z1194,Z1194⟩,Z2388,Z3317⟩,⟨⟨Z642,Z6154,Z642,Z642⟩,⟨(R u27 Z1395 27),(R (R Z7654 u46 46) u110 110),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2642,Z3670⟩,⟨⟨Z808,(R (R Z6667 u46 46) u110 110),Z808,Z808⟩,(R u27 Z1558 27),Z2875,(R Z4802 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5365,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1038,(R Z7045 u104 104),Z1038,Z1038⟩,(R u37 Z1969 37),Z3234⟩,⟨⟨Z488,Z5849,Z488,Z488⟩,⟨Z1239,(R Z7375 u104 104),Z1239,Z1239⟩,(R (R Z2434 u103 103) u109 109),Z3384⟩,⟨⟨Z683,(R Z6318 u104 104),Z683,Z683⟩,⟨(R Z1469 u21 21),Z7700,(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2688,Z3811⟩,⟨⟨(R u65 Z859 65),(R (R Z6787 u46 46) u110 110),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u91 Z1598 91),(R u121 Z2933 121),(R Z4890 u8 8)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z5452,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1109,(R Z7142 u118 118),Z1109,Z1109⟩,(R u44 Z2175 44),Z3264⟩,⟨⟨(R u91 Z541 91),Z5986,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z7462 u46 46) u104 104) u110 110),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R (R Z2486 u104 104) u108 108),Z3508⟩,⟨⟨Z733,(R (R Z6472 u46 46) u110 110),Z733,Z733⟩,⟨Z1505,(R (R Z7782 u46 46) u110 110),Z1505,Z1505⟩,Z2806,Z3873⟩,⟨⟨Z920,(R (R (R Z6857 u46 46) u104 104) u110 110),Z920,Z920⟩,Z1641,(R u57 Z2955 57),Z4975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5091,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z985,(R (R Z6951 u70 70) u104 104),Z985,Z985⟩,(R (R u98 (R Z1762 u97 97) 98) u100 100),Z3074⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z5689,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨(R u85 Z1176 85),(R (R Z7242 u46 46) u110 110),(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u44 (R u36 Z2237 36) 44),Z3284⟩,⟨⟨Z603,(R (R (R Z6078 u46 46) u70 70) u110 110),Z603,Z603⟩,⟨(R u91 Z1380 91),(R (R (R Z7540 u46 46) u104 104) u110 110),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2616,Z3596⟩,⟨⟨Z777,(R (R (R Z6608 u46 46) u104 104) u110 110),Z777,Z777⟩,⟨Z1535,(R (R Z7816 u104 104) u118 118),Z1535,Z1535⟩,Z2862,(R Z4764 u8 8)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5174,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1026,(R Z7008 u70 70),Z1026,Z1026⟩,(R u36 Z1837 36),Z3158⟩,⟨⟨(R u65 Z437 65),Z5751,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1206,(R Z7335 u104 104),Z1206,Z1206⟩,Z2401,Z3333⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z6210 u46 46) u110 110),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u27 Z1400 27),(R Z7662 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2651,Z3694⟩,⟨⟨Z814,(R Z6702 u118 118),Z814,Z814⟩,(R u27 Z1565 27),Z2890,(R Z4808 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5390,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1070 85),(R (R Z7076 u46 46) u110 110),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u37 Z1973 37),Z3241⟩,⟨⟨Z495,Z5869,Z495,Z495⟩,⟨Z1244,(R (R Z7386 u46 46) u110 110),Z1244,Z1244⟩,(R u44 Z2442 44),Z3415⟩,⟨⟨Z700,Z6358,Z700,Z700⟩,⟨(R u85 Z1481 85),(R Z7707 u104 104),(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R Z2697 u100 100),Z3818⟩,⟨⟨(R u65 Z872 65),Z6804,(R u65 Z872 65),(R u65 Z872 65)⟩,Z1620,(R u121 Z2938 121),(R Z4900 u8 8)⟩⟩,⟨⟨⟨(R Z193 u100 100),Z5490,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1113,(R (R Z7159 u46 46) u110 110),Z1113,Z1113⟩,(R Z2219 u108 108),Z3268⟩,⟨⟨(R u91 Z550 91),(R (R Z6008 u46 46) u110 110),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1324,(R (R (R Z7476 u46 46) u110 110) u118 118),Z1324,Z1324⟩,(R u121 Z2516 121),Z3540⟩,⟨⟨Z753,Z6518,Z753,Z753⟩,⟨Z1509,(R (R Z7786 u46 46) u110 110),Z1509,Z1509⟩,Z2829,Z3880⟩,⟨⟨Z931,(R (R Z6869 u46 46) u110 110),Z931,Z931⟩,Z1645,(R u121 Z2976 121),Z5021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5115,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1002,(R Z6973 u70 70),Z1002,Z1002⟩,(R (R (R Z1812 u97 97) u100 100) u103 103),Z3100⟩,⟨⟨Z387,Z5729,Z387,Z387⟩,⟨Z1183,(R Z7268 u104 104),Z1183,Z1183⟩,(R u44 Z2242 44),Z3304⟩,⟨⟨(R Z613 u108 108),(R Z6094 u70 70),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1384 91),(R (R Z7552 u46 46) u110 110),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2626,Z3614⟩,⟨⟨Z793,(R (R Z6620 u104 104) u118 118),Z793,Z793⟩,⟨Z1546,(R (R Z7836 u46 46) u110 110),Z1546,Z1546⟩,Z2867,(R Z4768 u8 8)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5187,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1030,(R (R (R Z7013 u70 70) u104 104) u118 118),Z1030,Z1030⟩,(R u37 Z1880 37),Z3197⟩,⟨⟨Z459,Z5798,Z459,Z459⟩,⟨(R Z1222 u8 8),(R Z7362 u104 104),(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2407,Z3353⟩,⟨⟨Z671,Z6250,Z671,Z671⟩,⟨(R u91 Z1424 91),(R (R Z7673 u46 46) u110 110),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2669,Z3756⟩,⟨⟨Z820,(R Z6740 u104 104),Z820,Z820⟩,(R u91 Z1580 91),(R (R Z2906 u104 104) u118 118),(R Z4834 u8 8)⟩⟩,⟨⟨⟨Z149,Z5400,Z149,Z149⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z7109,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,(R u121 Z2100 121),Z3251⟩,⟨⟨Z500,(R Z5922 u104 104),Z500,Z500⟩,⟨Z1250,(R (R Z7428 u46 46) u110 110),Z1250,Z1250⟩,(R u44 Z2452 44),Z3446⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z6370 u104 104),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u85 Z1488 85),(R (R Z7721 u46 46) u110 110),(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R u37 Z2708 37),Z3825⟩,⟨⟨Z898,(R (R Z6833 u46 46) u110 110),Z898,Z898⟩,Z1626,(R u121 Z2942 121),Z4907⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z5504,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1123 85),Z7165,(R u85 Z1123 85),(R u85 Z1123 85)⟩,(R u44 (R u36 Z2225 36) 44),Z3272⟩,⟨⟨(R u91 Z558 91),Z6022,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1344,Z7501,Z1344,Z1344⟩,Z2548,Z3564⟩,⟨⟨Z758,(R Z6572 u104 104),Z758,Z758⟩,⟨Z1513,(R Z7795 u118 118),Z1513,Z1513⟩,Z2837,Z3886⟩,⟨⟨Z935,(R (R Z6873 u46 46) u110 110),Z935,Z935⟩,Z1650,(R u121 Z2980 121),Z5029⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21324 ok21324)
