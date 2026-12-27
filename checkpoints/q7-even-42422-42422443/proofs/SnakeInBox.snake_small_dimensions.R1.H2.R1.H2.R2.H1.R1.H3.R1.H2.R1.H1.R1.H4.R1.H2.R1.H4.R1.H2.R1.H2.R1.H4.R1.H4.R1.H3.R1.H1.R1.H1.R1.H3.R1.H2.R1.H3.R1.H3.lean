import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s33169 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 57349) (lf 57349)) (node (lf 35736342732825) (lf 7084306414808068325404) (lf 35736342732825) (lf 35736342732825)) (node (lf 9298023808194401697948) (lf 720660606197432346) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7315742819) (lf 103363622961166) (lf 7315742819) (lf 7315742819))) (node (node (lf 221195) (lf 3408231) (lf 221195) (lf 221195)) (node (lf 12416589993) (lf 8265006128515753967656) (lf 12416589993) (lf 12416589993)) (node (lf 1630279) (lf 1044943972181000243) (lf 1630279) (lf 1630279)) (node (lf 2056371) (lf 1071938082557493268) (lf 2056371) (lf 2056371))) (node (node (lf 7822122132367603810436) (lf 783712106733486108) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11216124835161333678120) (lf 900822187572265018) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16376307860) (lf 9445426594857286320136) (lf 16376307860) (lf 16376307860)) (node (lf 68727329366109) (lf 87968178733088) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129505521691) (lf 1144030863249358932) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639529) (lf 9372081032898448162936) (lf 8120639529) (lf 8120639529)) (node (lf 7181475939) (lf 1153009474127265804) (lf 7181475939) (lf 7181475939)) (node (lf 3318163) (lf 13288308806) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 3260741) (lf 4630618117) (lf 4630618117)) (node (lf 106113677893785) (lf 8265006121918684200988) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575583) (lf 10737836064) (lf 12953575583) (lf 12953575583)) (node (lf 13429788191944845590572) (lf 1044913185855602702) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 95667176464518) (lf 3342703) (lf 95667176464518) (lf 95667176464518)) (node (lf 1523886) (lf 7084333445201925619756) (lf 1523886) (lf 1523886)) (node (lf 57729259970569) (lf 15972810803) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712114405) (lf 999883785980379162) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671546515) (lf 1008893187614048286) (lf 10671546515) (lf 10671546515)) (node (lf 483379) (lf 9150593972437638709312) (lf 483379) (lf 483379)) (node (lf 6376087635) (lf 74772965261320) (lf 6376087635) (lf 6376087635)) (node (lf 141304358985951) (lf 122057602613296) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 51131384569869) (lf 7084252369413516525592) (lf 51131384569869) (lf 51131384569869)) (node (lf 11584834534455804051482) (lf 9127780360) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 61029942616135) (lf 108857825738764) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162383) (lf 127558247841886) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208302727) (lf 3342667) (lf 11208302727) (lf 11208302727)) (node (lf 15369347241) (lf 9298167905236374257692) (lf 15369347241) (lf 15369347241)) (node (lf 96718788228421268288241712) (lf 12013928496) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 110621361578709332567638062) (lf 87970862596116) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5570207763) (lf 3473785) (lf 5570207763) (lf 5570207763)) (node (lf 61026049777679) (lf 1116987273641852972) (lf 61026049777679) (lf 61026049777679)) (node (lf 6375989319) (lf 1153049059969204328) (lf 6375989319) (lf 6375989319)) (node (lf 2023655) (lf 1071941381092376602) (lf 2023655) (lf 2023655))) (node (node (lf 88520954929301) (lf 954857688666898476) (lf 88520954929301) (lf 88520954929301)) (node (lf 16443220149) (lf 9371954905720602493000) (lf 16443220149) (lf 16443220149)) (node (lf 1826911) (lf 999873891315466248) (lf 1826911) (lf 1826911)) (node (lf 70927023808625) (lf 1153024867290349628) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 52229017165839) (lf 7822194189957278826520) (lf 52229017165839) (lf 52229017165839)) (node (lf 33539064438813) (lf 1466380) (lf 33539064438813) (lf 33539064438813)) (node (lf 62129454243941) (lf 1153052355081388044) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277083) (lf 140746079174748) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9740205152083657170948) (lf 3277149) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15503532199) (lf 7084360459103108497438) (lf 15503532199) (lf 15503532199)) (node (lf 141300197695649) (lf 557107) (lf 141300197695649) (lf 141300197695649)) (node (lf 70926084153393) (lf 9932668948) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 46732801155093) (lf 83570400452632) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715618958) (lf 900815590502498350) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150867) (lf 8190993954647226564616) (lf 14430150867) (lf 14430150867)) (node (lf 8523849851) (lf 1153009474127560736) (lf 8523849851) (lf 8523849851))) (node (node (lf 85231410240267290920763402) (lf 864793392700719162) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1466519) (lf 1144030862041284692) (lf 1466519) (lf 1466519)) (node (lf 1144037465621446814) (lf 720660604922314764) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 116061638501487749844697152) (lf 753732) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 87421577519247) (lf 9371846792941266337816) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021045) (lf 1112516660839645198) (lf 139100906021045) (lf 139100906021045)) (node (lf 108807751488355205353373736) (lf 693632414114856974) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3178801)))) (node (node (node (node (lf 548871) (lf 3178813) (lf 548871) (lf 548871)) (node (lf 10625612834976808796184) (lf 7084324429206577840156) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1564735) (lf 10335182874) (lf 1564735) (lf 1564735)) (node (lf 68727060930667) (lf 9530015758) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9887652997285959254020) (lf 3309929) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15637881001) (lf 9150485872852442087464) (lf 15637881001) (lf 15637881001)) (node (lf 98531217821732469624815622) (lf 974940) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224480056518695862450) (lf 87971265249306) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7822230220957885309060) (lf 900805697045331996) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 97318524493969) (lf 8265042170506912530496) (lf 97318524493969) (lf 97318524493969)) (node (lf 12618104422856248672278) (lf 8560009900915381501960) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304224768189) (lf 9445777888822361391136) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 33537051025421) (lf 1117015862554853472) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416622745) (lf 1466487) (lf 12416622745) (lf 12416622745)) (node (lf 1876069) (lf 1044931877552914444) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 130855172161606) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1220741) (lf 3211591) (lf 1220741) (lf 1220741)) (node (lf 123708011454621) (lf 9298023790048298139676) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325179) (lf 87967104655392) (lf 17114325179) (lf 17114325179)) (node (lf 69826572574827) (lf 8560289127390813863950) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 97316511015049) (lf 3539313) (lf 97316511015049) (lf 97316511015049)) (node (lf 59926672416781) (lf 7822284272944942678060) (lf 59926672416781) (lf 59926672416781)) (node (lf 15638012103) (lf 17181335680) (lf 15638012103) (lf 15638012103)) (node (lf 16980549845) (lf 108861986488346) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429642887) (lf 783718703803252776) (lf 14429642887) (lf 14429642887)) (node (lf 1532083) (lf 1035933474928508992) (lf 1532083) (lf 1532083)) (node (lf 68725987057755) (lf 891787500258377736) (lf 68725987057755) (lf 68725987057755)) (node (lf 140204578824415) (lf 140749300564016) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 103914654638229) (lf 9297861658262689251352) (lf 103914654638229) (lf 103914654638229)) (node (lf 11585104751532957909018) (lf 74774777397256) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 108203214782563297027211302) (lf 753676) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293455) (lf 15570141288) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13355835527) (lf 3391829) (lf 13355835527) (lf 13355835527)) (node (lf 15369412781) (lf 1144000075715706908) (lf 15369412781) (lf 15369412781)) (node (lf 141300197744829) (lf 891816085010481203) (lf 141300197744829) (lf 141300197744829)) (node (lf 16040902830) (lf 7305703368091958116372) (lf 16040902830) (lf 16040902830))) (node (node (lf 82814444134824463330082835) (lf 3219847) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819243183) (lf 7379508373079091216430) (lf 12819243183) (lf 12819243183)) (node (lf 6375989263) (lf 140754065293420) (lf 6375989263) (lf 6375989263)) (node (lf 113643749955258445950943288) (lf 846764695439769632) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 101715631349909) (lf 94567664582700) (lf 101715631349909) (lf 101715631349909)) (node (lf 466967) (lf 1035937872975020104) (lf 466967) (lf 466967)) (node (lf 69825364451359) (lf 9445777875628221857800) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023743041) (lf 122058407919676) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 86441664369572614550798358) (lf 8264952076524132401176) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723839311917) (lf 693632411363393550) (lf 68723839311917) (lf 68723839311917)) (node (lf 66528037642343) (lf 6936642382528994508814) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522847) (lf 9445804950002544263272) (lf 3522847) (lf 3522847)))) (node (node (node (lf 92919001325701) (lf 3277151) (lf 92919001325701) (lf 92919001325701)) (node (lf 1384489) (lf 8265006123018195828766) (lf 1384489) (lf 1384489)) (node (lf 9445602264933595545760) (lf 6174572595) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 811059) (lf 891794097328144404) (lf 811059) (lf 811059))) (node (node (lf 83418980840616371454885892) (lf 702645114417414168) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 62125695688749) (lf 1008901981559586862) (lf 62125695688749) (lf 62125695688749)) (node (lf 1744981) (lf 6936642379230459625480) (lf 1744981) (lf 1744981)) (node (lf 8523833435) (lf 8560181050895361425440) (lf 8523833435) (lf 8523833435))) (node (node (lf 87421711769747) (lf 1008911879311720512) (lf 87421711769747) (lf 87421711769747)) (node (lf 1368215) (lf 1135030259722092640) (lf 1368215) (lf 1368215)) (node (lf 53332690051105) (lf 10334978060) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224751841) (lf 15972810820) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 122606218043535) (lf 1008889886931681304) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557138605) (lf 1112477078823108628) (lf 106115557138605) (lf 106115557138605)) (node (lf 136904835915977) (lf 9445426598155821203470) (lf 136904835915977) (lf 136904835915977)) (lf 3326257)))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 1106053) (lf 1106053)) (node (lf 10625756967207516209176) (lf 783712104586002460) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523358271) (lf 1044919782925033498) (lf 8523358271) (lf 8523358271)) (node (lf 68726792478765) (lf 891790797719519246) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9961593105863866925062) (lf 3244397) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 128104984289417) (lf 9298167911833444024360) (lf 128104984289417) (lf 128104984289417)) (node (lf 126458200129735) (lf 15570108467) (lf 126458200129735) (lf 126458200129735)) (node (lf 8121131061) (lf 96767358402586) (lf 8121131061) (lf 8121131061))) (node (node (lf 5838675991) (lf 1035913685866692636) (lf 5838675991) (lf 5838675991)) (node (lf 7084346957107568115856) (lf 9150485886046581620800) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 122609976533143) (lf 7305757404690416893960) (lf 122609976533143) (lf 122609976533143)) (node (lf 139105000128700) (lf 846773491532791856) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 33537319477269) (lf 136349106503792) (lf 33537319477269) (lf 33537319477269)) (node (lf 16711688377) (lf 666607515064238088) (lf 16711688377) (lf 16711688377)) (node (lf 59930430971973) (lf 12616957964) (lf 59930430971973) (lf 59930430971973)) (node (lf 3227913) (lf 1153030364848685126) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617319431) (lf 3375433) (lf 2617319431) (lf 2617319431)) (node (lf 8264866511433774596240) (lf 900805694897848348) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1581121) (lf 1044923082466983968) (lf 1581121) (lf 1581121)) (node (lf 62129856700463) (lf 9445804900524521013262) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 97317584773257) (lf 3473779) (lf 97317584773257) (lf 97317584773257)) (node (lf 1548461) (lf 9371810775139363586092) (lf 1548461) (lf 1548461)) (node (lf 127556839325832) (lf 135805256138844) (lf 127556839325832) (lf 127556839325832)) (node (lf 16443416757) (lf 127553684439066) (lf 16443416757) (lf 16443416757))) (node (node (lf 13745439023113) (lf 1008898685172187176) (lf 13745439023113) (lf 13745439023113)) (node (lf 11363716799950966136882) (lf 9298276011418640646208) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 53332555767837) (lf 9127690248) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445881521099733975230) (lf 1071953475720151088) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 103364831715476) (lf 8264852997332330070040) (lf 103364831715476) (lf 103364831715476)) (node (lf 16845873339) (lf 1071955126732570632) (lf 16845873339) (lf 16845873339)) (node (lf 131407277777063) (lf 15972810764) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277077) (lf 17180917868) (lf 3277077) (lf 3277077)))) (node (node (node (lf 22541666164743) (lf 3408215) (lf 22541666164743) (lf 22541666164743)) (node (lf 125356406538372) (lf 7379454321087469649950) (lf 125356406538372) (lf 125356406538372)) (node (lf 106115557171377) (lf 16577429564) (lf 106115557171377) (lf 106115557171377)) (node (lf 62129856946281) (lf 8560081965106489327636) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10403111059) (lf 3359103) (lf 10403111059) (lf 10403111059)) (node (lf 131404458762415) (lf 7822284274044454305838) (lf 131404458762415) (lf 131404458762415)) (node (lf 1646737) (lf 846751500762972168) (lf 1646737) (lf 1646737)) (node (lf 141303956283625) (lf 8781496943784004911136) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 720660063086346376) (lf 864786795630952494) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 974871) (lf 1144024264971518024) (lf 974871) (lf 974871)) (node (lf 105785658228184424664121374) (lf 693635708220506124) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889590849) (lf 140750105870396) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 88521357615247) (lf 7379562404179991855128) (lf 88521357615247) (lf 88521357615247)) (node (lf 95507501207548606221221916) (lf 846754803257671694) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 62129454227529) (lf 8191020979543525720078) (lf 62129454227529) (lf 62129454227529)) (lf 3457315))) (node (node (node (lf 6198790635083801870468) (lf 3490145) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128457) (lf 8265042151815214858270) (lf 57727649128457) (lf 57727649128457)) (node (lf 565315) (lf 122057803939908) (lf 565315) (lf 565315)) (node (lf 2007267) (lf 127553281785876) (lf 2007267) (lf 2007267))) (node (node (lf 99516339626131) (lf 837753103238774808) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737416605737) (lf 7379562419573154644020) (lf 35737416605737) (lf 35737416605737)) (node (lf 51132995510293) (lf 8559955857719852957704) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980598971) (lf 10738171936) (lf 16980598971) (lf 16980598971))) (node (node (lf 86871888846994) (lf 1144019868133081152) (lf 86871888846994) (lf 86871888846994)) (node (lf 4362543157) (lf 9372081019704308629600) (lf 4362543157) (lf 4362543157)) (node (lf 1585337444088922144) (lf 87965493886988) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 9482770506747171569856) (lf 130849266434116) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 8191210140077751713934) (lf 1134990677303492632) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139101174472877) (lf 9932529684) (lf 139101174472877) (lf 139101174472877)) (node (lf 128108474212521) (lf 720654011879129102) (lf 128108474212521) (lf 128108474212521)) (lf 3473717)))) (node (node (node (node (lf 872488965) (lf 3547567) (lf 872488965) (lf 872488965)) (node (lf 106113677910169) (lf 7084387479601361141788) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523341871) (lf 1112492472791433248) (lf 8523341871) (lf 8523341871)) (node (lf 68726792429613) (lf 9530343438) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 96216999387271) (lf 3162479) (lf 96216999387271) (lf 96216999387271)) (node (lf 12483674284) (lf 1144006672785473576) (lf 12483674284) (lf 12483674284)) (node (lf 1646665) (lf 884787) (lf 1646665) (lf 1646665)) (node (lf 7852564565) (lf 846761398515499034) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268893331) (lf 1144000076923781148) (lf 10268893331) (lf 10268893331)) (node (lf 864788446912512144) (lf 9298113881832055013440) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 6376104027) (lf 8560136001704948105224) (lf 6376104027) (lf 6376104027)) (node (lf 69826438225983) (lf 96764271558704) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 51131384602653) (lf 1144050654458658936) (lf 51131384602653) (lf 51131384602653)) (node (lf 9150449853405299277976) (lf 891787497708085256) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15638241507) (lf 127550328700940) (lf 15638241507) (lf 15638241507)) (node (lf 3244301) (lf 15570108508) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764852231) (lf 3195211) (lf 4764852231) (lf 4764852231)) (node (lf 8265006124671490523280) (lf 954848890426392604) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 70922862567473) (lf 135800424333344) (lf 70922862567473) (lf 70922862567473)) (node (lf 61029808201775) (lf 84672327663636) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 792721505079378056) (lf 3375481) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 61026184060967) (lf 8265105209906579554348) (lf 61026184060967) (lf 61026184060967)) (node (lf 647179) (lf 140746079264860) (lf 647179) (lf 647179)) (node (lf 974951) (lf 1044919782925369370) (lf 974951) (lf 974951))) (node (node (lf 31337759285257) (lf 1144006673993547816) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916265447573) (lf 9298113886230101524552) (lf 103916265447573) (lf 103916265447573)) (node (lf 12839366271999406669852) (lf 1044909887320719368) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70927023841401) (lf 8781695110963702595632) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 52229017165851) (lf 9150341748868272947224) (lf 52229017165851) (lf 52229017165851)) (node (lf 1548349) (lf 135800423710732) (lf 1548349) (lf 1548349)) (node (lf 9076870068535266394278) (lf 1044957166320730124) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490073) (lf 127550597431388) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9740061028098481635332) (lf 3539287) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 6912548903) (lf 7895981169550786134046) (lf 6912548903) (lf 6912548903)) (node (lf 141300197728433) (lf 1044938475629772860) (lf 141300197728433) (lf 141300197728433)) (node (lf 70926084202545) (lf 846758099980615700) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1220629) (lf 3309953) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 9371810776238875213870) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 5460875831733246869512) (lf 5839167571) (lf 5839167571)) (node (lf 9445854497302812360888) (lf 999887084515262496) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 828750302635262088) (lf 900818891184865332) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1515687) (lf 8412724220483030745172) (lf 1515687) (lf 1515687)) (node (lf 140202699579551) (lf 81368424022028) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926621089889) (lf 1071960072789917756) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 122606352326807) (lf 9298023787849274884120) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557187765) (lf 135799216242702) (lf 106115557187765) (lf 106115557187765)) (node (lf 66528037642313) (lf 6493947546356924235790) (lf 66528037642313) (lf 66528037642313)) (lf 3457321))) (node (node (node (lf 7379454317793767399558) (lf 3391845) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15637749927) (lf 7379481348182792060968) (lf 15637749927) (lf 15637749927)) (node (lf 11953940565910847266882) (lf 13289021510) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 2023651) (lf 1044916484390486036) (lf 2023651) (lf 2023651))) (node (node (lf 99516071190661) (lf 83572548304920) (lf 99516071190661) (lf 99516071190661)) (node (lf 11215908654132681343016) (lf 7896071256936496496698) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16376307922) (lf 84671522357256) (lf 16376307922) (lf 16376307922)) (node (lf 68727732019293) (lf 130852622024736) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1286173) (lf 1135017066924834888) (lf 1286173) (lf 1286173)) (node (lf 4362543145) (lf 1117019159479058534) (lf 4362543145) (lf 4362543145)) (node (lf 141302345490593) (lf 999887084514967564) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162371) (lf 1153049056546455620) (lf 3162371) (lf 3162371))) (node (node (lf 53328528793629) (lf 9372080980121890029592) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100905971869) (lf 1044916484390150164) (lf 139100905971869) (lf 139100905971869)) (node (lf 1049465172316979368) (lf 792711604306575374) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3424567))))) (node (node (node (node (node (lf 90117) (lf 3391803) (lf 90117) (lf 90117)) (node (lf 53328528777241) (lf 7379454319987958022172) (lf 53328528777241) (lf 53328528777241)) (node (lf 9298023808194401632412) (lf 98416626008090) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8255283307) (lf 846754801445732366) (lf 8255283307) (lf 8255283307))) (node (node (lf 1206980094170578948) (lf 3424615) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11879653513) (lf 864783494948585512) (lf 11879653513) (lf 11879653513)) (node (lf 98531217821735768226848834) (lf 135802974470214) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1859795) (lf 1153002877058121748) (lf 1859795) (lf 1859795))) (node (node (lf 7822230220957885309074) (lf 810733704497758236) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11216124835161333661736) (lf 954865383100809274) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1761367) (lf 6936696422425988169736) (lf 1761367) (lf 1761367)) (node (lf 68726792364093) (lf 1071944679627128864) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15944730714125) (lf 1008923973939626070) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120639513) (lf 135798813253640) (lf 8120639513) (lf 8120639513)) (node (lf 6778806307) (lf 11811553292) (lf 6778806307) (lf 6778806307)) (node (lf 3326211) (lf 122059079008326) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 4630683653) (lf 4630683653)) (node (lf 123705863938201) (lf 8412580074508629049372) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114341567) (lf 12013797408) (lf 17114341567) (lf 17114341567)) (node (lf 13429788193594314358828) (lf 78072574083086) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 95668115996815) (lf 3375473) (lf 95668115996815) (lf 95668115996815)) (node (lf 1417261) (lf 7379481350381815316524) (lf 1417261) (lf 1417261)) (node (lf 1477237857281687620) (lf 15973376110) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16712114389) (lf 84669643653146) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429642899) (lf 86871083188254) (lf 14429642899) (lf 14429642899)) (node (lf 417827) (lf 9298167925027583557696) (lf 417827) (lf 417827)) (node (lf 8255168603) (lf 108860778528776) (lf 8255168603) (lf 8255168603)) (node (lf 141304358887647) (lf 127555160834096) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88521223397525) (lf 7822122132363240767512) (lf 88521223397525) (lf 88521223397525)) (node (lf 11585104751533025091634) (lf 16577003528) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 108203214782563847118798918) (lf 999907975236206604) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211535) (lf 14899052638) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 13355786375) (lf 13355786375)) (node (lf 15369412777) (lf 9371954881531346681884) (lf 15369412777) (lf 15369412777)) (node (lf 96718788228421268288241696) (lf 11812134960) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 110621361578709332299202606) (lf 720657310414012436) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1812127763) (lf 3506553) (lf 1812127763) (lf 1812127763)) (node (lf 91277957943850287122137102) (lf 1144008871808729132) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449731143) (lf 1153049056546578536) (lf 7449731143) (lf 7449731143)) (node (lf 2023639) (lf 792721499911225376) (lf 2023639) (lf 2023639))) (node (node (lf 84122774184073) (lf 1008900884195442732) (lf 84122774184073) (lf 84122774184073)) (node (lf 16443154581) (lf 8486529204579442917448) (lf 16443154581) (lf 16443154581)) (node (lf 69825498701911) (lf 8781650052977196253192) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023808609) (lf 108864268189756) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 17044242358287) (lf 774702706307989528) (lf 17044242358287) (lf 17044242358287)) (node (lf 35738221977629) (lf 974860) (lf 35738221977629) (lf 35738221977629)) (node (lf 66527500755045) (lf 5682263785514463297550) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326235) (lf 1153052355081388124) (lf 3326235) (lf 3326235)))) (node (node (node (lf 84122371432583) (lf 3293533) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745419399) (lf 7084387480700872769566) (lf 11745419399) (lf 11745419399)) (node (lf 141300197630113) (lf 1466436) (lf 141300197630113) (lf 141300197630113)) (node (lf 13577380161132323209264) (lf 81370035027988) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 46732801187861) (lf 1135012667535679552) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 9150485876150976970798) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 8559928836122088685576) (lf 14295916691) (lf 14295916691)) (node (lf 8389615723) (lf 108862389141536) (lf 8389615723) (lf 8389615723))) (node (node (lf 85232590831888008332066826) (lf 1135009370343440442) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564839) (lf 9298276022413756923988) (lf 1564839) (lf 1564839)) (node (lf 139652943757470) (lf 792718200033984524) (lf 139652943757470) (lf 139652943757470)) (node (lf 141304359002361) (lf 14898937924) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 105014032031887) (lf 8265096191712208519192) (lf 105014032031887) (lf 105014032031887)) (node (lf 103916399599773) (lf 1071955127135223822) (lf 103916399599773) (lf 103916399599773)) (node (lf 136904835916005) (lf 8191048001141289992206) (lf 136904835916005) (lf 136904835916005)) (lf 3211569)))) (node (node (node (node (lf 155659) (lf 3277117) (lf 155659) (lf 155659)) (node (lf 10625756950164884652056) (lf 7822194192156302082076) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362592315) (lf 12013748250) (lf 4362592315) (lf 4362592315)) (node (lf 62129722712109) (lf 78071500144654) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1171471) (lf 3391851) (lf 1171471) (lf 1171471)) (node (lf 15637749897) (lf 9298059825442386935848) (lf 15637749897) (lf 15637749897)) (node (lf 98531217821735768159698950) (lf 2023516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8389599349) (lf 720660608948895770) (lf 8389599349) (lf 8389599349))) (node (node (lf 1237015) (lf 954848892573876252) (lf 1237015) (lf 1237015)) (node (lf 106114751783057) (lf 8412616123096857378880) (lf 106114751783057) (lf 106114751783057)) (node (lf 12618104422856248573974) (lf 720650714417987592) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141304224719037) (lf 1071944679627259936) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51129237069837) (lf 1135030261064368224) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711622837) (lf 135805256138803) (lf 16711622837) (lf 16711622837)) (node (lf 59930430972003) (lf 1071953475719790604) (lf 59930430972003) (lf 59930430972003)) (node (lf 3383707) (lf 140750776959046) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 3227975) (lf 1105927) (lf 1105927)) (node (lf 106113677861009) (lf 9371810766343270563868) (lf 106113677861009) (lf 106113677861009)) (node (lf 12819226783) (lf 87968916930592) (lf 12819226783) (lf 12819226783)) (node (lf 62129856929839) (lf 1044913186124136462) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9731956873) (lf 3359091) (lf 9731956873) (lf 9731956873)) (node (lf 59927477723149) (lf 7896071249239915102252) (lf 59927477723149) (lf 59927477723149)) (node (lf 13490512009) (lf 17180917879) (lf 13490512009) (lf 13490512009)) (node (lf 16980549813) (lf 891797395863027738) (lf 16980549813) (lf 16980549813))) (node (node (lf 7895918115861830975622) (lf 810740301567524904) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466515) (lf 1116998268758130752) (lf 1466515) (lf 1466515)) (node (lf 68725718605909) (lf 9127559176) (lf 68725718605909) (lf 68725718605909)) (node (lf 140203773386943) (lf 999895880608481328) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 87971467575444) (lf 7084261376612771282968) (lf 87971467575444) (lf 87971467575444)) (node (lf 12819341499) (lf 135798813589512) (lf 12819341499) (lf 12819341499)) (node (lf 131407277777123) (lf 14898937868) (lf 131407277777123) (lf 131407277777123)) (node (lf 3326223) (lf 130857453863016) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13355901063) (lf 3424597) (lf 13355901063) (lf 13355901063)) (node (lf 98967590600836) (lf 9298275991627431346204) (lf 98967590600836) (lf 98967590600836)) (node (lf 106115691323553) (lf 12616958003) (lf 106115691323553) (lf 106115691323553)) (node (lf 17047609518) (lf 96766955749396) (lf 17047609518) (lf 17047609518))) (node (node (lf 10134659219) (lf 3375485) (lf 10134659219) (lf 10134659219)) (node (lf 11879702671) (lf 7084387489496965791790) (lf 11879702671) (lf 11879702671)) (node (lf 7449731087) (lf 1153052355081461870) (lf 7449731087) (lf 7449731087)) (node (lf 13872528070710259515448) (lf 103364830920736) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 101715094446217) (lf 1116987275252531244) (lf 101715094446217) (lf 101715094446217)) (node (lf 417831) (lf 9150620998433449492552) (lf 417831) (lf 417831)) (node (lf 69825364418591) (lf 9445804897225986129928) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023611969) (lf 127555966140476) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 86441664369572614550765582) (lf 7084387477402337886232) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 68723839311901) (lf 720654013691068430) (lf 68723839311901) (lf 68723839311901)) (node (lf 62129454243913) (lf 666610814739972110) (lf 62129454243913) (lf 62129454243913)) (lf 3211553))) (node (node (node (lf 110512261111941) (lf 3318163) (lf 110512261111941) (lf 110512261111941)) (node (lf 26940786663433) (lf 864777997390446622) (lf 26940786663433) (lf 26940786663433)) (node (lf 9445602264933595480224) (lf 12013240388) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 111830139851395718072385586) (lf 9445624759837960749076) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83418980840616371656237060) (lf 756688309945958424) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35737416622121) (lf 9150593962542034059310) (lf 35737416622121) (lf 35737416622121)) (node (lf 51132995625029) (lf 7305577260705321746440) (lf 51132995625029) (lf 51132995625029)) (node (lf 8523833403) (lf 891800694397911072) (lf 8523833403) (lf 8523833403))) (node (node (lf 102815008792731) (lf 105562780860480) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023575) (lf 1144037459111051360) (lf 2023575) (lf 2023575)) (node (lf 70925010329633) (lf 84668569567244) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224751809) (lf 17180917828) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 122608365592719) (lf 9150593950447406153752) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557138589) (lf 81368424275988) (lf 106115557138589) (lf 106115557138589)) (node (lf 136904835915945) (lf 6493974567954688507918) (lf 136904835915945) (lf 136904835915945)) (lf 3375413)))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1204357) (lf 1204357)) (node (lf 88521357631641) (lf 6862999529118679597084) (lf 88521357631641) (lf 88521357631641)) (node (lf 4228341791) (lf 1153019921233346586) (lf 4228341791) (lf 4228341791)) (node (lf 68727060930661) (lf 9530212366) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9961593105864873598986) (lf 3260781) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 128105521160329) (lf 9371954888128416448552) (lf 128105521160329) (lf 128105521160329)) (node (lf 117661167575174) (lf 15570722920) (lf 117661167575174) (lf 117661167575174)) (node (lf 8389566565) (lf 792718202986954778) (lf 8389566565) (lf 8389566565))) (node (node (lf 2080563219) (lf 85771571560476) (lf 2080563219) (lf 2080563219)) (node (lf 864788446912544936) (lf 9298059838636526469184) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1108007568553951382) (lf 103363220307976) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140754468896956) (lf 103365904662576) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 51129505521685) (lf 138548129792112) (lf 51129505521685) (lf 51129505521685)) (node (lf 12416524441) (lf 693629112828510216) (lf 12416524441) (lf 12416524441)) (node (lf 64328745918533) (lf 103360267517964) (lf 64328745918533) (lf 64328745918533)) (node (lf 3326217) (lf 8781695123058330501190) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764803079) (lf 3408201) (lf 4764803079) (lf 4764803079)) (node (lf 8265006124671624773784) (lf 9150485866255372320796) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 35738356162593) (lf 1112516662047604768) (lf 35738356162593) (lf 35738356162593)) (node (lf 61030076833839) (lf 6493947549655459119124) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10805715081) (lf 3506547) (lf 10805715081) (lf 10805715081)) (node (lf 12685025453) (lf 900814490990870572) (lf 12685025453) (lf 12685025453)) (node (lf 647235) (lf 12013371484) (lf 647235) (lf 647235)) (node (lf 2023543) (lf 10335649818) (lf 2023543) (lf 2023543))) (node (node (lf 18143619768329) (lf 92368641327144) (lf 18143619768329) (lf 18143619768329)) (node (lf 93091568025198314593337364) (lf 9372062987713613070400) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725987057693) (lf 130851011411976) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445881518900173848766) (lf 8560289146082511536176) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1302559) (lf 9297870665461944008728) (lf 1302559) (lf 1302559)) (node (lf 12819325083) (lf 1112519958971924488) (lf 12819325083) (lf 12819325083)) (node (lf 128108608413863) (lf 17180917772) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227927) (lf 140753461313646) (lf 3227927) (lf 3227927)))) (node (node (node (lf 40133852209159) (lf 3424599) (lf 40133852209159) (lf 40133852209159)) (node (lf 125356406571140) (lf 8264898036627138740254) (lf 125356406571140) (lf 125356406571140)) (node (lf 106115557171361) (lf 103366106251324) (lf 106115557171361) (lf 106115557171361)) (node (lf 70926084202605) (lf 8781442893991406600212) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14161207443) (lf 3383707) (lf 14161207443) (lf 14161207443)) (node (lf 11745419407) (lf 7896071250339426730030) (lf 11745419407) (lf 11745419407)) (node (lf 1843345) (lf 9126903816) (lf 1843345) (lf 1843345)) (node (lf 136905641238713) (lf 891800691847757856) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 828750302635278484) (lf 95667176210478) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 93696104730989123072213014) (lf 9298276015816687157320) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862871) (lf 720657306387382284) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889525345) (lf 999902477678247996) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 105014166282395) (lf 7822284261949826400280) (lf 105014166282395) (lf 105014166282395)) (node (lf 95509714830349899919622172) (lf 9529876494) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 62129454227497) (lf 8559955861018387841038) (lf 62129454227497) (lf 62129454227497)) (lf 3522851))) (node (node (node (lf 7379382255801213173892) (lf 3514795) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920940896786848227366) (lf 900806794409476126) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 581699) (lf 135804584968260) (lf 581699) (lf 581699)) (node (lf 2007251) (lf 9932996628) (lf 2007251) (lf 2007251))) (node (node (lf 86321931657349) (lf 864774701003046936) (lf 86321931657349) (lf 86321931657349)) (node (lf 62125695672361) (lf 900818889037381684) (lf 62125695672361) (lf 62125695672361)) (node (lf 64327672045589) (lf 8781316786604770230280) (lf 64327672045589) (lf 64327672045589)) (node (lf 17114816699) (lf 122056528871456) (lf 17114816699) (lf 17114816699))) (node (node (lf 102265185861787) (lf 1008916277358231624) (lf 102265185861787) (lf 102265185861787)) (node (lf 3825639465) (lf 1035953266137808996) (lf 3825639465) (lf 3825639465)) (node (lf 1585337444088905760) (lf 891800691847462924) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 1157564759124213952) (lf 122053039210564) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1318945) (lf 1143997876692451352) (lf 1318945) (lf 1318945)) (node (lf 139101174472861) (lf 12013699092) (lf 139101174472861) (lf 139101174472861)) (node (lf 136904835670185) (lf 8191075022739054264334) (lf 136904835670185) (lf 136904835670185)) (lf 3522869)))) (node (node (node (node (lf 1409359877) (lf 3178821) (lf 1409359877) (lf 1409359877)) (node (lf 123705863954585) (lf 9297996768450533867548) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523341855) (lf 135800424005664) (lf 8523341855) (lf 8523341855)) (node (lf 13429788193594314408036) (lf 130851414065166) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 96217938927759) (lf 3211631) (lf 96217938927759) (lf 96217938927759)) (node (lf 1425580) (lf 9298275998224501112872) (lf 1425580) (lf 1425580)) (node (lf 57729259987013) (lf 1466476) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564533) (lf 8560136011600552755226) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671562903) (lf 756691608480841758) (lf 10671562903) (lf 10671562903)) (node (lf 864788446778294416) (lf 9371900858127027437632) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 6241869907) (lf 846751503984590856) (lf 6241869907) (lf 6241869907)) (node (lf 115457138711704186634616894) (lf 1153018270220582960) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 33537050976269) (lf 1144052853481914492) (lf 33537050976269) (lf 33537050976269)) (node (lf 1531963) (lf 891787500996575240) (lf 1531963) (lf 1531963)) (node (lf 16443580645) (lf 7248314380) (lf 16443580645) (lf 16443580645)) (node (lf 3260685) (lf 884828) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4764917767) (lf 3244363) (lf 4764917767) (lf 4764917767)) (node (lf 1306097771362959395) (lf 9298113862040845713436) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 70922862567457) (lf 1112519960582537248) (lf 70922862567457) (lf 70922862567457)) (node (lf 110621361578709332567834702) (lf 693635712649740308) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1204243) (lf 3408249) (lf 1204243) (lf 1204243)) (node (lf 34637904994319) (lf 9371909854331165917228) (lf 34637904994319) (lf 34637904994319)) (node (lf 745539) (lf 127550597431347) (lf 745539) (lf 745539)) (node (lf 974935) (lf 84669643849754) (lf 974935) (lf 974935))) (node (node (lf 31338296188937) (lf 837764098355052588) (lf 31338296188937) (lf 31338296188937)) (node (lf 12416622741) (lf 1008916275210747976) (lf 12416622741) (lf 12416622741)) (node (lf 12839492374438441861148) (lf 74774039199752) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70927023841393) (lf 12617023548) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 18144022421519) (lf 9297915701458217795608) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738222026805) (lf 135802302988300) (lf 35738222026805) (lf 35738222026805)) (node (lf 9076843046387410583718) (lf 1153049056546455564) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522841) (lf 1071984262045827164) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9740205143286557491204) (lf 3178845) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3154436131) (lf 8264916051025648255006) (lf 3154436131) (lf 3154436131)) (node (lf 141300197728417) (lf 1071960077420576828) (lf 141300197728417) (lf 141300197728417)) (node (lf 70926084186217) (lf 8560136008302017871892) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 46730922074131) (lf 85771571191836) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040452239) (lf 8265042160611307880494) (lf 16040452239) (lf 16040452239)) (node (lf 6107603027) (lf 6493893499862860808200) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410315284664) (lf 1044923081460056096) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1269787) (lf 954862086713409588) (lf 1269787) (lf 1269787)) (node (lf 1515671) (lf 1008922872280514644) (lf 1515671) (lf 1515671)) (node (lf 139653010940118) (lf 9932275724) (lf 139653010940118) (lf 139653010940118)) (node (lf 70926621089857) (lf 8781695117560772362300) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 105014166282383) (lf 8265042148516679974936) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557187757) (lf 999877188910473230) (lf 106115557187757) (lf 106115557187757)) (node (lf 66528037642281) (lf 6936669404126758780942) (lf 66528037642281) (lf 66528037642281)) (lf 3359023))) (node (node (node (lf 7379454317793767399556) (lf 3457381) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318121824393) (lf 8264925063722461151272) (lf 97318121824393) (lf 97318121824393)) (node (lf 11953868501719538221060) (lf 13288529990) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2023635) (lf 81371108966420) (lf 2023635) (lf 2023635))) (node (node (lf 117110136316053) (lf 1134990678645768216) (lf 117110136316053) (lf 117110136316053)) (node (lf 91882494649641645491191848) (lf 9150449853951027707962) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14295908500) (lf 693629115579973640) (lf 14295908500) (lf 14295908500)) (node (lf 70926889492573) (lf 140748226822176) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 18143888236565) (lf 1008922874427998292) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362543129) (lf 1135043453861691504) (lf 4362543129) (lf 4362543129)) (node (lf 17248821409) (lf 1044923081459761164) (lf 17248821409) (lf 17248821409)) (node (lf 3195139) (lf 130849266565188) (lf 3195139) (lf 3195139))) (node (node (lf 35736342749209) (lf 7084261378811794538524) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100905906333) (lf 1044916485397217300) (lf 139100905906333) (lf 139100905906333)) (node (lf 1117020816129196200) (lf 96766553096206) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3473719))))) (node (node (node (node (node (lf 155653) (lf 3440955) (lf 155653) (lf 155653)) (node (lf 53330676293661) (lf 7822176177757792567324) (lf 53330676293661) (lf 53330676293661)) (node (lf 9298010295745849426076) (lf 135800021352474) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8255299691) (lf 8560136005003482988558) (lf 8255299691) (lf 8255299691))) (node (node (lf 1206988890263601156) (lf 3457383) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 15637815465) (lf 8265042157312772997160) (lf 15637815465) (lf 15637815465)) (node (lf 98530627489893313900199942) (lf 753715) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859763) (lf 9445804903823055896596) (lf 1859763) (lf 1859763))) (node (node (lf 7822230218758660702340) (lf 837755302262030364) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 97318524526761) (lf 7822320312737077985344) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232641470535) (lf 87970057289736) (lf 52232641470535) (lf 52232641470535)) (node (lf 114852675792889672658419772) (lf 1044923081728786464) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 33537051025429) (lf 1144031962760986710) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953526453) (lf 135802974158899) (lf 12953526453) (lf 12953526453)) (node (lf 15504023779) (lf 96763197653004) (lf 15504023779) (lf 15504023779)) (node (lf 3449251) (lf 127556637229126) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 10000343173) (lf 10000343173)) (node (lf 106113677893777) (lf 864776897878818844) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819325103) (lf 10738393120) (lf 12819325103) (lf 12819325103)) (node (lf 1957999) (lf 1071934784022478862) (lf 1957999) (lf 1957999))) (node (node (lf 95668115988614) (lf 3441009) (lf 95668115988614) (lf 95668115988614)) (node (lf 33538393350157) (lf 7084360466799689891884) (lf 33538393350157) (lf 33538393350157)) (node (lf 1477220814650114056) (lf 15972884590) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16712114357) (lf 1071941381092048922) (lf 16712114357) (lf 16712114357))) (node (node (lf 10671546503) (lf 1144001176435408926) (lf 10671546503) (lf 10671546503)) (node (lf 417811) (lf 9371954901322555981888) (lf 417811) (lf 417811)) (node (lf 6376087579) (lf 891787499184635912) (lf 6376087579) (lf 6376087579)) (node (lf 141304358887615) (lf 11812044848) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 103914654638235) (lf 8264843990133075312664) (lf 103914654638235) (lf 103914654638235)) (node (lf 94905178124558541550665754) (lf 74772965122056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 108203214782563847118798886) (lf 1044943972181000204) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244303) (lf 130856782774366) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134610055) (lf 3277139) (lf 10134610055) (lf 10134610055)) (node (lf 15369314437) (lf 1116978477548830748) (lf 15369314437) (lf 15369314437)) (node (lf 106115691421873) (lf 16577331248) (lf 106115691421873) (lf 106115691421873)) (node (lf 140203773452463) (lf 8560009907512451268628) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5570224147) (lf 3539321) (lf 5570224147) (lf 5570224147)) (node (lf 11142328850567594819598) (lf 9372062976718496792620) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5302181903) (lf 1153057309863182440) (lf 5302181903) (lf 5302181903)) (node (lf 2039929) (lf 96767761055776) (lf 2039929) (lf 2039929))) (node (node (lf 88520954929289) (lf 1026915282704957484) (lf 88520954929289) (lf 88520954929289)) (node (lf 9002857885867424759956) (lf 1026930673720262728) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332690001951) (lf 1044909887589253128) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023808577) (lf 891816086486958140) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 34636696870927) (lf 7084333434206809341976) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723839311925) (lf 2023436) (lf 68723839311925) (lf 68723839311925)) (node (lf 57731273498697) (lf 5903624714399380570126) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408159) (lf 1071978764487721054) (lf 3408159) (lf 3408159)))) (node (node (node (lf 92919001325703) (lf 3342685) (lf 92919001325703) (lf 92919001325703)) (node (lf 15503581351) (lf 7379562407478526738462) (lf 15503581351) (lf 15503581351)) (node (lf 7121298999747529801888) (lf 974916) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 13577380161132188991536) (lf 81371108769812) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 83417800140907063963435012) (lf 116555749425163) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 26941189365801) (lf 9298059828740921819182) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134419) (lf 639585921125171208) (lf 14430134419) (lf 14430134419)) (node (lf 8389615707) (lf 891800693324169248) (lf 8389615707) (lf 8389615707))) (node (node (lf 85232590957989897477251082) (lf 900825488254632000) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564823) (lf 9372081013107238862932) (lf 1564823) (lf 1564823)) (node (lf 1843297) (lf 846761396367736844) (lf 1843297) (lf 1843297)) (node (lf 141304358969569) (lf 15570108484) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 122606218076303) (lf 954846691403137048) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100906021037) (lf 1112519959374577678) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108608659657) (lf 8559982882616152113166) (lf 128108608659657) (lf 128108608659657)) (lf 3244337)))) (node (node (node (node (lf 548883) (lf 3309885) (lf 548883) (lf 548883)) (node (lf 87046201075363972919820312) (lf 7084333436405832597532) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 4362592303) (lf 10335739930) (lf 4362592303) (lf 4362592303)) (node (lf 68726792478821) (lf 1044913185855406094) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 9961448981879698046982) (lf 3178861) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101716705222793) (lf 1008898683024703528) (lf 101716705222793) (lf 101716705222793)) (node (lf 127008023060679) (lf 14899634270) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121131109) (lf 720660610022637594) (lf 8121131109) (lf 8121131109))) (node (node (lf 2080579607) (lf 1008892088102420508) (lf 2080579607) (lf 2080579607)) (node (lf 106114751766697) (lf 8486403099391829803072) (lf 106114751766697) (lf 106114751766697)) (node (lf 122609976631495) (lf 96766150443016) (lf 122609976631495) (lf 122609976631495)) (node (lf 140754468946164) (lf 1153009474127888416) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 51131384569883) (lf 1144037460319125600) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953526441) (lf 806222407751811080) (lf 12953526441) (lf 12953526441)) (node (lf 57731139264581) (lf 1153018270220419084) (lf 57731139264581) (lf 57731139264581)) (node (lf 3178761) (lf 108858899660870) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006706695) (lf 3293511) (lf 1006706695) (lf 1006706695)) (node (lf 123708011454617) (lf 7822320292945868685340) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325167) (lf 135800424202272) (lf 17114325167) (lf 17114325167)) (node (lf 62129856897071) (lf 8781695092272004923406) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10805715087) (lf 3391859) (lf 10805715087) (lf 10805715087)) (node (lf 1450157) (lf 864785693971841068) (lf 1450157) (lf 1450157)) (node (lf 128106595147913) (lf 127550328897587) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547861) (lf 10335518746) (lf 16443547861) (lf 16443547861))) (node (node (lf 1253401) (lf 837761899331797032) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 1135012667536048192) (lf 1482805) (lf 1482805)) (node (lf 51133398294557) (lf 122054918258696) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445881521099734106334) (lf 1044931877553274928) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 103364831715482) (lf 7379409281792660979736) (lf 103364831715482) (lf 103364831715482)) (node (lf 105016045559963) (lf 1044933528968298504) (lf 105016045559963) (lf 105016045559963)) (node (lf 128108608643271) (lf 15570108428) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490067) (lf 140753058660456) (lf 3490067) (lf 3490067)))) (node (node (node (lf 13356032135) (lf 3490133) (lf 13356032135) (lf 13356032135)) (node (lf 125356406571176) (lf 9372062967922403770396) (lf 125356406571176) (lf 125356406571176)) (node (lf 141300197744817) (lf 12617932860) (lf 141300197744817) (lf 141300197744817)) (node (lf 139654017630382) (lf 792714904452071444) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 7379535394676855488558) (lf 16040468655) (lf 16040468655)) (node (lf 12322920488879339913230) (lf 666607512983797768) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13872496543863466164280) (lf 846764697050382368) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 101715631349897) (lf 1135001673762045996) (lf 101715631349897) (lf 101715631349897)) (node (lf 516135) (lf 1117002666804641864) (lf 516135) (lf 516135)) (node (lf 105785658228184424664186958) (lf 9529573388) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889590897) (lf 12617351228) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 86441664369572064459407374) (lf 7822257240352062128152) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 68723570810925) (lf 1112477078420455438) (lf 68723570810925) (lf 68723570810925)) (node (lf 66527500755017) (lf 81373390077966) (lf 66527500755017) (lf 66527500755017)) (lf 3277089))) (node (node (node (lf 92919001391241) (lf 3342687) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727112241161) (lf 9150449838557864919070) (lf 57727112241161) (lf 57727112241161)) (node (lf 9445602264933327044768) (lf 7986708548) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2023669) (lf 9932865556) (lf 2023669) (lf 2023669))) (node (node (lf 86321931657363) (lf 774702708455473176) (lf 86321931657363) (lf 86321931657363)) (node (lf 62125695688745) (lf 9298167915131978907694) (lf 62125695688745) (lf 62125695688745)) (node (lf 51132995624981) (lf 81372987424776) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255135803) (lf 8781541979780278698016) (lf 8255135803) (lf 8255135803))) (node (node (lf 102815008776339) (lf 1116998270368809024) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076653869361316282518) (lf 9298276029010826690656) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010313249) (lf 792721498568917004) (lf 70925010313249) (lf 70925010313249)) (node (lf 1157564759124410592) (lf 122052099670084) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 7010483411371519295630) (lf 9298167903037351002136) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472885) (lf 98416223354900) (lf 139101174472885) (lf 139101174472885)) (node (lf 136904835899593) (lf 6936696425724523053070) (lf 136904835899593) (lf 136904835899593)) (lf 3391797)))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 1204359) (lf 1204359)) (node (lf 106113677910173) (lf 7084360458003596869660) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523341883) (lf 846764694902824992) (lf 8523341883) (lf 8523341883)) (node (lf 62129722662957) (lf 122055320911886) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 81605370723245044522893318) (lf 3309933) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8560118009301034123400) (lf 1116985074618597416) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 126457260597382) (lf 15570231400) (lf 126457260597382) (lf 126457260597382)) (node (lf 8389566549) (lf 8560081968405024210970) (lf 8389566549) (lf 8389566549))) (node (node (lf 5838725143) (lf 1116978479159509020) (lf 5838725143) (lf 5838725143)) (node (lf 797232803100295312) (lf 9371846814931498893376) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1108003719927611542) (lf 846751502910849032) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2089087) (lf 11811717168) (lf 2089087) (lf 2089087))) (node (node (lf 33537319477261) (lf 139647641436272) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711622825) (lf 720650710592782344) (lf 16711622825) (lf 16711622825)) (node (lf 13134604257418583777378) (lf 557068) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3178765) (lf 9445804931310846591046) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1543626759) (lf 3457353) (lf 1543626759) (lf 1543626759)) (node (lf 8265006124671624773776) (lf 9298059818845317169180) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738222010401) (lf 87968178397216) (lf 35738222010401) (lf 35738222010401)) (node (lf 69826438324271) (lf 6936669407425293664276) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11879456905) (lf 3539315) (lf 11879456905) (lf 11879456905)) (node (lf 1433647) (lf 9298059827641410191404) (lf 1433647) (lf 1433647)) (node (lf 745551) (lf 16576774236) (lf 745551) (lf 745551)) (node (lf 991351) (lf 130852219371546) (lf 991351) (lf 991351))) (node (node (lf 18143619751945) (lf 1116985076229275688) (lf 18143619751945) (lf 18143619751945)) (node (lf 11363716797751741530132) (lf 9372081002112122585152) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 68725718556701) (lf 140746616209416) (lf 68725718556701) (lf 68725718556701)) (node (lf 9408965512754617893054) (lf 8781650074967428808752) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 18144022454287) (lf 6346436649659320827928) (lf 18144022454287) (lf 18144022454287)) (node (lf 16845856923) (lf 98417028366348) (lf 16845856923) (lf 16845856923)) (node (lf 131407143526599) (lf 7248510988) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375385) (lf 1044957166320730204) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40134925950983) (lf 3473751) (lf 40134925950983) (lf 40134925950983)) (node (lf 2751782947) (lf 7084324430306089467934) (lf 2751782947) (lf 2751782947)) (node (lf 141300197728441) (lf 135802303250492) (lf 141300197728441) (lf 141300197728441)) (node (lf 62129856946225) (lf 846758098370002964) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14161240211) (lf 3408255) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 8412580084404233699374) (lf 16040452263) (lf 16040452263)) (node (lf 15101141137) (lf 74772964802568) (lf 15101141137) (lf 15101141137)) (node (lf 141303956185273) (lf 10737975328) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 828746454143238280) (lf 837768496401563700) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1515699) (lf 9372062992111659581512) (lf 1515699) (lf 1515699)) (node (lf 123710025162911) (lf 792714901499052044) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889525313) (lf 1044938474623041596) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 122606352326811) (lf 8265006119719660945432) (lf 122606352326811) (lf 122606352326811)) (node (lf 95509714816837451367415836) (lf 12013649934) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 66527500738633) (lf 8781316789903305113614) (lf 66527500738633) (lf 66527500738633)) (lf 3375401))) (node (node (node (lf 7379454313395251101828) (lf 3539297) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879653543) (lf 1008893185466564638) (lf 11879653543) (lf 11879653543)) (node (lf 680003) (lf 16576774212) (lf 680003) (lf 680003)) (node (lf 2007219) (lf 130851816718356) (lf 2007219) (lf 2007219))) (node (node (lf 99516339658901) (lf 900803498022076440) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446957) (lf 9150593965840568942644) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544308438262509879316) (lf 9445399573259522048008) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2072701) (lf 127554087092256) (lf 2072701) (lf 2072701))) (node (node (lf 102265051635858) (lf 1026930675867746376) (lf 102265051635858) (lf 102265051635858)) (node (lf 3825639449) (lf 9150621013826612281444) (lf 3825639449) (lf 3825639449)) (node (lf 17248821471) (lf 10737680396) (lf 17248821471) (lf 17248821471)) (node (lf 1157564758855778496) (lf 1071978764487606340) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 18144022470681) (lf 9298275989428408090648) (lf 18144022470681) (lf 18144022470681)) (node (lf 103915996946589) (lf 9933086740) (lf 103915996946589) (lf 103915996946589)) (node (lf 1117020816129425608) (lf 8560009904213916385294) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359031)))) (node (node (node (node (lf 4630585349) (lf 3195205) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454623) (lf 7379562406379015110684) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575611) (lf 891800691847618592) (lf 12953575611) (lf 12953575611)) (node (lf 13429734148749317144620) (lf 140747018862606) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 96217938911367) (lf 3285391) (lf 96217938911367) (lf 96217938911367)) (node (lf 12483674284) (lf 9372062974519473537064) (lf 12483674284) (lf 12483674284)) (node (lf 40136939708425) (lf 974956) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852433461) (lf 10335322138) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893319) (lf 864777999537930270) (lf 10268893319) (lf 10268893319)) (node (lf 1466419) (lf 8412724209487914467392) (lf 1466419) (lf 1466419)) (node (lf 8255152219) (lf 8781496930589865377800) (lf 8255152219) (lf 8255152219)) (node (lf 115457138711701987074490430) (lf 108863462883376) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 51129237020685) (lf 5829873772398985314328) (lf 51129237020685) (lf 51129237020685)) (node (lf 34638710399003) (lf 9127223304) (lf 34638710399003) (lf 34638710399003)) (node (lf 134155989721314) (lf 140746078846988) (lf 134155989721314) (lf 134155989721314)) (node (lf 3293453) (lf 15972810844) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9597689991) (lf 3260747) (lf 9597689991) (lf 9597689991)) (node (lf 12148121769) (lf 1008892085954936860) (lf 12148121769) (lf 12148121769)) (node (lf 35737953509409) (lf 846773490995847216) (lf 35737953509409) (lf 35737953509409)) (node (lf 110621361578709332567834670) (lf 8559982885914686996500) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1543675923) (lf 3424633) (lf 1543675923) (lf 1543675923)) (node (lf 61027123601455) (lf 9150593961442522431532) (lf 61027123601455) (lf 61027123601455)) (node (lf 876635) (lf 127551335661672) (lf 876635) (lf 876635)) (node (lf 2040055) (lf 1071941381092245530) (lf 2040055) (lf 2040055))) (node (node (lf 10330428900450345598996) (lf 864785696119324716) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16443187381) (lf 9150593976835685220424) (lf 16443187381) (lf 16443187381)) (node (lf 12839492372788973043740) (lf 1071931485487595528) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70927023841377) (lf 103360267583548) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 52229017165847) (lf 7084324427007554584600) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723839311931) (lf 16576446476) (lf 68723839311931) (lf 68723839311931)) (node (lf 9076870067985174806694) (lf 130849266565132) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162395) (lf 1153049056546455644) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9740205152082650513412) (lf 3195229) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 6912598055) (lf 9371720695450234617886) (lf 6912598055) (lf 6912598055)) (node (lf 106115288670369) (lf 1112519962461585468) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129722695729) (lf 8781496937186935144468) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 29139004497941) (lf 123154966773827) (lf 29139004497941) (lf 29139004497941)) (node (lf 131403384938639) (lf 8412616113201252728878) (lf 131403384938639) (lf 131403384938639)) (node (lf 5704933395) (lf 6936615357632695353352) (lf 5704933395) (lf 5704933395)) (node (lf 1121531563521933496) (lf 87968178536480) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 32437673631771) (lf 98965711093812) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023609) (lf 9298167936022699835476) (lf 2023609) (lf 2023609)) (node (lf 123160269340830) (lf 81370034634764) (lf 123160269340830) (lf 123160269340830)) (node (lf 70926620958785) (lf 13288128580) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 122606352326799) (lf 900803495874592792) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557187741) (lf 999877190588547086) (lf 106115557187741) (lf 106115557187741)) (node (lf 108807456308923179341512744) (lf 693632412504244238) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3440943))) (node (node (node (lf 106507) (lf 3539301) (lf 106507) (lf 106507)) (node (lf 128104984289447) (lf 7379535391378320605224) (lf 128104984289447) (lf 128104984289447)) (node (lf 11953940559313576148996) (lf 16577511494) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2056419) (lf 1153002877057990676) (lf 2056419) (lf 2056419))) (node (node (lf 99516339626117) (lf 756690508969213980) (lf 99516339626117) (lf 99516339626117)) (node (lf 11216124826914795126824) (lf 9298023806540972556346) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 134154714497172) (lf 8559982879317617229832) (lf 134154714497172) (lf 134154714497172)) (node (lf 70926889492541) (lf 999887084515459104) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 18143888236557) (lf 116557897138260) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120705081) (lf 1144050653250650224) (lf 8120705081) (lf 8120705081)) (node (lf 140752589668512) (lf 87968178241548) (lf 140752589668512) (lf 140752589668512)) (node (lf 3227907) (lf 140746079174724) (lf 3227907) (lf 3227907))) (node (node (lf 53328528793625) (lf 8264852999531353325596) (lf 53328528793625) (lf 53328528793625)) (node (lf 7084401006900703232156) (lf 81371108630548) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1117020815994978472) (lf 8191147080333092323342) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3506487))))) (node (node (node (node (node (lf 155655) (lf 3473723) (lf 155655) (lf 155655)) (node (lf 53330676293657) (lf 756690506821730332) (lf 53330676293657) (lf 53330676293657)) (node (lf 9298023808193998979228) (lf 891797393312735258) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13355992209000642732130) (lf 8781496933888400261134) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 1206988891270258698) (lf 3539303) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12416524425) (lf 900812291967615016) (lf 12416524425) (lf 12416524425)) (node (lf 98531217785703672605851654) (lf 1466460) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1728691) (lf 6936696432321592819738) (lf 1728691) (lf 1728691))) (node (node (lf 7822230220957683957892) (lf 864776900026302492) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751783081) (lf 7896107289032050409536) (lf 106114751783081) (lf 106114751783081)) (node (lf 52232641372183) (lf 720650713344245768) (lf 52232641372183) (lf 52232641372183)) (node (lf 114852675792889672658288700) (lf 8781695102167609573408) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237069845) (lf 123154966904928) (lf 51129237069845) (lf 51129237069845)) (node (lf 12416622761) (lf 2023475) (lf 12416622761) (lf 12416622761)) (node (lf 15436906723) (lf 999895880608120844) (lf 15436906723) (lf 15436906723)) (node (lf 3514795) (lf 13288439878) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122437) (lf 3162439) (lf 1122437) (lf 1122437)) (node (lf 123705863938193) (lf 9150449837458353291292) (lf 123705863938193) (lf 123705863938193)) (node (lf 12819325087) (lf 16577200160) (lf 12819325087) (lf 12819325087)) (node (lf 62129856929895) (lf 1152999578523107342) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 88520417992841) (lf 3482023) (lf 88520417992841) (lf 88520417992841)) (node (lf 59927477755949) (lf 7379562415175108132908) (lf 59927477755949) (lf 59927477755949)) (node (lf 1477237857281687560) (lf 16577839214) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16980549861) (lf 1153006175592677402) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429708439) (lf 774711504548495400) (lf 14429708439) (lf 14429708439)) (node (lf 1482931) (lf 1026926275673751616) (lf 1482931) (lf 1482931)) (node (lf 53332555817045) (lf 8560181037701221892104) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304358756543) (lf 130853695766576) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 103914386186389) (lf 702645112269930520) (lf 103914386186389) (lf 103914386186389)) (node (lf 11585104750433446281242) (lf 98415418245128) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 108203214755541699262988326) (lf 108858899480588) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3260687) (lf 140752387571806) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11208351879) (lf 3342675) (lf 11208351879) (lf 11208351879)) (node (lf 12148121733) (lf 1134992876326748188) (lf 12148121733) (lf 12148121733)) (node (lf 106115691421857) (lf 1044931877552939056) (lf 106115691421857) (lf 106115691421857)) (node (lf 17047609574) (lf 8781370836397368541204) (lf 17047609574) (lf 17047609574))) (node (node (lf 5570256915) (lf 3187075) (lf 5570256915) (lf 5570256915)) (node (lf 11879702695) (lf 7084360467899201519662) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 140749501890668) (lf 7449862223) (lf 7449862223)) (node (lf 13872528070710259515496) (lf 792721501521838112) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 88520954912905) (lf 1035922481959714860) (lf 88520954912905) (lf 88520954912905)) (node (lf 466983) (lf 9150611991234194735176) (lf 466983) (lf 466983)) (node (lf 69825498701855) (lf 8781695088973470040072) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023743073) (lf 12617220156) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 52228882915343) (lf 7379481339386699038744) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221912093) (lf 16576643084) (lf 35738221912093) (lf 35738221912093)) (node (lf 57731273498665) (lf 6493920524759159963662) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440927) (lf 1071984262045859944) (lf 3440927) (lf 3440927)))) (node (node (node (lf 110512261111943) (lf 3162463) (lf 110512261111943) (lf 110512261111943)) (node (lf 1035923583082487942) (lf 7896071241543333707806) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 9445602264933595545776) (lf 2023492) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1007667) (lf 108861583835156) (lf 1007667) (lf 1007667))) (node (node (lf 83418980732527781374738436) (lf 1144052852273938443) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416622125) (lf 9371846805035894243374) (lf 35737416622125) (lf 35737416622125)) (node (lf 117661972979858) (lf 5903624711100845686792) (lf 117661972979858) (lf 117661972979858)) (node (lf 8389615675) (lf 8191246169420499304480) (lf 8389615675) (lf 8389615675))) (node (node (lf 85232590957988797898440714) (lf 954868683783176256) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 2023615) (lf 1117015860944175200) (lf 2023615) (lf 2023615)) (node (lf 70925010329693) (lf 84666958954508) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358969537) (lf 884804) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 122608365592731) (lf 9298113859841822457880) (lf 122608365592731) (lf 122608365592731)) (node (lf 139100906021021) (lf 720657307662549012) (lf 139100906021021) (lf 139100906021021)) (node (lf 128108608659625) (lf 8781343811501069385742) (lf 128108608659625) (lf 128108608659625)) (lf 3309873)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756967207516225564) (lf 7379481341585722294300) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4362592287) (lf 135800021549082) (lf 4362592287) (lf 4362592287)) (node (lf 59930565189677) (lf 108861181181966) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 9961593097067773902854) (lf 3195245) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 128105521225897) (lf 9150593959243499175976) (lf 128105521225897) (lf 128105521225897)) (node (lf 127008023044231) (lf 16577708126) (lf 127008023044231) (lf 127008023044231)) (node (lf 8121131093) (lf 792718201376342042) (lf 8121131093) (lf 8121131093))) (node (node (lf 1677910023) (lf 1026906486611935260) (lf 1677910023) (lf 1677910023)) (node (lf 106114751766673) (lf 900825486107148352) (lf 106114751766673) (lf 106114751766673)) (node (lf 118211661586583) (lf 792708307382304776) (lf 118211661586583) (lf 118211661586583)) (node (lf 140754468946108) (lf 9445804910420125663264) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 18143888187405) (lf 1135032460087623780) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526425) (lf 1112467182413004808) (lf 12953526425) (lf 12953526425)) (node (lf 59930162520133) (lf 103358656905228) (lf 59930162520133) (lf 59930162520133)) (node (lf 3211529) (lf 1071965570348056646) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543577607) (lf 3342663) (lf 1543577607) (lf 1543577607)) (node (lf 7084274890716363292816) (lf 8265042150715703230492) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 17114325151) (lf 1044923081459916832) (lf 17114325151) (lf 17114325151)) (node (lf 69826572574799) (lf 9445777878926756741134) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11879456911) (lf 3424627) (lf 11879456911) (lf 11879456911)) (node (lf 12685025453) (lf 9150449846254446313516) (lf 12685025453) (lf 12685025453)) (node (lf 15638012041) (lf 127551335628892) (lf 15638012041) (lf 15638012041)) (node (lf 16443547829) (lf 122056126218266) (lf 16443547829) (lf 16443547829))) (node (node (lf 18143619768341) (lf 864783497096069160) (lf 18143619768341) (lf 18143619768341)) (node (lf 11363464596172608782356) (lf 1144019866925006912) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 68725987057749) (lf 127552476479496) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445881521099734106302) (lf 96764271755312) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 103364630364308) (lf 7822131139562495524888) (lf 103364630364308) (lf 103364630364308)) (node (lf 12685107355) (lf 1112516660436992008) (lf 12685107355) (lf 12685107355)) (node (lf 131407277777095) (lf 884748) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227925) (lf 15972810860) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122313) (lf 3359063) (lf 1122313) (lf 1122313)) (node (lf 125355869667460) (lf 9372080982320913285148) (lf 125355869667460) (lf 125355869667460)) (node (lf 141300197744801) (lf 12617441340) (lf 141300197744801) (lf 141300197744801)) (node (lf 139654017630382) (lf 8191147083631627206676) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 14161191059) (lf 3539325) (lf 14161191059) (lf 14161191059)) (node (lf 131403519221927) (lf 7379562416274619760686) (lf 131403519221927) (lf 131403519221927)) (node (lf 1843401) (lf 693629111150673928) (lf 1843401) (lf 1843401)) (node (lf 13872528070710259417144) (lf 846764698124124192) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6789122479188201341064) (lf 1144008873016803372) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 516119) (lf 1135017065582559304) (lf 516119) (lf 516119)) (node (lf 105784551419033653416149022) (lf 78071499702284) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889590881) (lf 130854501072956) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 88521357615255) (lf 8264979098121896673304) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570745373) (lf 846754799298174990) (lf 68723570745373) (lf 68723570745373)) (node (lf 66528037642341) (lf 666610816350584846) (lf 66528037642341) (lf 66528037642341)) (lf 3391779))) (node (node (node (lf 110512261243017) (lf 3440993) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339370061833) (lf 9371810767442782191646) (lf 31339370061833) (lf 31339370061833)) (node (lf 9445602263833815416992) (lf 16576643140) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 2056437) (lf 122055723565076) (lf 2056437) (lf 2056437))) (node (node (lf 99516071190675) (lf 810731505474502680) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446959) (lf 7084387492795500675124) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327672045637) (lf 666607517815701512) (lf 64327672045637) (lf 64327672045637)) (node (lf 17114833147) (lf 9445624766435030515744) (lf 17114833147) (lf 17114833147))) (node (node (lf 837756402579759250) (lf 1135012668878323776) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515577) (lf 9372063005305799114848) (lf 1515577) (lf 1515577)) (node (lf 1585337444088922204) (lf 846764694902669324) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1157564759124410560) (lf 7248511044) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 8191210140627843104918) (lf 1116976278525575192) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557073053) (lf 891794094777851924) (lf 106115557073053) (lf 106115557073053)) (node (lf 136904835899561) (lf 87970459942926) (lf 136904835899561) (lf 136904835899561)) (lf 3424565)))) (node (node (node (node (lf 9798992004) (lf 3522881) (lf 9798992004) (lf 9798992004)) (node (lf 123705863954589) (lf 9297969746852769595420) (lf 123705863954589) (lf 123705863954589)) (node (lf 4228243487) (lf 846764698862321696) (lf 4228243487) (lf 4228243487)) (node (lf 68727060930605) (lf 127552879132686) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 87420906365063) (lf 3342701) (lf 87420906365063) (lf 87420906365063)) (node (lf 12550791341) (lf 1134999473396514856) (lf 12550791341) (lf 12550791341)) (node (lf 126458200121478) (lf 16577790056) (lf 126458200121478) (lf 126458200121478)) (node (lf 8389566517) (lf 846761396904886298) (lf 8389566517) (lf 8389566517))) (node (node (lf 84023517438318590189256710) (lf 1134992877669023772) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 864788446912544912) (lf 954868681635692608) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1108007568553853078) (lf 8191201120230085984264) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70927023726687) (lf 1044931877553078320) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 51129505521677) (lf 1135043455203901560) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711622809) (lf 846751500763291656) (lf 16711622809) (lf 16711622809)) (node (lf 13134604255219359170628) (lf 6174572556) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3195149) (lf 14898937948) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617368583) (lf 3162443) (lf 2617368583) (lf 2617368583)) (node (lf 8265006124671624741008) (lf 9371846795140289593372) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738221944865) (lf 87968917061664) (lf 35738221944865) (lf 35738221944865)) (node (lf 69826438291503) (lf 693635711039127572) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11879587985) (lf 3252619) (lf 11879587985) (lf 11879587985)) (node (lf 26941189316623) (lf 954857686519414828) (lf 26941189316623) (lf 26941189316623)) (node (lf 876623) (lf 140746079043635) (lf 876623) (lf 876623)) (node (lf 1040503) (lf 140747824168986) (lf 1040503) (lf 1040503))) (node (node (lf 31338296188949) (lf 1134999474738790440) (lf 31338296188949) (lf 31338296188949)) (node (lf 12685090997) (lf 8265096218100487585864) (lf 12685090997) (lf 12685090997)) (node (lf 12839492374438441861204) (lf 999873890375925768) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105473) (lf 1044931877821808688) (lf 2105473) (lf 2105473))) (node (node (lf 34636831121435) (lf 8264898033328603856920) (lf 34636831121435) (lf 34636831121435)) (node (lf 9224227824150620029082) (lf 87968916439052) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 131407143297191) (lf 130849266434060) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424537) (lf 1071978764487606364) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40134926082057) (lf 3490135) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154452519) (lf 7379472335485979164702) (lf 3154452519) (lf 3154452519)) (node (lf 106115557105825) (lf 1044938474622779443) (lf 106115557105825) (lf 106115557105825)) (node (lf 62129856913457) (lf 103364025614356) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226767) (lf 9150449847353957941294) (lf 12819226767) (lf 12819226767)) (node (lf 15034024080) (lf 999873890375270408) (lf 15034024080) (lf 15034024080)) (node (lf 1153058410315284712) (lf 87967104794656) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 828750302635278472) (lf 864790094165835828) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564857) (lf 9372081006510169096264) (lf 1564857) (lf 1564857)) (node (lf 140202833862815) (lf 846758097832804364) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889394241) (lf 103361341521980) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 88521357582479) (lf 864774698855563288) (lf 88521357582479) (lf 88521357582479)) (node (lf 95509714830349899516968988) (lf 16577052686) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 57731139051561) (lf 9445399576558056931342) (lf 57731139051561) (lf 57731139051561)) (lf 3408169))) (node (node (node (lf 7379454317793297612932) (lf 3375461) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11342766217) (lf 7379472340983537303592) (lf 11342766217) (lf 11342766217)) (node (lf 55531042054213) (lf 13288128563) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056439) (lf 140747421515796) (lf 2056439) (lf 2056439))) (node (node (lf 117108525703317) (lf 954846693550620696) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446953) (lf 7379562422871689527354) (lf 62126769446953) (lf 62126769446953)) (node (lf 12544308434414017740820) (lf 5903651732698609958920) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 70926889607261) (lf 10738303008) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 102265185853586) (lf 109960827371592) (lf 102265185853586) (lf 102265185853586)) (node (lf 8120639541) (lf 1117018059967430756) (lf 8120639541) (lf 8120639541)) (node (lf 15101321377) (lf 87967104499724) (lf 15101321377) (lf 15101321377)) (node (lf 1157563659344150720) (lf 127550597431364) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 35736342749213) (lf 9372062965723380514840) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100905971885) (lf 16577101844) (lf 139100905971885) (lf 139100905971885)) (node (lf 1117020816129425576) (lf 8781370833098833657870) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3408183)))) (node (node (node (node (lf 1409392645) (lf 3227973) (lf 1409392645) (lf 1409392645)) (node (lf 88521223381137) (lf 7822284264148849655836) (lf 88521223381137) (lf 88521223381137)) (node (lf 12953575599) (lf 1112497970349654048) (lf 12953575599) (lf 12953575599)) (node (lf 13429788193594314407980) (lf 999877188910809102) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 86871083442310) (lf 3309935) (lf 86871083442310) (lf 86871083442310)) (node (lf 1523884) (lf 9372080988917983051816) (lf 1523884) (lf 1523884)) (node (lf 57729259986953) (lf 2023532) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980582645) (lf 84668569911322) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429659287) (lf 963857191340261406) (lf 14429659287) (lf 14429659287)) (node (lf 434227) (lf 1008911877164236864) (lf 434227) (lf 434227)) (node (lf 6241869851) (lf 9127362568) (lf 6241869851) (lf 6241869851)) (node (lf 141304358985967) (lf 11811913776) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 51131384569877) (lf 6346382606463792283672) (lf 51131384569877) (lf 51131384569877)) (node (lf 67624193450011) (lf 12013600776) (lf 67624193450011) (lf 67624193450011)) (node (lf 1892455) (lf 13288128524) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 17180917852) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10134560903) (lf 3293515) (lf 10134560903) (lf 10134560903)) (node (lf 11611218053) (lf 9150593952646429409308) (lf 11611218053) (lf 11611218053)) (node (lf 70922862469153) (lf 11811577904) (lf 70922862469153) (lf 70922862469153)) (node (lf 110620845065368920025317422) (lf 720657308803399700) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (node (lf 61026184060943) (lf 9371954890327439704108) (lf 61026184060943) (lf 61026184060943)) (node (lf 12175328519692063621130) (lf 1153049056546455603) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2089207) (lf 999883786920116250) (lf 2089207) (lf 2089207))) (node (node (lf 10330428900450345598984) (lf 900814493138354220) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12685058197) (lf 9298167929425630068808) (lf 12685058197) (lf 12685058197)) (node (lf 12839492374438441811996) (lf 8560289124092278980616) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70927023841345) (lf 1044938474622844988) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 34636831121423) (lf 7379472332187444281368) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570860085) (lf 417804) (lf 68723570860085) (lf 68723570860085)) (node (lf 1908841) (lf 140746079174668) (lf 1908841) (lf 1908841)) (node (lf 3195163) (lf 130849266565212) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9740205152083657170950) (lf 3244381) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11745435815) (lf 7084333437505344225310) (lf 11745435815) (lf 11745435815)) (node (lf 141300197695665) (lf 108859637678148) (lf 141300197695665) (lf 141300197695665)) (node (lf 70926084186161) (lf 891794094777991188) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 46731190542357) (lf 1008889885857701912) (lf 46731190542357) (lf 46731190542357)) (node (lf 131404458745999) (lf 8486403089496225153070) (lf 131404458745999) (lf 131404458745999)) (node (lf 102157552558725185994768402) (lf 78074452492296) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153058410315186360) (lf 1071944679626932256) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 50029859676187) (lf 1135006071808557108) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564851) (lf 1135023662652325972) (lf 1564851) (lf 1564851)) (node (lf 139653010940062) (lf 81371108376588) (lf 139653010940062) (lf 139653010940062)) (node (lf 70926084087873) (lf 108857825738820) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 122608365609119) (lf 9150485864056349065240) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472891) (lf 1044933529370951694) (lf 139101174472891) (lf 139101174472891)) (node (lf 108807751488355205487591464) (lf 84671925010446) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3522863))) (node (node (node (lf 122891) (lf 3359079) (lf 122891) (lf 122891)) (node (lf 128104447402121) (lf 7379562412976084877352) (lf 128104447402121) (lf 128104447402121)) (node (lf 11953940565910645915652) (lf 135802974339142) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2056403) (lf 8781695095570539806740) (lf 2056403) (lf 2056403))) (node (node (lf 6641530511650192507012) (lf 774704907478728732) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11216124835161333678124) (lf 9371810782835944980538) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 134154714497172) (lf 8781343808202534502408) (lf 134154714497172) (lf 134154714497172)) (node (lf 70926889361469) (lf 1044923081460252704) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 33537319477275) (lf 1135023663994601556) (lf 33537319477275) (lf 33537319477275)) (node (lf 3825541145) (lf 1144052852273938544) (lf 3825541145) (lf 3825541145)) (node (lf 6913040483) (lf 1071944679626637324) (lf 6913040483) (lf 6913040483)) (node (lf 3252619) (lf 1153052355081388100) (lf 3252619) (lf 3252619))) (node (node (lf 53330676293663) (lf 6420223628153316507676) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808194401697964) (lf 135799619026964) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7449976939) (lf 846754799835119630) (lf 7449976939) (lf 7449976939)) (lf 3522871))))))
set_option maxRecDepth 524288 in
private def p33169 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44c632582a11fb30ca47ec44b3804612d425984f10a7a11ec430c861113a2082897c029020944b60b8912b802a027a894c7030c3d449e00c8271010a407c18150bb803242ea892ca9b15221d0c54f5123a03e0bfa890c2d706d9447e01e802500e1447639282df0c95358636180450a2d05fe6b0819502fe06646b54e8b85b602926b0ce8b034206346b04e8b9aee0624745511b8dfe3e6a88cc70312dd445e4b889690e8625b288ac56d0a750ede19483b6a2271bf43818e268a2b1b0c28a5111886e0bfa887c43907a5220e45f88828fd3203c3f4510d89c21a22885c287029601c2884c6d506d9441e1389006915b22b43355105802a05da881c0210b221dfa880c11b212943fe4b584d5161d43660f2903280c31dcc86c864a80bf0184000805e9fab3f541c790fd86ca119287dc79b0f9a084287cc0e90f5f22dc3d747bd8f7a231c40d4853917e214a83cc7e920f2405a87bc03d0156027a87ac2db0c9541be361906ea1e710dc10750f1889e0db436a8776a1df094419d836ca1db04b408050b58af242d2875c35b06ba1452874c72b0abd439e013814d050e01ea872c6710cfa1c42871c7230c95438634f8710a1bf159c29d50dd8676041283cc80f112d12e625c84b520f1436e0a38072a1b30ad421882fea1af00f405580a090172274405479f901e1e7a86ac2db05411f3644e87cca1a7232442e50d185b60a6a867c03d014e027a866c019218d432e1cd82a0a193006404250c7896e42a2862c6c30d7e158a861c6c30d7e156a860c1eb085a029285fc5af0c9142f614380768bbb177423e50bb81061e543cb88c711921ef43c78163000e0172369c6d30d1142e600c805ca16f05f484b80bf20e51f0644e87c0a16b1c8c2af50b38e121c2c34450b18b5e191a857c2b1049d42b6166829aa1570aa4854d09f0109429e1598310a14b1c0c15581a10c3e0d3c04350a38c3e2254431444f889e11841b650a18656005a84fc34f0c3d427622a836ca04700641389022a1370b6c05047e790d61f9a836c02120d94266149814b00ed425e03e801f031e020a84ac07500e60e4c0a9509383ae076c1b6509184b23f3244ac86b1129423e1c98156a11b048c289504b8d7e10a482547318d7e1cc2845c395052903d619380f507120d12763c05b0f431e84463878c9adb35b40c58ec69083210425f508987d203fa843c02d010a1e6402e8791916e1e4236fc6bd0dbd223e464888ea00b1af4802508581ee06aa841c397200942060cb8e92874b0c841d2507f9022234646988d0a0fb14940e38162a0f70d942365079817e058a83bd06b010941d63d1881d91922072839c16320e33f8c3ca506da0da020a837c4e10a2941b623d906b8f3e203c4125069905622dc3d247ef917e1fba400c8d3100138de0c58e368f0b1fbc1d18785100933de0c58cf6a0cf416419946d98d7a17bc36c5061884211b282dc6b506ee416a818c42d0c91213e35a868f1fbe1b34830884e9feb09cc1a98ff50fa907260e4835320621f1a3f9c19f1ad51e263c487f286670c7c19950658d7e1bbc3964849919a2122831c32707da0e143558344a0c3234c45c47d9914e1f6282fc815117b22fc45e47878f0e230a460c7d9114e230282ec327070a0d1282dc6cd066241663f688baa0af061c6b050558f2e414e46487caa0a319f43864e359c6a062c72c48178f12205a827c5850b391ede45f87b690ab2154442c8a7110922ae3da813c8f171e2c455866aa09b16142dd47ed919a1fb2825c6f30e6109b61b9831f04da3fdc19a47f58f161fd41a9487f91a621fa824c13d06a63fd43da50478d020db2822c6bf085a1cc43998681059e0db23dcc18b02fa390a3c3c7870f71410e19486bf0de61a22820c6e707470c841d1503f90fe234c3ea503d91a6213a81dc6ef0e5d1ec608f81548e2722743d8470f8e2619bc38750278d86047c270851288df1af435084fc82b31af4813415182b20d6c0a8446b88de0d5c2355039964a2dac3ad8b6ea06f2cac5bd873f16f940d60ea9033819a05c2444c6ad0b39117e1c98294889b117c226836c8bbb208c2ee87818f022222448c891103f22dc40f450b8d76142a818c8bf0ff1140635e83950dbd13ee27d86730a0140be337867f09f140b61c9811f02ad40ae1c9832b02323f6a27ec3950db903ee07d84fca0530e5c36f5027872e1b72812c6a10dad408e042902185fa407e3cb88c90fc5401e24f9006a03b197480b501b859a192280cc4710b22007423e477f810a1e643bf881f08f9405e2c8861ca02b14ec809c79b20232274430500f875a074c0b7500d8072402e15f9002a0131c0c310408580fa0212803c03300b9401634f86daa00701fc0485001859602827ffc29100e93ff61c7846c9ff714243358851119a22b2413c8c7104d3fe632a861c9fef0d4c3f58ff591a61fd27f9c49d1f153fc614180749fdf04d41054fed807202427f5c28b00e93fa63ca8fe7918e1e827f2c14506d93f8e46387bc9fc31efc46487a2869f2254435879c86930d241a784428d2b14bc34a870690e321cc4384fdf89b214227eec0ed01e6005a7edc6c104c20db27ecc4290de60eda7ebc38f0442054a7eac38f0456055a7e9c5c10b8a2d327e8c2610b713f3e2e0857f0b290a3e08f851284fb0a3c13e836c9f9b15fc2d24fcb847e005a363c6b50d8d) (ReplayFast.packedGroup 6 0x132490045878b5a161a907c38b0db548368af83448213121c8348fec820704240098102a41722044228594a41307448d05205a40a44d2903d13b0105481689d90c8a407067427888a6a403071c04751ff89e2039a8fecfe91fd947ee13d8070a3f313c423d51f78f461e5c04351f58eee1dd48f9c6ef0e6947c621486f30e6947be32b9022a3db16142dc51eb8b2a219c41b51e9910a1f428f3c09f008a0db28f2c4e10a25469e26591a6a3c71f0425f51e184e2128402e917308f5477e28f8166a3bb146429c4fe5829a3f928edc5110255476641291d78f3e020a8eac8271035474e21283b6a3a320a43cb8082a39f1c8c85851a9804646a28e6c04300e5472e391855aa39302fc0c38162a38f0db48e2c121024a005a8e1cfe7011d47063e087a7011d13fe35684fea37f1bec32f862291a7163c46951bd8c1a14f28ddc4f100461844307853d10c2460a8dcc5af092146de40d851f0fa546d62a2848aa3670ad480151b18086005a8d7c6fb0cbe187a8d6c49d08f546ae8aa8070a35318744489182a34f00b480551a5908e22028d1c5d10ba601728d0c1a32065467e33f8514a33b110c4018812a337167c8ccc5030915465e16580a2a32b1464420519380920ad40525191834645d28c7c2b522ed463628f8164a317118c18c5189833a007c04451878c3e461625e853a91b3068c46c518389e211fa8c0c7230ee545fe0a2827aa2fb167c2455175805245d28b5c89f0c7d458628f9151817e059a881c5a1090d20b644f882ca16f009c1418070a133112c8b050918032020a83ec525113141ce016808ea0db0aa4864505b828205241b64ff58b3216ac2c34fdf805a400a7e9c04921353f3602480a491b3033408048d384761f42466c2bf1fd923260e38873118f001c04748bf8bfe0afc32048b78b5e125213dc27b051a0db245ac049013d22ce01687951fce400a458c04322d522be11d883684b7096c12a82fc915b00647fa45dd88e21772453c07d20d9227604090b68eff00843bf4899803e41ca445c471220521ee348905a90f3009484c4873810241f2435c6b921211ee60c187b881f71ac407d484b8d723f322d3c6b90b4d168e35c85a28b531ae42d445a58d72169223dc47108f511fe238847e88f311c423c447d88e211f21d4c32107510e8619083a08a131aec28448198d763f7a365c6b50d951b3e35a86ce8d931ad436446cd8d6a1b3238dc6b70e351c7635b871c891711cc24543a786420e9a0b0c08102c1059e040816682cb02040b2448388e6120a244c4730911121e23984868b87170c7e941638102058a049c07f01250cbe18f832e86630c7c1984335863e0cd2046c07f0119025603f8094811f01fc047448588e61212041c07d0105021e03e8086811301f404447ad90321eb23efc8190fbd1f2640c87c88f7720643dd4839917e20e23e7c8bf0f9d203e45f884a8f07203c3c147c3901e1f0a3d5c80f0f551fe646487f8801f232400740c990e6032242bc87310ad2136439884c899b229c266423b914e08ea433c8a710f520d64538834908f23344564607919a181a3bdc8cd0ef5211646688789007233440147db91a61f6a421c86b11b12036435880c8ffb22743fe4117916e045a3bec8b70ef920ae45b882a8fa7231c3e94779918e1de241fc8c7113120f646388668cd722d4335483b916619aa41cc8af0cd520de458866a8c0f222c30344df908e137a3fec84509bd133642184cc897f20f425f47fb907612fa3fcc839097d1fde41f84be8fa720dc25f43538ffa0d4a3e8c7fb06a51f3e3fc83528f671fdc1a9423b8fa208ea3d6c7d304751dee3e7823a822f1ecc08b40c98f5a0322007c77b001d1e0e3c1800e8efb1df400747798ef2003a846c4710942164400e91509fdb131403f8feca1071af4841504d89ca423281dc6bf20751b661ca86d8a0531b0482650258d7a40a280cc6bd204913f635e84fc9fa3128480c472d8d7e1cb239ac6bf0e691cbe35f872e8dbb1af436e46d78d7a1b5a399c6bf0e65035e19580d68db71af436d4345864e0d122ddc6c10b7516f636085bc8bdf1b047e845b98d8216e2147c6c3051d144e36185128a2f1b0c28b446f8bde11ba8bdc1d1014545e6024900090d32274434507380fa060c05f9073011145de156829aa2eb0db40a4833b01fd45ce40e878ea2e30ab4127516f84961abc82e516d84d21624127516b804e005a44fc86b113d45a6156824ca2cf0ab48b2c2cb0535458e38b8640a2c311748aa515f8052093a048c03900fe11cc3c787a31052016c02e808f01221214088841704ae3fd28aec07f0f1e1e8c02d808f025a06cc1185155807e45528adc44b05a20c628acc59f0bf1455e0138283049d4556020836ca2a717fc3204ff5a172016c1bf8ff4a07f40fc139515188fa453e448861c8f27203c3c9407b852201e603c801100f54536381853aa29700cc85c514985120db216ec04705ba02828a3c1e106d94516149836ca28721d43ffc35310321ffa870c77321c21dd23dfc8c90f7d414e1b6804705a6029242ed05310b945062fe85fb0b0a16f2896c1e5225944fe7438d6f1aca06046c94e879d0e05f40cb8e989d0f3b340c58e86a27b09c402f513b8f1e1e5e464879698a7314c62a836ca27310fc4b55137887e1bec4b751358032441a899c43f1ea13d0679e86fb1e81)) (q (ReplayFast.packedGroup 6 0x404c04353af850602c418d53ad844e085c45a53ab8e0617fc84f45a784b2169a9d4c029067e09422d3c57f0b4d4e9e1f8870ea74b06fc83953a382f248ea9d0c3af05394e7e01c8fe7104e487690e9002a20302ac01e910121ed4e7628f818102c54e6e0cc85690a3245329ccc19501114e5e010847aa34b15fc2c88603234a212a946c519107a3f9c2b49247038200ac94653958a064c729c9c033090d4e461548084a18f0aa4863538f813e08dc0228047089d4e3641188950c354e2e0cb91d78a76475c4325389816e135a9c3c50d09cf0354273538583ba22d2228c45105020c6a9c1c19727034c54043537f822a20629bec3770d954936025924c829f01b41c9814ea6f723243ca5379a34e3eba9bbc1e502ed4dd6019849d00b54dce01887f4a6e309a49b048c191821b329b7c02904a54db624c923a89eb136427a536b82fa4baa9b4c0490925288e50e8a1f08ee288a234c38f08d14d9e1b2835702ad4d960088250a6c7416419a536180520942949c025252601c29afc4c526154d76474890301c2242a9adc1c720e54d6608c80d6a6af1a3c36553558d521c329a9c55726a310bc399534f892a14529a6c02d257601723e0c0bf003e1f040b3534b9ece3e1c24e8d30a6930ac414d534785423f643275345823a046400b5343a2aa005a9a0c02101093b1e0168ec720050b5616a82d906d94cfe16a82d91fc923267f18fe70992232299ed06b011148ee010923aa677048c00b5339804e09423e0c7c10f36022299bc02d0119025601c84c5012904960138124a50f1a4494347058dce1c1299ac02120ee11ea999c6c10d7e191a998cfed1c314cbe016805ca65b012c24a532b805203fa994c0cb01fd478600e91e08eff11c43bf48739fc221ca94fc02902060404193929ea64f38647d18e73245a3aca992d15500ed4c8e01691c3a3861e52990c1e521ed4c7e15486550c3d4c760d9855ca6370ad487153198316147c0b15317833a4bc498ad0130a714c4e01c8486824b049408d8072a623008495e530f8e2e1542986c79f1141427e84f8088a61700e4242530983aa1572983c7030a79472628f91c8a60b218429e53038f862192980c47b10c214e297fc1d1013d4bf60e890f6a5f700640168fdf011e42e402d8417021a0b9412b88aca5f3052c97bc33901fd47ee05891faa5eb1e743d480850002023a979c3af053d4bc600f819d01054bbe0198484a5db062c975c02101054ba6238802109e2067404187950f321e6c3e9881f202246f68de847ea5cf09a485c52e5819a0ebc0ba47d98fb220da396c7330e5a0d5c33786da89fb17cc27e46c78d1a1b1a09fc10d03fa04fa971c39702ad4b860088252a5bf0b7c0ed80a2a5bb12b402188b6a5b71dd43b9869f09f94b6602480a08f0f1a3c09e87870d954b5e39f92d58822110a969c40f088503d61fc80f4a5a31d441be86cb20be110a967c6ef0e61437e28c90dea07f1e643cb881f207e11f2966c00101054abe23992ae9cbb067472e52cb8e461932964c42f0e694b1e8d285a4a58b00e404752c38fa6223430f503f80661e3c414805b00ba121c1bf903ea5831f643f8527fa4fe40ca2cac2730b2a21143eb5239803648e295fc019257b065c04152bba3861e3295cc4bf202214da81ac1a320694ade3be8798a56b077404f52b388c60c6a958c1b5011d4abe88185ff0ff54ab601992078032481a955c51f0ff14aa60bc8238a54f007c04252a583ee0bfa3f0cfe70fc142f60a590bca54713240e08092a5433f9c9475075a0ea11f294fc0cb06d94a7632a8a06876f1bc41db529b825a041294cc26906294a5e3c9805ca52b07a404f5293802a0412948c00700b11fde44a87f6a51f00e4262808e8ff720ac3fd50ed803a11ec02d84e921d94a362a7850309254a2e15f8092a017132c80552898df615b429f528786ee1b22942c821104a1c4c3c986f381ce001c02d44298de610a4397528390e220ea940c02d004648e48b991f8a4ff109c0ba51f9804647e2928c1c10ad2494293ed001248e1eac432527b913e1ea2880d10100e549e60d99032a4ef1e7c0445275824e145a7fcc5ff1ff102a601e80a8a4e704b403b514584fe4512938c797212d49be3cf9096a4db131c3e9526ba44a0222934c0bb04a20cb4072512185a64482933c1e903d60db28eec4e50a2940062b491dc815302a480052658f1e1e5c8485263819e143427352618fd60cc292fc35703dd49760dc852502c5496e2188312a40f063c9039238a4b3121c24484c10a11495e022804706d9440e2619102a28f078c8a3484d909a20ea81fc259207e21aa424c4d90a1213d44248850a383147c0da91c102c549560a59154a4a706cc0475251a48e082c927c7cd0f4d4936026836ca48f1324923524b836a12e625c808ea49302fc07352478382023a922c49b2479490e01c84c5036a05f4920c08f1fd2020a91fc02d00b548f60108591247748940415239826a016a91bc48720d2023a91ac5670a6d48ce2d785f8a46341ac8c1522f8e261e6a907c6a5241d48b60e38898a457488c7f6407b816201ea914c0cd002d1ac607f86b10201433e0ee90cea44f03344585225a0d611f2911c7a324431e5c042521f817e060c439521d890e486e15a859f0c914866415885ea42f1e7c4205215876a05d2909c4c91fbd4846134805ca403) (ReplayFast.packedGroup 6 0x11c424392b725d600ac3ce880d0a5a0eb2303c0b51ffd14b696e8c76875b30445fc8b8b190242dc01280cd2782124c61785b70a5a315c0d3850f075914b64ac8975188d0eb60668025063a4be41d6450f823e143c9e5448782f206840cb848725ba010c5fc90b7185d121e18e8b8517de301c6248c1d216e0094066900f25f245521a5d07121f20084238807f064a0c8c01c84c50efa4adc3d28179258a06cc604903317e1003e2da8625004211c403f832506462e4401c84c50ef24adc3ca8085001e12745ce400f864611c4192800f10521de440d87830cce0d2c334847b08fa121c29685a5108222043078606972316d45c8907121f211c403f831d17e22e1c63b8c09173a51b4066802d0022013495b81790342065c6258c21201e517a5c8cc77095232424bac0271fe12566152917e8b6b16d403f8471256e00b45ce85b500fe11c495b802b20e243e44ac8bf0875b0db41d6817492b300949148c088b6b43e403f81790342065c2da8499093612845f88959173a42dc6104959a0e20084238832506460054008802b0ef2206c4ac847f09d2041c080838912ea051ca374975802a0c745cc8b8317262e5c5ca900f249925660108471064a0c8c01587790f2a0214151858912b22e5c19f92e092b30054838831d0086010401f946f170a301c624900f22e916d60cb81a102f243e4010847100fe0c94191921d0b6a45b400a801100561de440d947108f516d62df847100fe0c94191831f17de2f9c5fe847d10361de40168b91095602cc9e0897512b216d4357859c97fb16445fe521d804211c403f8325064600e4262877d001e1e94414921ca2db065c0d0817920e20084238807f064a0c8ca359467005251cc5c9802d0ef21e543c6881b010a017423e82a322d942b615190aca8e703340cb81a102f20084238807f064a0c74191942328e24e5c40d8779005a2e0c5cb8b95067e403c82d80fea8e313a4083833f1895519e010847100fe0c941918b99180e00b406687790f1a206ca33546b804a51c46038c1d189203340a3946aa8e312ac85b9227180142de05990b6a8df11c40158043256e065c60e546d98ee22dc648507183164bb483891dea777009485b8147034609ec84c93baa8cb5194604546b867e03faa34c2cd2741519e01490eca8cb308446cc025028e23628efc3250642477a95bc3250646008495b92eaa06340c4323540f895e01ec148940f09ad518640d847c8b0b1614a305463864a0c7c00f819d01d151862f385eea8bf493482d92f6a8bb03349ed50f980420c9418f92f109e243e2918c02124624bc2a2dc33f2846416c99550f9833a43e43cc545988e2229aa2bc325063e515609a80e4a8a70c8418f81a10e060f528bfc321063e06548bf54518ed2420a8bfc43707a1403e0d2900e84f709ec039917f00e909ee020803f1fca09ec03c544f855e0eac1648298a89b15a428c9316a1b721943cf92f09fe302d47f850b7804a436a812c147216d403601c84c5204a4032a25c0271fe146662cf91990ab951268359188a88f16842ee5445823e124aa21c81b104a3f9c3c992faa88303bc00b543f805a491aa1ed20f0bf950ee28c853aa8731484383c78b11961c1aa1bc2a9111550d62508271252e3f42924c17b24914a6615a9298a26b006489a913b272150ce239851909821f4aa18c5190a7950be264928ca85b47e409e530b893a4c2a436c1c1099215a428c886ca85705cc0bb80cd036150a6264808ea52f4a5c4125413843601ca936c51924d94166a099059250d509e066816ea84b073c8d05423809a005aa10c19d03363452a0fc11f02a550761669176a27f05fc89f537f8a8a4dfaa0dc25d0c5a212a07dc4e101f550661c086c8a6af0e0c9ab46cf8702176c36753fd882a4ff2a0bc80120811e163738785066138ce719818b1aa9505634b8332a8271a44198476b8ed60e4480254118eba4df6348937ca81f08b418d540d8dce0e92a05c42d0e65502639f86e18dc21c6a991d3232121501e3508158a80b1fb4198464189961902a01c33f1b214b4634592d0a80310b496753b38a3e4ecc83880868dd71bac38d53ff83823aba932c019005a499402e53fd8dd6151c38d53fb895222da9fac6a527e94fe61c58344a7eb0e2c36e410f821e4fd29cfc4c5273d4fde405879aa7eb043406184b5011d4fce9f98e8903163bc29f9c17d032e3ab23dcc7b91c72063c74453f1a7e237bc0dc8e14a7e3071c0da8ef2a7df061c6b453ed85fe407c04453eb8606407c04353e98d460562834c72703be157a812d06922051406812850100f121b6436854ea7cf0fbc23553e5832e021a9f1c027066e0a1c12553e185fa0de417f53df80ae08229eec36d22420eac14c53db875e05ba061c0c3021a058a972c1a725c94dce0179372a7b30cfc014824aa7af00bc02c53d5866e0a24125535b89924d6a3f0c7e105f93fbe0c98feea77b10e49de4ea3809222d424981b30a06153a732cf6f1cca472475150bd804e42f2320c64120054f4e0218074a7a30ecc14c53cf8072440a9e6c0350376023a95dd2bb00b54f2e35884f902014f26008824e8c831ea444f8640a78f130c9c953c5804e45c29e1c4ab2783010c24a486d90da1eac04753bfa042021a9dec6ff07a54eee0e9822ea773012445b53b7834e43629dac27704954ece0c58162a763))) (q (q (ReplayFast.packedGroup 6 0x13e22fbc6890b3617daa75c6550bfe47e44489128a607539c98191c8a9d3027c00a80ff070a08baa73c51f09e2061c29c54e58676040aa71c52f08f5538636186bf0ac1537e15387030c45537616d91e6a9b745147f28078a68f1fe444d46d385b64d1c86845f786da452436985f6a9b31c0c0c6853aa9af044440c4401880e0a5c200522d804e053491654d5883e119aa69c47d11221882a68c0cb002d533e2ff926c8f931f2443a54cd8736059aa65c5ff09861f4a7fdc4ef09d63fea942c01d026a47e427881932509532615387032585531e134948ca98b25ac4ca94c388461ccaa60d37100b94d1e15893468ec3197c2b68760a97f06e42928550a97b16dc24b54bb89e23bc2a5ccef10e063b2aa5bc0cd03dd4d5e9ab85de8ec310fc37d8760a43b06cc0fd921ca96b448414d54b38b122e1290ed21d1f9952c62cf8494909b0e6c1e944f589b2213427a54af8bfe187a8c3c2a70e0606648c354ad81b61de2905c57f24161692a55c33b04a152a619d9360a94f04cc3d954a5908e220443554a385620cdc129529b841602ec94d54a18e221dba327c6bf0d820b6c327516b898645aaa4ac14b292945ae2d085910caa17fc23e8b850bba208c172916aa93f2254311549d88420fbc232549b8d061672a4cc3c51839521606880168d0b0c9c1284507800a4e7213bc3270cea1a142ce825082c302fc0b0412f81964caa08bc28704ee0db201dc0bd007604bc2838116a2db069c0ba510b81365214885916ca92f046c1b6549586764caa888c2a72221524e2138400a923209c881548f802e032c890545f8242517aa46c2b127b1522e15890d0a91311543b7516da2da07baa42c027007a07a404d9484a217009c01e809b2216451aa38c027050e51c28c9c2ff0366464aa43c2b123f55216885836ca9071c8c87a54818302007409a80bf23fd44a61539128a25707948958176a8ff11dc29e547d8db2005aa3dc2b525b151e6108885d0a7d51de44a91bea58717fc32a92c2a8eb10fc2b5820ea29309e48a45473875e0ac414c54718676092aa37d46f0605428e9cd8703214551be44787e2a003064c800546d819a069c995500189e2400297cc08125f151ae1d78402a8cf166c34454658db222c2a2fc42702da07baa2dc43f060543ce0cc85692736217487954578ada10ec1075453807a009c8505449807a0124258541b849a418c18d540f8026093a908c02b24224f22a04c1b123b606b29fbc02103164f049e5d01301114a560229294a783147c0c5853aa20b079488280a4a7770cfc0d493b588ae101a7a9c6c10d86012424b4e8782f206540c78e871ea6436472c44e189c213e29d9c08920d611ea3ded1f90f7a47229d5cc8709e22fca88fc147223d339e6738d07273351248fc53978d82125a989ce4103363b2a987c19720014c2e26192eea5f314943e952e3826a48e400380e4a58b1e643c88795104e13048a585c7272549e614091de880b0c9c1948404a4970cac194817487a302249fb83d0a45b0a1c038521d856a0c02906c1a724f1480e06681a700520cfc08351d3853e474c14d51fb80520cfc12951e783ba028a8efc3370499476e0668176a383424c8f351bb8d86049c1b6518387fe05ac2035163898e458a8bfc49b08f945b60a1911ea2c3065c91d514f8236054a87cc33f0499143e091850e84f702c413d50b585564eaa852c17b249541c60c091c0a0d300a4914505983164eca826c52524591f060c187c08f0f0e0c3c34fff897a46ea45fc655117d3fc603e90a48c0f12bc3034c818166503a624c01b28ad311e1559452987b13149854c1d86ee4162608c57920d1302600c9398980f009497c4c018096476a5fec4712405032619280c88f5b0c8c3d6423b864608ea3bdc3230ef5137e23a84de8ffb11d43fe4bf98046460a43dc31f10f52fbe2e0941a9733009c9da4b9788225022375c4c52625105620a86ea8b4f171c2d34b9585624bca5c9c11f25c52e460ea90b49717061c8b0486b8b8e21aa5c2d14f08f903d635580f48db31b0c82646a18d421b625c1c99912e21d444cd495988ae0c6a358d20d049919a624d91028ccf010c2558974890f483c2fb43ad804e01ca18ec79b25d5073e32a863e801f003c1d688210e26199c5f8400f875a206c7f1834b18120eb4412879f25d606840bc931110363f8c1a58fe7001e328426581cf057e024c0d991a10cd1073e24383ad104a1e7c97581a102f24c44238802100fe0c94191881b0ef200ac61080cd004a0c740a388d90d62468427c81d3039e19ec8fd8175075e30f2243c3ad104a1e7c97581a102f24c44238802100fe0c94191881b0ef200b401c8fe306960c745c98b9917062e545cb80cd201e121a3c1c28b00f114b62ff86150c7d0eb61d6800f1942008423890710f0625645c29397093214b25c3c043216d14b618e8b871812308405990b7277600ac2968c3e970b13a4a324959a0e230243c180cd00fe11c40cb92b700560eb401280168a5b01fc19283230a5918d631a85508f0743e45f846699802517460a466789e2518a2dac567261d14b63be87a520150eb61d68b9c890f00a4a2d43ada0e243e40078ca109960084238807f064a0c8c016877d256e2fc460487a502f206840478c4b036651721a5c18b23bd003e03f85b5001e0d2c1d684af095632021d6d07121f2) (ReplayFast.packedGroup 6 0x3d5262bcc5718b20a8c014807d22ae093c68c82691cd649949a687f90366057c8d08e9aaa8300a4141824aaa4f08cc22b82a303520cfc1fe93b5280f1bc4a4386a70e192f962ff86530c352f861558e010042121c1558bdf0b2211f441188950546115c0d4833f276a0ff437a88b7025f507409748b78bfe194430d412f86520cfc0d488b717ca0a0413a83ab025d2f7e5ef8be11c0a52340d4833f289e0a0413a812fa0b604bc1b646238cb61bf431152bb82f248f294dc02d247e42e40968269045e549c1885075805a4aea326c6bf0c9940fe68c81a11a71405e7ff861a9d0b0ce41b64e6b8f1e1e8c97d4487816e08cca0384870546320415582850bc20c547a882b50e1e50747358f4f0042194c26589931fbe186483a4e6b9a3a345432986fb132532a6193832907f9121ea038233050a553465495491cd634d48648795104e121c80b859f09521bac7c54e6b9a6a432499a87951d0a3f9c2658fdf056a33d6156831499530a142df82e30c4a32a467a8d35219240fc24385af1f1533d631285bf19ea43243bf903f0b1239ac919c4a9246539ae94d8e6a99eb550467a4ca9850a456c2578feb00f201049998ca91fc9553614285e1280e08cc171941d2a921c3caa686532a9555367a785bf0dfa34cc8648979207e12a47c4554b855a2522aa4c2ad1901551e0d194252a8b03348ba554399da55069cc8d2aaa670ab414f503f804240faa98c6530bfe54820ecc57703b154ae2bb84d6a80f0a142f0940705563802a94c14700f5548637e819b213d547e19d924caa270ab49e45407a80e37349cc8e12a8c3194ca57540784660a142f08e1d1c021bf4010807d08e2384c0d080890f2a1e6c80890df1c2a15dc81a84d71bbe12a428f8e0f2996507470d53e98b1245c287cc19b011140fe262903ea02f008483b847d2a261624a1e4e2da19244ec91f4d4388ae0acc7ef82b5062133fe25990c8890f1dfc2c4848726c12f8e15990f897671bf40c4909e8bc3115ca9942338bc208ca5d8c6bd0d7e1dd2456c6790b39182e9f195348bc3118ca9844b3899600b43ca87991fce1e440479003115a016a119d5412a3e12cc305859108c6008423e8823103622543c08fe3016e15ec5f185e105460aac18d8317046609a414082751c5a50745d98bb11a3a0b241b681d91bca350c0d281a919fe487c6794de5a8c208e22f0c0b70af6008423e88250f3e118c8648089231205e40c581a104721784a69941d0bfe33cc68e92e519fd178637a85e1280e1dda5f1c57b016e1644010847d10461e0444a846317c60a8c18d823304d250747168d3c97c71644010847d104a1e7c4118895219250745f185ff1a792f8e80b86511a7908ce2c8802108fa20943c9881b1fce00b402d923d00ba04b40bc82690466549c189460baa82182c15582a308c6008403e8471016e15ec18d831704d20a0413a82b517c62ebc5d68d19283a0b2469c8d4706da17fc0ec8d3f24da206c23e91f90b12521c6784be3805a499485c81790f1a08d47f395208c1755043054b59865a0ffa305c463016e15ec6978021219200b43ca87991fce1e4402d805d025a09a4a9445e18dea14d4299877727d22d62259c0b7283a550401084b30b2211f441187812a560a8c231831b062e09a414082750af637942ff860b17c62f942f082c90d8a0a7c1b6877503b247c26f2c4632a8212cc2c8802108fa208c44a8781283a54ac151831b04d215ec6f28e1aa8c3046c11a4e2d8bfe379632885e10c361b1437a87768967547caa0952b05560a8c231802100fa11c45ef8be11c0a02dc2bd941d08a2513c18d8e2d04ea17fc1b681d91c523884259926d28c107660ec8237023e1572259c5ff05563814151807d08e2162430c91fb1ba647e40ce84b310361f4c28f8b951bc9550624c953eaa57222ca954de78bfe381c5ca8de6a11b17fc328908caa57547c70b48b7a91a381a13ec5af116e4cb4a95827caa7f02dca9d553d8e064fdaa9dc57b09ad54e625784d6aa6f12b49e955359fca46aaa99c2b3063542d60d090b4aa630ab49d7552f8a561f4aa96c02d004217fc26586411fbe185483a48b78b5e22dc2fd932d009a1b541b6952b85a21c943265529846e0c64a93c1b3056a4cda456c10d082e0b04456501b8b5e406aa8fc0b708c6547aa92c2850635548e15a952183660232a8fc285055a0c6a8dec59b0b321a228d4c021033a13c48d491bd231154760cb9114a8eb05f40dc9474a37b12f43cd90110f32207c8de51158df6445294dd3991f01497692e81b9253518ee35b86b90c75546e24d8faaaa3339d477c92ad1f113a1674284f11f85545e67984f11a7951b619f946caa2b00f40558fea98ff3d4c63f5513804211f4a88c58926c14cf60c5933caa1f3f6486a550d8b4e2e5c31e550b8516009c25688b101de01daa84c197287715a4a1d550788fa54162c49486aa0709a4196824caa0317fc3289016a88f1644a23517f804216448bf54478042194424d9446a60f13c428c9306a9ff116c0d28232a96f032ca5b48af864622baa7ec19d0df6427aa7dc49d229552b6a56805aa9f3451c7e6438387061b32a7bc3270209181630285230fa549760be925c8c5307ec17f454d8c521532a7ac337073140868109390a9e70e141b654f18b121dfa7f5c0271fd553be26392f8a9670a9ca5954ed819e)) (q (ReplayFast.packedGroup 6 0x381e2ff85910ca22e126f4c463062d379e0d195449baf2ab456187451581375637e94609a970acc93c4c13893a3e225d9cd2d093a3e0a5c3c2cb062917866958487893a3e02007d167001d09ee22b90a6846750f4128400f8466003c24385e104f63e7c5c38d490b223eb25c3c97509323eb424d8e77170e3e2a4bacfad094234d213dc5e1016e121c00784990466135c2b2857717664ccc69b8f9f19823204141897500f60acc013915b002a086c1118f5104f605c438193f7182533067f98d34976702dc007849909ae15dc2f0848704662ecc66095491a6935268c4906b17f1330603e84711c3a3e9c7d990c9099614642ff9216976717841198f9e8bc350742f08487001e330437d8d491766194c32d951b1a66199c7c94bb3801e121c2f08cc10df6352405b849900422ecc141866700f2051c6a58591093646a47334d4b9f5639c42ff94fc97671bec0108d33176617fca7e909f031633b481a8cf89a9312847d590c9069e5182660ccc11a56199c68bcf9909363e02660c4a11f312fee5fd8cc10936348a660cd2f17f7128424e8f84976734cc5fd8d2c82bf0abc0af45e1a83a02dc007849909ae08cc14285e10e1e15dc24380212a92330468b8bb29983330486486fd13261e6c32990111f3a33147d24d378b5e46e499686472062144c33f87309a2f34cc0108653216a2fec68b4bb39a7a17fc3878d3d1a6e345432987170dfa54845d9909f16fe33bc67d817926a640ca680c4c90fa52fee2638bfa99e71beca304cc58342437a661cfad1a6a4b747c54bd985660c4a3ebc5530c8d182ea4f879c890f507405b84870b7e0a8c00784990fae009c1418975080a439c125807900821abc0a38345289e182a3ebc00f090e12842c882ab054608cc6998d131a6a19443eb8ced1a562fe44488bd8890f507424380b7055608cc7a8800f0932135c2bb8cc19c023d3c7a38cc11e91121e22b9527016e121c03e8e171ce23eac26584fb1f3213c40ce92e91216147c0d28eb0890f02dc2434cc189922fea25fc4bf197f404429e4caf850a02c40139536995b009c13d4c5d856a51ca5fdc6fb0bfe01f423885670a3249b495c888d08ee2f925f0c67f0e191f5e9dd81a908ae0cfca0383fc890f0a8ca92412f850a5232007c00f1116003c09784871ce24e647cc440585064f1206dc02100fa11c401690c91c5a1dfc99a879501b604e42c780df0ef2499412a877b0fae09ca007c12f090e08cc0078405283a0aac7a8923d17c239747ac4be18042164423e8823112a22dc308c6fb1e8d10161558e5b17fa3d52007c00f2576121c151944f046604bc308800f016e115c5f0860b0042164423e88250f26206c7f38823112a4a6c202460b804e0a0c8ab824b064e0d04456860a880b50742c882a300fa11c42028d3d1a9633cc32d8bd8880b115c05b8be1289e17fc26588b70fa61bd420293b508060cdc1d78bfb0df6147c6804bfb975633ec1b694ef1bca15dc69b400f88ae1844151812f090e08cc010941d289e003c23e881d016e2f845fd8fc9198a330465f8cc30996182c7358d488c17009c141860a97f7121c0978611001e4e8c1518457090e04bc30880b717c20084007847d104a1e4c40d8fe710462254a27941d25362fec5f293af1a8d2fee37a86fb080a4ed469c8cb1066e009c1419534801f0a8c2c49157001d2f7e8db91f8801f50741718bdf001e39fc5fe8fba801f00842658c5d001e00840418bfd0f2e33c45fd8e6a98bb34e46578cad18b312cc0414bdf97be2ff40c58b951c792f7e73c8183172a3ae25accbaf175a0db2308c2ab025e121c11980210c2237247028f510b22196c23e8823112a2f647014611854604bc119802108ae2f7c2c8847d1046206c41088951fc61c4c3088dd7283a38c445b86f518b205e40d28e271bd213c405f8b8b01d20e6c5ac4c5988ae100c1cd83af1c4e2e2c6f44bd98df6067480b461197be196c010859108fa206c7f18823112a0aac151812f08e2316430886fb25762f6262dd24d0a22125a5ecc6f5289e507422b93b50806101419b83af016e2f845ec8e251bc20db4a778de50aee387a62cd41d0c3622dc25e8de71baa54cc0c180bf29992f8613a815f858e0c42097c4870466057c097888b283a2f8262bc2832792316a5f0c77f17c20b8c010858918ae3f2465f8cc319fe3524141951318b5315e2c48c570dfa316262dc0b12049315e01482ad0042093c8ab826918ae421c6a34c57804217fca308653112e427c3cf90c9207d2f86a788623856647ea097c15f046600840978bdf0b2211f441188952a02507470386231c612f7e2438e16825f057c24380210772115c15981a9067e4ed41fe86f517be1644a6985ff025d057e243823305460aac5f095271ea2315ca0e8f511e8a4aec22e844b0042164423e80b71046225440d802902be3a6c62d8c5d1a3a051c14191aa82bf112c010859108fa02dc41287931046225440e881b005201f4238802d217248f4134815f18b63174125824f0686167433e91d322ee0334a1282c722e9057e0168fe70bfe132c45b87d322ba023c37d821d02be468474c4f458042164423e88250f26206c41188951ea24aec05b8fe725363a6c9d78d1c9d37209c45b86fb1a2a199c9e78f4498af0aac0108471283a3d6c2ff84cb0ca6315c2c4847d1046225430d8c598df6) (q (ReplayFast.packedGroup 6 0xa8c14293d8982b206c4128fe70f263052617c47d0b124dba60bc02127b209a49974c15a65e4a647ef4bab8cf613e2357c0db1c310f860c58cf881b7036c5d54161855a305206dc2a301b605841f08283004e02d4202824b0d5e417418d43e181b605841f082a3182b0a0c0138451080a092ca3886af0b3a19e433e91d305360334164934297cf009403a925500f10f860b080db001e0a4401383e1016a12bc30380790a5a010401f844d054611a4a7885fc88d30e5c0a9444d88a20c5418d841f089a11a25d7c2ad05920c5218cc36d059e0c645d6c4230c952eae45380da974f008491043e187c2036c0138291170f4fa43bf43e181b6009c14882a308a202d42578607062a0c6c2969471083e4552167c2cf07c12d6619594f682c3036c0b088a7a9e210123d4c1a720651ac62ba84d68a5b1b0435e85fa86d70dac1ae815288a30c9c125444583ca027a1fcc2c9088a0c421a0c4ab27a5058615180db001e02d40b083f90506009c202944f27c6092c19383410b3a19e434191ab22aa005c5ca935887f30a0c01380b5095e181c2288079007e054a1f0c2d106d9058606d82832919036e0b0888b07f200840b0859108fa206c41380db0556507468e83e1015e45e41658d110d6202821fcc3e1056645921f0c1610f52036c1f0852d2479058606d83f902c1188e2c4862287f302bc16582ad0146028414c8047008a109c1fc8281050a2d62358c02b22050fe61658cf487c31ea40b080db07c20fe491e43e18f5200840b0859108fa20943cf80db283a5234134931117562e9c69e8b87288e34920b0c0db1a5e05841f0452d832e063c67743f9832a065c68a43e1850a008415683f901121e6440f847d0b1245c41f0802909a21ac21fcc28501b6003c1fc819518290fe66838ce703425234681416181b6003c01082a305560fe42968bad175e34246718d19053251cc1cd8cfd02fa490c0da80831a4e1e545c38fe302c233c2296c2a3050a0c4c15580db001e0a64296923b0b12185430c915f049a0f6483181b1148d14b660a8d031a0e51cc67b43f98f520ad406d941d058e0b241fc8ce31a8e14b40cb8d388a5b17fc26582ab01b634645d78bad0042020c91d879d0f2a162430a889f1fce352c31f8fed01262d642cf8d270382316c69f43f9a83a0ad415580db050a305414282ab0546036c0108471010648ec453879d0f2a162430a8619113e3f9c8af824d2792545c296802101061e547f38bfd1a2a2f9c1fc4c15832e063c677948d1a292f9e2548cdf1fda348a296ccd91fda132c675852d095252c23d4c00f1a0a036e01080db0b7e3f4441287930f5202bc44582a30596028c05080110056011c0229211217209a4188824b0842136c35788ac970f513ca46827500525234140836d249a53423d4d1771fa2206c412879f0f2648f444582a305563f9c01082b5170e4afc84b817d0f52380c6e793d904d2017c096946d1bbd2e1e15a85911fa2206c4128793247a222c15182ab02f23f9c4118895001e2e1c5f38fdf099650747238bfd1e052f9e0078dc517fa37c25c3c2b5170e00b47ef90b9099609a49ec941d1da12e1e6f693d9067e50741838df7080e1bd445b47a9805a48fc0fa808c896700a4342804521dd036e8b380db09661ea470b802d240e39c23d4c00f1de912ce25980db0f52008404287990f221dfc2c486230f2a3f9c3ce880d05c63d2c70b8c95192206540168cff248e53047d58fa1065a4fd472e8fad0e4615d43ba876d08621bd41eb47d984d245c23d4c021001e0b8c6188c2f1bea33fca0e8f0681b712cc06d46b18b122524a0d86131299036e142877f0b1250741569171049a00a419683e122ce003c01080850f321e4425495190f5e0b8c06d8f451b9a2fd45f88cfe87c3162414282ad049a17f455986a50716184c3588ab507c20a7a06dc00f05c637bc06d8e408dd3159426b44db864e53ca259d1670dd2507426d82ab05460b8c01087a9010648ec3cc85890f221ebc80b87d924ca12cc1348e7f291a3d6a3ecce0523f6374a3d4c6e909b60aac1518197031e388473c802d032e00843d4826900ba1e3c40e847d0b1247ec7aa46e985460a1437480af170d1ba6142941d09b60a8c17180210dd2020c91d87990b121e443d7824f049a00a41968f451b9a12cc73a46e9850a136c15582a3032e063c37487a91cb20a8c15584db050a1ea40078b950f711ea60cb941d004200a49ec91710b1211f440d88251fce1e4c91f81f520e6132c7ac46e99b9e0a149ec8e02896717fc016802100fa11c495b80832476185425944dba2ce003c77a800f05560a1460a941d182e1ba426d93128dd300b400782e3004201f423892b7010648ec30a860f1df212ce3ce889f0966132c31d44dba83a003c77c800f09b60ad4a3987b889b7132c2ff802d001e0b8c010807d08e254b47ef8ec70d6e1e8c3d487a5103a1fe444f879108fa11ec26d86e92172164c2c7852d01be0dfc12c8be70fb209ca60bc00f1bdd0fe651883f9169d30560148021283a45c4a4685891bda3b4460a8c1708fa132ca215017826a405a812c2690499405e02f950325c53f2698588270f293e4e19691689e8b063c9714e9b8b124f22735c4590625397637e843b07ad396e38a91170e8a1d2c4c44e3d8cda19dc35f94a09c6307440bb4e25834a08ba70fc3290541) (ReplayFast.packedGroup 6 0x10ac11b53d1a76a40dc9e2d3b527894eee9e89037276a4eea9e8c7410e921cec59853cb8956010c24980b3004e135c2bb947c851f1a0c14753c58eaa2e029dac75b0e8a4ed29ddc7410e722cb29dac75116fd4e8e39c874316454e867cf8f6b09e239da9c2cf151e3e13c4725536f8bb23eb29acc3610d0e144a9a9c079045e4d36183838d29a94d0e3a08749155d33de0108cf70111476601091d908fd1f863f09002a4a3064c928530780ba4bee62c923ea4e349c43d152e7a61e065c93e886500024b8e3cf92bca577067c98352ad803652b2950c043092a161403a529b804211c403e851f0fa61e548b25299852e028a93cc5ff0caa44a293bc79722c949be0f2855ea30315e48c0525585524f943ce879b112a40448d784bd2a3948e61a793e4a44302b49c251eb8b02183437191eaa42f12649735215803202228f1c1b5251d4616043879d0f36225480891850c41176e2ed9286a3a71d44a4c51b78d7215fca5251b189f60334a4a8bab2356009c8aa922909f52eae3368baaa3571a1c33a84f8a35329245228743147946468c891a916421d245b751a98e8e1d7c59951918eb61d643a08b24a2fb046c08e809e9acb364c6ab81871ac945e639c896ea2eb396c4c6516f8bea40c41ca924ca01b126c806516d814210ac04f516989e213ec50551658316020a8afc4e50246035a8aec02d2851456e35186da925324cc49782ef12514566024849482df0ca419581d1034605ba8abc6750d0e0c9c19584f9020d43be9b98810a14f1a1c1b08c790a264da2034c32921a901960348065002d2586194829e83eb25840fe81f5144125864ea81f91341255e4ab8961077e25ba843c4bd0a7941ae7f492eaa0c70ab414c505da5421e52228c2ad05061142823c13517e540fe19591b0a0670cac01291b0a02f28a41df8a18874b1a5c373881510221fbc4008333074a03640ad81aa9f8f04041c481069eaf0124a3e93689eab1e549884f45a1663b3a768d26d0f293b3e3bb87730daa1c9c1b64ebb8dea42a26eac2ab1ba920d641a88369d33064c6cb433d867a166c1264e8da02614fa743ce072a020004a48888c9cff03340d64e5d84d24f62723c1e5014933de67b87989c771bec2b6853f24de219271ac1e50ab938ae15793a09c4b0e6c0bb4e05893a4ab26fbc1e502e137d60f291da9bd303348b64dd38a3e060488a4dcfa4ee225a33dc6fd0cf52f9637d8be49a97478c8e44d27875e06c2692c38104e5347640283a49a3745f42fc4d0b8a5611e2683cd9f093636b2228c02708a133de40f847e970f2e1c0d88170928f16844a34ce783063a62659c19719cd32a60e88e2498af38d40c481a11c7530c60d588fe985f52ec7204c17832e3a1a60ac5550a252e1e0bb817107ba0f8c18d4afd8cee411a453c38f02a51f6628c88988d5f2e1c6f881951c050f0619f8c2e85030f0445386af07820c543ec80db0502036c6988021010a1e6440f80b708fa1e4401691a32a951f6606d8d31005200840428799103e11f42c487910fb24cba463c02d247119ee21d83d2880b0a0c013916f0809188e2788f9a878f07542bb823487830f04683428199ee34c213ac28104ea0db21e0c3150b7e0f041518d1d02c10f0601486af01b60f041e38d3088970b249e843cf836a231c9ce43c7a47616241e343c185461abc1e083cf01b60ff61fe819503423c021fececf032e3d5a1e7c3cf0c4648ea1e7c33f0052036c01083cf182e1e3c40e847d0b12094a1e7cd0b032e34ea1e0c02905460c542df83c10506315caa084510686167433c8c3087830a8c35783fd01b60f04698923b0b1200a41e3c7d924c90f0606d83c11a76068468d43c181b63d3405b81790546036c01081a1079e0f1c1e08189196632d475d941d019a50947df92150996112c2c48c1508f9112e0668029049e094c13a834323221c4422583b315f90ff601480db0352115c9dd833f1a3a4f6465483fd04d209d4378867b1a623e6c066926503163aca33dc0b701fe041c35484f90e1a19ec2bd8de920b610ac11a4d1d85064f6268cc0430956124a688c36906b2054a684c01704c60db267bc02d01b633dc9038ef6862b0c54683c0db19ee33fe5fe8f9a99ef036c73940df81be11ea66cc043095642da65ec18b119132ee28e853a98b30dfc0168fdf011e095c62c4b87832e06846f64595804206849e586ff21bd0c5618a80db0b2a1abc7d4802501b6008414880b5095e0d04a948f871dee02147cd8795032e209c91d86eb0b1245622cac31501b600841718b87197632f47158d4519fe50747e3425584aa160c2ca4b87850a00a418a8b8698b3043420b9048986f2cec3aa8b0898630094058814719b10c5661883b901b600841718315197632f4715941d02c23f1c6a28c5903423ee218acc3107720a8c18a8025016a0a442578c810c0e14b403c8041007e113218acc31062a065467b4315862a33da5d7c6ff0a7d0c5661880db031206847118285054600a406d8021283a45c42c4847d103620947f38793062a30dc61a8d0b1e16132c97d43158052114405b8315175e0b1c75d8cb52a8d340e014828522e133de014828527d248ea18cd3330631339e0be8eba9863339c61880db1f5133d6780818b1d19256605b895899e306d49ce4ceb895a124a673c0db1e99050e0a191aa99b301c484c831a9863))))) (q (q (q (ReplayFast.packedGroup 6 0xeb40a390b7004a01e400a80ff070e455420f842b045d0eb66d4847109f6356c27888e5156e14dc95c860f10be207c5fc4095860a019c2bd806b1b6636bc0f88d831b521bec2bb8dab2796367c41682b502f2085c86f90f710c6216c6a6880d1fce01fc04a9433038e0a7c6b4839b03464bcc6ad8d911ffe4ef2182c0670af601ac6d98daf03e2360c32f93cb1b521bec41684cf01660eb420183050352341c3878b4e875b36a46d78db30df613ec6ad84f11e2e2d7a182c2230f0507c6033806b105a133c9e59549015235346d78d9f178a2f0415a8d071b5a0b346d882d1195901ae4168067099e15dc9e580b31bae01ac054800f19023e6c7d183050a3201e4a0381470446086c0b8932680d7375c41680670aee159403581f108060eb47cd8fa31ce614642cac4f1033a4c548c443ad80d607c42018dd7105a008403384cf0aee15ec2b293cb056a0eb42ca440380ce133c0598147216e00948ab840300f20054080842b01fe2eac1c391548b2b165478f8f291e42392c37d85191e3516562ca85a10f4516568228595033a462480a879d112a41322cacdcd1fda399a201c067099e15ec0598147216e00941179353002a42220f8cdd7105a008403385770af615949e582b502f2085c04490f70f3a1e543cd88951fce40440f88f19208a413480a853b0352068c37d894483e34cc47c3406b9bae20b403385770af601ac7cd8fb11f46165428c8f4d03e2085c0d481a521ee4c9a0f8c0670af63ec46eb882d1f3615dc7d185951e9a326c64f84cf03e2051c85b8025002a010401f8101180e0db48179355083e109420141f1a19e39ca035cdd700ce133c059806b00f2051c111822d03e2252449e8a0b85ee249a0f8c4fb1e3e4e14725819d141501ae6eb882d0042019c2bb857b279602cc78c806b0e1e07c24a2cf9f1ea254f475b41f180fa25249c8894d0cbe18243ca8f8b1f4e50cc7cf4125816643dc01e941280d7097c78c8dd700ce133c2bb857b27960ad4059909912c2049468b841f08a60b84999829f22aa07c41ef90b700d6179c4a4894d0c26251268bc2b51eee0a2c03541f18756412c32382e080d7140468b806b1292252c32f936e824b42649798067099e15dc059842b024a07c2867c19d22d1426603384cf075b02cc87b803d04360eb2826c4bd0a3246bc7d3501581121e543cd8fe720224054822cf811fda384a80ac5390a761bec9d04f77828e06a41174f199bae20b403385770af6159478f8f291e42146437d859527ee3c6c7898e9125ca392a6ebc82d00ce133c9e580b30546320478c82a9055631146208dd71e253c661518c9f19363c941528f4d1baf0a7c01390e707564554039807504be3f92640c0a91902003ca0d8280905b3d9c6ca8f191e2a20b415182ab1e760a0c4ac482d9e323c54033857b1ed63d9c7b086fb0aee3d8c28c882d1eca196c6318d9518ce133c05985010aca3c6c7308147216e01e401f9099060a0a348228dd69e37067480a91889e33019c6ca882d0af602cc7b382a91ed63d8437d8f650cb625244c98f1785621c3a444c8891eee3df43308f189113222478b865b1e35222632f865d1ef120b67b3882d00ce133c2bb857b01663dac7b18d951ec2146426088891e2a54a403d80a905223204730822304363824a0382a302e2413474e488980fa1bec6318c6708e60aa49618f6905164cfc03c482da7963d722d0c79727210f7628a86830b750b369e7882d024109de04a939526bd048632885a10bfe130c31f40678166135c25784992796019c05481211b2a367c6d48daf1a9a36b416685190a3e36ac13b8d68859b02a46a68039098a01fc95782cd1b6109de81a81d51ab615748fc85031036209c9af412181520a047b38e091eca3d847ae81210a32147c7b18e9d206a0754730855d0a064d7c414879723120a8c15592f31e7504860548e090072131403e92af059a3da2033c0b309ae12bc24c93cb056a019c7918f151e4a360c78e8f1f08e2008403e917f10363f9c41381211bf602549af81b30a0615747908519038e151474891a1270a392c0ce93008243433c790851929960b6c79340678166135c25784992796019c09090cf25fa447c87b81b304ee22241ee8e6d1f364fa47cb48899ece0aa43ec43dd80420f747398e671ce238e4154933d22fd0f769cc87bd05523aca13bcd951b5235a43de8d5a8243345c0908d951b5e36b432e83dd028e09da1eec0271b5e36546d6865d17824f4c038803f07ba09de27d8d5b09e225f2090c2b5004e04840a3807127a609dc01f83dd804e01c402082e126660b5419d929304a20bee44486ad0d0613e2090c06b28863d9a035c2a900d638247ae8e6123fa4622035c2a92732222c73840678166135c033806b00de097c85093d305f60b849998117002e048406880cb046e08c40d783ef07ba0a7a17dc0b309ae01bc9e9806b00ce4284257849927960ad487b81d7289e5184a23944f05f6319c08b42fb84d20bec64b811685f7008432e859108fa208c41287e70f3e0bec0448431255151866ca8d9f1b5e36b474382db1b61513ea278bc5022d513e1549447993e045aa21cbfd1ce550a6707849b1c2d345e78f8f611b523e6c7cc8d17286d506e7c3849b1f51501e009801500e94fa675682a920f91a1e34385148fb336547308f611ec61f6474e53d3883e) (ReplayFast.packedGroup 6 0x3c4ca1b8f4ca3d7154415a87150c95474602184ad00ed471e80d8f4e983f0aa477b4bcda91a032c08b43b187620252526cbcd1ea6307a521ca43144e28ac3a18a209487290c526874b147d290e3a2875d148546a634991eaa30b45b40f75181805a47428aec04d0b6e12523d0c02d265e1e848055077a68a054a82bc12d01d53d0624d80da9d330a2ca464e558e06475a680c07f1a0138fe47e891392260bdc4834e318052523a716c219229d35ae01486a49acf10ac8e34d658856525a6a8c697078a0cc2352c6a527f104a6094933a9a4b219c3f843b787ce0eda68ac101020a0cfc0d6427f84fe010401f94da84ff01cc03a827f1fc933ee231918099eb127418a4c41893a4e4a4b0cc4112c121b6281886c99cf02bc45a93690aaa135a620c2ad188121062ff84cb108133560bd891299670a14126445188a2310262bc32906564dda616cfe922b9303e194832b1c612de625780b32a552dde87393d116692dd600c90a8916722cc8644b7389420a025a5c52919012d1e0108e069673006459c8084968743241a78ff88fc30afc26587e0967344eca7d4b3787f608e2525c02922ad258e640879492bf257c1dd8962931326244c5873913192306010907708fd1fce4608a3f0fe628f2460c8c114961d4c52248c18eb2230249cc73912712a4e39d8a4c8617107c185846c930b108c398476788461d9c23647b9930a35c474c8d5882f71ee45498d6b1aba05ec6bb45d59ace365c0c38d588a6b14d42ea4a939526415c6a94a93832606046a84a4f830e358a29aca4f0a6a14c459f4a4f967214cc59b4985930a398c0c78ed6930b065c0ce8e3e92ff32cc67a40eb803e03aa2a5c54b25711b866ad93ef1b5103ae0ce92f1245e03aa2a3c54708361b82492c04f02ad247e48b89190e722452363c8bd0d8d172e2e185ca82bb07e40ae8e888a9705e4616897e89b733ec66a81891a290d162a58345124a150c48f43458a8a151c4c24263883e098c26d40ef871203bc1a24a47809a52f24c1ca2f0e9a1ce452448c18e9e291a3f9c74d0fe51a3e0d08189181d06160c2868f18ae0674673468f830a35921c0c2571a4a0e0434788c09243067472a454b931a260c2a5892094831af435f876c946b28d47a08f4c946b1bfc37e8f6e945f291c5258741149d28b68d487f30ea61cec52147f394961d6452045d5945a28d42978a2e8b87170c2ea8b4b0b9e2d220c2ca93030a35440c68d5c830b06143f94a938336315a2ecc73915250d161a2867301ad17360cd8e628b972d0c2e58b730bb22dd22e5c5cd0b962dda5a1cb47168617245a245d58ba217545bc4c55803238b2616c5350a6625ea60cc2ab0e0646125ddcc1917722f1c0cc8bba9833306462a8195185930660cb81a118314b16023809ea57325fc486852f121525fe48b897f0a62262a957c62d241503e607c9440a5530074264926517fa020c3cc87910f2a3f9c00c92fa90cb4b8c432527d832649f286fc6fb21bd21b6016886ca51b3f9c98e808ea5171eaca1f527f9fd2491a911c0212446491a912d2c52475189e3139392a1f7007491290c8821300e4262810892074afc0cb90fa8d1b07044474243922a090c487868d0d95090e48a891304861b3c47e4243922a090c9be89028d931a342e786c8a4ef13c498b52698042068493551fda90e51cc06b4dcf8042373ca8051f38942036a6b0c8b51ac2027a8eed3f11d124ffc6ef4a9f95361d0454f456b8ada15ac7cb45178d0619c427c448f8db2005c24781290a2d474600e9434a34b00648e886ea9e2f13240cb8f16a2d302b497f48c982fa23243ca936aa27b10842334fe1a43e3f849ad511f80fa146426492e8a23713c4a2642df85be0292271c4e302e9419e8b2818b26f5417e82582a09107220c45242e584ae0b9413946c78b9e1b1a2f1c5e323d9410621691f28bcb17948f64abf8826410255dc5691e8d2ae63a48b708c232ae43088f4c95731bf488d43b5876a0a8252ec69120ce4a1a52dc44120be4a1a52cca591572296c2a58abe94b32aec52c854314b92aee2a28547157540de8739037276a2cba72cc197031e3962873c7152775433e3a293a29d0f126c74343f9855e0fe20dec215293900ee0de803a917f132c45f50bb819a49fa19ec289067942de25795148d47029c88f44e18d461382091c12323b902462628090a133164c8d25089810242ea379c01b0de541360099268986f30dc59f5045a4ee1e8a80ac49b05013ffe277920a9e33033493f91b09e2f4a344368795259939a601c87230213192c32382b50b3e0422724c2b5217d375e7f492be9b8312a426b4d8d899201fc7f387d30012491a68bc2dd25be4702685c5751e9132b62ff84c7039d320623994ca96cb079c1d991da882f010c7f541c988fa218429d4131882e0dfc12b813103911fde2ff87f71ff12d862ff931e963712749cf49459036209c33448e589ae12645fe488f89964a2a42fc4a1227920b609381768b430abca3445378b2217fc238888f103a1fe468588b6880702cc257953a875b1bec182c7031ea108be734865f1c9107c60f8822f16361d545b2422f8e761d2458c41f196be2c5c39f8b60812b0ac414f406b9b7e363432a8dc080cf20b403384cf0aee15ec2b293cb016601ac5e08bc51b3e36a46d78db31b561bec260851903e2360c32f8305012a)) (q (ReplayFast.packedGroup 6 0xe8aa52cd2702ed02463cb809090e700e443954a1903647e294fd4e5253d0586141948d02c1527e0228e30a93b0ebc8955499826a356a42ac1351b99169612e881910aa1692a4bd1331e5210ec789549586b23422a48c73f1329523e25e861e8e0f10fc38344838d721aec24154858dfe262aa3ec1351cd92ebe0cc8baea26710dc899524fa49e0dca955c081255551a67f1800702cd51861598e6aa8af192c04d855e969742a45a58794a8ab062c744440587560b5c14e4311880a0c42a27d39f10354c1606594b488f34c1423c487390e6480229cc4f10a711936360864ca88f10e4181520b8d32482aa21c019003a35c28a6c1a12299509e3a78a8aa083191482043258346509a191c323064a1de2a20c42d0c8a40ea814c2610bce40a2a1acd1f01523822a0dc1c70992062c92041f7983e4d020fac1f503fe07ec0fb89a4a21b1ab4886489d8a3e2272a0bc7370af91ff639f8745132d141628287fca82b00e42629071000a490a960c47701b547de2168d08a3c71d8c81d45e384ca178a455c37b258222aa840c17d23ee478a6b6cd6d02fa42026b6cd6d1d11504e1fa86a49f7719748934225844a3eea9dac19727694ffe77b8fa3038238627ddc3ef03613ee67dd8fb91e5e195c7df4fbb9f763cb43288f309f77195432e8fbaa7f3188c73950fd86b643f29fbcd3127e33bdc09a8e729eb7197432a8f5aa7c70afc915c02124554f168a285fca6fb0ee460e531d85de4c729b1c359070e4502969c1ff25a53ff61538ef6845b08b47fe526b804249aa8cec69126c50e8e205919d07454d8e1bb936326f94dd60ea855ea203013c25843a38dce102c1de83a288830de420583bd0881316e1b08c5a982f07cc60b4125824a4402917c01d26e93f6e1c98fda81c71a74071425786f2095a092c125245d49763a493c49c5b007c9f14599804211f22a3c73d0a8d161e2cc85868f630e5c3d84767871e38b208cc3910ecd03be08c80eea21705f492e409180320242351c6a322150e961df83a49d9f2ec47674e69898a39a29f7c14929d142662ff9098a7d7007ca7e44b3808e12ca62dc35b18b54ade23892b6a28314b48a053e980365152202c2ad08094f8e15595309c7b1af471e4605898e18129e9c0432a150dce0cc945685cb0dcc17253d1838e3a221ecc41d070a0f6423353cb8aaa07ba9ddc87f10d54e561fd93949e231a7c377870c975b107c5d645d59aa61752764d3bb1e2210fc76453bb887210ec7614d5186e235429dac1c124810c1e1c68306a493539c92481fd23914e8e28f8c80a44700e49114ec780323b1a9d0c2610b794e561f3829e94b70dc452d45c7a4ca46942e3923aa6f709c43d05377a34e0aa47f490c8a6df483c08251c38d4e167283dc021054a470c0424247848e005a80bc35b20f533ae0218cea9437405c1dd83c5143538de0d281d502e5357608194ed01fd355e01c86689aa7060c71b8e6297d306740cb8be88323354c6ab8195033206446ae53538a3206748eb50dba1b614f299fd30517f1282e5058948a67b47b41284973840e25ca810c2db24ad1f8632a82a90fc20afc0009020a4ff49fc84b533b80da423a971c39325c5293e0c18a4f1b094c4e21882f71251396615893e29aa74c4c6ab8d53033e35da378c6f10e2135566aa81931b09355e99d8e591aae364a99dd3131add4cc601f9484a64f108420f80a2a5830434957c40f0fe90c1e20f830708d90b9634b833125820b927e7c25d255d34961988d251f9d0cd606c833488831d5417b8440982b049c60a48838b82220a98fc11d1e2501961c9934500ca05520b5c16b084e0eda186c38d061a119a98ec40d0881220e3168bef1106198a42bd31d263d0d4e35d835310ae142a370c6e10667060c1995257a4ae029298fc375282908ae1158ffca63b505c3f543e9870a0fa423353178d8209941b652ff8c8e099432552fb961e2d3c1de8b009aaf064c0cc8d56975f15b45d752e9886e06549f552e384be3592968c02127214a865b38b690ea22c7a91acfe70bfe1f4c004900aa45f02cc26b51c7893a0a028b9c6c30d821242856d17310bd2dc69c88fe920152dbe5b78b710ea22c920c1c183033a3ab2199ce6d031638e2071c0e306653f6e08d842f1fb53a8e25592a099cf307c3bf4c4d883a107c1504abb870a0e341284a5d86ee2972349c8212022208c44a819f0e0614f425e861a84e7146437d923484af095c17582728cd71034968454f8d261b8c2c0866a889b1464680411d9e763d3422680af016a364470082811a2647cc24e8f4b1e8604748e3444d889a3d247a68f3b1b22036c24c800f1d9631446268f471576065c98885190f2a1e6c7f3883d2022437c7a8854f1c0202a468991f3093a3d2c7a18ea304fa131c7a7454f899250fc0e0854f1a264a3c2818d191e8511367a68f3b1b22036c24c844d1a2647cc24e8f4b1e86339c6e08e01023a3d3c2d787d72371113679d8d911e9a003c76580db09323d1c988879b20221e7444a81970152380408e8f4f09ae15d47a8951d0c224a2425e8477215a188208ecf3b1b2231449718d13245e02d40138283095e3fac3c18f4d023a010400782ad08994b8e2658d91259a1e8c3cb8f4d1e8e003c95f8ecaa59b463c7ef52b985523fe444688971fce1e7c8058001272148be7a586671e86022c79d90150936) (ReplayFast.packedGroup 6 0x41463389050a84315e4a105397850a51823dfc457272d141e3cb87bf0a0e4af2157c2af25e551ae0d2946aa29b0aac8a64fef83663fba6c6c5191b1953e619e8688912f195493c82bf112e1fa488851299fe212f48a650878e061e743cd88952022421c89454f3985a43e2a48c8b10766457aa3ac027022e01c298ac51f03164c549765423854a0aa47a6538d85522302077c0ef2999444e8898e02a67f0aa46168084a6733fa444751c99122537a523ca470db2508a616c79d185a1e525a0c4391681448e1529123010d32fe907933897170b549a447b7a71a2fe21bac19d0df646249f5879b097a32fa09fc591267d03a628f80bf23922e2c29e80e701d22afc1ba88050f6e04fa7a2cbb11e89517e1588ab6a8430754a7f53cf88a6111c1b653bd8af224829d9c47125da147c3cf8840a7630db436a93c49243116c49053a1804e47429cbc1d52717069411a53638b2249aa305c65d0b22182a490c14726c5173649085cd1e7924860d08920a703407c17c51d5893647e48ea93cea0bb417404351a3a34618829b1c1a904714c4e7628d0d026a392a974c65121694a9e09a8e60985b1f9c44f8fe7185943e615492a6811f43e404752b7a8be0a828e8c28b23a149d659c82ed2455496e95d886123f12ae62388ab9234d1a36238868ca13316445fc468d95721a32049c7a3012515262a49098a49313249244d018f2a1e6c68090110c1a50c2924c01929e533560d58cd48a9322fc2a4888e9ac349d46b051e98eee41043ba514d83424ec48a64ed18bfe3b428c8c519032e15a49c051178bea4e842fe503780324e2a616c2a90caa17fc15f84cb25721f8480588bf119a223c9f0863f04b2169c01a841b23d12c8e2c984eb0c0646da55cc7ab1081182e01082a90c164e42327c64f15722c8a256d47520aa4daa20bc4ad082d2df615a925a96830a948919340958330b486446ff8dfe445a556cac10e8a2ab2524d191206e29243ae874b16f9292681b9191165e1d0c595496b834a05ca4a9cb3b16121d245a04951948a292451249299252254c989895092a725ac1758952a46b2d345a88739169d46c658791b115e544365878757169d2cf63ad8b3ca1d33d4ca7c453b8a3a14ea674c2a521d12f361538bcc97bf50846744a1b87164d8a50bc08117bd1b0e3a98a1a8c9f1d5450b43cd8d864432034c0690c9d0b961e682e48d4701f495b442b88561a8a878ca4121e145d6011924889eb1aec27a509980fe48d268ac0291a293fee35d8ffa8b8f127c2e34d258d363492810c2a525d12f7e2388bde946b1ae484c48578e6e28d2327c64f20410efe1df8856908301fc4204fcf8b823f3a4c1c6c51305089e113822300f14496339851492a30bb44a851178342475a6f3c75916212d9e1c2824c964b2d9c6f38b68932f30bc76a496d964a25b43aa875b132d25b64b6874d12dd28463a98a109cb7449439e874f1539266688b8e5b22ea1d744cc52a1a5424e5c522875d14494e5e3af93bca54328fc51e875b144145e64c889950e72264a5b5cb6b16d21cfc58f513d92d652444c950cf8026092a6f3c73916d52e0e25090fa96db009c143838900e1255e4ab8b6d0eb61d244cc4b6d93221d144ca4b25932626443a8896a94231d643af8b30941b2d4c3ac8b4e93ff27fc5128a0705d628424ffc9ff05de0bb450049ff93fe0bdc5064b21a5422c845b6875b16452c863aa87530e9a2c8250dc75f0e8e2cd250bc73b0ea62c92509ca1b1426285c1de8a148ffb2e0c3fe917912d908c6118913d047124e649b89391269176689285d9151d257e01093b292ab25544af42df80520334a118de683c7078c16f4b6f96de433c5b6873f16414976361939692bf3d4472d8b8292af25ac4b6874112e125564ab895f077a0f144aa50e7885e10ac32550398e4615e43ba5037a32240e45b38745163d2dde8738b77206e49743a68b32aa072cfc3a68b3c9e3303340148f19020d53f625091f8a9ef04d472f5251826a00b492848ab83f622aa712c42f259d0dce37f8373087606cc71283d2a9e700b49da5185a30a027a0a1c14306d94f465fc88610a714cfe278933ea65300a419f81a902824ca28d8c3c5169d376e0d0818b1bb529263a28a4891b323640d191a103a646c20a1c025028501ee7f2807aa77b1d6451350f983824f4237bc01f21f114ee2b686f70a754966a1687b510fe40f44359258864b07441925145a28a2f9a874c1a12779077e0ef90e8a9e310fc2b6820ea9df0ee40d854eda2ca4af474454e989362ff2a72c43f0ada2c7a123c0f1048d536e5b384d51699511e3309446a53f4fe47b34e7f8052041473f929ea9b336a46ca84f11ab54a5e39185750abd33be00e929708f933a667481a119dd136e67c818b09b5535615582a91e250c46156831084f70a0c13d54d383423cea887c1891bc139ee19f81a926551a9685793390d4a17f25e6c6fd221d09ee058827a9733065c0c78e7a8757009c914412b867e00a415880951cb24d245cc83ab05aa359c8aa8bcd268a04a409554d1a8e635a2965c5b12595334628f94d8999f333c5ca8cd0a99b004c12854cb9e92372481a8ddaa96352c470952b3a5b64acaa60ceb11c563d2aa5ec6bb091552ee71581b0a96b2e540c15199a3321922a58c0a91a55189e2398626a95b543c87a46278fa6209c31343a3877a))) (q (q (ReplayFast.packedGroup 6 0x39647a652698086497468c84ab004e4b7481c941d090249a497a92d10f3a2254a328511212a4bdc5f98e710b221974a6f8e591cad4bde96887990f5e1e547f38021004e13c40ce92310b22324c77a925519862e1c3958007022e49ce93980e6a5eb392c7918ec5270a063c2c891d8a4d33c7c7788e6d004e12ac0218d19124614448ae925d25ba063c719903f022e0db472c8f9900ee0e3c7a381b10cba10dc5125039a83a334c6d48d951b5e010c92e8d1925ba009c6c18bc11b5a356c93685910cba008c23f86931b2204a472c486190c24a22719c2d929220a82147c0b32a6a0a3a384c7091c6522fe0598147117d3a3e8a493a897c319cc5f045f79fea17da231c01922ca41b47474159816e15dc9c484632072056424690e6a437432c3e051a3a06243c28abc4a90a2619fc33991b926b24fec0258011002a45cc8ae85af22ae42fc69b90310c8e47dc878905b23461c428abc57b1f1d413ea9e823887833974412801d005a01743c7879721920a8c1e094229cbb00743cf879321924cbc1518e5d2845293e00e802d0f3e1e4c86493af25d60174151826927b239345ca8a4e96b313145ac503988c6544c2f4903896b309dc90d8c40843f455c10f8b5884eb1a9c82741d98aee430c05b84570566076413a4fe580ce192273dc0b31cf53dde014932917153136626951483bf02cc02184ab24ba47348ae903f27ea077c7f24e7b88060f720efc57703bd111e0a3802903524ca419f8e7b22ae040c6ae801517561aa4a3a844729263dda925c0b709521f5ca9f8d36a34706a497b4b8b85624f545c550f9803241b4138913b265d396672c8b8aa10353549348f12933b1bec32d861a8637006438191a31fe10c5e05a953885a307d44ce90f913f509d618b831b05a209d27c7c4a91a6d2136381884c9d7b36dc8a78ebd21023e3a8e6c4ab2399453e7df82a91b6d43e6096820713f9439e39185752396157c8708127233d12362ba848d09ad1cae39584d321ce157a603c1ad227e241a491d4651a3112363918575091a191a48ec095065204aa42ec1811ba62174a78450f819a069c9258c070a1d1f5e25485af23721f5c26b45b7903a541a287c0252786346436085b70a1e42ec1b6491b9246246c17b891c93fb26c4534820113f92e1e2ba872321c6548c2af4553887e1beca3c428d816a12ac68c91730682135c2888553051a0b3c32548a1a29e4c923c1c1b3170d0f7639185750abe135c97f91cb0956191c09383dc8d1b222c5ca94d486330a14919403f850602d42578feb0f06010401f814b06310da60cb8d5485c303345b282e106d25252321c5190d1903960c7801f057e132c32a82a921f22dc44508799000e190c3d780e5063e53ca952cd1105c20d941ab81529143226c450889f0f2e1fa497a92a5010d52ee15f8c1f1165375e6eb91a6a19f0cdc8674d218bc2348296bc3e702ed4ac6a5d8170a0ff02ec0b84161850602d483f8160935306c40c8870f134e26a43298304889700a4156824b2452112ca8f507f895e14b40a14469816a199c141802708d1342e6858f5082870a0c0a14be7a5561e8c95843f987f22f9a234c4af08d10a3e0138417051d251601c8944917f12bc3c1428f8956010c68c93c306820a3c039461f857e17fc32a88bf0c3e4f8417f92d720fe2e5a0e7c5ff039d551e2df83152a8b12649c440e9830e03a22a6c5690a991526265854891570434455408f8992023a8b5c49b22d54c4e027931298b70d9462d554182b605ea1b9c19906e525563b889548857514c215530586564c128bac4f122e954d605984ab2a554ebea6a90c888bb521ca1142c984ea45c2163c27b05660a0c05882c7059254d422e93aea763068c11a4d0f8aea157c39393b08227044c3bc41d383a609fa5d4d53b1e512e966878d3b17522e9499f42778f4620a413b51a5852e05da319c473099601fc28f818b22ca46943ca8fe70fa618cc7ef553d825a06cc00c9074aa6f0aac044537b803a12849bd5533a54e01629facd19091e4f0a93dcc5b06d945de9fa846f049529e69a281568bdf2b8453c82f7159d048615f88cd24f60482147c28f0bdd45561d5844b22a9050e156947122ee0b241638142aa5312bca9455319a0a4506771849d1da911a63038079008200fc2349140aa5b334c6ca849d1b3d549e68284a11da91536238807d262215343ca53d3983e3b12959c589290e4fe28e8c1b5248133ee15f888f03fe0bfa657c02723a232bc14182ad0496057c1c4907680f7115c14880b100f52cde01382d31cb2359a385c25d0f9d057e1418027055a4f4c125407b87f2057c03d415988ae33ec81c8b370e16056259bd2b308ae33ec2bc8b36aa4b46c45a9875b16254ace23187230af24aca188c283062154868fd858527b1546e0f582d71f9915267f3854880c31bd4030551980ae23a23d0c2710f41123624691caaa2f39d409a8ef88f43006c3d045138b5e46e49968512aa2b2aec2335253802a00ac9298170a6734dac0da9338a7df027c00893eea327464c104526d9ab613c46d446438d6e1ae4321454d907a1532831c39b20c5153628c854d24d9544e3918646aa1f1ec43bb52a983424aa2a85c2691f2547de35f91f6a9ff356c81a8d68a9f30ec415894f927b91bde15586f6905b1b6441685129c671c843b94a4f949e38caa30c0571519) (ReplayFast.packedGroup 6 0x1c9624e91f9103616ae4138c3d0a061314016928c8b4b0c640ef8da90b4a15dc9c4924b0932367c8fc881b103a209c5ac45a589e20b8c4b0804f09f635d45e28151026a4a0447b84992a5a09f46d984d30ada278a098d28f1fda48fc098932e8753367c24e84c5003a04d446390750f1e1e340dd881d1fce209c23e847b1fda30f4620858f0b490c6618c8e6f0632077c00e802d09920ea46ad8725276a323c2d58e51149f3f442508a4f1049323e8f9800f1c891c9673c91f3230239322d5d1811ce10ea6264831903be007401683a90b564ed43748e4b27220aa43ca88b3056a42fc58d8e668b570c6473643a99ab60c660ef83a90b560c6439292310b223e82469c53f0a7a15c428e851b25051c967da91f323023caa18cc1df0b560ea402788d309e248c45fe858909320c647908c8d191e2ecc45385af24663e9c99691490e4a42c2453c2a9114d0c665fe92310b12013c18c8bb291a70ea47cb4783a3023e822a9c56d0aa51a3625092848b5736ac1d4c1df005a0ea47f0927f223e16ac3c185131e5a3a4c250868c8f0747cc0078efe8b570ea40ef911f005a49fc26487831e3e0aa411988b31c9216aa3c1c00f1de1174676291811de9144e8c08f988753144c0ef8da90752360c8c08dac875336b425083a88a271e0c0ef8da917822f142e88d9f0b5e4fec254915d0a263e3c9969031002219cc33f857b21e22e2c388478383be36a49288d748ba312749cf94a08753496c1d4811d0b4235a22d8c49d1b410ea60e387bc86eb128491e4233803a4e443cc87910f2a209c7f382a9005a01fc262922b251e30f415d82b7022a00742388323104e0aa424e8b3921f64cd424192ad04de234a0efc2331a3e08cc698823303be0dd41d485b11a4600849c8879d101a0aa491582b51a560a849a490e30736344c6748d348b6308cca0e8d0c87530dd411983a919da174469643a986ea08cc0ef8d231a1a33b400780391a5a49fc682437599a608ce1198f67283a077c11985b10f063d746328c611cc23c5476a8f61003e0aa4059819d27221e743ca880d1fce3fb415a82bb109a3dac32f837527d613b427984bd0c02180c41c921b100a3a741d48b95179a3cea426d53b09324e7a3c1c2331b2916c66ca8f5d1cc23c5401c909724fe1e547b18fe71fda3d8415a925521c63daa273cf49054209ce21b884c8467077c2d8823309ce1e0c7338e4b1ce6390496882a90f3a1e543cc879b112a207c808917f1ce2100c5bc939f1cee39bc736827308ee46fa3c1c4e70f06399a5d7c4c9038215a428c91eb25451e0e7258e730552488c9158e6f056a438c73692551ced139e27386e99ce6003c72044e79cce07cc0458281093202d401084c5007240549218e6d1ce238e40cb82912482501c3c142338b62077ca0e823309ce3e1c78e8ee3055216ac7c18b791f0a16446a48f808b574b442388f81033a2eba273c4e71dee02cc2d58fa316f23e6ca748fa88b573e6c5fe851909321ba493b44e7a83a139c2d592d1055248ac3cc82b5103e45fc6808b791cf63e647d684f1114d34061548ef1185e438c4538efa8b573c7c76294e916f23c8a273d41d0b564b44154922b056a139c370819d033651cc7a344e78f32207c8bf847109ce34047cc8baf1f413406201905f0c95139e2388ef3185e3bc427391d88b5711c478f93851e4206742d54baf89e2139c91845aba4624bc4273c5191a0108ce0ef85b1283a08cc7c390970f3640443cc87af0f2a3f9c0c780211e3a3e042788bfd2462400492a84990b223e0c7c58f85170e009c145802b000e49ca119c5b1212e1e6c80887951fce07cca0e80210116490c7f6928f056a08cc9ff8eb328e63d348718f9b0c462ebc7d84233a12e1e547f38fed056a063c92284e704663c8c8718f9924aa3eb2119c021248600e484b87951fce063c25785ab246216245c38027051608ca2d5cfe71fda0ad40f98ead21c651cc81081b1292e11ac269890689cf063c92290970f2a3f9c7f682b5007249fc94784c5104e07cc0458fa123ba3c84257864b0c9213ec7cb859f0b5648c492a848b0b123e9c28184e705160a8482186d10bf932fe0078ee28bf3162468d45b183be356ca0e802309f636a46cf8d831b5e49b42d88d0708f6206c41386eb0b3e17e47f28d748bf349b40118d0708f620848088d9f1b52064c6d192891cd236ca2d8c4af0b6235d4059953b1b66197c4be45b18072064c93e8dab0b622fe440d88211fce40447f69289056a438c6d945b1895e2f042c4828b0bf217f42d88cbf0d6215d48e587230daa1cac8dd855e9b4736e472c85691b4536e6278803924fa36e42c8849b289e2fe2810c039098a3f9c413928f1fda06cc15a91989cb336846d18da5032614642c893d09c670a9c6a5c4370e060f4a2ebc07f0a3e06d46a541dfa83a40e40ef85d71a3d2e7e37d860a914f197c1ba45d79a6234345d18ced173e17446968d2b24622ff42c48591093234bc8ae85af246640c4144927a8ba34b443cd90110f2a3f8c90f8cf9172a34ac95d8d1283bf40e4a0e85d10086497468c84ab004e4b747b28c631e2a3d9c32e94650a2238cc72c81df022e3cec2e681b11daa01dc21b88a7144917462e8802703bd174681c804324ba346496e941d24d23bdc7d48f25193639cc0c786231f36516497391d91f4617442eb85112042)) (q (ReplayFast.packedGroup 6 0xfe01092eb248a490c3ca8eb11d5a3f9c7f682b5007e3a4492a90e31d6d00fe60580e101160a0401f849d19f10566047810901c205647b38ef71f0e3e6c01084c50072065c98892410f3a1e540d9880d1fce476c3d48fed07363d3415a83731e4a33a48718fb086e73e1c64d8f6701c2022c80a82811f5200fc9a5415981c2023c08481591daa3b8c77885511d8a0aa40fb922b25ca1e7415a8ecb101a0a8487181a107362f3477d415981c2023c066810902b23d7463e8f8118f24c443ce879b101a1f349728f4305560dcc7c585750e46472c2af81270a2a079c339867f0e2243843b683912376119436e82cf2595056608480e1011e05647b092e51e761c0c1558f3b021203847b08197011e03343d393e503661e743cd91db101a1f341cd837307a63dac21890e682b3038406692e502b20aa496887a724561e743ca81b3056a20348ed8171073605e427392551a961504685902089cf3d1c5e690e31f3d0566070802125ca00e4262931f032a0aaca9b92410f3a1e543cd81b3101a3f9c413901123b6400c1cd867b02b21c0c1e981ff183244a429f888308ee1baa0accb871f3d023e0478ef7011e04244048f67004200e42628fa3276a3e6a047c10909ce056476a8ef31dc600e42a88ec503ee3fa404741598116139c8ee810902b24a3c3d1879727e61e9c97582a9283a3c520acc1591eb9139e08480e109ce3b547798ee31de2132428c80390aa23b1415481f724561e5415a8fe7104e4a3c324859f09164b942a2914d1d9515466118ed501c2022c80a82811dea127401f8d0489cf03840848551055220243d381c11ec63e5c988922b032e1e7415a880d25ca139a404cf5d1f0616847c047a7a0ba4a3c0cb87a3174e3d822a8c109172a4c7c0ca82ab010e1e543cd8fe7202215440e0939b251e3e022a8c0e101163d8c7c18c8d1e4240541408fa1007e2eca084cdaf1aea0424045941d1b0636a42a88d69036a21746d985750e46438c16c855f03da049c8e545519b3e00e426280e125ca364415384370e0606642a881b323b60e6c1e98809101a202c7f388631126400c15a90e31b66197c2b691868aa300e4262928f0aa21e946d9882b0aea1c8c8e5919b0c8d1546927928e821336bc6d58d751b3e13240e08039248e1e9c4348da90a3215a42a88715175e54b40844baf9b5650746c18d751b5207048798baf1b2130f61358a34975f038418dcbc1178a04aa136d2bf0f3640443cc87910f2a3f9c3ce880d112a065c00c802d05561c0c18d84b7097a4c8c9d293cd229a14f40ff81fd07ae016434e826c96b344647a84873831600e4a0d800510e519ee0ca867a933b445425e899c919350dc01c84c5004211c403f82a927224cd43bf922b0f2a1a642c782b7104e0c8c241935f0dd613644258a35110242a43e986e5108d218698881f68b4316847aa47298df651fc8df45a584e20f022d0c83d1fce2eba21dc4c5007248da1d4c19728a90c660bc84e923b108ce238919483bf46a4a1d41599f06232475440e182b23d9c0ac8e6101c205640ef802d04660c64a0e8f1520da0aa43ce87950fce3f9c1d48f650cba09c481182b5170e3daca2393491e750ea678a906d0f2a0aa42bb8f6120423d748e790bf07523daa18cc1df046603840ac802d1daa4a9c84b87951fce3f8c7b090a5170e3a747b592550ada3c54481843b0b423cea070c1591cc216940ac81df005a006c18c8f631eca36547f08e9d1ec24bc40ce879d0f2a1e643cd880d1fce1e44808921321be0ad47b587291e2a0aa4138865d00b251cc1508f3b07360382394c0b72a7e485c8c540e18e06421c07083d48b57413c11a45a582b239840ac81df005a3d8c2648d951fc23a747b092f1033a14643ca93231fce209c90982b5217e51cc3248f5d1e76167c8da914c863305640ef802d04663b5493f8f62846736540acc1591ce608cc0ac81df1b5e3ea42508cfe84670564739815903be013c1198c9b193e3e6c9188bfd0b1212649a585af27f645bc91942339b5e05660ef831902b208cc2d28e712302392c8f98d5a8b4b15dc00e8d5b001e392c9c882a90f2a16ac73391cf1cee42fc73683a98cbe1bec15a90cd116508ce0ac831903be356c1198e71230247cc72542339ab63904027808b046602e472587d71cda399c92a849d1cd239da119cd5b01160a0424e901b1ccd0766430847a82b30c640ef823302b20ea400781d9001e00740168f2327221e547f38f9909e2229c5c38fac8753077c0ac8233063200b41d49181094247cc9038ec4875300b477a818f212e1e543cd8fe720223e645c384f125123eb20ecc4a1111648f4a5a94d482b308cc18c81df075236a427884fb1b5a46044b08d8302b236cc37d865b16be076438743a98466077c6d68fd1094220943c988c71ae908ce18c81df005a0ea411985a525e248c45fe87950f36162424c8fe720222e1c39485af22e61f5c919915d0bea0e5436d86750e5649ea394c19d09e23e2c4539289197e3c722d2c3a90632077c39485af27f612a48b987d718b61244026850d190e1cac2d247299f0208ce045849d04662ff41408f1e8e4b164c2c788d287530c640ef83a90aee430c5e08da90e4a367c2d793fb09521f5c62d8491009a17de395850d0b4b191c39485f68753169418c81df0116013c2df85410c4a02e46ba87d70751) (q (ReplayFast.packedGroup 6 0x3ea425082810b4a3c92030c061038e0244010804b007e03840458c9b1dee327c6988f9b257a1e643c8808f1f5212840c6408f811e0dca0e3c04b007e0244030802101c2326c77b8f9b051a065c95e8f250f2a1e6c7f38fe30f9a071c75981b5263253c40038b871f610636010808b1a623ea4140932f04e23c92048c061009602440accef71a623e8c9248f9a812300fc0258d190a0612ac0308ef71f463c5c7cd40619b5e012e01f80e101b20244010804b03e633640e982a927221e743ca87e71fce3f8c0268159206a15dc0fb83c10316147c1a5818d06121c8c10f8d2f0c161974030421f805a2e1a0c6c02127221e6c80887951fce1e7444a82a90cbe1bec8df860b218e14f46978c9508ee0634932415981c200fc048804b009a00840e993910f2a336416783c1197a07dc0ac91810c161c0c9728d1282b3074c070803f0122012c0268cd9059e0f0401093910f2a32f40fb82a902b234ba026d3fb095200448b99157009a54ac8d5821e83a700fc070804b19b2024400780d912c23114686804d149e3c8a025c091007e022c18d82e300960dcc0e980b9091a0c241e0925504910f062898d2a86133eb48c08d3483a7022c01f831b05c6012c1b980e11a321444913830907ba1c8c2ba872b03a50c2601f804b0116024418d82e306e60c247788efb173e3bd2184c0e1007e024418d804b01160b8c1b9804324ba489c819804f00424e443ca8fe31fce1e7444a82a909020c24305901d096e0f047cf83cf1d6d0f06095861086133e6492a8cc280970244010831b27221e547f382e3007e022c02583c1059e10ec697943709320c2221dd43f0ba10f0601f80e1004a4fd2025d2dd27f616bc2548d37266602e402584910c8e40c426b93590eca45242fd431b8122008401f80e10116258418d941d188a3b1478f8197257a1e743cc879b112a207c80883731e46164491e8fd1133a12646868f29008634648718511217a0b521b9d2dd01721f5a18dc091283a3b1479085a11e3d0a36012828c86133414695942f1a5907b6254917304fa023c7c74091807e038404881ed19b22f145e08cd3230236b4026d3fb0b5e12a4025804d22ae46e42fb87d6859f1e0c69642498ba234120fbccf923023ac20f6c1ed01220b8c01f808b1aea334c05c91811b5a12a43eb8da9237221b46d541ed812200fc070808b004a34646ba81c71ad206d46d4885d1b664fd428890e30e4615d416c81d383da157a0e3c03f244e0382048d41d1b05023e9fd801527f616bc85f84a90fae00440258491059e09f418485fb09c20e5c9b7408d80fe13249458232807f02447b3808f0122507478a82a91eba023474e803f1ec2062c43980871ec60c6c3ca409181223e1c0e9808f038e02440708625004234c49a58e5d07822094417827104d611f423d920b0dd5074e04781c705c60244010808d007e038401280b3028e3acc64f8f87117e131401c8f9b1f52062c439849b248248ec7d181b30b1215dc73d891d189a08da0e3c1c70123023c010808d007e07cc07080d903a6024415492d10f3a1e543cc879b112a3f9c7f18791202207dc63e8c7718f231ec7548d23005a46049ad8f851f063e040c5851f04924cbc62a826f18b2030c7bb813d096e3d0c3dd91af229a21d42b84249970e1ca47c541f7811e024496887951fce074c046803f007207dc9008249063715dc8104249963634b20fbcb1b19f102460e9808f007e003c0468e91188630fc78e8d0d093a3c7c0c592ed0b8e02420e9c08f007e003c04680e103a63aa478e88bf25a23e047c28795197a182c7c186fb1cf63e2a0e9c03f0166023c04680e10c4a074c15492d10f3a1e543cc879b112a213440f901122fe22fc7cc8eb11f5a062c28f84e683a7038401f81470166023c007808d12c23a446228f1f0316074c45f8f2326c604aca6a41d38932126c03c828b1e45071e04783731e49063662c8c54811f36bc070803f1b2a367c2628471011a35a45e08bc5177e36a4a0e8d83011e54b4669801d230236b47bb939f22621e3440d82b5265e11f423d8fed04d613ac3d187a5255620ac51a86ea811f038401f941d1b0602346b48da90a3e367c6ca80b3028e023c0e38dab1cd22de46d98dad0df6164418d8d910e1e0634153898f08f22534120824909d24a4a0e3c0e1007e36540478d9f011a35a40e3843b0b3e3f92047c8bf1a0d02360468f87011a3d9c0e98039098a038401f808d011e46840d9907b25ca3d320e9c1d3011a3c920e9c08f06e60236070803f206a023c0468f5d1f06003c78e82a911b2348c0acc1091581023604780e1007e0234a0e8f1505523d848d081b320ba4b94a69408d811e00fc070808d25a21e547f3928f021306cc8d0408d811e00fc00780e1206a07cc7908f1f188630fc04688d9172a3434954931e811b31144b08499093a126c686808d1e45023e070803f1b2a2f145e0808f1b3e00e49cf8d95019a068c3c6881b005223648768cd2811f1264683952d011b00948d080b303a500fe0848159007e3e1c77b8f670042490c759403f82b2023c084803f1eba3b8c75481b526d61e543cd8fe71fc640447c08dd319e23e2c003931b011900fe312803f1daa3a242a88ec5055207dc915879d0f363bc415a90e3112a40440c5851f1df6139e32f86fb237e51fc464403fa7e600fc7b094151d39) (ReplayFast.packedGroup 6 0x211c3ff86e50dda147421e83d31d7a51cc7ac42af8d7252f213dc4f1006a01840728f9c84b7180430192c6838b11ec8ec8591094d070e01a806101ca3e220d2c0e5212e1e547f3803500c23fb47c440e5a12e1e547f388cd01ca0aa47c340e5a12e1e547f3888f119a1e743f38f87057e195431480e48307194c8b14139a5d61e547f391b31c55037e3d7877d01ce08ec09b87d08163132c9388fde80cf15a428c81c11b1a18d49514035806a00b400f8183007e070c0338f9d16e23c7a033c1c3030604e401a802d003e019c5b880df0e6e02c206fc035003e00b45b88f291c5a037a058cc43187e07cc11380b101bf2e5498f4067a5e21e6c808819d0386060c01f813901be07cc06c8f27194232940e284fb044e447c278923101623e942c9858f1e9e54ac03381a5060a28e20e2c8a709e2089a0e1c183007e003c7b481390306037ca9f800f1ed60b8c71682af263d060e0c18f9a833753144ca843120ca1cb44b6418381be00d497887951fce060c2bb93890335060e7d1803525e21e547f38183016e066e792803f26f1060e28c803525e21e6c8088799103e06740278f6723f214e49a584a10aca37047d44139830600d401681f3003e01fc01f819b05c6089c23892eb0d461e743ca87990f361f9c7f38fe30f5e40448d38faf04f632947ce8eb5055215042789231017e12e428f94e700f6229c0738779038a070c30985710272096c8a14227807e3d9c1138f688337037c0cd857727120b3601f8f251d223c5478f93b31e4d066e01a802d003e066c0c6c18d1e3d066e06f953f033615949c442c79f46003c7b1419b858e003c3118eb3262a3e6a098c3af1e99037e0cd80df093200fc7b38f651ed2319463084a90bfe3d747b08473006a07cc00f92f10c661e543cc8fe7089a1e44098419b81be126401a84cf033643e43d0803f1ef50b1e00f8f6b1ece3d847b186fb26a5066e06f8f15007e066c06f801f1ed209fe7b38f6125d204720cdc0b7007e066c06f8499006a09fc2658f6125e249943ca82691fce350a13fc0df1ed109ee13d8fa4833702dc24c803502f206740c1819b023a115c2d583c70996132401f8fb684f73f8475a40df806a1264045828117fa012c7ce84cb01be0afc78f40df803e3f7c76387a30f2e207406f92ea80f7067486d4067a862234a01ac03f006a019c7b4403580ce3d9c01a80671a3e01ec113cf1518ca3184a79407b85c6089c25784ab1eca3d7401c9103059a20a415a87970dee09ec98f403580ce126403d8035044f0b8c7b380372a7e3dac716931f18ce258401382c6806b019c01a8037807e3da201ac06700f63d9c0598499006a19543298ba8806b019c00f8f150bfe132c15f939105522dc43ce8795006e00d401c87e7113e3f9c25293e105fe18ec4478c61255e20c20a2c03f1a6501ee68f806780ce01ec0078d3080f7019c03d8d0c81631bdc3cd9011033613c488f92310e061c9203dc067063607cc00f807b27220aa43ce8795112a1f9c44f8ba50a9249e430f407b9a62019e18d801f00f602cc0a28403095e019c15f82271936327c7d8865916823d34013828b082e09fca038f87201e060c058422796e200ac7f54067828a100c7928f291c5a4c7c0339348828b012c1e082271e4a05141e7c94522fd089e0258227051e40347c343c19f523c8c64a8c9129e5089e2c892b8828b0a3c78e40b1a0d6233203dc283001e0f0464f82e312c203647cd819d016201ec0458fa9202a199c7c340b1801e4fe427d953f1f6202c403c814501161c3c3088a3b044e3f5caa38b5d163214043ae8b628783022c24c82808637012c18d8f2700960dce0078fae86370c6c0258f9c86372ff424c84f100963ebc699911f114e02cc7d283098d623eca182c613060a0c247d843058c260c140598d310dea162401f8faf234e1e8c3cb8f671b5e4d0497582a32846116ca43946b0dc10c163098589061200fc7d783050cae3ea2184c659007e3eba182c08b05c63d9c64d8c9f017236bc25783090f2a3f9c447900b119a00ac7c3830509290c264308f9a860b06cc2578fb127fe3e1c67585b30a22343a16fc1a11ca90b3ea9b901319a10a361528c088493195417f8b9722a5087e0bd88e883ef0f8c89581aa83a7195493c843728dd071e17c862b06050636790941b1d21043e30883051f3d001628f81970ada1beca8e91d710b600147f18cf081c304d421f890281230e6c0ff83d2807f012c6308c65007e038406c8f67012207cc66c804d1a3e36547b2802d0032063481a8e9d1ec245940c587950f323f9c7f18791283a3c54154865d04e2449c8118059081a0adc087837b2091063602580e10122365401f8cd91a3e00640168f631ec2506c74e81a318ce318ca1290bb05bd02460258f671daa02446ca818d1a3e00b400c81c71d3a05f40da808326461e543cd84b51fce40447b0951d170e3daa0e3c04b1ece02446ca818d1a3e3b546338c6518c600fc07080d901163d840478f6504da4b9479d418d80963b54631803f01c20a3478a82a9031a3a740da88b1017641647b0418d8096038401f8c63051a3c5496e8f650cba3b542878f611e76065c92a84371ed64c6c891409180963b547b18d950122347c9248f608123012c76a8d951ec600fc2558d190a063c5c7b0404b807e012c070806119b2022c6d78d31009a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc0589249032a3e640978f4681630b8c77881a101234b9498f407788e24bac991879503821134778406d81160a042658f971f460b1c2ff8ef325364afc0cb8eaf0f3a1e6c99180cd25ca2254406901103663d240e182ab0e0605dc23b80910a7d019e00c802d16e23e8a01ac145007e3e942648019005a3e740d290671d6a00d4030cb951e9d00d600c90671d6a3be4264801f1cea06840849322803f00fc06f818f003e13240e09323003e00fc06f806d1a66425c3ca80671a55007e01f80df031e01b40308481006a347c5ce8ba11a6611c484b87990f3e207c69888411a56007c27881c5246100d603b8035007e037c18282270f321e4407283c11f5500d603b802d007e037c00f83050f2a3f9c7f190a5006a3d947b48e9d04fe31740584035860a1e547f3803f01be00b47f190a50f321e4406c84fb026a01b401a8151031e03947cc8fab1d6213c426581390362268a03bc03f01be04d418287990f22231c03b8227006a022c03680b901b2054401f84fb11ee13c423b938527f24ae47ce4077807e037c09a80d900da00d40a884fb00ee12d42658f691f5e3e74278923113ca184c03d407780c212a418282bb01b213ec26b803f01be04d4016801f0f321e4402c87951fce01b401a8151031e41cc7ef82b5061e01dc08e81b1133e268c155929e80ef00fc06f8135005a007c3cc879100b209a43ca8fe71fbe0ad401a80d900da054403084a909ae01dc839830f036639ac14e84290abe15ac7d3430f84d2036418781f517b206c203bc03f01be04d4016801f0f321e4402c82690f3640443e687951fce0364036803502a2063c4d289e9062208440d893a51fbe10c41bc82b506260f8c1fa83fb139e272403b89ec857700fc06f8135005a007c18287990f220164134879b20221f343ca8fe7031e159415d82a3062208445be8fde862312d42658f690a723e72182c03f212e037a15dc565007e037c09a802d01b201b401a8151031e007c90a87990f361e443e68059041608440df837909a623a447c88ed03620f8c1fa83fb11e223bc47d8077874a1102036c061008649742558d19006a0364013806d00ee4e8496e811f207e3da40a98f9d06ae0e5c9188589278901de01f806d01be425c3cc881f1ed23eac7d790991f3901b631280df031e009c0308667008649749e184ab1a3200d400f80d9011622c481f812922be139415d9095212e1e643d7830500da01dc08b81e707662e54a15406d81b204b40368d1123da4132182c027207e22c406c93a10b5a0a2c09692a5209a0ed4a3342bb92460182127ca51150a07fc53f40df80c200d406f8ef509523be42658c21184a3b5477b85ff29e63b146578d05005a093c77840df857600d46108c2501be007c762933f1ded0aee01a8ed500c2022c33395270501096e00f819d23fd037e01a8ef880c3096c06f803500c200fc76f406184b6037c01a80611df10ade26594bb1d89096e12d80df006a3bda141c08b1dc633d476a425b84b600b406f8035003e022c5b882831dc6471c76a428381be00d4762425b81be00d412d8d04849f0ab41428035033a48c494d85891d1232cc12785fd027235aa13dc2a305163a6c7f5425b807e037c01a80d91dc63b5477c825b1d8a09ec2348ef484f700d412d8ec50116405212dcc1f27c5019e41e8fe70996019a0e1c5ff055640220d2cf9d276a3e9206fc0df007e3da40e181a501be096c00f9243007213140c7803501b23a747b092bd24821e540d98fe71fda0ad471581b102e2494c009860704fe3d9212dc0df1a3e007c0e19243007213140d280df031e00d406c81351d3a3d840a892bd276a4c8c3ca8f6303663f9c7f682b51c5606c47b381711352048c2ba855c8387037c7ae41a581be089a09bcf8918f631dc99f8f8681cb128446340df81160394140849904b6381401c84c5212e1e54413803500c2036406f8469050a34ac6999231026e17e206fc25b0116039480a90970f2a3f9c7f682b5003e490c70280d901be34e475c80b51c560c4206fc08b01ca0a0424c825b202a425c3ca8fe7251e06fc0d98fed056a209c2628039055e063c35193cd003e490c7028799006a018423880d900fe13c49188589034a35146a38cfd0b1e0b0406f80bb256104de918858909e2425c3ca8fe7251e06fc41384c500720abc93f818f0d464f347f6879908e2007c03f82c10386030428488590ffe04dc7c980ea81cb039478f90970f2a3f9c12d8827098a00e4157818f0d46007c9218e0501ca1e6401a923117fa53a424c8f250b1213c4030847101b2163c13d8d0d004e0a2c352427ba51e06fc0d98fed056a13149e6803901b201fc79c8e95058251cc06f81b120fd096e0728f1d006a01847c4808b050212647c084f1246216240d290970f321ebca31881f0f221e7c0c7801f04b600b409a80592a1603aa12dc4711a522e6c42081c5838a163c2c9851b0a3a20d20d2c0b528960a0c9b28079065a415a072c03500c203940d28fae83871de42c180de834b069415d82b7006a01840728ca1212e1e6c3e687990f2a209c7f3879d101a11c40c7801f00fe0aa40e184c50072488c92293cd04f647642c78593055e037c060825b09161424428885910a6211c3ff886f0c0604dc21e87d304221b9428e856f0cbe42aa12dc2bb056e0ad4650807f1096096c44088870fa6) (ReplayFast.packedGroup 6 0x1e543cd88950fa6404423a88dd11b606a408e87031baa070c29e85710d3221bc40784f681bf00e4698800f1a3d02460318039006a007c06f80e519da34c46868091206a0aa41f0808681cb037c01c8063000a00d400f801901ca39cc7929035234e411475940e5803200b401c8063006a001400f8b711c9640d416640df800a00e40974063800a00e406f806302120394097cd2b1f364ddc78f4109800a00e415b8d0481cb001401c80e51a62375c79240e5800a00e40728c6118ca347c78a8c2d257d039600281970996007c01093110f3a1e543cc880d1fce1e4440f93cd012200b499191a71fbe4e947e881390366310c16682c123b61ea41cd931f29aa1c0c0724091800a00e45ce8ba1185a3432031c0df0072001426580631a0a34c46958d1f0bfe008494d8cf925ca047402192e90b12340c697406385c6037c01c808b02123d84778828116e617847cc8063032a02449f94063800a322c643802d0996018c09b8eac8213037c00284cb011604246138ef718463b542ff8b7325363bd414181371d11042601680df000a132c04592bf032e1e549918827036a04bc09c81090d6631941578c0d17122dcc63d8137192904e63518c60825f00142658197264606d401c808b193e326c7598f6705022dcc9a581371f51042600284cb257e1e547f38fdf056a065c99181b505c6037c0458109263e4b9474e8b73025e5302084c00509964afc3ca8fe71fbe0b0415a8197264606fc0dd87990f221e744068019005a007c38182ab04da418c072c3d3086a22ac3fa80590faa095a06fc039000a132c00f8ced1cc22fcc5fa8bf717e239047368e73005a00642389311032e17fc616924117ce392c0d98e39027204740d8942b008605c41d98589002603441644005807e0012030d2bf006f4154a784005807200d4045803703e604240728f891f3a3ebc7b492bf0f32207c7e88fab0952001479380b924aa0c22002c1091ed23ebc01b8f9d257e1e6440f8fd11f561e547f3808b050200147d980df1e9e018475a81b5266e0ad49cb406180c2037e7b4808b050204247d780371f3a4afc3cc881f1fa23eac3cd90110f3a22540728f89194e007c73a8ca3005a037c75a8137850a112a002c03702123e7495f879b2022065c7b48faf003e39d42b680052512445475a8477096a3064991920d1e9d03967d7810901163da407291c71e4d042601c8d32806f00e469980371df20dcc7ce8faf1e4e00e401a801f1cea3be481a8eb5003245943cd90110f3a225428f818b194a329c6518ca10a820aa48c08fab021204847a787291f6604c69948c1122925232090c2a90e060b7c29e84eb08ee13bc31091bf0c061804941857082130aa401c8035003e39d477c90351d6a00648b287990f221e547f1879d112a1e5c28f818b194a00b4650854100da499491d805b096e09a41378589018604f48d793a90f763d3c43a857105bd039624e88c9055249d206fc2ab0e06065c28f80630a7a12dc23b862081630b8c22882ad28e24552021c2ab2472070a01cc03905c6114400f8043007e02d473a8ca70285010e0588039016a010c171845118ce050a058c01f00863982031c02123a1010e021803905c611440b0404380c607cc01c80430c4a007c045901508d239c2031c039003e1ba401c80b500860b8c2288063184e050a031c039011654a400790151f51010e021803918fa0b8c228801f1cce012e05a81428087199c01c404181fe0c64082403981be0394025801f00723c9c7d780b100424e443cc881f0f2a3f9c3ce880d009601047c4928f22fe06cc7d5828b117e523477c8f4f2486065475a91db04e63e72020cfe319b23be402188b1075602ec75a8cf11f3900e606f80e500723c94020804307560b32020c0e51e3a0f3c79184af188a11440128021009622fc1458ec5291a490ca6a931f1d224d0491183ab26621e7479080411e3e22545b28cf3038645141b68f290b12018c50d86d515760e6201cc02100960424090813700724f8c46694230f4a20aca46866905163ea2090c10919b23bdc99c92271d65042615f84cb0042012c154810927c6167c9e1813681bf0394010801f01be39cc5fa8bf1267e392a084d2d1261a073a072c0371e2a03946308c651daa3d9c61682a927ca3d82072c01f1e2a02cc7b387e104d2398466c814700f212bc7b38f5d02423d9206fc03f1ce902c615494231ce6327c48e8fae80ef0aa47b3406d803200b400f878f0f464c1a033c5190b6900d60338d1f00ce00d46968d2b0a3234c4010847117422e7499f88411a1a1e7c00793111a09019e03b803500ce01b400c802d09963d9c7b18f6116e2432428c93b520ce3c543cf88411daa3a7497280b703463cec0d088da80ef019c7b1803500ce01b400c802d1ece3d845b882ab20ce4c7c9728e9c80db007c7304067803200b401a84cb003e019c7378e6d276a01b47258b711ce501b600f86e880cf0064016803500da01dc0c68067003200b45b880de80ef00d42658077057e22cc5ca942280ef00d4036806708e23c7c28c8f2510821e7c5ca93ae80cf019c790406d806a132c03680b101be17fc00793f300ed037e00c8f9b20ce3aca058c03500da022c14084a10932006406680b1001e068c7cd8fa90a3254fcaa38fb10aca05d437f8130816300d4036808b0502128426581590bfe)) (q (ReplayFast.packedGroup 6 0x21e0438f1f000a52c2043cd2b1f3602c46d4812f022e009c87b91c521ae0b4c01e80ab22da514c04380ef245a4bf48e0868f18a5045e85b90d721ee02aca2982b1166e1b0463f8947196103be01390f7238a435c169803d015645b4a298bbb0322045c2154087804e00f400b90d7056a02ac32a8087277e1e74134889500e23fe42c490af04a203bc5b680f925fa41da097c005004e19542ff8d4f02720a2c7058021268242a43ce88950fce3fe42c490af04a2380c889832d025e100c17f86af056a432c1e84139800a353c7108139016637c409e86af02fa2e546f0413d800a373c7054139800a388409e82b5028604e47084143800a38846a780270c4a4f0c68c8ea306824734458811f2056139415091fd1c160ecc701910f1b9d04f600280270caa17fc09e8e11068209a4705907905f904f600281399d0e382a097c005087210dc71384031be104760028e1282130db4a4f925681bf0a248ef40b78daa17f2058c0051a5602c46a782a91c4502c687b90d728a602c4a1182a9196a2cda058d45321ae43dc6da8bc7054e2cdc6c94009a95e224423d4005801200146d4408d94de29a43a38a6a8117366424e8da480ff04d4073406d85c607cc387846b292e44dc5ac403f9ce204d46974035893600d433440398ace5212016c06d11223f42004c03f000a36bc6d885ff005a35d40048dab00fe00e4669407f800a3654002807f1b5a12bc0168d75001236ac01f8db11b5e17fc5e28bc108e2190c2268d8310b602d4148939b200236441fc8d5a80ff001403f8cd3007e36c46d780091b5614642ff802727ea367c06f8d9480ff00140048dab005a35d401f8db11b5e17fc01cc08d1b2900260028d95000a02dc6ad8daf178201fc40d80391b0605840048cd31fa236b201cc005005a35d401f8db1099636bc2ff82bf112e00e40584009805200140168d75178a00fc6d88daf178205841428cd322e200742c4800900c635a409b8d9e80ff022c2748005016e356c238802d1aea00fc6d884cb1b5e17fc5e0807f0fa6147c6b492031b22225c6c18161023a334a045c005016e356c0168d75011606640c080b19b224b946b4408b8116001405b8d5b08e200fc6d884cb1b5e17fc5e28bc100fe04246c88703097e147c6b480b119a6007408e888d103601b423d8dad026e54b2058c005178a02c208ecfe7000a00fc6d884cb25990426002802d1aea00fc6d88daf25ca00246b4408b800a02dc6ad802d1aea00fc6d884cb1b5e17fc5e28bc10116360c15f8897007236446b481a7067e00a417089011e3202e205bc471000a00b46ba803f1b62132c6d785ff00fe03640c984f109f602dc42087d30fd21eac40d885b17f214f429c87030c32184c6c88ab719f60acc6c140b7800a02dc6d68471005a35d401f8db11b5e17fc26585d71ad2036427d84f103262f145e081090caa194c6c18db30aea0c5c6698151026a4a044d189e32a5a06c4294938713ce161c85941098a3a146c00280b71b5a036427d8471005a35d401f8db11b5e17fc26585d709e2008c0c98bbf178604246d986fb251207643db8863093216242c9858f112a211c67988bb054604746c18cb3050a50f208ed28910c6210c3b083830aa5042628e851b09e203642ba8b5b147214a40d887b716be0ee41f385930b1e0fcc5818839162e102c68e40b781b213ec2788471000a00fc6d884cb1b5e17fc03f86510b221edc5fc86fb103636cc3e985750a522d6a016c005007e36c42658daf0bfe01fc6ca8471025e15dc0168dad0ca2164408480b7023a1f4c28f94ff1ad213c45fc86930f7e364208ec109016e00146d78d95005a36b42c8803f1b62194409785ff111a206c5f2861b17f23f446d987031ab6334c9de8d90821300140168dad025e365401f8db11b5e17fc6c1918119a604246ad94ff19b2147c06f8d9e821300146d78d95005a36b42c8803f1b6219442788bf90d2604246c8402d825e15dc0028d95007e36c46d785ff0272334c08e8d830caa2ae4016851f0e2a4dd46b4411d800a04e409785771b2a11c401f8db1099636bc2ff80b71b82367ca96918f04ee207408e413996f204be0028d9508e200fc6d88daf0bfe36ac226888d027236b40978cd3016612bc2018db317ca09ec679412f800a04bc6cf8dab027236b401f8db11b5e17fc6ca8471089a206c28c801d093a2ae403191f91b0616246818d5a825f00146d581391b5a00fc6d88daf1b2a1464254813d19a62ae46c180b72a7e04ba09ec005027236b405984168273001401f8db11b5e17fc265807f1b2a11c428c87f91052113440d8fd10b22355c6698bf91b3e33646ad412f9b661c5c329819a823b4aac8fc94fe821300146c1937b19a602cc14784471b3e47546ad40e5883e10b43b940df88e6132c03f87fb1aad024e2ff81828123040408180cb1d0901b62c888b68013024400484cb00da024628f85ff09962f9c42080070f8633c201cc039001201b6006907080c7127423e4039836a4aac04940358a6e20a2016c02d057e190200fc087069e2d82002c063012200147cd800f1ec100160318091007200d42bb81f3000a132c00f80df0032039464c8e73193a40d475991650f2e551403640e58032007c0078e61001e02dc01c80350aee40d474e800f000a17fc0f984cb007200d42a0801f00fe062c28f91650f3a) (ReplayFast.packedGroup 6 0x197ca2d40038262334a000c4c322d60004001803483ab011c13c82d304cd04c60748d3102620aa468641318376077468f84992a86008c12d8cf90262077468f8499027e4cd42748d3125a21dfc2c48795095201f4695851f03aa02fc6918c810aea0cfc0148d330e460aac68a8107239640b45c9824d07f61db2155c1230ab5096e9db80be83bb04fc0118d0503aa1ac468f93410f3640443cc87af0f2a3f8c07480b90aea11e421d825b0b1202fc0ee9175290e33b212dc02303aa1ac468f93410f3a225407480b90aea11e46988ff91a6507765ca8cf883ab34c40118d0501d234d469592551a19070637d865b291e4452061c575091a030a098cd1f026234c40118d0501d234bc68681bb111634ac92a948312e904fe0748d0c826303a46868d331a5e04c43ce88951a62540468f41319a624b4468f410d8aea11e2074d1670375030e25884d680cf131c03340bf9a5634c468981bb017e459c68640bf99a606841558703077206ec27280890f3a22544068b611a660b6c150839b1a963414032c0ad22f644c2011c50100ca02c40328023206a0a7405f84c9018609dc15481dd00ca03a42788d49114e16440e040c380462e4405f8065053a40d40ee84c905520a3c1418277038e06746e740bf80ca0a7408b802300ca09dc81a8065017e030c14781dd00ca13c445380ee818701945c88282817f008415481dd00ca18942ff8655216a02fc20180c3033a427c37a82810aee4c2481a942108b6543a061c2a90aee4c2481a815b00ca15041cc942108b61ec475d8776817f15dc0ea855f206a077403284290a1238dc9f582cc8047019418b80bf00ca09dc0328023053a13248368799103e1e443ca88271fc61e7444a801903ba062c28f808103e63f440e3810d057e00cc24e8063190246b491794fb09d6030c1379258821b01940d1818d053a0aa40ee804d0506195485a8cf3050204c407740bf80ca008c14e84c9055207740c58277004202243cc881f0376019413b829d19b20afc8bf8b79038d008e032811703ba147c03281f30a82008c07480bf053a41b415487c111321e6420987af04ee13c493b825b114e04343e4857081d30194147402380ca0a3c01181dd00ca09dc0dd81c709e2100c07788a70539008e0ee81870a3e019409f827709e2008c2c8847f27a2206c4108fe30e264044074413f830e147c381813f04ed14267a8842912d51406032829d022e003c13b44f78376100c0e3410d821a072a272c0210032347a264c065022d077608e8065815a4a542bb922100ca13240ee855f09ca1572273c4710f32207c3ca801900fa130ca9791ac89cb467c0f544cb823e0e24829444f8d721c2a032c1dd0af253842659221015a4b1494a8687271e113c11a8c11015a4ad4008801523ce4a540ee92c51a12416c032838904960a5c158912b035d133600e849d261612248a5910708f611f412c8ffe899715e40ee855c899302b4a6e44c58d3e1c3225ecefb026a39da25dd2eb2276217a25cc2db20be43d225bc049116a4da48b68127279512d616d948b2261129e69f91911a71124622980ad0352416c19c857b0471100615581a109210ce622980ad0352416c19c8103028640bc0509355080112960f29296889713c46a4860d00f507ae39781eb089512469f290132875122e89d886088f31c8ca2b4473826a240a228c2a90caa17fc03e801908a111a628c8c8088af12745fe4451969641b2226d2c90e6a112e21680a2827304e44f9444195322a5439c8a968877021c69e44358942071a215c9d1161207f4532441f893a0fca20bc51f08fa33bca34881a87f342b47e843f3806633ba1e6d02f09c20f342fe43cf8af612a42d7915d265a468a006c6732935002e006800b299d0f1e2c88fd10cba472216fc6fb0ada197ca728a3d07e62da2149c02509a2134c8e590e32a26140c684859f0526052c43c8589020a00ac31084e9096e12f424592190a79079e05c802709a6430c268828b05261a140f3855f0aba1c9ca0f932483cf079c4504293852602da163c2a929aa0b7c97282c682af4d9c0ab924d28890f064d38a3100ae281a1dac11d053a09dc918828e8757219498743a78dea007a0b1c00d0976058a002c00510a90e960028dda87330014a654383800a50d21b9c00514990d3e0029428868700142664341800a2f2218dc00517a10c660028bda862f00146ef4313800a3392188c00517b9073600281cc8587001416142c5800a0b120e5c00503950c3e0028cda861300146e84305800a370a170c0051b890b7e0028dc6859b00146e442c9800a3772163c0051bb10b060028de2857f001470742bb800a337215bc005171d0abe0028dea855b00146f7429d800a3532148c0051b950a3e0028dcc8507001470d4281800a380213fc0051bfd09ee0028dec84ef00147044273800a37e2136c0051bf9095e0028df2844f001471441d9800a33820e3c0051c2d07160028ce28383001471741bf800a38320ddc00519bd06d60028b8c834b00145e541a3800a2f5a0cdc005179d06360028bd4830700145e941758ce653341a180d682c334540d54159926a0bc44a54145838e0c0c31887d28287005400880fe827b079494c8df480ff0e9c49d401b803601fa09cc9f10e7227ba097c0051c29007e154801e822f001470c40ef800a3872058c0051bf5))) (q (q (ReplayFast.packedGroup 6 0xc14e801905061bec32990b5018e3d24113826d050a0acc4ac8257257a065c2b6879d0f36475c44a90110a3e2f940bb9288818f0a0c08b8003053a006432990b50df601fc06382a302ce4af40cb856d0f3a1e6c8eb88952022147c5f2928902ee0b1c278827282ef162400c92bd0f361f3496081bf050a09fc1648be3281e0ebc0bb8fef0521059e01182ac818f0a0c08b86530df617fc0018b7505390316097857501dd01fe08b82830caa0a7415485ff000641b43ce88950c3a16243ca8fe3113e1f9c00c90a90df63fc417181870336031c03f857f0b1e162c06282330562521c08982b528e60a641cd81670a3e062c8a882e100460c220b3c25b1d11044e32a85ff27c20bfc155863d10224b52062c29d000641b43ce82a90caa1f9c13d85ff112a18742c487990f22227c00c90a90df61be47f882e303e6065c05c80c5056a4f8417f863f055618f421984c310621c6c46b87cf026600bc251805a818b031413f40c7853a0b8c35b86b906360c4431e8023056a02e40d28197018b51cc1589487186101fe141818705c60a740018117055217fc32a8ff120da1e743ca8fe303361f9c13d88950c3a16243cd87cd0f320064854879f00fa044c23a851b1902059c893830305fe09bc15a82bd018a08cc063807f0ef200bc13387b280ff000c14e8117030e0a0c32a8019055217fc854906d0f321e7c3cd87cd0f3a225430e87e704f60b8c7f887951fc6066c089807d0a3632040b39127060609bc17f82bd018a08ec403807e818f031c0608248818b207c380801900fa065c0e281cb018e137406287b30f9e21143e38597039a4f7c23d41cb8a3611d43be823b0f5a1f4443e81330b2e0824275811509bd071628d8007005e01441a989030a5e137a0b3c29d022e000c8368795050617fc089847500fa146c3e98c81030e0b8c15486551fe21e747f1819b0fce09ec44a861d0f361f343cc87910f02006485486fb0e021e7c0e58197086610f40e2863905d60764422877b03aa1ffc3e788c50f8e0adc003805310062afc0b381cc80a7001c0cb851b0d960d4c26f84eb0a5e165c10580530bbd0ade28d8475003201f402c8779040e13749c141c588ea0aa432a906d0f3a1f9c13d85ff112a187444f801921521c043ca807d23de0bf415588770b2e13aca2c80550572071444088870ef60adc3ff42b988ea235446b877b0f9e0ade0628778855721fc46881c483970a7403e8117000641b43ca82830226146c64082a90caa1e743f385ff112a187444f81cb081a104417e863d0b4e099c440427b857209ac17e41cb8226072c133c80300fd096e0118b950581072e0c38283022e17fc32a829d00063fc4119906d0f2a01f428d8c8105521e7444a861d0b121e643c8889f0fce006485486fb0f3e235444087c5102621440e2844306920ad4175837b0396016400390590a16137c2768249a8e6521c18241138506061c171829d0006045c15485ff0caa3fc4836879d0f2a3f8c0cd88950c3a1e6c3e687990f22227c3f3801921521be4380878b107220dc423887711ae201444281c5057a0ae4457807f003201f40cb81d9224e0c0c2cb826f08e21ecc099802f022608220ecc2eb03b101fe14e8117050619542ff8ff1030e01fc119cf49004609ea0ecc43d0f66075609993d6838b19542ff824905fe0bf4261950c80ff045c1418655053a0aa42ff800320da1e7444a861d0b12006485486f91fe20b8c0c382b1290e01fc011812e80ff0a7405c807f03560ea447f407f82b60ebc03f419b853a0c841a5831903360d0401182b1075e02e449d41bb80321e2c423881110ee165c13891ef224e016415e82b906f6529c2214187822e0a0c0c3829d0bfe000c836807d098e1e7c1198276830f0a0c08b829d0006061c13b41b59062128a0c3c4c70bfe01f4119879f257e02c4007c00f055904c62508019257a065c9124003800606ea074c1d12715000e0018cd2817f02b468b92df05ba1242001c0bf2916061c21d8d1f1a6203a40018d2d1a6633b427881dc81d302fca4582b12a4200a407493d503aa02542028329026202b45d191c0826302fc09880e9056200a49ea833f14f204145d1930481d302fca43858900520cfc158948b2a4252340c3934901d2347c098800305a6117c08280150db2125c5fd923a830f10ec0cb83e104b60712032c2db00c904fe5348a6f0a86299a098cd1f026234cc69884fb19a6061c09f865509d204c421d800300420aa40ee90b519ee54147a44187826210ec0018187036a335c0ec819707c2096e9048d04830f04c421d81c5199a061c0cf8cce838b10ec1f08b9517bd06d626381310876146409f865508e2096c15b81b5053a01f401082a9216a065c1f087f70576341406685890b224ca48078e8f0389096e098843b04b602b4682819703320604667425b99a605e4098843b032e0f84682832522d207440b78047008a028c9f7842517560db20eec519098e17fc03e8471004208cca6784bf0f3e206c044861908fd04c60dd825b1a0a334c0ee84e90006347c0989335118212642c884a727722ecc8c88d2084b706ec05681bb25be0b7466981dd09d2096ca9d84992666347c8d584fb12be345c248920909b5096e0dd92df000640bc39890f483bb0a8c0ee90d10625077615180e9055243441874131800635048c88d3a806b) (ReplayFast.packedGroup 6 0x49600280270249055e011812f0355048e47c88f305ee23aa089ce611daa3d8478a80e11ed503560029321004605440018117022613ec06a94d91b6235d46c18daf0caa52644f240d5800a044c08b812f09a649bc38a8e3509a213ec990802302a2000c62b81e50a8201f400c8123090201247e691590a220ad42cf90c1262e0dbc06a817328560a7c0bc83b9044a0fec041879d0f2a227c0af816703064e140ab929f030e26c44e788df13d227b455f86550a56182440383430fa5061e29789d903fe26ca0c1c9af13c607fc4e94157a70a060c9fc81571f39060e7b881571edd059e27d899713c6279c4e989e5139a1d4c1d14123825e134c09140d5800a000c00c8113022e13ec011815103ca0ebc0c881b1010605c43ce801501aa034444f8e47269e0ad414b859f02be267c4d194232709057e001951726264fdc0abc5ff0caa18f2097c005004644ac693912c8247001401181e51c6a048ca528df68257295c55381fb137d045e00282db022d048694a8514822f00142529321022607948628c57004602947e680a3220a00540158047008a37dc0bc83af0766414c86881b108d61c3c26984d10c920a8c19d8e350a2a41bc3418e7f0b7604b41cb83930b7e045ca9681211b0235f46b786fd2a490486a4b824f161e2b3c5828b1105da0e0208bc003003248543cc879b0f221f3402d9531292e045c1088f610ada3daa08bc0030bc21274660934b24aa3c72089c00503ca044a06dc00503ca008c06d80b9022702bc8cb40db800a008c99080031de2079477b80050046150406d8ec520da4cd49c6879d0932128424e88950fce227c77a8ee3009212549dc8fcd1df2167c15a927919e6044c5b040db81b60012047c0052642000c00e81e50046045c0478c2f276e43648ed8ecb297205e41cd95370f3a20340908ec501b702bc06d88b5093a3b8a090c0050046007c6748ef9094a3bea08bc0231ae903be00280ef00463a242a080190752147c044879d0f2a1e643cd88951fc6207c808834b1dee308c6128ec5184e3f4477a81170932127439481211dc63bec7658049092a124c2ba85b30b5a14342888f45023b112484e4117804600641d480890f32207c77b8fd101de3b143ce88950f2a3a2428f807d23f243ec4af8e410b12045c7718c8100f63be419f804c822f00140118ef5009212a49fd8ef919e62d8432a8efb0a5e15d459d40ef800a02bc0118ef701b6126424e8ee3096e135a062c2b101bd02e69e98d748167008c77b40b1896a0012047c0231de101ee9b88b38809b52b4002404b85522d0a002c0050239003e2558002800b0a740268117001e001433382bf1e8209da002c04d283a0012007c18d009a071c03d82bf001e000c67a8276801f01340c681a30096003a03dc00f00f6057c002407b83da003a026c07b055a045c047800f04ee013466c88d9117e02cc1a783a526c6071a026c2770042008c09780b10306045c047807d001e000c002906d0f2a1e64413881f1fa2071c02682bf235a13040318b39188250cc2758c3c8167003c0598446811f0aa4058407b84ee02c403d82a9022d01ee08b925503e6065c975879b20221e6440f879d101a1f9c44a807b001e06340d180ef01720a043818437273649e41eb80c5025e0a0c196808f21c60afc15a82d905f209a40958003095e135c87391cb21fa048c149412b8042003ca8880628173068c0c6807b001e02e4002807f80522e2c19f948701964d1403f40b99d32003a03dc197001e02c4975879d022e22540e3818d034601ec1ba865d0b22000ca6f812b050102d616881f513fa080c10289aa80ff1624020400f823a003c13b83b50b22045a007c00f038d01ee05881570539003e08b807b01de0a74147827724621624978879b20221e547f180b90f321ebc8ba831700fe12bc00786b1016a008c0f3407b81720a7403f804f24aa01ec1c1827280f70a7405c828f00f613c471d40b982ce003a03fc00f00460544147807f09f609dc15684f1000604d426988f680ff003c011815100fe0a3c86184fb04ee0a740018187017223920c3c4f10b7e0b8c18a82ad19ea258424c8135057e09f44f1856d01dd01ee0ce829c801f003c08e818704ee0a3c09782bf053a507405884f1033a446c1568117114e0aa40778cf72732164424e84f6801f047413b828f025e01ec14e84f1289a003a03dc11d025e061c0c680b10336045c147827700f6000c96e81c70b220ed203dc51909e20a744538bfd00f603bc21a86f5079d066e08e812f051e09dc156911b0539061e08e812f051e09dc141811709e20a740ce81dc82ef0aa47fc400f801e045a0abc283022e071c1548dce826f1f3c3ee82c4818f0bac543407f823a00160018005053a045c0c3807f04ee3f448f9882504da1e7c01192bf055d00160c3812f00460ab403f80b100060a7408b800504ee10d406d4005830e031c097807f00060a7400c92bd0f3640443ce8895032e008c08b8283050a09dc4b091c701b61264296817707721c0c0e18589258214f428f80ef057e0c5c05b8157026e06c427d8005134505de0018117053a0a1403f81770b124b0498f82b317c60934196828f000a03aa0bbc07f263e0a14001829d032e01fc0c3811712c2471c06d923123b2031424c84e90a5a03bc15f828f08b21c2493191bd17c5031e03f8187022e)) (q (ReplayFast.packedGroup 6 0x4f74002434f83ce4f9a1a5d3ad00090d1e86c800486874b7c0024341916a001216ec2dd00090c6e88e8004863344b40024317a1aa001218ad09300090c4e0f3908a814b0294002409981320012023c0470009011602280048623079c797430f83ce3cda184c1e71e490c160f38f3285c7079c79542e183ce3c8216dc1e71e290b660f38c4485af079c79842d383ce3612168c1e71c990b360f38f348597079c72542c983ce393a163c1e71ca50b0e0f38e908583079c6b142bf85a6001204ec09d00090af616d80048577079c23242b983ce11aa159c1e708d90abe0f38466855b079c79642ab85ae001214ec1e71e390a560f38294815702ac002403d807a0012053c0a7000902b605680048147028c002409f813e0012050c0a1000907960f2800483a3074400241d783ae00120f4c1e90009025e04b800483b7076c002409b81360012149c1e71b0d0a460f38d8a851f079c6c4404980920012142c1e71e4d0a0e0f38f1e850323cc4b28057125d048600281211ac109fe154906d00961e747d994771f3909f6a438f4284ef3adc77d8f9f113a36ca139d121000909b60f38d8284cf079c2359133180d096e78386551e09095e1cb8d6484930014023825f014108ee0f3835906c611b2119d47d026a46447374227a93235d2112d209000908460f38ec48417434400241f596de07d43a787430eba2cd20fac1f50e961d5c5c041f596621cf459941ed800a026c9ed406b83ce01aa05cc005216e07d450e9531017200140f38ec500924fec77c80b30caa2892077c0ef1de102e600281f503da42dc0f38005143a000ca9880b900924da450486d9204e3f2c4d08057140107d6268890683db3b540028a1d143e42dc23b81e7000a000ca988ec51dee35d402493fb00963be20e0c1e7017106560f38ec3183e35c20bbc1e7000600fc6c18ec500323c7c95f879d0f3622548088f2503ce0014789819529aa07049cd92e91e523c84a418f268187001415492eb0f361f343ce87e7112a1e54238807d098e3fe432a801f0c0a1f4c2c785932326148421b8706807f3e640f68ef51b5a00fc7d080c31ce2446c7b240c383ce3c8c0f68ef51b5a3e647d482a927ca1e6c3e687951fc600fc7d0919109d215a428c914d1e96480c014833f22163ac201fc00502ee3eb4a4181e7000a36b406180ab000600647918fab1f5219547cc90b51e960aa40fa81ed1dea0ac4a438151007e270a0fac1e7000a36b406180ab00063c8c2c4804b1f5105de0f38f991b5a07b477a8f2324aa3ea2061cfa903ce00140f68ef51f3236b479182a924aa4f947d6879d0f2a1e643cd88951fc61ebc80880c31f5649e40bb8f4b0b1252747588f6522ea521c05440c387ba030a0f6cdad03ce00147b284711f3207b47a580231f4214640568c9719263c8c7d482a903ea3eac05f8e710b2a4e642b384992a763eb20fac00503ce3c8c15481ed1e9601f40118fa10a3202b4a6784c725861e5437d906d23123eb40018e710af624820f6c1e7000a3c8c1dc82a503423d9401080890f3a019444a8fa924f23eaa0f3d1670009058e7f1816325f1059e486816711d1078676e849d1dd507767d38f91299e3e520e6c983145e2a4c52240cf819e46f20e5c35b24bd071e91a81c716ae1d045a941c78e761d345aa41c5964228440e287570e9e2caa0e2ca11165a1d745bd41bf80320eaa0d2c64f16d5068e33188a311521f6c40b82c3068e4c720cdc03309110636002914724ad061ea8c88fc82cf081c483412f800a01140f0809e824b159c77940af9b763c247de91611ef102a66ad8005015e008c72081251ce204bc3588e6d02ae39cc73b81970ada44b492a86fb1c72392c28f80a909ca475a092ce73000a049472580a9000647cc7304125800a008c7208bf317ee049400190f721ae4c8415a8e391cc24dac3ce87e71ce619748888b371cad04960578e73000a0aa489a865d204651ec73340af89a200146ad80ab0006008c7208e6d257e1e643c88bf317ee059c0c38e6129f6399c02480d522b2124c09282610a2202bc2ba8e730b2239c4144914924ce43042af40af800a39b46ad80231c8202bc7258e7724aa39ca0c3c1671ab6008c7208e6d032e398427d80d50356049450284771405059e0028d5b0156000c0118e411cda4afc3cd9011032e02bc725815104d2035471c81ab0a3e39cc88a8e77021a0f0432a8e74825f00140c38047252a12bc0018e61003a008c0a884a91cce2fcc5fb8bf517e2390424c81670be617a42f68e6d025e189408b817b1ab6055c4748083121e516447e8911027604cc3cd869909d609648db886b2022221c29d87ff1cee10248844167895e000c730801d004605442548e670b7e390424c8541025e045c0bd8d5b02ae23a448a80832476516409d81330f2a1e64413879102ce452a097ce6d004639d4261812f1c7205ec040851f1ab6335404186270f29061e00284451c72027c0d980a1252a12bc0018e61004605442548e670b7e2fcc5fb8e4109321504736851f0302356c0ab908911d248eca2c850704d20dfc099882902ce245416591211c960e4471f41678d3200cc366884f1172122498593ba824b0014010802329da1e6440f817b23b248ec9188499024a000c03184a11cce39c49dc8e7502ce02bc9c2804b1ce5059e0028023096e37020afd4830009) (q (ReplayFast.packedGroup 6 0x2ae0558002804f009c00140a7814e000a01ec03d000506ee0dd82da83bf065c0ef449186ba12421e6c517079912ce263854c84cf07cc133428d87720a3224bc327099507de0fb81b0892b008c77c44838976061a167d1ef030d06260c482ce88f7453c16b43f9804650aa1f9d127030d0f568118186819b0fe40c340c9819a0322098c0230261095e35e8256878f0f1c0c343c1a40a061a1bfcf5b263d0da642f81868697072480343478ec63c42131c04504c50c4e056953a84e344d40c341e983d23002039c03d00e501d601e807480e300f403841d3879e320a0e4c271030d06de05680230a550606024849682770f3c63e40b184160f6c18b40819ad2060428f808101763654238826d0156000c0568d91035a10dc6d782a7016236c432a81d32992289413484c30a42367c25483c08177365413680ab000600fc165868d1ab60c4c05d80cd1ad20d2c0c0851f0d1a356c138801d177e2f0c1dc94870b120fcc23e8cef082e367c411881b104a1f9c7f18793273a217c0db852d027607f49b986610cba4c040e488cb09de1c12189cd950156000c01f868d1ab60c4c1a381790332500c99543479b2a02ac00182cb007e1a346ad831304da02b41a3946d069736441e38dae868f1a346ad801d1ad2147c68a84e908f64784980881b104a001c7f18793273a07f442f43138156000c136803f04e23654165812d00be1e3c40e8fd11b5d0b46211829d871a0aca12ad3f1044e0aa444592a71da9086e2a48090830f024405682110396061a0f8c49506d2063c16841cb84da065c141418784da0b6c250923d061105de05f8447019712a401f4091817e012422283750682258404893fb09520f7422382bf2376049c14481770aaa30548f2848f0cfe00a496480cb0daa483c1c885e308d60934158870f08be07c2065c091017e012425483dd088e0d040bb8555091e00a42228375057e25848dd82890366072c23c834b04360874065818729ea06120e5c0bf068212a41ee8555024e4794027825482ef02446e080be812302fc285809082af27444f0874513bd032e05f804908f20962048c1cb0046013c0bb81cb019600a405f842500460dd415f8049088a0f3c02789610562521ca46908f05f645dc0ab80908197008c02781510195055e15883cf06ea0afc1a0896107c201240ab9487291a5484006838d092e30542ac93950ee207d423541cb817e0dd415f83410366012422283cf009e0b6c4b0829d03960c54165825900520cec248801709ee1b6424b85e5267a16e455d83130cfa439426792c921c20714235425984b20a0a165c4a1007d096616d82cb0f7a0b0a0e5c0bf00920dd41a083cf12c2072c21a8258853b02fc024847920d2096602784fb04ab13940a8845f11ed032e01184fb08be139447b40c9802a032c26d40bf84da154c06481f30a76032403e82db003a258414e828305b20c2424e84c10a3208941618255105231042cf82590b32144c40d80bf19020a1212cc2c303160c2403e8589290e12fc98f828512c654da12ac18b003a11c43cb881d25560224307806281930a7429b828301920842098c179068e12ca064c03305b6127403e801d08e24afc0cb87950f321e6c35194592476209c41e8791202213ac27794fb245e0dfc09983d5098215a409894332876120c62085810c1a1b8c2a78259236e095441d87ff0e321de4a5f80c887ab0b6c95f87990f2248bca7d849d032e48ec1708269257e1e6c808879d101a16240cb830926c20cb419f931f09921c0c1ea83d70736081c21d8cd10585154e29b82ca83bf4afc3cd90110f2a01f409881df2865154614192bf0421148e34c803309824e4c24287d30afe148c27a4549815a084229dc2e10046084229cd3512816028a29bc28305b60a7422b826c83db069c0f6436f89520dba11cc0ad1bca08d411c81db0292416c139804701410b060f984b305a60604160428d886e508c9c0828c8627092418941e7812e3f7201ad06d203e00d2089c0a91cdd03a60f38112800b03a4002433986720012226c44d000907ae0f580048a5b487400244cb89960012248c491000902fe05f8004821b0434002406580ca001225cc4b9000914ae6b08004827b04f40024109821200120fbc1f7000914a60f390608a43079c7ea446383ce118a289c1e721010da60f383688a1f546c002450b9fa60012284d19300091406a7c800489ef3d5c00244e583ce4c4a0f1c1e30009137e87480048463079c11844dd9a2e0012192c3250009136e8c280048993079ca6a44bf8da6001225bc1e7292d12d6a4580048967079c6b64405880a0012116c1e7045912c60f38ec887b3079c1ec44ab83ce3ee2253d26f000901a60348004894b3a2c002449583ce3552249c1e7202d0fa60f383e8891b4c9c002422b83ce08aa244cc57000904660f3811888ff303c0024479a2d20012236d2c5000911ae0f38f28845f079c117446783ce2222232ce350009117e0f3938488b345f40024449a14e0012223d159000905be0b78004888b45b4002443b9bea001221ace310009109694a800488231114002440999520012201c4b300090f86933800487bb4da400243cf9ea600120dec1e703790ed684d8004875f470400243a5a28e00121d1d44900090e6660b800487073f340024381a18200121bad2d900090dbe9dc800486a7) (ReplayFast.packedGroup 6 0x79c0a740af969e2cec5708b0f0d8a109c1738ab3015e098412085cb01ad02be3628b4f161e02bc2df80d7847a474c57940af80e608f41c9840680d709a426984d1015602b40d18b09159e0a3c588875901ae109c3bb8b1305d20b143098655161601ac32e80af0b0a0dbc814406b8c92111c0358f7f16723e52162cf7d1f8236fc13ac52f2669035e26984d103462c24055828f16221d6456782c5161a09d458585cf01ae2a9c17486150cca1b1c45240d78346134405584d316120a3c5888acf0eb20b1458682751616173c11e8af101ae4df40ccc6f10541035e0d184d10156134c584828f162208f457883770eb22b3c1628b0d04ea2c2c36488bb0fda098433a86710d522c1419a83050b7a0d34026828901ae06621a6c3b907f6038c50e43058346134405584d316120a3c588823d15e20ddc3ac8acf058a2c3413a8b0b0d9222ec3f68383060a0c3c3ba8a1d0e1e0ee4071433584c216ec2dc83050c9509d62f38274858b167c2e48447017e0ba4553823d15e24a1c45c887f06690a3e56783c7088e2c3405f862d04ba0ba4553828f16260d1c58a82c5066b2fbc1208b0a858b106444387df05890a3e1e38447017e0ba45538b0d047a09045788b0b0d36184c7e741a389a6134405580ad03462b6c1478649088e2b7c05f833505ea2a8c3af8269047a09045648add06e21a6c2e0857f06fa349419886130caa1fac3f887ed15ca21fc468886710260d1c42585a30b2e2b9c1a68b3925aa1c742b48db686fb0ee41dd83c5159a2b9434f86f0866b111c05f82f515462b7c3248adb0ebe2b8c2e4823d04822b242fa8c1d086e096a147c4d109a6068c56d875f01560f1c571828f08d60bd4551823d04822b2456e85cf23a6307457283b90e1d0a3e0d184d101560f1c571837d09a62b6c3af80ad0eee1dd414782f5154608f45648691060a40a456e85cf0d9222ec3f683c3141e0fec19a81b087870f0c60e430f82d60a82182c4d107ba0e0c2ac823f091d0a3e4b0821b017e081c1c18fdb138d068e26984d101560bbc206821b030e02fc1ee844707060f1c21386f508aa11ac3ba86ef0ab24b24312836f03460a3c182830f08020ab222ac75f1679109e0e2877708d50f1e2f583c6880f46c45878ae113ba2d3c5a682070cd5031e2f78407018e2c3a203c2ed05de29fa1fcd10d0ebe1d4c58943c784c20e5403943b3a8c227a21d1c9d500ae2a0219bc215069d0a9e1548000852b135452442278d7a1afc5bb8cc8833319340c640d787660c5a03ad4371731003601e80ab088a027c2908191004e0a2c03a8251001a0af400b80d703ca133c95091f51c7e11aa0bac9c3137a0bdc4da40ff8052040c07f8d5d0d5a05d205dc38f124902061368da91b5e003c0568d7500da36441538199017636c432a85ff24f2428c4498dab101638cc1cd8081043f07941fc40bb9b52003c0568d7500da36440cc8daf04da0c5c026839b022e38cc6d5880d10c64e6a036c00f1b5202b46ba8d950002007403692851ab602ec6cf8033043e1e3ca63805c843f000400780ad1aea36546d4806d250a356c00e85b68177000400780ad1aea36546d4806d250a356c14a80ba80db003c6d480ad1aea02ec0008daf1b2a127425d8d9e801f00046d78d95044e0b2c24e8d9f0092003c265881d09ed003e00780011b2a089c24e8d9f088e167c1ba82b5043e36c46d78da904da364493c888d107e32b46d580230d6201b46ba4227801e36bc136821f1b6219544bb421f801e00046d78da91b2a0af425a83170a16028c6c880651b3e1c0c6ba849d12f206640b58908801f36bc6d4826d001e36c415e84b501463644032804d036635d408b90f31b55003e007803f0952367c24c8daf1b52365413686550bfe130c10f80a101460114023822706ae0a2419b8d5b29d6285ca688d90866f3654000801d1b5e09b45e2948d080652cc6c84227836636bc6d4826d17822f141b6831507c2109c6ba8dab053243cc1588d90843f003c01f8bc1178a0ad419b8273008a0afc0008bc1178a027c18a84351aca0e940d58227043d0cde24c8daf1b5236541368289066e16240628d9129d652a46ad43378952367c2618daf0bfe09b432a84991b2a000400e8da908fa2e1441182a3054e225444f8d9117ca186c8a980df1b661bd438a85ed2911003e24c8d95000200746d78da904da2f042df85910cba07241e38fd10bba0e8c8808d911046206c2cf809f014211141da82b1112a3f8c0c081b3057e36c445b8be523761bd46d9833708aa101c1ff918302f20e6c8c68d68800336bc6d48d9504da2f045e2803d0156009c290809f051600fc15e82bf1ace36c4143800100ea003c6cf428b804e02ac14584af00e9148601e80ab0141145e01e8025013e0284289c07525c6000a27bc4a9088e16cc1ee836f009236545e0809f088a46ec158815501be356c2c48bf91b51132e25484470b5a16cc2cf83dd06de36c41368bc1178a226c25d809f06ea049c15a8501195a14346d544bb84da0dbc6d88655015a02ac6ba829529320544a6c84fb13c90a56254844706de05561589520809f013c0aa4151809e0542039c04f0529000e039800280eb01d4001407180e2000a03cc079000505360a680028297052c0014287850e000a037c06f00050a2e1458002895f12bc0014147828e000a012c0250005))))) (q (q (q (ReplayFast.packedGroup 6 0x8140e48a7313ba28c404d80c715c202fc20683dd023e2d34213875d02d603d45808af30776296a057c00909a6134405580ad015e042c06980c70262026c0f3824f01ca09bc17b826b05e62c245328aa7162607e41628a1d0eee0a5ca0483f5023e2bdc1dc8af1160e0c84209869706621aec08a8ff6821702bc00484d309a202b40858773061204c6063809b049e0bdc1798b0914ca2a9c0fc802d1439042e26884d3015e042c4a981a30ada0c42085cfb1015f002426984d1015602b405780bf07ba034c08580e5023e1dd4130846a823f047c093c3971249042e05680ab09a2134c00480af01a602fc22383dd079e25840d9809b024e192c085846b0eea138409884ab0b661b5426f83e1124a096436c8d14826302ac0c38285007e02ac05f84d105b60f742818447079e25842d986d504da0f8425982e08217194c4a9856d05ad034e26880ab017e0f740c380ad01a6049c2ac842f03de035c2ac92c923e219fc41640d786de00fa069c4d1015602fc22383dd079e0b6c4b0800909a602b41c180e504ca10b4322811f06da125c1cb8427288241041368151026248ec2c480b700524cf2057c65f018e026c12780e504de0bdc1798b0914ca2a9c0fc8a1d005a2c4c14b940915ee0ee41fa86e708262bc434b83310fd61e2440088cf281a1a540ad9085160900b614b83fb2811002626984d1015602b41348009056a026c04c802d015e034c1e38347088e191c05f80d7010208fc32a80d081af02fc77c86551ded034e06980ad0156134426980090136026401682690eea089c10d824101ae35c476e906d0caa042c3cc40d7815a02ac26882690012134c04d8099005a034c3ba8227048216fc10d8ef70caa096c06b8c1f21f5096e10d86550eea16242fa91e90c8a1252120c21b04820a3c7828d7b04b63b6c30a86451672111c774428f8cba170c32b86451e15090610d82410cba3bda120cd7b19ce3b6a113c00909a6034c3ba8bb10136134405580ad01ca054412f8393085a026404d802921420422072c0e5085626b40ff89da81cb04b4215820703f629c2069c0af015a02ac26884d30012026c04c802d04d21c3c07282270482034c096805f0f1e1e5c1308f7d1f8236fc00e92bc84c311546f38b088483089c07280af0012134c0568f0d149210b405992ce844f02bc38783b10989068e21f89530e8e2c52072c0af015a02ac26884d30012026c04c802d03460f1c1a384470c8e02fc32f80e4834709a405680ab09a2134c004809b013200b409580af0e1e034c0d180bf08d6111ca208a48834702ac096805f0f1e1e5c32f906d1b6504ae05580ad0436197c32e86551dc23604784825d05522ce2069c0b508560fec22a812b05ea11aa057c0ad0156134426980090136026401681e7015e0e543bb81a31f6102be0578009056a09a426984d1015602b4113877701a60f1c2238daf047f02fc00c828d1e9a08fc3c787972192020c15192f312fd08fe8a58f86844f02ac00484d109a6079c05780ad0136026401681a31efa3f041138cc7250a10d474141e787f230da0d1c2bd01cb11ac32a8fb281a702ac00480ad09a2134c04d8099005a09a43bb83c7088e02fc32a82bd1b62034605f82a921921e643c8914b1f1102be05680ab09a2134c004809b013200b412f82b504d2086c03580af03ce2cfc55a875f0346197432a823f1f964284120807301a22ee46c08d7f0eee1dcc38f82d51fea1b44069868881a302ac004825f015a134c268809b013200b413482b5015e079c59f875f043601ac0d1865d156a19541208073047e42847e590c90f321e448a5837304ba1ddc07283c706da111c06884bf1dd90976787836f1ddd09061ca82890eee3c220d1c2690345079e05680ab09a209a400482b509a6026c04c802d015e086c0358755029e068e7868d7d1dba1ddc59c83c7088e3baa0a7c0ab043602b4309865d0caa035c864877f0f323b6c085cedf0f220dbc8a58ed281af02ac0568d711af635fc20f836f1ae502be10d806b28860be458987e30f2e20748648d7d1ae2184c23e406b85ea3bdc30b8b12805b0ad41348b3b161e29cc20781ff0436510c0168b4f00d60f2460f8ef7032a35bc6bb8b950c3202542998e890736105a035d44304360bf43f18797103a43246b894e31aed00b6a21821b056a09a406b802d15660bf414b823d0fc61f945808af30f2e1e4419083bb06e2432402e8443176e43ba016c6f504360a8c60f8ef7032a3ff45dc8bb5057a35bc6bf829f172a00b41f38e891af628c4aa082890869002626984d1015602b40358b3b161e2b8405780d700120b9c4b0821b017e11ac1038447070627741e38fdb0ee900265598241168a002410281ff14620c3c5394009956608f45798371063e035c37a8ae1081a09a4a21810b169a1ad4004814f21921e643c8805d26e622e4a08414f9b0235f46b88d771afe438c2c88d79183a496c8ce4009a886053c6be8d711aee0024278919c829f086c864879d0f3222543c8881f16c2017402f8f011dba00bc8fc87872669042e5708269078e0d1c324844716922d4431b8eed1afe2ce476f40d78eba1d2c5a6834716a102be5878ae1081a2cec0578b4d078e111c5a480bf0d7209741738ab3169e0fe4587823d15e646c418f83711aa21fac3f687f51026042c1a4813325a608144ee8a731462) (ReplayFast.packedGroup 6 0x52e1d78289295504fe08a808103e6042401f828b04360aa487d827f02171264189408d89f602040f98109007e0a2c10d906d0f2a0aa403e8107015a11c408a812109e24e640ce88a71282242c08582b1011a06ba090c113299e39d2084c081020e02b404a8591021203dc06d81210552024416c80e3075d048605680951706352401e852101c6009c5fb8d67013d04260848115896a0192084c081015a025407b80db02120a8c15484c905b212449948352821302042c880ad012a2e0c01e85210212038c24c8435168e329a085c49906263fca083c0811916041c05680f6820f07cc083821b0552045499a877f0b12042c83687990f221e540568023012a3e5c0908445013e11e41d781b31d5a41f47368131851252a2090cc8500463e5c2c4882703e6086c00e84710092005401592111f02017426092ef04d64e4c26c8a3525f23ab40e891a50145045608380ad093a045415a83751f0104560858107093a07cc10d906d0f3a227c0118f97093207cc10d8f8106de111c2cf8cad1f39042e0f98107043641b43cc881f1fa200fa084c025028e000a083c521010e0af47ce40ef85fa42e415a802b0141036e15581db014502ce1349510811f020407780b3011e036a07dc49d03c23b947768cf31ddd03be011821b183e03ba07cc95709aa055a04ac10701f60d5404a80ab06c202b449280f902f246ac19580810032020c3cc881f18c646b4224848902c1041e07d80f902f2042207dc355012a02ac1b080ad124a46ac193832b225e041a04ac0f902f2025407d81098932318ca2c808081f746ac04a897d01f205e426b856512c202046318c8719364e3497586131d1902560838095007a00948504095820e03e48d586810cea0d541b08329064e0cac0148105124a008c0b781a90446088426b804d0e22113404a895481f3292c07c80ad23560d541b08327020e242c07d804f01ba2fca083d3ab18c503ee01e80f908f21b8207cc32b064e0d841aa91ab01f203ec0558bf306aa0d841958327235603e40a98c6327560204611818f208e268a07dc35506c20cac19391ab01f2054c07d8bf301ba265c9d5819318d503764ad80dd11ed03ee1aa836106560c9c8d580f902a6242c9ae93ab17d903e60818107124a009204ac0f700461af407c82ab057a0ebc19383290d0246ac04a8675053e113427e86dd0db61dcc15185ed08b611fc12880110052027c0c281af0366242ca6c93ab180631c483e8bec812b03dc04a40f981ee028c70f831481ef011c15f80a0812b03dc0eb81db0d3e1af418a8afd0652025438840f78d3e1dac236809f014608d411b8045007a0aac57e804f03521c4207ac48d08c20eba072c24900e5038e013814d012d034e1aa835f056502e624f8f5c815f04842b140998296025e1438070811b012423c406ba5ae05c2016c009015602b4137805705da0bcc01680970136038c072402d811a0bcc055826b05da002402b826f09a602b401681f914be01ac52a402d85e602ac176800900ae09bc0e484d3015a03ec04c80b9005a0a5c4d08a1913f602bc38782bf05561cdc5d8815101b203e40148a15214204241cb919d144d02be1dc83f7142a054406c832f0fd61fb446888bb015e289c1a3908314561cdc9fe40b982ea295450480f5154a02e41dc815101b203dc1978aa90fd640f443d937f155e047c55540b99fba06c2046c2f30156002402b81c909a6134405680d301ca02e40ba8a09011a03d45578aa50eb2467460e80d929dd02e6055800900ae0bb417980e501f60724056802d01720b2c76d40fb814a27fc4e28aa1002203d41fd82510d4e0662072c09b061e27fa069c2f301560bb4004805704de02b406980970136038e4e28aa101c644fc834819081c705e41dc83f707ca2b1c56580e506620cbc071869b01b22b4456a817b09c613fa072c7eb0fda234445d80af15ae0d1c08f8ad915a61d1c2a1841481a705e4055826b05da002402b826f09a6134405680d300d6029452f801502e244fc0ae83e51595034e1798057039205d452a808d155e1d6406986cf154a230c43885710ae615142988aab01f62aa2069cc1d233a0ee406c8190811b0d1c08f855f07ba2964773849d1db101ae0bc829702e605ec0bf913f01b20fdc03589ab14c6298419787eb0fda234445d80af14da0d1c08f808d14de04fc20a406b82ba2bbc4e5831f065e1fac3f688bb00d62bec057c7590bb501ae1a3811f15fe2be435b841b022a1fd2004c4d309a202ac0568009015e086c063809b01a60394035810b14fe29941798aa7005a0a5c50e8af702e60572085c2f705ea29dc528802d052e280c0b9815d14f9039654282f7161101ae05684d101a602ac057821b00d60024063809b01ca09bc17b8aa71626042c50e85331dae3c046bb861321f5042e532829715ee502420983b907ea2bc434b878481cb13440568a8b029e3c046be82751db9034e2688009015602bc10d80c70136134c0568b3b161e2a1c539837905e2072455980d3169e079c0728a3102624b4c40a810b117a2d34345941882630a5c97d410b8d7a026c539881510221fbc4688d510a8e2bcc5a883270716504c21682bf0211039629983cb1dae35dc76690fb266a16249d48c2e81a72acc539802d052e28c40b9815d160102be00484d309a202ac05680af16762c3c54381ff040e)) (q (ReplayFast.packedGroup 6 0xe40a782a30416043a0a7c0390286070401e809f03661bd439b856d032e00dc18e8197007a027c0d987cd202254249e0853f09d213c4038812d041a12dc1619203022501c601e809f004e0254038814f04920b641d282c2806f065c01b92ea82871cdc3878b950e6e1c3c04a80f7028600441d880db049e1c341d786a72945050e39b80390e1e0ec407b80db0546008c1208067012a027c0eb824f098a1c341d793cf06720cf42ea84671492085c4a840ff9cb6176206ec1eb03e901e61c88114808f008c35f8204807301e439b80dd0046019c0b9804707de08a43878f631ec200e479d404781fe13ec0b980dd00ce319c0a194d91216019c6ac8d97012a17540cf8479025e363c02393ce828703740338f6101ba008c03380ff1ec6398428c85671e361bec7b340ff82e601e439b848d07d2037403382db0286088432f93a703ce03fc1ed832504461af435f8c6f177a30140c58a2c8447114c246809501ee0eba07fc3e9055e0c341ad838f044a03fa0f3c48d0862019c16d817907de085418680a3011a0ad40f3800e8443019c7b34143891a08a410e822d0286027a0b9c0dd02e6019c16d8f670cbe09944c9420589ba14e20ffc1eb12dd07d689e893705ee25ba0f5d13d0eaa1cec4b8417381ba019c03c80950e6e05cc35e9083200a0e541ab835905b61c3c19c83fb0812175471f417381ba1cdc011824112ad037606e80790e6e05cc0f5857d024a1c3c0fa809103ee25a20fac7370afa07fc110820503e904962b581250ad63bc20fbc737096e10e476541eb812a1cdc212813d035a44fc0f5823f0a420094102870f013209cc35f81cc83d71cdc0488c0704ce023c258413d863204f40fb417381ba01e41138173044607ac12d826101ba44e404842658df63d82130c08f1da9096e048865f04b610fc0478edc84b725b4212809512de1cec3a9897112d2155c267809f0146005400891f7072e0e541404259811e3b7a0f5c2270e6e0fec1fb81eb2106040c81784c483d71cdc0b9895707ca1bbc0f542238e6e00f4290809f088a08141118557038a0af481d42238e6e08141118b76840b009404a86bd040a12bc28b4223804a1cdc1fd83f70446292404a824f099e145a127c66d0cee1c32111c69f210635720b9c22702e61cdc2be899904461a7c841920f200a0fec1f2835b0206050c26d84e309f105ce39b817283ff00f4290844503fd089e1138737049e07dc1f183170a71094680c85ed09ad093e1138737047e05ce0b98538847f0c640bd823e8483500471280a2847f13ec483890b08be10fc4cb422789f61cdc11083fb07ee089c2be85410632044c0bd935d120e2464a2887451229089e39b822708be265c21f8999120e25a4841820311e5089e27d898112ce1d2c4bd42218e6e08842be8223844625c44b7873d12d1088e111899b0eae2632111c73f0e96262a110c1f7063205ec48c89070e7e245a06ec0790e6e0d3c24682b9022a0fa41f88391071e088411180dd01924caa06ec4fb0e6e15f451689890a9615ac4cb80dd1c85088e39b8079044204541c882b907e20d3c18c891f02f61cdc03c834f021204541c78319091a0fa424980fe844304541c782b907b612341f4834f0442150418c822309f6044c0bd935c8447040c81781eb862e07aa110c115071e0ae41f8848d07d20d3c2be8985205e040c036854b1cda3bc40c7935c840b1b7c1cb839500e107fe39b857d28021cc433784d7038a12bc36b4159a6862ab203cc07903fe253a03cc94900f224f43ad875512960d1c4a6407982b21cdc08c82d1022a0e3c4a580790eb2133c4a1407991da249c49f805700f1056604a87370046019c16d81ff129e1afc825853906861374967894d10ae114c1ff893d070e0e2c3a8815883ff252439d87410e9225344a5876b127903862b680e083ef008c0fb41e780324fb20edc35d06ce0aca0d7c1af034a1d5c3a58b7e835f0694597873d1659068e16d8f3f0cba3d3202fc05d00be00cca7b419d8bfe030a0ccc69d24c1064e1548fba830b121430184f482ff04d4089417d897a48bc7c54045808a00a400b92b7014905d62d6844682e7412c18b410182fa0592022c015002201147e38925020105c6771836f1df105be056800e82d748a46884161928623b4103893c82bb00f404f84db02af009c8e2414f804e025a053c11b12490236053808c829b05e491d8f6a82971d344f540b9807e128405c4147a68a4cea09fc65d00ce3bda098c11b024d045624682b28213123414e408d804a051c0384067811a02b404a8c9f0102019c01e8521013e075c083c0e304e5019e00e808d0212045475980231f46041c2c480ad0316459491d879509321274165883d1f0e0c4c1a0836f1f6206cc0338fae822b11e41128081022a39ca084c08d1f35041e0468f9b020e023405680231ce6020408a809f08f206cc75981090f7a042c7d84115809200f422b8f86821f021c7ce41099f463e6c7398eb30ace4c0a083c081011a041c01f8c9f022a521c05680db01ee02541d783091f5e508c07182cf07820ad41ba8f86820f02b406d80f70052025464f814a811b02b40f98023020e0204084803f0516086c836879d0f362254808808d01ee036c08a813f0b12521c087857b026219b433b8711148104c6056809502620eba087c10f16c23e947a78cc51f65) (q (ReplayFast.packedGroup 6 0x3547bd903100d1035624e8477045e4c543d48eaa819700dc05580bf087e2c7ca7281fd1f1a48bc7b740c5806e02ac268803909a607141e38447017e09a400480b1087e1cdc350807905be197c5968b270c3200d42d88d96816300dc05580bf015a1cdc0408c1f03c24324095879d277e225415a864901f63b5c6798ede80f301e401b8737015602b40d6913f0162031425b821b00f200dc056913f035a07dc062ca2114521d4c51240b1806e02b40558737016207dc25b821a816300dc26a8079015a44fc0d680390e6e28a4512874d0e76289c51583950d42456c9078fd91446284c79d407981ba01e42538039006e1cdc055821f038a10a41e382bd0c9101e60358077007200dc39b80ab038a025482586bf072a0f1c03c83a5285501e61b1825f0c921cca035c0ad006d00e601b80ad006e134c01c81c500f201ac01b80c509aa00e425387370572523405840c580d6032c39b84930072071c05d80c501fe1102062c039018a015c06a874d0e762a7206ac039153d031606289f90e8227d2062c74d0e7627da035c0cb007200dc39b842304560314269806b021e035408a80572a05045601c8a910e9a2a3a06ac14b13d901ae01c80d500d61d643a98a9b00ae27d2035c03901aa01ac3a78a9500ae27ba087c3b3167502c637081ab0fe501e639b82b9016201e2057c471104e006403e849d1c0a148c8d64093a57e1e6440f81bf003213ac0ef806280f310c403c80cb0e6e0ae401c94c3015e0b6c05f821b07060ad40878179022e024c14882d7059a446c163409385b611c410d80930ada046408a83088233086c14984730591024e16d82d306220b8c975930d0125045e39b948d0571045637d85ff0e2e131c049851911ce4d1a087c1cd03e2517416040af8e6e530c15c8039021e197c32c8fc51e163dec6de8fbf095a065c0578ec1034e0732087c737298600e42be8125164903fe02b8138819702ac01b4079806e026c03c852080c302d403080da816b366c24e8da680c3065c030407981ba1cdc294838f007201e405a80570196031406aca0d0ea61d3c5a640cb8e6e14a41c780b5006e026c06a8aed00ae2cfc0e48b6905da032c05f40d58e6e14a41c2838f039202d402b803701360ae406a8af515d60b9455e8337147e536c176821b03e251b416040d58e9a1cdc294838f016a015c01b84d1167502d605a89ed13d61d344f440b5816a27d43ac89f0816b1d4c3a789ee80f31cdc294838f007201e44dd89b70e9e26e203cc03901fe01e405a80c589a200da05ac0391512509c54240798e6e108424982b900f207948258de9024a13949f8865f151901e624c81b303de15641ee80bf010245049f98061016900e601b8737015a01e41c880390616107415040798e6e01e406280dd00ed031682583170e5901e606e8037015a02ac39b810f00f204c403b8037015a02ac2ac826109a200241ee80bf087e0e8c2b680b5890e3d8203cc737006e02b406e810f015601e408a811708521cbc08c84d10cde0f7422383830db61b5c08f85e3016a10ec06a40b5806e02b40558261016a03140d641178e6e00dc056810f01560af408b831700d23f641cb829b07c602d413041198e5e19fc337855d21d61b6a08ac737006e02b406e810f00ed01e608783570556143c8ad80a5002a004403c410f89260e4408c80390a521b6c2b0850f22490426158835280ef01dc0d740dd89a600da06dcf8d093a3dba057ce811e163f147bd911b1b7901e605f835706ca483c09386db020a19cc28a808108ca0ccc0d589fe80ef1b0c0d2406b93e22d3c02b8a96808f43fc4eb8057150500e61c882b2806f01e402380390546025407b80db006e1af408783af072a093201bc73700720a8c03b80370ffa011c01c82a30e6e01ac97083d9053200e4151804700d64b849e4873700ee01e4033803704c64d345de91fb07d62e546a9891e80d71cdc01c82a300ee01e4023809f00d6087410c82150052521c55d823080f3011c01c82a3006e1cdc03c80770ffa04540848b6680f3011c01c82a30e6e01e4907825280f31cdc03c8027012200dc01c82a30e6e01dc0ff82f52279011e01c82a3006e1cdc03b8047015e009c12280dd0121043e35e838b075d02be01c82a3015e092c023873700ee483c4ab40af808e1cdc01c82a300ee00dc35087fc808f03dc01c80950e6e123402380af02120e3403383af05b62ef41548c74815f123439b8039054603dc04a824b070a04540338c67075d011e39b8039054601dc0138245008d01de1058429053d011e01c80110052011c1c88091006e24e4179917880d7027c01b806708f2087410a85d51459011e04f8037012a1cdc08a806708f2087410a80470baa09445164037810200e415181430dea1cdc08780910552307c03b814f006e15b481b81b30a32147c1a0809f0146005410582ab0e1e2f8481d806b015e3afa0a7c1430072043c04882a90e6e053c4bf8b950e1d053e39b870f021e024403b814325d61e743f380390546082c60f843f0e6e0ec40a7829908f61c3415a86590d4e1aac8128300829f0f9c1ef890680ef00e408780770121043e01c82a302861bd401e809f0366043c16d81950552053c2b6819729e21f2c86985072a1214fc0b98c05082231ca0b9c095007a027c013852102ae09cc04c929e829f021c1058f70821f) (ReplayFast.packedGroup 6 0x4af43cc879103aa12040f987b900a654cc0008433087a00c409b405380260aa432e83d50392006400092bd0f321e440ea879b0f9a1e743c087e70f3e1e5403e8433087a007c2ff804b04f61c0437c858b03b21fd442388450ef622e423a851b056e533c3e9863900a501e6009803305b60aa403e801f0096320426187010df2146c0e7857f037501d637c8cba809f00fc000804d009e1284a4c80cd1b6a4a146af404f809a12840c3800103e601d412a8482809b004c00081f3015601340ae815b004e00f404f8521012a13ec07b801702d205b4027890b120a117c205843d086e0e8440288bd04861af412b80970749013e00081f3172a0642026c0ab007a027c290800b012a00040f984310aea109420881ab02f6059c27d8d1102a6242c12b83890726117c00688fd05e20ac447f400b8102004c000800b1f4e013401e80ab013e10440d98113002607cc13b404d80260014000846b001600ac98887990f5e1e440cb8021086610dc21e811309e204d4026801b05e24a42026c01308d64c443cc87af0f22065c0108c4909e2352409a801b01d6001c05e869b00b20cc413587eb19561fd2015c0131f3d002e0098005000211ac25b800b1f8239f465b8cb9031e12d47e180870bfe04d470280c31f21002e009911b1ced00160098f6a80030004002801300ce3daa002c0790002019c0568095000a00f4290809f03ae00ac0058095015a019c01e809f011a092463380e3062900ae16d82a918ea041a005c03d08f202b404f81b300ce013a002c00108620014005857b012a2ec411c400b8002019c7b38001004602b403384310af60014015809500f2022c0d9817903520b6c848879d112a1e547f180a300163a7c79e852502ca0ef45b0804d1ee1002e00080ad00ce10c42bd8005005601e40bc81a905b642443ce889500163a5c93c80651d49002e0008023015a019c218857b000a00ac04a8079011606cc0bc81a905b6508c848879d112a1e547f180a320b2002c7b4804d800200140d48431015a15ec015804c81470b6c7b68f731d423d248c6927907360c5c7ba408b80460d0411b8235014605240a080ed036e03cc8fb83451ec500ae0e893b0800b00042bd807900ce02b4218808b03a2001411b85cd0055022e000857b00f2019c05684310baa42443ca8fe3005608dc0d98e650002019c03c84310af602b42ea802b046e06cc03382db0552013e01187d88057000403c90910f321e4400c80ad025a013c109809f0056042c02d404f800202b422c808b11fa0e4c027408b8002019c16d80ad0862244a03cc16f000101b628c84ed01821412000c0010101017604a85750a223b3a000ced500da0844000805d1de23bdc0478079183e3bcc28c808b089601fe04a8ef9184e01fc720408ba6821e5403e943302e101e660f93410f3a22543ca808f08e201f41dc8ef70bfe012c5b085930b1e01e4a678ef280f3004c6148c2b1dfa131c30294390fa501760368079007e004c1088c1f26821e643c8879d0f02006400083b9211a12840e482cf06d2195c61a933500ba10341bd802f0886205445e844f26ad01e6108806d183e4d043cc881f0f221e743c08019007e3f4425081c917060f041b4933500ba16341bd802f00623c0400981c9094253f4a1687870f6a21fc2d4813f0bbd01b676a806d0a4201e424c84af0042084460f8ef7007e381c15e8ef880f302ac01e809f0a420254013828b0a2630cc360866d0cf21af42ce85ca80db01b4000c001042100de0098efa8003000476a8ecb01023bc460f90c90f3a225401b8ef724f23be201bc081183e3b2c77881a1006e01e201ac82700fa00e42608c41006a50ca03cc2cb1dee01de9b1803e806f18940408c1f21921e6440f8ecb1de2023c3cd90110f2a209c3ce880d00fa510c1b78ef31dc650cc01c80630982310477b803583421c0c6238b2328610006765803d0156000401a83b5006e01dc61c8c1b1876008432a90b480ef02ac290806b812a0096012803d013210d201bc4311d96000401a81a10362309c055803d013e055c290809504e60a1c71f4035815600f404383b51e05004e01a87370e1e00dc05682b1006a1cdc00986ab0161004e05a808b006a1cdc9709487076212d426280c500262e5403b4013a82e022c01b80350e6e0ec426280b525c212d4062829504a6004ca4380ab012a0934035824f0a82032c2b2807902a2044c04081c1026a03a407c82cb01be09e488b81e90211032e2538076818b00d439b9065070240ea05ac0350e6e1a9c058c3b10e19022e0358737006a093c5f0803707da0fc404a80ad0476124c04580b10a02470a058d2e1049a0c1c052408b806e00d41ef83f101360a6203cc15915622b143ad8ac280ef00dc05681ab02f6290a035c0350e6e414201cc48b29f500d60358737006a076c11d82b900720e3424980d3021101861b1835700e500d601b80ad0156025401c82690e6e134c2688009038a01dc35e86a1078e111c05f80610162197c03c80b5087e2cb458f8b27165207e410186190b8a29ac4eb8035085e046c8a4808a816b3b9424e8ed680f300dc056806100f202045ca83a88163078405a819701b5018601b80ab09a200e426981c5078e111c05f87370d420e54004807904d202c421f80c500c202d40d9801901061e643c880cb0cb2036c2b680e1163a)))) (q (q (ReplayFast.packedGroup 6 0x10d41ba400f849208f4151826901ca01841ae83931e9a39fc00784e900da068c165933480830004004804f012210dc218892900b624cc02082bd06fe3d32020c05b001200040f9803b012210c449480070b7e01cc0918207040207ec4988e3f123615d404e80c90082010c07e80168083004c00480010076024421b805b086224a402e80590b7e01cc0918297125a081c4988433000e036452e80410ed2017a039c013000207cc0048091086e001c06c8459124a049c1c4804114ba010a02dc0010012013c04884371e7600040278009012210dc7a38001009e0024048843700e607cc040805d00b210c40cb8e3f1896313c0d6805b027a024c7a44073839200fa036c09120da1e743cc87e70f220bf407782b506ea02e2021c0430121017e1df893680bb024417882f5126501665058090809f002400380950052521c027803d0a420a2c04c84350cda22b2027c007291a521c23783b105622e5425a8155001203dc218803b067e00a41dc8059009e166c2f88d5d0d62113414f8405076e1dba02cc0090076001c00081f3086201cc17d83931a2a0054064809f0aea016488081810ab24b6a02cc0010012111c05c897311e9013e00985bf0012024400081f308b2049c492828900823074021c92b05ee2572020c091126a0bdc4c8400b893a2ce405990fa801302ac01d8007000207cc218808100fa002c16d81cb030e02fc14182d90aa211c401f804909521e543cd836f088e0f741849011050a16cca6782e1009a017498f86f50012010c23b853d0a3e41a4161400b815602040038001086e002c79d9487096a3d9c2c4804b1ed1002e00080070156020421b804f012a07cc005805300b2072401f804100b7000421b803b000e10c47a18f4706de12a40cb80291e9e111c1ee85b3091e3d341d3805c80b302040008007015610dc027800b03e610c402c8f431e8e065c02d82cb0011016e04a836f09523d3c22383dd00520124834848f02523d340d6850f22924a7202cc0810002001c0558437009e002c029809503e60106014833f290e52341d88b950b12051c9f9926b0082033c16540538552014c2c48f4d00ab3e1c7cd84b502aa065c9b6844680a7521c7a6400b8102000421b80ab000e07cc0058039083e54147a3400b815612740408001086209a417b82f126821e643c8922f040e07ec00584d5018e026c539404f83e604ec6458c6718a212740cb8039067e02cc91d404d8952111c2d983dd02ea025428690b300b900ee0038001096e0cfc01d8081004300140098f9f0026008423581f3257a065c3cc8fb11f16207c922801b051600fa01dc007000212dc026803b030101360038001096e013422384a9009e0204009844709320cfc01481f3290e52342c482fb02524cec0a68102809f004c0268447000212a424c83cf0092001c25b833f08d6025421880a1099e02041589487291a10d42c482fb0726040c0b08179055248ec7be404d800e000425b803b82aa000425a84b68037006401c80b300c5002e00d800a8063120c066897f172a0ff200dc01b05ee261c04d8a748037294c04d89308017002c17b82ef14f5002e57482eb1519001e026800b000207cc21884fb02a2006c2a08575015205fc040818f000e060c4d181e50355001e00080070036020402680a91c0a002c2ba804f012a10c422f84f1086e3d1c7c084a902ea0f74223850d0a2216cc7a2401b8002013427d8007003a013c040801b08be4fe415480850f321e44018922f005e39b46448f97190a3e040c7836f033a3e72017c45f0552007404287990f2200c4917879500fa11c4278802f024100c6154801d010a1e5403e8471026a51f40bf8bf517e20484049802f86de399a00dc00103e6006c27293f1055208ca00dc00103e605444f2801b00023e6c736828305524e34309818f086e27044f389a307f63d1a00dc01d00024c440cb83ab0f32044c17087910f5e039c17b9290800f3d9c000804d0016013c6ca82db05520064042808b000e0dbc25484471ec216cc1ee879500fa07cc3dc843102a23da400f86550dea238402e94cf1ec5001e7b0802f05b636541548001009a006404287990f22022c0f987b9087a10dc21987af009e16fc0438031000e016c01d8e5f017a4fa400d84a30d3a5014419403b805e0d4416d8d95055200040268019010a1e643c8808b03e61ee421e843708661ebc02785bf010e00c4003805b09320bac17b87950f3a227c00580791cc200ec02a402f9cc23d84632804d05b636541548001003202143cc87910f36022c0f987b9087a10dc21987af009e16fc0438031000e016c135805309320bac17b879d113e1e5400587b300f200bc02acf630d6204347b4402fa02201f40df8569286601b427980750c02211a003c2db04d6021c0038033005e01547af8e5f18be1fd437993e90fd613cc198403183aa017c0188058811701349538000806300cc018805398be1fd40da404f8102013401f8001009e0064029808b257a1e643c8834b1eb9022e7af82711edd014e0268019007e0724000804f05b610cc21b843d03e61ee40298e6318d231b409a90910f321e443d78059000e4dcc9f481990035014e0278f670002013402781f30f72006495e87990f5e021c6328052810f31245f54053809e0b6c154803f009a19741ea82b5070606cc0e480190002) (ReplayFast.packedGroup 6 0x127401880811f1213841548655009642d423b945f1e85001e00080bf005600249428081022641b41548197266a001c3ce877f09de13ac4068589006e0124297801f1f1201ec196833f010a3d3a024c001017e0024836879b20221e54413857f0d7200ac0cb807d003a11c404c807500a20c8c41b91b7110a4c2c2d34037800202fc004906d0f3a1f9c15480d10caa00ea003c02b250a000405f800920da0aa4089879d0f2a1dfc44a88270b12001c9e3927904f900c600080bf0012126424e80811f1241b4154865500961e742c487e70bfa09a401d402d8102000405f800920da3da47e48f5c801f008c00080bf00124504047825901023b4c7e4906c800f00047b48f89093a066a000c00900560f3c00082db0122086c0c3847100ce001c03e9311032e1e743ca87990f3622544068fe30f5e404401f817709520dbc2d983dd050a17fca6782e1006215d498f84c90e063fc40e1808501120e6c10f82c3035a147c94d91750a7a18bc05084e908ee28dc2878a3323c614d2003c26d00030024003804f06de003c04082a91df2000401b400f809e12a4011831306de001c0248481001200ac059802d015a019c23c834100a6003c231804d036617fc26387950316058a016c02b0012020402d80bd00fa41b42388ed0800f002400387cb0f2e41b404040078012001c1548080800f013c25484470b660f7401681f3079e00ac004808120da065c3ce87e70076010c052826900ae0ad409683830366021c2b4817f14622acc03980b107de06f42108006809f0234040402d8056002432e8655005a065c01f836f1b6100b6040809509520f741b7802b00121954836879b20223da40168fa50db215a48c8939b010e00bc7a781b303720d041c181ed1d6900b6004865506de3da4238804f20da1e6c80887990f5e1e543ce880d0fce006403e84a9088e16cc1ee81f3079e00ac2ba86b10a2200c47a787031c6602141cd832d043e06b475a851f0312520429e812109d20a8408182b50176047c99d8041005a1dda04ac0090cba00fa015c081012a00ac0c382ac812b00ac046c009018a00fa015c283005602547c0402b86de00ac7b0806700123e7404082a9000300242ff86550952111c2d983dd20da012c5ba879d0b121bd43f3803b008609a415a80b70706029c046842f084200043b940959ec202547cb8081090212740578009012a02fc00e906d0552381499a87950f321dfc34c88270f2248bc054813300162124196833f26163d1c1cc8f9d01360e6c18b40af80ce02540478efc812b3d840338ef11ec2120405f849d001213040198c85010241b41548e05266a1e543cc877f0d32209c40f858f030a02ba023c095021100060008046818b00040c94013802605f2061c0950a25030604a80f4805b000401640bd8026097205cc01303b902d604a82568167004c7d340b1812a0f32052c0010a11028e04a84dc8143004c8ce409d812a359204dc00107a1026600089028123004c235408d812a46ea045c09504e5022600083d2810f0004107408580020f5a041c013199501e60098f5080e70004587406d800224f2030c00112dd017e00088e280bb0004514405b80263b8202cc001041101560098f0e80a7004c7bf404f80263eca026c0131d4d010e00082fe8083000417c403b80020c0a012c0131ddd003e0098d9c80133e6c00980010102002424080bf1ece00cc0338471003201f401c886104d209ac13787950f32209c1918791103e48bc26691ad00c64fc428186bb02223bdc7d8858926c2024c0cb845d065a0cfc7d188191e9a15d442c83d108ca1ffc1ce8eb280133e1c00480d7002600240e980811ece019c00784990596111c1ee8f9b1f5e3bdc7d885b3004a00c47d181bf27f211dc02a4031812a144408e804c804b004c04a83090102508c7b380671f363bdc0cb82cb0932111c2d98fb107ba00948c891d91f461624287851106da0a2405b40258026000404a8f4d06120204a118f6700ce3e6c430879b0f9a1e743f3879505963ec477b819709320f7428184470b660124238807d09d24fe401881b3014a0ad41469123004a015c25989031f461594931855f0e4246f2018c0010412083c02b8527028a0be2007cf9b0002003c184808128463d9c00c806707fa02243cd87cd0f3a20344af93f924d616247a680491f5e3bdc01f84a9088e0f742d98503004a0ad41c181b3041e14bc86583d2804b004c00080951f623d9c0338ef701020c24146912304d212cc05b8fa307c210d4052400f801e3d9c040923b25665162007cf6700ce02045ca897e801300040e980811ece019c0c380091f5e195c1f98ef70062061c15284a100ce014c12a400980263ec40408f6700ce002425a83fc8013000404080191ece061c041879d0fce072403384a124761624241825508ba0be415a8049094a5164274812d000200a40e485bf0092438c0048a47001e01840f18a0126c203c468a400f812a00a4a5b8d15020a0cec0c64009975a52dc004946d1a29002615d8359000f0e1473f40018002001c004800f007610dc04a852105b2009201dc007001e00240278521012a3144012400f809e00240008091086e003c1058f4d0102508c4a486551e9d003e00080070012013c0488437008200ec2188e3d03e6003c11e82a3012a020414480431e76002c7a140438092)) (q (ReplayFast.packedGroup 5 0xc247b380c303161264975923b0f7a1e742c48e730fce117402185d30081004e040800700160014000802700260a8c26482a701ee055c16c8047002e0a1c86740138102001c00480010016009c00980670b224fcc9358499093604ec0614013800e0024000808100223d846338e9d0a3e22640358e60802306cc005400f856a0022005c005000e027a004c0010a41001e00080aa800b00f4000c001017e0024040906d0f320014033800b0f22001c0094005800e0012005c0070016003c00080bf00120204836879d101a22543ca82a900fa001c01583ad00f21c3c5b0805f0342311c030805d011202b40d6839b08760c5c05980b900a6020c0498054801f000405f8009010241b43ce8895000e00ac00782b9075a008c0338b610972014a007c00700170cfc0078005000202fc00480810552001c033800b0049003e0038081067e00040104007800e0204000808d017d001e00080bf00560024003808120da1e6c3e6800f03e6065c00e801f26660af418d8019037e15a4274802f0132021c09681b3094a01a400a801121b9006600080bf001241b43cc881f003200ac7c18457007246b4031811304d213a42c4801b0536100c1238044803f057c003401d800e003c00e815f1ec5007600080bf00120204836879b202200ac9cd84b51e75003e00080bf0012001c04082a90c4a00b40078c671daa02b42bd82dd0146030436a806d0eee01941f28316801f000405f800920da1e6c808879d101a1e54154802b00ce45047798ee317fa1dfc01a807f1d95001e0038001017e0024015800f010201f48368795003a11c424e801e801f020400080bf001241b43ca807d0056003c00ecf691eba11a47b1400f800202fc00482a9005611c4033933521f613ac00f800f003a065c77c401f800202fc004906d0f2a01f40158f89299e3e0a00ec067005600cc351800f1df23e9465281de801f000405f800920da1e7444a802b0bfe139c5b04007800202fc004802b0a82008c2ba800f08ca0074040807d20da0aa41d4879d0f2a2254016803704d209ac1378031000e4a1499a90fb022616242c7801f1f1249e401490af1e85007e35d807d000202fc004906d0f2a00c43cd90110f321e447f1802b006648bc351813329ae3fec42c86f90a3a01d43ff801f03fa3ad41cf810080630004004802b1d3a3da49d18f5c805b008c130401d804600048a0855d0366020400080bf0056002483682a9032e1e743cd87e70f9a016402b803b0caa304c7b4400f800202fc2a0802b0012140c007801d005a020483682a91ed23d743ce865508a21f9c04c8057007500762818001017e0024015801d000e) (q (ReplayFast.packedGroup 2 0x92c00b82b102d20032001c0130102004400080070032000c1b58c9f055201c2001c0070002004c040802700320dac00184990516319c6458be9273201dc5ff4019800a41a40074015801e001c0974013801e001423c401182b6003e000828b000e0024000800b00220204007803f004e004c64f8f9b1d66) (ReplayFast.packedGroup 1 0x1000e009c0018009000a025a004c009002a022a002c00700120014007800b0026000400a8003004e05ac04e838900321d9c05a80c300de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33169 : (runProg 6 (evenMask 217) (s33169,get4 s33169 0) p33169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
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
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5927 := (m.poolC false [43] [24, 58] 1 0 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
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
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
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
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h44 h82 h85 h102 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u98 := (R u104 (R u102 (R u101 Z1932 101) 102) 104)
  have u110 := (R u104 (R u102 (R u101 Z1933 101) 102) 104)
  have u118 := (R u104 (R u102 (R u101 Z1934 101) 102) 104)
  have u70 := (R u104 (R u102 (R u101 Z1935 101) 102) 104)
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33169 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z789,Z5077,Z789,Z789⟩,⟨Z1549,Z6233,Z1549,Z1549⟩,⟨(R u37 Z2706 37),(R (R Z7121 u44 44) u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3786,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u82 Z1026 82),Z5366,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1765,Z6585,Z1765,Z1765⟩,⟨(R u121 Z2941 121),(R Z7290 u118 118),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z507,(R Z4754 u8 8),Z507,Z507⟩,⟨(R Z1226 u8 8),(R Z5668 u120 120),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R (R (R Z2169 u98 98) u108 108) u110 110),Z6778,(R (R (R Z2169 u98 98) u108 108) u110 110),(R (R (R Z2169 u98 98) u108 108) u110 110)⟩,⟨Z3175,(R (R Z7476 u110 110) u118 118),Z3175,Z3175⟩⟩,⟨⟨Z675,(R Z4875 u8 8),Z675,Z675⟩,⟨(R u27 Z1403 27),Z5872,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u57 Z2493 57),(R Z6945 u70 70),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3326,(R (R (R Z7776 u44 44) u108 108) u110 110),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z815,Z5141,Z815,Z815⟩,⟨(R u91 Z1585 91),(R (R Z6321 u44 44) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2778 u38 38),(R Z7159 u110 110),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z3825,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5420,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1834,(R (R Z6645 u44 44) u108 108),Z1834,Z1834⟩,⟨(R u121 Z2974 121),(R Z7357 u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4777 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5735,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2287 37),(R (R Z6842 u98 98) u110 110),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3240,(R (R Z7668 u44 44) u108 108),Z3240,Z3240⟩⟩,⟨⟨Z691,Z4910,Z691,Z691⟩,⟨(R Z1468 u21 21),(R (R Z6003 u44 44) u108 108),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2600,(R (R Z7003 u70 70) u110 110),Z2600,Z2600⟩,⟨Z3382,(R (R Z7823 u44 44) u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3670,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z922 82),Z5176,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1628,(R (R Z6466 u44 44) u108 108),Z1628,Z1628⟩,⟨Z2830,(R (R Z7195 u44 44) u108 108),Z2830,Z2830⟩⟩,⟨⟨(R u1 Z415 1),Z3862,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1167,(R Z5503 u120 120),Z1167,Z1167⟩,⟨(R u37 Z1969 37),Z6698,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7395 u118 118),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z592,(R Z4804 u8 8),Z592,Z592⟩,⟨(R u82 Z1351 82),Z5773,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2382,(R Z6875 u118 118),Z2382,Z2382⟩,⟨Z3269,(R Z7696 u98 98),Z3269,Z3269⟩⟩,⟨⟨Z733,Z4957,Z733,Z733⟩,⟨Z1508,(R (R (R Z6074 u44 44) u70 70) u108 108),Z1508,Z1508⟩,⟨Z2648,(R Z7036 u70 70),Z2648,Z2648⟩,⟨Z3446,(R (R Z7841 u110 110) u118 118),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3746,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z971 91),Z5236,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1651,(R (R (R Z6541 u44 44) u98 98) u108 108),Z1651,Z1651⟩,⟨Z2877,(R (R (R Z7250 u44 44) u98 98) u108 108),Z2877,Z2877⟩⟩,⟨⟨Z475,(R Z4107 u120 120),Z475,Z475⟩,⟨Z1199,(R Z5547 u120 120),Z1199,Z1199⟩,⟨(R u121 Z2093 121),Z6743,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z3106 57),(R Z7452 u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z639,(R Z4838 u8 8),Z639,Z639⟩,⟨(R u91 Z1385 91),(R Z5813 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2433 u103 103),(R Z6917 u70 70),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3290,(R (R (R (R Z7748 u44 44) u98 98) u108 108) u110 110),Z3290,Z3290⟩⟩,⟨⟨Z761,Z5020,Z761,Z761⟩,⟨Z1533,Z6156,Z1533,Z1533⟩,⟨Z2673,(R Z7062 u110 110),Z2673,Z2673⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3598,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z798 u8 8),Z5091,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1553,(R (R Z6265 u44 44) u108 108),Z1553,Z1553⟩,⟨Z2755,(R (R (R Z7130 u44 44) u98 98) u108 108),Z2755,Z2755⟩⟩,⟨⟨(R Z272 u38 38),Z3799,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u82 Z1030 82),Z5379,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1789,(R (R (R Z6631 u44 44) u108 108) u110 110),Z1789,Z1789⟩,⟨(R u121 Z2945 121),(R (R Z7300 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z511,(R Z4758 u8 8),Z511,Z511⟩,⟨Z1233,Z5710,Z1233,Z1233⟩,⟨(R Z2193 u44 44),Z6789,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3188,Z7485,Z3188,Z3188⟩⟩,⟨⟨Z679,(R Z4886 u8 8),Z679,Z679⟩,⟨(R u91 Z1423 91),(R (R Z5927 u44 44) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2541,(R Z6978 u70 70),Z2541,Z2541⟩,⟨Z3339,(R (R Z7780 u44 44) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3644,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z819,Z5146,Z819,Z819⟩,⟨(R u91 Z1592 91),(R Z6325 u110 110),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2808,Z7163,Z2808,Z2808⟩⟩,⟨⟨Z385,Z3832,Z385,Z385⟩,⟨Z1111,Z5455,Z1111,Z1111⟩,⟨(R u104 Z1850 104),(R (R Z6650 u44 44) u108 108),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u121 Z2978 121),(R (R Z7363 u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4785 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5743 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2332,(R Z6853 u118 118),Z2332,Z2332⟩,⟨Z3251,(R (R Z7672 u44 44) u108 108),Z3251,Z3251⟩⟩,⟨⟨Z709,Z4919,Z709,Z709⟩,⟨(R Z1473 u21 21),(R Z6007 u110 110),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2620,(R (R (R (R Z7016 u44 44) u70 70) u108 108) u110 110),Z2620,Z2620⟩,⟨Z3388,(R (R (R Z7827 u44 44) u108 108) u118 118),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3708,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 Z927 82),(R Z5189 u120 120),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1636,Z6497,Z1636,Z1636⟩,⟨(R (R (R Z2855 u103 103) u117 117) u120 120),Z7229,(R (R (R Z2855 u103 103) u117 117) u120 120),(R (R (R Z2855 u103 103) u117 117) u120 120)⟩⟩,⟨⟨Z429,Z3868,Z429,Z429⟩,⟨(R u85 Z1176 85),Z5511,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1973 37),(R Z6708 u118 118),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z3074,(R Z7434 u98 98),Z3074,Z3074⟩⟩,⟨⟨Z603,(R (R Z4809 u8 8) u120 120),Z603,Z603⟩,⟨(R u27 Z1365 27),(R Z5779 u120 120),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2398,Z6880,Z2398,Z2398⟩,⟨Z3273,(R (R Z7713 u44 44) u108 108),Z3273,Z3273⟩⟩,⟨⟨Z747,Z4984,Z747,Z747⟩,⟨Z1515,Z6105,Z1515,Z1515⟩,⟨Z2652,Z7042,Z2652,Z2652⟩,⟨Z3467,Z7851,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z181,Z3754,Z181,Z181⟩,⟨Z989,Z5261,Z989,Z989⟩,⟨Z1655,(R (R Z6545 u98 98) u110 110),Z1655,Z1655⟩,⟨(R u57 Z2927 57),(R Z7262 u118 118),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z484,(R Z4733 u8 8),Z484,Z484⟩,⟨Z1205,(R Z5568 u120 120),Z1205,Z1205⟩,⟨Z2117,Z6753,Z2117,Z2117⟩,⟨(R u57 Z3117 57),Z7457,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z645,(R Z4852 u8 8),Z645,Z645⟩,⟨(R u91 Z1390 91),(R Z5848 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2439,(R (R (R Z6925 u44 44) u70 70) u108 108),Z2439,Z2439⟩,⟨Z3302,(R (R (R Z7752 u44 44) u98 98) u108 108),Z3302,Z3302⟩⟩,⟨⟨Z768,(R Z5038 u120 120),Z768,Z768⟩,⟨Z1537,Z6176,Z1537,Z1537⟩,⟨Z2681,Z7067,Z2681,Z2681⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z803 u8 8),(R Z5111 u120 120),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1560 27),Z6277,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2762,(R Z7139 u110 110),Z2762,Z2762⟩⟩,⟨⟨(R Z323 u8 8),Z3813,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1034,Z5401,Z1034,Z1034⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z6637 u44 44) u108 108),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u57 Z2950 57),(R (R Z7336 u44 44) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4763 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1248,Z5714,Z1248,Z1248⟩,⟨Z2214,Z6830,Z2214,Z2214⟩,⟨(R (R Z3209 u110 110) u118 118),(R Z7633 u98 98),(R (R Z3209 u110 110) u118 118),(R (R Z3209 u110 110) u118 118)⟩⟩,⟨⟨Z683,(R (R Z4898 u8 8) u120 120),Z683,Z683⟩,⟨(R u91 Z1427 91),Z5961,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2553,(R (R (R Z6985 u44 44) u70 70) u108 108),Z2553,Z2553⟩,⟨Z3353,(R Z7786 u110 110),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3652,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z825,(R Z5153 u120 120),Z825,Z825⟩,⟨Z1606,Z6335,Z1606,Z1606⟩,⟨Z2816,Z7172,Z2816,Z2816⟩⟩,⟨⟨Z396,Z3839,Z396,Z396⟩,⟨(R u85 (R u82 Z1126 82) 85),Z5463,(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z6660 u110 110),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u121 Z2982 121),(R (R Z7379 u44 44) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z567,(R Z4792 u8 8),Z567,Z567⟩,⟨(R Z1329 u18 18),Z5750,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2342,(R (R (R Z6866 u44 44) u108 108) u118 118),Z2342,Z2342⟩,⟨Z3260,(R Z7676 u110 110),Z3260,Z3260⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z4930,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R u85 Z1482 85),Z6022,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2627,(R (R (R Z7020 u44 44) u70 70) u108 108),Z2627,Z2627⟩,⟨Z3417,(R (R (R Z7831 u44 44) u108 108) u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z149,Z3718,Z149,Z149⟩,⟨(R u82 (R Z933 u81 81) 82),Z5198,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨Z1643,(R (R Z6508 u44 44) u108 108),Z1643,Z1643⟩,⟨Z2860,Z7234,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z443 65),Z3880,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1183,Z5533,Z1183,Z1183⟩,⟨(R u104 (R u102 Z2050 102) 104),(R Z6720 u70 70),(R u104 (R u102 Z2050 102) 104),(R u104 (R u102 Z2050 102) 104)⟩,⟨Z3089,Z7442,Z3089,Z3089⟩⟩,⟨⟨(R Z613 u108 108),(R Z4815 u8 8),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1376 27),(R Z5785 u120 120),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2406,(R Z6901 u70 70),Z2406,Z2406⟩,⟨Z3277,(R (R Z7717 u44 44) u108 108),Z3277,Z3277⟩⟩,⟨⟨Z752,Z5002,Z752,Z752⟩,⟨Z1521,Z6127,Z1521,Z1521⟩,⟨Z2659,Z7048,Z2659,Z2659⟩,Z3483⟩⟩,⟨⟨⟨Z188,Z3762,Z188,Z188⟩,⟨Z1008,Z5270,Z1008,Z1008⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6550 u98 98),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2932 121),(R (R Z7274 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z491,(R Z4739 u8 8),Z491,Z491⟩,⟨Z1212,Z5598,Z1212,Z1212⟩,⟨Z2135,Z6760,Z2135,Z2135⟩,⟨(R u121 Z3138 121),(R (R (R Z7468 u44 44) u108 108) u110 110),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z4858 u8 8),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u27 Z1395 27),Z5852,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2460 u40 40) u44 44),(R (R Z6936 u70 70) u98 98),(R (R Z2460 u40 40) u44 44),(R (R Z2460 u40 40) u44 44)⟩,⟨Z3313,(R (R Z7757 u98 98) u110 110),Z3313,Z3313⟩⟩,⟨⟨Z776,(R Z5052 u120 120),Z776,Z776⟩,⟨Z1541,(R (R Z6205 u44 44) u108 108),Z1541,Z1541⟩,⟨Z2689,(R Z7076 u110 110),Z2689,Z2689⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3620,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z809,Z5127,Z809,Z809⟩,⟨(R u27 Z1571 27),Z6308,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2771,(R (R (R Z7155 u44 44) u108 108) u118 118),Z2771,Z2771⟩⟩,⟨⟨Z332,Z3818,Z332,Z332⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z5414 u120 120),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1818,(R (R (R Z6641 u44 44) u108 108) u118 118),Z1818,Z1818⟩,⟨(R u57 Z2954 57),(R Z7347 u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4767 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1252 u120 120),Z5723,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u37 Z2278 37),Z6835,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3231,(R (R Z7649 u98 98) u118 118),Z3231,Z3231⟩⟩,⟨⟨Z687,(R Z4902 u8 8),Z687,Z687⟩,⟨Z1446,Z5993,Z1446,Z1446⟩,⟨(R u82 Z2571 82),(R (R Z6997 u70 70) u98 98),(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3375,(R (R (R Z7819 u44 44) u108 108) u110 110),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3663,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z829,(R Z5161 u120 120),Z829,Z829⟩,⟨Z1621,(R Z6340 u118 118),Z1621,Z1621⟩,⟨Z2825,(R (R Z7181 u44 44) u108 108),Z2825,Z2825⟩⟩,⟨⟨(R Z400 u70 70),Z3858,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1155,Z5481,Z1155,Z1155⟩,⟨(R u37 Z1881 37),(R Z6671 u110 110),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7384 u110 110),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z579,(R Z4798 u8 8),Z579,Z579⟩,⟨Z1345,Z5759,Z1345,Z1345⟩,⟨(R Z2351 u38 38),(R Z6870 u110 110),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3265,Z7683,Z3265,Z3265⟩⟩,⟨⟨Z728,Z4949,Z728,Z728⟩,⟨Z1500,(R Z6044 u70 70),Z1500,Z1500⟩,⟨Z2642,(R Z7027 u70 70),Z2642,Z2642⟩,⟨Z3437,(R (R Z7837 u110 110) u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3724,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u27 Z945 27),Z5214,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1647,Z6519,Z1647,Z1647⟩,⟨Z2868,(R Z7242 u110 110),Z2868,Z2868⟩⟩,⟨⟨Z459,Z3891,Z459,Z459⟩,⟨(R u85 Z1189 85),Z5541,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u57 Z2067 57),Z6731,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3100,(R Z7448 u98 98),Z3100,Z3100⟩⟩,⟨⟨(R Z617 u108 108),(R Z4828 u8 8),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1380 91),Z5796,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2427,(R (R Z6907 u70 70) u98 98),Z2427,Z2427⟩,⟨Z3281,(R Z7721 u110 110),Z3281,Z3281⟩⟩,⟨⟨Z757,Z5010,Z757,Z757⟩,⟨Z1527,(R Z6148 u110 110),Z1527,Z1527⟩,⟨Z2664,Z7056,Z2664,Z2664⟩,Z3512⟩⟩,⟨⟨⟨Z192,Z3776,Z192,Z192⟩,⟨(R u82 Z1019 82),Z5330,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R Z1733 u38 38),(R (R Z6574 u44 44) u108 108),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u121 Z2936 121),(R Z7279 u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z499,(R (R Z4747 u8 8) u120 120),Z499,Z499⟩,⟨(R Z1222 u8 8),Z5655,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R Z6772 u44 44) u108 108),(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨Z3166,(R (R Z7472 u44 44) u108 108),Z3166,Z3166⟩⟩,⟨⟨Z671,(R Z4866 u8 8),Z671,Z671⟩,⟨(R u27 Z1399 27),(R Z5863 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2471,(R Z6941 u70 70),Z2471,Z2471⟩,⟨Z3317,(R Z7765 u98 98),Z3317,Z3317⟩⟩,⟨⟨Z781,Z5056,Z781,Z781⟩,⟨Z1545,Z6217,Z1545,Z1545⟩,⟨(R Z2696 u120 120),(R Z7108 u98 98),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z790,Z5078,Z790,Z790⟩,⟨Z1550,(R Z6254 u98 98),Z1550,Z1550⟩,⟨(R u37 Z2708 37),(R Z7122 u110 110),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3787,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u82 Z1027 82),(R Z5369 u120 120),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1786,(R Z6592 u118 118),Z1786,Z1786⟩,⟨(R u121 Z2942 121),(R Z7291 u118 118),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z508,(R Z4755 u8 8),Z508,Z508⟩,⟨(R Z1227 u8 8),(R Z5676 u120 120),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2170,Z6782,Z2170,Z2170⟩,⟨Z3178,(R Z7477 u110 110),Z3178,Z3178⟩⟩,⟨⟨Z676,(R Z4876 u8 8),Z676,Z676⟩,⟨(R u27 Z1404 27),Z5874,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u57 Z2497 57),(R (R (R Z6975 u44 44) u70 70) u108 108),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3327,(R (R Z7777 u44 44) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z816,Z5142,Z816,Z816⟩,⟨(R u91 Z1586 91),(R (R Z6322 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2779 u38 38),(R (R Z7160 u110 110) u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z3826,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1095,Z5421,Z1095,Z1095⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z6646 u44 44) u108 108),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u121 Z2975 121),(R (R Z7359 u98 98) u118 118),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4780 u8 8) u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5736,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2290 37),(R (R Z6849 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3245,(R (R Z7669 u44 44) u108 108),Z3245,Z3245⟩⟩,⟨⟨Z698,Z4912,Z698,Z698⟩,⟨(R Z1469 u21 21),(R (R Z6004 u44 44) u108 108),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2615,(R Z7004 u70 70),Z2615,Z2615⟩,⟨Z3384,(R (R (R Z7824 u44 44) u108 108) u118 118),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u82 Z924 82),Z5177,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1629,(R (R Z6467 u44 44) u108 108),Z1629,Z1629⟩,⟨Z2831,(R Z7196 u110 110),Z2831,Z2831⟩⟩,⟨⟨(R u1 Z417 1),Z3863,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1173,(R Z5505 u120 120),Z1173,Z1173⟩,⟨(R u37 Z1970 37),Z6699,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7424 u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z593,(R Z4806 u8 8),Z593,Z593⟩,⟨(R u82 Z1353 82),Z5774,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2388,Z6876,Z2388,Z2388⟩,⟨Z3270,(R (R Z7698 u44 44) u108 108),Z3270,Z3270⟩⟩,⟨⟨Z735,(R Z4962 u120 120),Z735,Z735⟩,⟨Z1512,(R (R (R Z6075 u44 44) u70 70) u108 108),Z1512,Z1512⟩,⟨Z2649,Z7037,Z2649,Z2649⟩,⟨Z3449,(R Z7842 u110 110),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z172,Z3747,Z172,Z172⟩,⟨(R u91 Z979 91),Z5247,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1652,(R (R (R Z6542 u44 44) u98 98) u108 108),Z1652,Z1652⟩,⟨(R Z2884 u40 40),(R (R Z7251 u98 98) u110 110),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z478,Z4547,Z478,Z478⟩,⟨Z1201,Z5548,Z1201,Z1201⟩,⟨(R u121 Z2100 121),Z6744,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z3110 57),(R (R Z7454 u44 44) u108 108),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z640,(R Z4847 u8 8),Z640,Z640⟩,⟨(R u91 Z1387 91),Z5814,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2434 u103 103) u109 109),(R Z6920 u70 70),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,⟨Z3291,(R (R (R Z7749 u44 44) u98 98) u108 108),Z3291,Z3291⟩⟩,⟨⟨Z764,Z5022,Z764,Z764⟩,⟨Z1534,Z6162,Z1534,Z1534⟩,⟨Z2675,Z7063,Z2675,Z2675⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3602,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z799 u8 8),Z5093,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1554 27),(R (R Z6266 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2757,(R (R Z7131 u98 98) u110 110),Z2757,Z2757⟩⟩,⟨⟨Z300,Z3803,Z300,Z300⟩,⟨(R u82 Z1031 82),Z5380,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1791,(R (R (R Z6632 u44 44) u108 108) u110 110),Z1791,Z1791⟩,⟨(R u57 Z2947 57),(R Z7301 u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z512,(R Z4759 u8 8),Z512,Z512⟩,⟨Z1235,Z5711,Z1235,Z1235⟩,⟨(R Z2195 u44 44),(R Z6790 u118 118),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3197,(R Z7486 u118 118),Z3197,Z3197⟩⟩,⟨⟨Z680,(R Z4887 u8 8),Z680,Z680⟩,⟨(R u91 Z1424 91),Z5938,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2542,(R Z6980 u70 70),Z2542,Z2542⟩,⟨Z3341,(R (R Z7781 u44 44) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z88,Z3645,Z88,Z88⟩,⟨Z820,Z5147,Z820,Z820⟩,⟨(R u91 Z1596 91),(R Z6327 u110 110),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2810,(R Z7167 u118 118),Z2810,Z2810⟩⟩,⟨⟨(R u104 Z386 104),Z3833,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1115,Z5456,Z1115,Z1115⟩,⟨(R u104 Z1851 104),(R (R Z6651 u44 44) u108 108),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2979 121),(R Z7367 u118 118),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z560,(R Z4786 u8 8),Z560,Z560⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5747 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2335,(R (R (R Z6863 u44 44) u108 108) u110 110),Z2335,Z2335⟩,⟨Z3257,(R Z7673 u110 110),Z3257,Z3257⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z4926,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u85 Z1475 85),(R Z6008 u110 110),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2621,(R (R (R Z7017 u44 44) u70 70) u108 108),Z2621,Z2621⟩,⟨Z3390,(R (R Z7828 u44 44) u108 108),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3710,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 (R Z930 u81 81) 82),Z5190,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨Z1640,(R (R Z6505 u44 44) u108 108),Z1640,Z1640⟩,⟨(R (R (R Z2856 u103 103) u117 117) u120 120),(R (R Z7231 u44 44) u108 108),(R (R (R Z2856 u103 103) u117 117) u120 120),(R (R (R Z2856 u103 103) u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3873,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1177 85),Z5521,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1974 37),Z6711,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z3075 u44 44),(R (R Z7437 u44 44) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z605,(R Z4810 u8 8),Z605,Z605⟩,⟨(R u27 Z1368 27),Z5780,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2401,Z6883,Z2401,Z2401⟩,⟨Z3274,(R (R Z7714 u44 44) u108 108),Z3274,Z3274⟩⟩,⟨⟨Z749,Z4991,Z749,Z749⟩,⟨Z1516,Z6111,Z1516,Z1516⟩,⟨Z2653,(R Z7043 u98 98),Z2653,Z2653⟩,Z3470⟩⟩,⟨⟨⟨Z183,Z3756,Z183,Z183⟩,⟨Z995,(R Z5264 u120 120),Z995,Z995⟩,⟨Z1656,(R (R Z6546 u98 98) u110 110),Z1656,Z1656⟩,⟨(R u57 Z2929 57),Z7264,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z485,(R Z4735 u8 8),Z485,Z485⟩,⟨Z1206,Z5569,Z1206,Z1206⟩,⟨Z2122,Z6755,Z2122,Z2122⟩,⟨(R u57 Z3118 57),(R Z7458 u118 118),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z647,(R (R Z4855 u8 8) u120 120),Z647,Z647⟩,⟨(R u91 Z1392 91),(R Z5849 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2445,(R (R Z6926 u70 70) u110 110),Z2445,Z2445⟩,⟨Z3303,(R (R (R Z7753 u44 44) u98 98) u108 108),Z3303,Z3303⟩⟩,⟨⟨Z770,Z5039,Z770,Z770⟩,⟨Z1538,(R Z6193 u98 98),Z1538,Z1538⟩,⟨Z2682,Z7070,Z2682,Z2682⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z804,Z5115,Z804,Z804⟩,⟨(R u27 Z1565 27),Z6290,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2764,(R (R (R Z7152 u44 44) u108 108) u110 110),Z2764,Z2764⟩⟩,⟨⟨(R Z324 u8 8),Z3814,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1035,Z5402,Z1035,Z1035⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z6638 u44 44) u108 108),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u57 Z2951 57),(R Z7337 u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z4764 u8 8) u120 120),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R Z1249 u120 120),Z5715,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2219 u108 108),(R (R Z6832 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R (R Z3210 u110 110) u118 118),(R (R Z7636 u44 44) u108 108),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z684,(R (R Z4899 u8 8) u120 120),Z684,Z684⟩,⟨(R u91 Z1428 91),Z5965,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2558,(R (R Z6986 u70 70) u110 110),Z2558,Z2558⟩,⟨Z3359,Z7792,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3653,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z826,Z5154,Z826,Z826⟩,⟨Z1614,Z6336,Z1614,Z1614⟩,⟨Z2819,Z7176,Z2819,Z2819⟩⟩,⟨⟨(R u104 Z397 104),Z3840,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u82 Z1132 82),(R Z5469 u120 120),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u37 Z1878 37),(R (R Z6662 u110 110) u118 118),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2999,(R (R (R Z7380 u44 44) u108 108) u118 118),Z2999,Z2999⟩⟩,⟨⟨Z570,(R (R Z4795 u8 8) u120 120),Z570,Z570⟩,⟨Z1330,Z5751,Z1330,Z1330⟩,⟨Z2345,(R (R Z6867 u44 44) u108 108),Z2345,Z2345⟩,⟨Z3262,Z7678,Z3262,Z3262⟩⟩,⟨⟨Z724,Z4935,Z724,Z724⟩,⟨(R u85 Z1487 85),Z6024,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2630,(R (R (R Z7021 u44 44) u70 70) u108 108),Z2630,Z2630⟩,⟨Z3425,(R (R Z7832 u44 44) u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z150,Z3719,Z150,Z150⟩,⟨(R u82 (R Z934 u81 81) 82),Z5201,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨Z1644,(R Z6510 u110 110),Z1644,Z1644⟩,⟨Z2861,Z7236,Z2861,Z2861⟩⟩,⟨⟨(R u65 Z447 65),Z3881,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1186 85),Z5534,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u104 (R u102 Z2052 102) 104),(R (R (R Z6724 u44 44) u70 70) u108 108),(R u104 (R u102 Z2052 102) 104),(R u104 (R u102 Z2052 102) 104)⟩,⟨Z3093,(R Z7444 u98 98),Z3093,Z3093⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4822 u8 8) u120 120),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1377 27),Z5786,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2414,(R Z6902 u70 70),Z2414,Z2414⟩,⟨Z3278,(R Z7718 u110 110),Z3278,Z3278⟩⟩,⟨⟨Z753,Z5003,Z753,Z753⟩,⟨Z1524,(R (R Z6141 u44 44) u108 108),Z1524,Z1524⟩,⟨Z2660,Z7049,Z2660,Z2660⟩,Z3486⟩⟩,⟨⟨⟨Z189,Z3763,Z189,Z189⟩,⟨(R Z1011 u18 18),(R Z5273 u120 120),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6552 u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2933 121),(R (R (R Z7275 u44 44) u108 108) u118 118),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z496,(R Z4740 u8 8),Z496,Z496⟩,⟨Z1214,(R Z5613 u120 120),Z1214,Z1214⟩,⟨Z2136,Z6762,Z2136,Z2136⟩,⟨(R u121 Z3144 121),(R (R Z7469 u44 44) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z4861 u8 8),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u27 Z1396 27),(R Z5853 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2461 u40 40) u44 44),(R Z6937 u70 70),(R (R Z2461 u40 40) u44 44),(R (R Z2461 u40 40) u44 44)⟩,⟨(R Z3314 u120 120),(R (R Z7760 u98 98) u118 118),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z777,(R Z5053 u120 120),Z777,Z777⟩,⟨Z1542,(R (R Z6206 u44 44) u108 108),Z1542,Z1542⟩,⟨Z2693,Z7077,Z2693,Z2693⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3632,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z810,Z5136,Z810,Z810⟩,⟨(R u27 Z1572 27),(R Z6312 u98 98),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2774 u38 38),(R (R Z7156 u44 44) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z334,Z3820,Z334,Z334⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5415,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1821,(R (R (R Z6642 u44 44) u108 108) u118 118),Z1821,Z1821⟩,⟨(R u57 Z2955 57),Z7349,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4768 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1253 u120 120),Z5724,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u37 Z2281 37),(R Z6836 u118 118),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3234,(R Z7651 u98 98),Z3234,Z3234⟩⟩,⟨⟨Z688,(R Z4903 u8 8),Z688,Z688⟩,⟨Z1447,Z5995,Z1447,Z1447⟩,⟨(R u82 Z2582 82),(R (R (R Z6998 u70 70) u98 98) u118 118),(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨Z3376,(R (R (R (R Z7820 u44 44) u108 108) u110 110) u118 118),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3665,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z852 u18 18) u21 21),Z5163,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1622,Z6344,Z1622,Z1622⟩,⟨Z2827,(R Z7182 u110 110),Z2827,Z2827⟩⟩,⟨⟨Z406,Z3859,Z406,Z406⟩,⟨Z1156,Z5487,Z1156,Z1156⟩,⟨(R u37 Z1882 37),(R Z6689 u118 118),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7385 u110 110) u118 118),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z582,(R Z4801 u8 8),Z582,Z582⟩,⟨(R u82 Z1347 82),(R Z5770 u120 120),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R Z2353 u38 38),(R (R Z6871 u110 110) u118 118),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3266,(R (R (R Z7690 u44 44) u98 98) u108 108),Z3266,Z3266⟩⟩,⟨⟨Z729,Z4950,Z729,Z729⟩,⟨Z1501,(R Z6060 u70 70),Z1501,Z1501⟩,⟨Z2644,(R Z7033 u70 70),Z2644,Z2644⟩,⟨Z3439,(R Z7838 u110 110),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3742,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u27 Z947 27),Z5215,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1648,Z6526,Z1648,Z1648⟩,⟨Z2870,Z7244,Z2870,Z2870⟩⟩,⟨⟨Z463,(R Z3979 u8 8),Z463,Z463⟩,⟨(R u85 Z1190 85),Z5544,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u57 Z2070 57),Z6736,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z3101 u108 108),(R Z7449 u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z618,(R Z4829 u8 8),Z618,Z618⟩,⟨(R u91 Z1381 91),(R Z5798 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2429 u103 103) u109 109),(R (R (R Z6910 u44 44) u70 70) u108 108),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,⟨Z3282,Z7728,Z3282,Z3282⟩⟩,⟨⟨Z758,Z5014,Z758,Z758⟩,⟨Z1528,Z6149,Z1528,Z1528⟩,⟨Z2665,Z7057,Z2665,Z2665⟩,Z3536⟩⟩,⟨⟨⟨Z193,Z3780,Z193,Z193⟩,⟨Z1021,Z5333,Z1021,Z1021⟩,⟨(R Z1734 u38 38),(R (R Z6575 u44 44) u108 108),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2937 121),(R (R Z7280 u110 110) u118 118),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z501,(R Z4749 u8 8),Z501,Z501⟩,⟨Z1223,Z5660,Z1223,Z1223⟩,⟨(R (R (R Z2165 u98 98) u108 108) u110 110),(R Z6773 u110 110),(R (R (R Z2165 u98 98) u108 108) u110 110),(R (R (R Z2165 u98 98) u108 108) u110 110)⟩,⟨Z3172,(R (R Z7473 u44 44) u108 108),Z3172,Z3172⟩⟩,⟨⟨Z672,(R Z4869 u8 8),Z672,Z672⟩,⟨(R u27 Z1400 27),(R Z5869 u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u104 Z2481 104),(R Z6942 u70 70),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3319,(R (R Z7766 u98 98) u118 118),Z3319,Z3319⟩⟩,⟨⟨Z783,Z5062,Z783,Z783⟩,⟨Z1546,Z6219,Z1546,Z1546⟩,⟨(R Z2698 u120 120),(R (R Z7111 u44 44) u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z793,Z5079,Z793,Z793⟩,⟨Z1551,(R Z6256 u98 98),Z1551,Z1551⟩,⟨(R u37 Z2714 37),Z7124,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3789,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u82 Z1028 82),Z5375,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1787,(R (R (R Z6629 u44 44) u108 108) u110 110),Z1787,Z1787⟩,⟨(R u121 Z2943 121),Z7292,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z509,(R Z4756 u8 8),Z509,Z509⟩,⟨Z1228,Z5708,Z1228,Z1228⟩,⟨Z2181,(R (R Z6786 u44 44) u108 108),Z2181,Z2181⟩,⟨Z3180,(R Z7483 u118 118),Z3180,Z3180⟩⟩,⟨⟨Z677,(R Z4882 u8 8),Z677,Z677⟩,⟨(R u91 Z1421 91),Z5918,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2516 121),(R (R Z6976 u70 70) u110 110),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3333,(R (R Z7778 u44 44) u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z817,(R Z5144 u120 120),Z817,Z817⟩,⟨(R u91 Z1590 91),(R (R Z6323 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2806,(R Z7161 u110 110),Z2806,Z2806⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3828,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1109,Z5432,Z1109,Z1109⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z6647 u44 44) u108 108),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u121 Z2976 121),(R Z7360 u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4783 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5737,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2291 37),(R Z6850 u110 110),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3246,(R (R (R Z7670 u44 44) u108 108) u118 118),Z3246,Z3246⟩⟩,⟨⟨Z700,Z4914,Z700,Z700⟩,⟨Z1470,(R Z6005 u110 110),Z1470,Z1470⟩,⟨Z2616,(R Z7005 u70 70),Z2616,Z2616⟩,⟨Z3385,(R (R Z7825 u44 44) u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3703,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u82 Z925 82),(R Z5187 u120 120),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1634,(R (R Z6468 u44 44) u108 108),Z1634,Z1634⟩,⟨Z2850,Z7198,Z2850,Z2850⟩⟩,⟨⟨(R u1 Z421 1),Z3864,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1174 u21 21),Z5507,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1971 37),Z6700,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z3052,(R (R Z7427 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z596,(R Z4807 u8 8),Z596,Z596⟩,⟨Z1356,(R Z5775 u120 120),Z1356,Z1356⟩,⟨Z2389,(R Z6878 u118 118),Z2389,Z2389⟩,⟨Z3271,(R Z7699 u110 110),Z3271,Z3271⟩⟩,⟨⟨Z738,Z4968,Z738,Z738⟩,⟨Z1513,(R (R (R Z6076 u44 44) u70 70) u108 108),Z1513,Z1513⟩,⟨Z2650,Z7038,Z2650,Z2650⟩,⟨Z3462,(R Z7846 u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z175,Z3749,Z175,Z175⟩,⟨(R u91 Z980 91),Z5258,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1653,(R (R (R Z6543 u44 44) u98 98) u108 108),Z1653,Z1653⟩,⟨(R Z2885 u40 40),(R (R Z7254 u98 98) u118 118),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨Z480,(R Z4605 u120 120),Z480,Z480⟩,⟨Z1202,Z5549,Z1202,Z1202⟩,⟨(R u121 Z2106 121),(R Z6745 u118 118),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z3111 57),(R Z7455 u110 110),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z642,(R Z4849 u8 8),Z642,Z642⟩,⟨(R u91 Z1388 91),Z5816,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2435,(R Z6921 u70 70),Z2435,Z2435⟩,⟨Z3296,(R (R (R Z7750 u44 44) u98 98) u108 108),Z3296,Z3296⟩⟩,⟨⟨Z765,(R Z5025 u120 120),Z765,Z765⟩,⟨Z1535,Z6164,Z1535,Z1535⟩,⟨Z2676,Z7064,Z2676,Z2676⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3603,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z800,Z5104,Z800,Z800⟩,⟨(R u27 Z1558 27),(R (R Z6267 u44 44) u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2758,(R Z7133 u98 98),Z2758,Z2758⟩⟩,⟨⟨(R Z321 u8 8),Z3810,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1032,(R Z5399 u120 120),Z1032,Z1032⟩,⟨Z1799,(R (R Z6634 u44 44) u108 108),Z1799,Z1799⟩,⟨(R u57 Z2948 57),(R Z7304 u118 118),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4761 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1238,Z5712,Z1238,Z1238⟩,⟨Z2207,(R (R Z6822 u44 44) u108 108),Z2207,Z2207⟩,⟨(R (R Z3205 u110 110) u118 118),(R Z7487 u118 118),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z681,(R Z4888 u8 8),Z681,Z681⟩,⟨(R u91 Z1425 91),Z5958,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2544,(R Z6981 u70 70),Z2544,Z2544⟩,⟨Z3351,(R (R Z7784 u110 110) u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z822,Z5148,Z822,Z822⟩,⟨(R u91 Z1597 91),(R Z6328 u110 110),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2813,Z7168,Z2813,Z2813⟩⟩,⟨⟨(R u104 Z388 104),Z3835,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R u85 (R u82 Z1122 82) 85),(R Z5460 u120 120),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨Z1854,(R Z6657 u110 110),Z1854,Z1854⟩,⟨(R u121 Z2980 121),(R (R (R Z7377 u44 44) u108 108) u110 110),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z565,(R Z4787 u8 8),Z565,Z565⟩,⟨Z1307,(R Z5748 u120 120),Z1307,Z1307⟩,⟨Z2336,(R (R Z6864 u44 44) u108 108),Z2336,Z2336⟩,⟨Z3258,(R Z7674 u110 110),Z3258,Z3258⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z4927,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1476,Z6014,Z1476,Z1476⟩,⟨Z2623,(R (R (R Z7018 u44 44) u70 70) u108 108),Z2623,Z2623⟩,⟨Z3408,(R (R Z7829 u44 44) u108 108),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3713,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 (R Z931 u81 81) 82),Z5191,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1641,(R (R Z6506 u44 44) u108 108),Z1641,Z1641⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z7232 u110 110),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3875,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1178 85),Z5522,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z1983 u40 40),(R Z6714 u70 70),(R Z1983 u40 40),(R Z1983 u40 40)⟩,⟨(R Z3076 u44 44),(R Z7438 u110 110),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z608,(R Z4811 u8 8),Z608,Z608⟩,⟨(R u27 Z1371 27),(R Z5783 u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2403,(R (R (R Z6894 u44 44) u70 70) u108 108),Z2403,Z2403⟩,⟨Z3275,(R (R (R Z7715 u44 44) u108 108) u118 118),Z3275,Z3275⟩⟩,⟨⟨Z750,Z4993,Z750,Z750⟩,⟨Z1518,Z6112,Z1518,Z1518⟩,⟨Z2655,(R (R Z7046 u44 44) u108 108),Z2655,Z2655⟩,Z3472⟩⟩,⟨⟨⟨Z184,Z3757,Z184,Z184⟩,⟨Z999,Z5265,Z999,Z999⟩,⟨Z1657,(R (R Z6547 u98 98) u110 110),Z1657,Z1657⟩,⟨(R u121 Z2930 121),(R (R (R Z7272 u44 44) u108 108) u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z486,(R Z4736 u8 8),Z486,Z486⟩,⟨Z1208,Z5570,Z1208,Z1208⟩,⟨Z2124,(R (R Z6757 u44 44) u108 108),Z2124,Z2124⟩,⟨(R u57 Z3124 57),Z7459,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z656,(R Z4856 u8 8),Z656,Z656⟩,⟨(R u91 Z1393 91),Z5850,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2451,(R Z6934 u70 70),Z2451,Z2451⟩,⟨(R Z3311 u120 120),(R (R Z7754 u98 98) u110 110),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z771,Z5040,Z771,Z771⟩,⟨Z1539,(R Z6194 u98 98),Z1539,Z1539⟩,⟨Z2687,Z7071,Z2687,Z2687⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z806,Z5116,Z806,Z806⟩,⟨(R u27 Z1566 27),Z6305,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2766,(R (R Z7153 u44 44) u108 108),Z2766,Z2766⟩⟩,⟨⟨Z326,Z3816,Z326,Z326⟩,⟨Z1040,(R Z5412 u120 120),Z1040,Z1040⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z6639 u44 44) u108 108),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u57 Z2952 57),Z7339,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4765 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1250 u120 120),Z5716,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z2220 u108 108),(R Z6833 u110 110),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3211,(R (R (R Z7645 u44 44) u98 98) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z685,(R (R Z4900 u8 8) u120 120),Z685,Z685⟩,⟨(R u91 Z1429 91),Z5969,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2563 u18 18),(R (R (R (R Z6994 u44 44) u70 70) u98 98) u108 108),(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3372,Z7796,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3656,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z827,Z5155,Z827,Z827⟩,⟨Z1618,(R Z6337 u118 118),Z1618,Z1618⟩,⟨Z2821,Z7177,Z2821,Z2821⟩⟩,⟨⟨(R u104 Z398 104),Z3841,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1148,Z5471,Z1148,Z1148⟩,⟨(R u37 Z1879 37),(R (R Z6664 u110 110) u118 118),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7381 u44 44) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z576,(R Z4796 u8 8),Z576,Z576⟩,⟨(R Z1331 u18 18),Z5752,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨Z2348,(R (R Z6868 u44 44) u108 108),Z2348,Z2348⟩,⟨Z3263,Z7680,Z3263,Z3263⟩⟩,⟨⟨Z726,Z4937,Z726,Z726⟩,⟨(R u85 Z1493 85),(R Z6042 u70 70),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2632,(R (R (R Z7024 u70 70) u110 110) u118 118),Z2632,Z2632⟩,⟨Z3432,(R Z7833 u110 110),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z151,Z3721,Z151,Z151⟩,⟨(R u27 Z938 27),Z5211,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1645,(R Z6512 u110 110),Z1645,Z1645⟩,⟨Z2863,(R Z7238 u98 98),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z450 65),Z3882,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1187 85),Z5536,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u104 Z2055 104),(R (R Z6725 u70 70) u110 110),(R u104 Z2055 104),(R u104 Z2055 104)⟩,⟨Z3096,(R (R (R Z7446 u44 44) u98 98) u108 108),Z3096,Z3096⟩⟩,⟨⟨(R Z615 u108 108),(R Z4826 u8 8),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1378 91),Z5787,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2415,(R Z6905 u70 70),Z2415,Z2415⟩,⟨Z3279,(R Z7719 u110 110),Z3279,Z3279⟩⟩,⟨⟨Z754,Z5005,Z754,Z754⟩,⟨Z1525,(R (R Z6142 u44 44) u108 108),Z1525,Z1525⟩,⟨Z2661,Z7051,Z2661,Z2661⟩,Z3508⟩⟩,⟨⟨⟨Z190,Z3764,Z190,Z190⟩,⟨(R u82 Z1016 82),(R Z5294 u120 120),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6560 u98 98) u118 118),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u121 Z2934 121),(R (R Z7276 u44 44) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z497,(R Z4741 u8 8),Z497,Z497⟩,⟨Z1216,Z5635,Z1216,Z1216⟩,⟨(R Z2140 u44 44),Z6763,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z3158,(R (R Z7470 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z4862 u8 8),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u27 Z1397 27),Z5854,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u104 Z2469 104),(R (R (R Z6939 u44 44) u70 70) u108 108),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨(R Z3315 u120 120),(R Z7761 u98 98),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z778,Z5054,Z778,Z778⟩,⟨Z1543,(R (R Z6207 u44 44) u108 108),Z1543,Z1543⟩,⟨(R Z2694 u120 120),Z7078,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3633,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z813,Z5138,Z813,Z813⟩,⟨(R u91 Z1580 91),Z6313,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2776 u38 38),(R (R Z7157 u44 44) u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z343,Z3823,Z343,Z343⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5416,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨Z1822,(R (R (R Z6643 u44 44) u108 108) u118 118),Z1822,Z1822⟩,⟨(R u57 Z2956 57),(R (R (R Z7355 u44 44) u98 98) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4773 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1254,Z5732,Z1254,Z1254⟩,⟨(R u37 Z2284 37),Z6837,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3236,(R (R Z7653 u44 44) u108 108),Z3236,Z3236⟩⟩,⟨⟨Z689,Z4904,Z689,Z689⟩,⟨Z1450,(R (R Z6001 u44 44) u108 108),Z1450,Z1450⟩,⟨(R (R Z2588 u98 98) u118 118),(R (R Z7000 u70 70) u98 98),(R (R Z2588 u98 98) u118 118),(R (R Z2588 u98 98) u118 118)⟩,⟨Z3378,(R (R (R Z7821 u44 44) u108 108) u110 110),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3666,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u82 Z920 82),(R Z5174 u120 120),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1623,Z6449,Z1623,Z1623⟩,⟨Z2828,Z7184,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z408 1),Z3860,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1157,Z5491,Z1157,Z1157⟩,⟨(R u37 Z1885 37),(R Z6691 u118 118),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7386 u110 110),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4802 u8 8),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u82 Z1348 82),Z5771,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R Z2354 u38 38),(R Z6872 u110 110),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3267,(R (R Z7691 u98 98) u110 110),Z3267,Z3267⟩⟩,⟨⟨Z731,Z4955,Z731,Z731⟩,⟨Z1504,(R (R Z6064 u70 70) u98 98),Z1504,Z1504⟩,⟨Z2646,(R (R Z7034 u70 70) u118 118),Z2646,Z2646⟩,⟨Z3441,(R Z7839 u110 110),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3743,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u27 Z954 27),Z5221,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1649,Z6528,Z1649,Z1649⟩,⟨Z2872,Z7246,Z2872,Z2872⟩⟩,⟨⟨Z471,(R Z4023 u8 8),Z471,Z471⟩,⟨Z1193,Z5545,Z1193,Z1193⟩,⟨(R u57 Z2074 57),Z6737,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R Z3102 u108 108),(R (R Z7450 u98 98) u118 118),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z621,(R (R Z4834 u8 8) u120 120),Z621,Z621⟩,⟨(R u91 Z1382 91),Z5800,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2430 u103 103) u109 109),(R (R Z6911 u70 70) u110 110),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,⟨Z3283,(R (R (R Z7734 u44 44) u98 98) u108 108),Z3283,Z3283⟩⟩,⟨⟨Z759,(R Z5017 u120 120),Z759,Z759⟩,⟨Z1529,Z6151,Z1529,Z1529⟩,⟨Z2670,(R Z7058 u98 98),Z2670,Z2670⟩,Z3539⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3783,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1022,Z5353,Z1022,Z1022⟩,⟨(R Z1735 u38 38),(R (R Z6576 u44 44) u108 108),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2939 121),(R Z7282 u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z502,(R Z4752 u8 8),Z502,Z502⟩,⟨(R Z1224 u8 8),Z5661,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2167 u98 98) u108 108),Z6775,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z3173,(R Z7474 u110 110),Z3173,Z3173⟩⟩,⟨⟨Z673,(R (R Z4872 u8 8) u120 120),Z673,Z673⟩,⟨(R u27 Z1401 27),(R Z5870 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2484 u108 108) u110 110),(R (R Z6943 u70 70) u118 118),(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,⟨Z3321,(R (R Z7767 u98 98) u118 118),Z3321,Z3321⟩⟩,⟨⟨Z784,Z5066,Z784,Z784⟩,⟨Z1547,(R Z6221 u118 118),Z1547,Z1547⟩,⟨(R Z2699 u120 120),Z7113,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3594,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z796,(R Z5084 u120 120),Z796,Z796⟩,⟨Z1552,Z6257,Z1552,Z1552⟩,⟨(R Z2722 u21 21),Z7126,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3792,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u82 Z1029 82),(R Z5378 u120 120),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1788,(R (R (R Z6630 u44 44) u108 108) u110 110),Z1788,Z1788⟩,⟨(R u121 Z2944 121),Z7296,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z510,(R Z4757 u8 8),Z510,Z510⟩,⟨Z1232,Z5709,Z1232,Z1232⟩,⟨Z2188,(R Z6787 u110 110),Z2188,Z2188⟩,⟨Z3181,Z7484,Z3181,Z3181⟩⟩,⟨⟨Z678,(R (R Z4885 u8 8) u120 120),Z678,Z678⟩,⟨(R u91 Z1422 91),(R (R Z5926 u44 44) u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R (R Z2537 u81 81) u97 97) u117 117),(R Z6977 u70 70),(R (R (R Z2537 u81 81) u97 97) u117 117),(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨Z3337,(R (R (R Z7779 u44 44) u108 108) u118 118),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3642,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z818,Z5145,Z818,Z818⟩,⟨(R u91 Z1591 91),(R (R Z6324 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2807,(R Z7162 u110 110),Z2807,Z2807⟩⟩,⟨⟨Z384,Z3830,Z384,Z384⟩,⟨Z1110,Z5454,Z1110,Z1110⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z6648 u44 44) u108 108),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u121 Z2977 121),(R Z7361 u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4784 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5739 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2330,Z6852,Z2330,Z2330⟩,⟨Z3247,(R (R Z7671 u44 44) u108 108),Z3247,Z3247⟩⟩,⟨⟨Z703,(R Z4917 u120 120),Z703,Z703⟩,⟨(R Z1472 u21 21),(R Z6006 u110 110),(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2618,(R (R Z7006 u70 70) u118 118),Z2618,Z2618⟩,⟨Z3386,(R (R Z7826 u44 44) u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3706,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u82 Z926 82),(R Z5188 u120 120),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1635,Z6477,Z1635,Z1635⟩,⟨(R (R (R Z2853 u103 103) u117 117) u120 120),Z7200,(R (R (R Z2853 u103 103) u117 117) u120 120),(R (R (R Z2853 u103 103) u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z424 1),Z3866,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u85 Z1175 85),Z5510,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1972 37),(R Z6706 u118 118),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z3073 u44 44),(R Z7428 u110 110),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z602,(R Z4808 u8 8),Z602,Z602⟩,⟨(R u27 Z1364 27),Z5776,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2392,Z6879,Z2392,Z2392⟩,⟨Z3272,(R (R (R Z7712 u44 44) u108 108) u110 110),Z3272,Z3272⟩⟩,⟨⟨Z739,Z4969,Z739,Z739⟩,⟨Z1514,(R (R Z6080 u70 70) u110 110),Z1514,Z1514⟩,⟨Z2651,Z7041,Z2651,Z2651⟩,⟨Z3463,(R Z7849 u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z177,Z3750,Z177,Z177⟩,⟨(R Z985 u81 81),Z5260,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1654,(R (R (R Z6544 u44 44) u98 98) u108 108),Z1654,Z1654⟩,⟨(R u57 Z2925 57),(R (R Z7258 u44 44) u108 108),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z481,Z4729,Z481,Z481⟩,⟨Z1203,Z5550,Z1203,Z1203⟩,⟨(R (R Z2112 u97 97) u109 109),Z6749,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u57 Z3112 57),Z7456,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z643,(R Z4850 u8 8),Z643,Z643⟩,⟨(R u91 Z1389 91),(R Z5847 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2438,(R (R Z6922 u70 70) u98 98),Z2438,Z2438⟩,⟨Z3297,(R (R (R (R Z7751 u44 44) u98 98) u108 108) u118 118),Z3297,Z3297⟩⟩,⟨⟨Z766,Z5027,Z766,Z766⟩,⟨Z1536,Z6173,Z1536,Z1536⟩,⟨Z2677,Z7066,Z2677,Z2677⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z801 u8 8),Z5105,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1559 27),(R Z6272 u110 110),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2760,(R (R Z7138 u44 44) u108 108),Z2760,Z2760⟩⟩,⟨⟨(R Z322 u8 8),Z3811,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1033,Z5400,Z1033,Z1033⟩,⟨Z1811,(R (R Z6636 u44 44) u108 108),Z1811,Z1811⟩,⟨(R u57 Z2949 57),(R Z7333 u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u27 Z520 27),(R Z4762 u8 8),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1241,(R Z5713 u120 120),Z1241,Z1241⟩,⟨Z2211,(R Z6823 u110 110),Z2211,Z2211⟩,⟨(R (R Z3208 u110 110) u118 118),Z7488,(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z682,(R Z4892 u8 8),Z682,Z682⟩,⟨(R u91 Z1426 91),Z5960,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2547,(R (R Z6982 u70 70) u98 98),Z2547,Z2547⟩,⟨Z3352,(R Z7785 u110 110),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z824,Z5150,Z824,Z824⟩,⟨(R u91 Z1598 91),Z6333,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2814,Z7169,Z2814,Z2814⟩⟩,⟨⟨(R u104 Z389 104),Z3837,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u85 Z1123 85),Z5461,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u104 Z1863 104),(R Z6659 u110 110),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u121 Z2981 121),(R (R Z7378 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z566,(R Z4788 u8 8),Z566,Z566⟩,⟨(R Z1328 u18 18),(R Z5749 u120 120),(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2341,(R (R Z6865 u44 44) u108 108),Z2341,Z2341⟩,⟨Z3259,(R (R Z7675 u110 110) u118 118),Z3259,Z3259⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z4928,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R u85 Z1481 85),Z6016,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2626,(R (R (R (R Z7019 u44 44) u70 70) u108 108) u118 118),Z2626,Z2626⟩,⟨Z3415,(R (R (R Z7830 u44 44) u108 108) u118 118),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z141,Z3716,Z141,Z141⟩,⟨(R u82 (R Z932 u81 81) 82),Z5192,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1642,(R (R Z6507 u44 44) u108 108),Z1642,Z1642⟩,⟨(R (R Z2858 u103 103) u117 117),Z7233,(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩⟩,⟨⟨(R u65 Z441 65),Z3879,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1181,Z5532,Z1181,Z1181⟩,⟨(R u104 (R u102 Z2048 102) 104),(R Z6715 u70 70),(R u104 (R u102 Z2048 102) 104),(R u104 (R u102 Z2048 102) 104)⟩,⟨(R Z3077 u44 44),(R Z7441 u118 118),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z612,(R Z4812 u8 8),Z612,Z612⟩,⟨(R u27 Z1372 27),(R Z5784 u120 120),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2404,(R (R Z6895 u70 70) u110 110),Z2404,Z2404⟩,⟨Z3276,(R (R Z7716 u44 44) u108 108),Z3276,Z3276⟩⟩,⟨⟨Z751,Z4995,Z751,Z751⟩,⟨Z1520,Z6125,Z1520,Z1520⟩,⟨Z2658,(R Z7047 u110 110),Z2658,Z2658⟩,Z3479⟩⟩,⟨⟨⟨Z187,Z3760,Z187,Z187⟩,⟨Z1006,Z5267,Z1006,Z1006⟩,⟨Z1658,(R (R Z6548 u98 98) u110 110),Z1658,Z1658⟩,⟨(R u121 Z2931 121),(R (R Z7273 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z488,(R Z4738 u8 8),Z488,Z488⟩,⟨Z1210,Z5587,Z1210,Z1210⟩,⟨Z2134,(R Z6758 u110 110),Z2134,Z2134⟩,⟨(R u121 Z3132 121),Z7460,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4857 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1394,Z5851,Z1394,Z1394⟩,⟨(R (R Z2456 u40 40) u44 44),(R Z6935 u70 70),(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨(R Z3312 u120 120),(R (R (R Z7756 u98 98) u110 110) u118 118),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z773,(R Z5051 u120 120),Z773,Z773⟩,⟨Z1540,Z6197,Z1540,Z1540⟩,⟨Z2688,(R (R Z7075 u44 44) u108 108),Z2688,Z2688⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3619,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z807,Z5125,Z807,Z807⟩,⟨(R u27 Z1570 27),Z6307,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2768,(R (R Z7154 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨Z331,Z3817,Z331,Z331⟩,⟨(R u85 Z1070 85),(R Z5413 u120 120),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z6640 u44 44) u108 108),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u57 Z2953 57),(R Z7343 u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z534,(R Z4766 u8 8),Z534,Z534⟩,⟨(R Z1251 u120 120),(R Z5721 u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2221 u108 108),Z6834,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3219,(R Z7648 u98 98),Z3219,Z3219⟩⟩,⟨⟨Z686,(R Z4901 u8 8),Z686,Z686⟩,⟨(R u91 Z1430 91),Z5985,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2565 u18 18),(R (R (R Z6995 u70 70) u98 98) u110 110),(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3373,(R (R (R Z7818 u44 44) u108 108) u110 110),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3661,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z828,Z5156,Z828,Z828⟩,⟨Z1620,(R Z6339 u118 118),Z1620,Z1620⟩,⟨Z2824,(R Z7178 u98 98),Z2824,Z2824⟩⟩,⟨⟨(R u104 Z399 104),Z3854,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨Z1154,(R Z5477 u120 120),Z1154,Z1154⟩,⟨(R u37 Z1880 37),(R Z6669 u110 110),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7382 u44 44) u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z577,(R Z4797 u8 8),Z577,Z577⟩,⟨(R u82 Z1344 82),Z5754,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R Z2350 u38 38),(R Z6869 u110 110),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3264,(R Z7682 u118 118),Z3264,Z3264⟩⟩,⟨⟨Z727,Z4945,Z727,Z727⟩,⟨Z1496,(R Z6043 u70 70),Z1496,Z1496⟩,⟨Z2639,(R (R Z7025 u70 70) u110 110),Z2639,Z2639⟩,⟨Z3434,(R Z7835 u110 110),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z161,Z3722,Z161,Z161⟩,⟨(R u27 Z941 27),Z5212,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1646,Z6517,Z1646,Z1646⟩,⟨Z2866,(R (R Z7241 u44 44) u108 108),Z2866,Z2866⟩⟩,⟨⟨Z455,Z3883,Z455,Z455⟩,⟨(R u85 Z1188 85),Z5539,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R u104 (R Z2062 u103 103) 104) u120 120),(R Z6726 u70 70),(R (R u104 (R Z2062 u103 103) 104) u120 120),(R (R u104 (R Z2062 u103 103) 104) u120 120)⟩,⟨(R Z3099 u108 108),(R (R Z7447 u98 98) u110 110),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4827 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1379 91),Z5788,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2418,(R Z6906 u70 70),Z2418,Z2418⟩,⟨Z3280,(R (R Z7720 u110 110) u118 118),Z3280,Z3280⟩⟩,⟨⟨Z755,(R Z5008 u120 120),Z755,Z755⟩,⟨Z1526,(R (R Z6144 u44 44) u108 108),Z1526,Z1526⟩,⟨Z2663,Z7052,Z2663,Z2663⟩,Z3509⟩⟩,⟨⟨⟨Z191,Z3775,Z191,Z191⟩,⟨(R u82 Z1018 82),Z5317,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1726,(R (R Z6573 u44 44) u108 108),Z1726,Z1726⟩,⟨(R u121 Z2935 121),(R (R Z7277 u44 44) u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z498,(R Z4742 u8 8),Z498,Z498⟩,⟨Z1219,Z5653,Z1219,Z1219⟩,⟨(R Z2141 u44 44),Z6764,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z3161,(R (R (R Z7471 u44 44) u108 108) u118 118),Z3161,Z3161⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z4864 u8 8) u120 120),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u27 Z1398 27),(R Z5857 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u104 Z2470 104),(R (R Z6940 u70 70) u110 110),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨(R Z3316 u120 120),(R (R Z7763 u98 98) u118 118),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z780,Z5055,Z780,Z780⟩,⟨Z1544,(R (R Z6208 u44 44) u108 108),Z1544,Z1544⟩,⟨(R Z2695 u120 120),Z7080,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3635,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z814,Z5139,Z814,Z814⟩,⟨(R u91 Z1584 91),Z6316,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2777 u38 38),(R Z7158 u110 110),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z3824,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5417,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1828,(R (R (R Z6644 u44 44) u108 108) u118 118),Z1828,Z1828⟩,⟨(R u121 Z2973 121),(R (R Z7356 u98 98) u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4776 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5734 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2285 37),(R (R (R Z6841 u44 44) u98 98) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3239,(R (R (R Z7667 u44 44) u108 108) u110 110),Z3239,Z3239⟩⟩,⟨⟨Z690,Z4906,Z690,Z690⟩,⟨Z1463,(R (R Z6002 u44 44) u108 108),Z1463,Z1463⟩,⟨Z2594,(R (R (R Z7002 u44 44) u70 70) u108 108),Z2594,Z2594⟩,⟨Z3380,(R (R (R Z7822 u44 44) u108 108) u110 110),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3668,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u82 Z921 82),Z5175,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1626,(R (R Z6465 u44 44) u108 108),Z1626,Z1626⟩,⟨Z2829,(R Z7192 u98 98),Z2829,Z2829⟩⟩,⟨⟨(R u1 Z411 1),Z3861,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1158,Z5493,Z1158,Z1158⟩,⟨(R (R u37 Z1888 37) u38 38),Z6697,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7389 u118 118),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4803 u8 8),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u82 Z1350 82),Z5772,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R Z2355 u38 38),Z6874,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3268,(R Z7693 u98 98),Z3268,Z3268⟩⟩,⟨⟨Z732,Z4956,Z732,Z732⟩,⟨Z1507,(R (R (R Z6073 u44 44) u70 70) u108 108),Z1507,Z1507⟩,⟨Z2647,(R (R Z7035 u70 70) u118 118),Z2647,Z2647⟩,⟨Z3443,(R (R Z7840 u110 110) u118 118),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3745,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z967 91),Z5224,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1650,(R Z6535 u98 98),Z1650,Z1650⟩,⟨Z2874,(R Z7248 u98 98),Z2874,Z2874⟩⟩,⟨⟨Z472,Z4095,Z472,Z472⟩,⟨Z1194,Z5546,Z1194,Z1194⟩,⟨Z2086,(R (R Z6741 u44 44) u108 108),Z2086,Z2086⟩,⟨(R Z3103 u108 108),(R Z7451 u98 98),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z622,(R Z4836 u8 8),Z622,Z622⟩,⟨(R u91 Z1383 91),(R Z5812 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2432 u103 103) u109 109),(R (R Z6914 u70 70) u118 118),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,⟨Z3284,(R (R Z7735 u98 98) u110 110),Z3284,Z3284⟩⟩,⟨⟨Z760,Z5018,Z760,Z760⟩,⟨Z1530,Z6154,Z1530,Z1530⟩,⟨Z2672,(R (R Z7061 u44 44) u108 108),Z2672,Z2672⟩,Z3543⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3784,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1025,Z5363,Z1025,Z1025⟩,⟨(R Z1737 u38 38),(R Z6580 u110 110),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2940 121),Z7288,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z506,(R Z4753 u8 8),Z506,Z506⟩,⟨(R Z1225 u8 8),Z5662,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R Z2168 u98 98) u110 110),Z6777,(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,⟨Z3174,(R Z7475 u110 110),Z3174,Z3174⟩⟩,⟨⟨Z674,(R Z4874 u8 8),Z674,Z674⟩,⟨(R u27 Z1402 27),(R Z5871 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u57 Z2490 57),(R Z6944 u70 70),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3322,(R Z7768 u98 98),Z3322,Z3322⟩⟩,⟨⟨Z787,Z5074,Z787,Z787⟩,⟨Z1548,(R Z6224 u118 118),Z1548,Z1548⟩,⟨(R u37 Z2703 37),(R Z7118 u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3579⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33169 ok33169)
