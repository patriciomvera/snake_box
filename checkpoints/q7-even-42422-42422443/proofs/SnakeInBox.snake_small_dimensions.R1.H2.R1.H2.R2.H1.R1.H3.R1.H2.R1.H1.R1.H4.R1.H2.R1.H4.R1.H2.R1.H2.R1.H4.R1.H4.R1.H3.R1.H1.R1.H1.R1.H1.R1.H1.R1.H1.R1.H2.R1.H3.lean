import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s39234 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889492541) (lf 9445723842328297963546) (lf 57349)) (node (lf 53328528777241) (lf 13087522846) (lf 8191291226307494019142) (lf 53328528777241)) (node (lf 4362592287) (lf 8412426952121298173980) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918371161194654) (lf 6493947545257412608012) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 1188963496369373188) (lf 17249067201) (lf 8707908125872637149216) (lf 1188963496369373188)) (node (lf 15503515811) (lf 963877533244899358) (lf 15503515811) (lf 15503515811)) (node (lf 1459221260487139394) (lf 1135001675372658728) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 134706081079461) (lf 9445615748240659480588) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 810733705035399300) (lf 3375413) (lf 129754989428796) (lf 810733705035399300)) (node (lf 61026184060943) (lf 1035951072684589152) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449731143) (lf 9371954901322555981888) (lf 7449731143) (lf 7449731143)) (node (lf 16040943843) (lf 103363622961166) (lf 16040943843) (lf 16040943843))) (node (node (lf 10478164998020239958042) (lf 3490145) (lf 140749300564016) (lf 10478164998020239958042)) (node (lf 8120639529) (lf 12483657786) (lf 8120639529) (lf 8120639529)) (node (lf 6376104027) (lf 114358336749576) (lf 6376104027) (lf 6376104027)) (node (lf 1153051262549885104) (lf 9445453626350655242266) (lf 1153051262549885104) (lf 1153051262549885104)))) (node (node (node (lf 1138823) (lf 139104664527069) (lf 107762877497376) (lf 1138823)) (node (lf 123708011454621) (lf 14228217940) (lf 127557308317776) (lf 123708011454621)) (node (lf 17114325167) (lf 7084360458003596869660) (lf 17114325167) (lf 17114325167)) (node (lf 12987084341976450695200) (lf 8117288045344570212364) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 106507) (lf 3383707) (lf 7674638258362913259556) (lf 106507)) (node (lf 57727649128457) (lf 123156846174304) (lf 57727649128457) (lf 57727649128457)) (node (lf 127008023060679) (lf 9298275998224501112872) (lf 127008023060679) (lf 127008023060679)) (node (lf 13208337187768711561254) (lf 140746884644876) (lf 13208337187768711561254) (lf 13208337187768711561254))) (node (node (lf 14429642899) (lf 3350935) (lf 127556637229126) (lf 14429642899)) (node (lf 167129056133160) (lf 85772107743256) (lf 167129056133160) (lf 167129056133160)) (node (lf 1712209) (lf 5903588682303826657288) (lf 1712209) (lf 1712209)) (node (lf 16980484269) (lf 7231970431693979353102) (lf 16980484269) (lf 16980484269))) (node (node (lf 121508719763613) (lf 3178861) (lf 8117459208518689669180) (lf 121508719763613)) (node (lf 138001528627387) (lf 138550545711156) (lf 138001528627387) (lf 138001528627387)) (node (lf 1810525) (lf 9445579717244617195528) (lf 1810525) (lf 1810525)) (node (lf 8389566565) (lf 1261594) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 4630618117) (lf 14093889002892771967038) (lf 8117414157129253093408) (lf 4630618117)) (node (lf 10773348927599102173218) (lf 711652313336627224) (lf 9445804936808404729936) (lf 10773348927599102173218)) (node (lf 96718788228421268019740704) (lf 1035937875927810076) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9445746397716005126304) (lf 8707601870102859120652) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1171471) (lf 3326223) (lf 8191291207615796346916) (lf 1171471)) (node (lf 101716168319113) (lf 963877534721294388) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455598217) (lf 123158725492832) (lf 114912455598217) (lf 114912455598217)) (node (lf 57731273498665) (lf 84671925010446) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 12416393353) (lf 3342663) (lf 2097280) (lf 12416393353)) (node (lf 11363716799950966136868) (lf 123155772080156) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14698602707) (lf 78074452492296) (lf 14698602707) (lf 14698602707)) (node (lf 16040911023) (lf 114358739402766) (lf 16040911023) (lf 16040911023))) (node (node (lf 52231030431759) (lf 3539315) (lf 9445732868219250393148) (lf 52231030431759)) (node (lf 68723839311925) (lf 139650862661696) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103322218709) (lf 127552476479496) (lf 139103322218709) (lf 139103322218709)) (node (lf 9298276040562678857908) (lf 8117414153830718210074) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 4764803079) (lf 70927023808609) (lf 8191291205416773091360) (lf 4764803079)) (node (lf 125906229502117) (lf 109961632899100) (lf 8560289170271767347292) (lf 125906229502117)) (node (lf 141300197630113) (lf 9372080982320913285148) (lf 141300197630113) (lf 141300197630113)) (node (lf 59930430971941) (lf 8560081960708442816524) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1269907) (lf 3277089) (lf 8781695104366632828964) (lf 1269907)) (node (lf 130304812916909) (lf 1144021520621748288) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695939) (lf 1135043457082949752) (lf 1695939) (lf 1695939)) (node (lf 15638241449) (lf 8560009904213916385294) (lf 15638241449) (lf 15638241449))) (node (node (lf 6862900449933387776138) (lf 3490133) (lf 7305793455477668479024) (lf 6862900449933387776138)) (node (lf 1564857) (lf 138549069316126) (lf 1564857) (lf 1564857)) (node (lf 1098999269653364932) (lf 6936696422425988169736) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16040730801) (lf 9445723835731228196878) (lf 16040730801) (lf 16040730801))) (node (node (lf 122606218076303) (lf 3359103) (lf 140750642741316) (lf 122606218076303)) (node (lf 139101174472885) (lf 139652339056726) (lf 139101174472885) (lf 139101174472885)) (node (lf 69825364418591) (lf 5903597691702104670220) (lf 69825364418591) (lf 69825364418591)) (node (lf 8523833435) (lf 114359544709146) (lf 8523833435) (lf 8523833435))))) (node (node (node (node (lf 548869) (lf 114852675792889672658419772) (lf 9445732849527552720922) (lf 548869)) (node (lf 10625756950164884652056) (lf 1597612) (lf 122059079008326) (lf 10625756950164884652056)) (node (lf 8523341883) (lf 7084306414808068325404) (lf 8523341883) (lf 8523341883)) (node (lf 1843297) (lf 8117261023746805940236) (lf 1843297) (lf 1843297))) (node (node (lf 92919001325703) (lf 17249050817) (lf 96768029491236) (lf 92919001325703)) (node (lf 8486285992611741450374) (lf 107213927809064) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125908377215173) (lf 8264979106917989695528) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041039229092) (lf 9445624755439914237964) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 954862087519223940) (lf 3522869) (lf 114362363281476) (lf 954862087519223940)) (node (lf 97318524477583) (lf 1135030264486920288) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449731087) (lf 1117019164847833190) (lf 7449731087) (lf 7449731087)) (node (lf 68726792478821) (lf 1163278) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 121506840682651) (lf 3391845) (lf 8781641067768174051376) (lf 121506840682651)) (node (lf 12416622745) (lf 14362706006) (lf 12416622745) (lf 12416622745)) (node (lf 6376087635) (lf 127552476479496) (lf 6376087635) (lf 6376087635)) (node (lf 2056437) (lf 7231862351899992031258) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1204363) (lf 9445872513900345131228) (lf 122056528871456) (lf 1204363)) (node (lf 8265006124671624773784) (lf 15033524320) (lf 8191345275000580702288) (lf 8265006124671624773784)) (node (lf 35738356260913) (lf 900822190524940316) (lf 35738356260913) (lf 35738356260913)) (node (lf 141302345490653) (lf 8781370831999322030092) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 1171595) (lf 3326217) (lf 7231970443788607258660) (lf 1171595)) (node (lf 89464347826474012186542088) (lf 136352529481848) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 8486466157489772093634) (lf 1135006073687605300) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 131407277777063) (lf 8781641047976964751372) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7895918115861830975622) (lf 3522881) (lf 1704016) (lf 7895918115861830975622)) (node (lf 97318524526761) (lf 138548666662936) (lf 97318524526761) (lf 97318524526761)) (node (lf 184724396580942) (lf 6936606350433440595976) (lf 184724396580942) (lf 184724396580942)) (node (lf 69826438324327) (lf 7305793436785970806798) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 121508719730829) (lf 3309933) (lf 127555966140476) (lf 121508719730829)) (node (lf 137451705696443) (lf 123157785346106) (lf 137451705696443) (lf 137451705696443)) (node (lf 53332555767837) (lf 8707745983091911983112) (lf 53332555767837) (lf 53332555767837)) (node (lf 7852564533) (lf 129752707727386) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 11074084997) (lf 141304358756543) (lf 8781496943784004911136) (lf 11074084997)) (node (lf 95119098552483) (lf 878307490654584856) (lf 130856648556636) (lf 95119098552483)) (node (lf 106115691323553) (lf 8486457122796149047324) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040483) (lf 107761535320076) (lf 6913040483) (lf 6913040483))) (node (node (lf 9961593105864873598986) (lf 3424537) (lf 9445669804630327558180) (lf 9961593105864873598986)) (node (lf 128105521225897) (lf 954870335869190202) (lf 128105521225897) (lf 128105521225897)) (node (lf 936859236700815496) (lf 1008923975818674262) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1621361843598311464) (lf 8117261024846317568014) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 32437673631771) (lf 3293515) (lf 130856648556636) (lf 32437673631771)) (node (lf 12685090997) (lf 138548935098396) (lf 12685090997) (lf 12685090997)) (node (lf 1744981) (lf 8781289765007005958152) (lf 1744981) (lf 1744981)) (node (lf 140203773485231) (lf 8781587005880947834894) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 88521357615255) (lf 3424633) (lf 108864805060676) (lf 88521357615255)) (node (lf 11658900734477227950108) (lf 15302459492) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1135030266232520916) (lf 8560280116893024223240) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1693423836756607032) (lf 8781496940485470027802) (lf 1693423836756607032) (lf 1693423836756607032)))) (node (node (node (lf 9597689991) (lf 70926889590849) (lf 120957017227296) (lf 9597689991)) (node (lf 8412490009117514285188) (lf 1008892087766876188) (lf 8707908158857985982556) (lf 8412490009117514285188)) (node (lf 9445602264933595480224) (lf 963864888861179934) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 107598678076773038304280612) (lf 8117414146134136815628) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 14161240211) (lf 3309861) (lf 108863462883376) (lf 14161240211)) (node (lf 130303739076749) (lf 123158725681248) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794243) (lf 1144024268595511348) (lf 1794243) (lf 1794243)) (node (lf 16712016041) (lf 6493992582353198022670) (lf 16712016041) (lf 16712016041))) (node (node (lf 8043618172539877081226) (lf 3490135) (lf 8560172052492199690288) (lf 8043618172539877081226)) (node (lf 1564823) (lf 102265856147496) (lf 1564823) (lf 1564823)) (node (lf 1540282755446358038) (lf 90169080578056) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 17248919761) (lf 8781695092272004923406) (lf 17248919761) (lf 17248919761))) (node (node (lf 7010483411371519295630) (lf 3506559) (lf 8781641078763290329156) (lf 7010483411371519295630)) (node (lf 139100905971885) (lf 139653010145376) (lf 139100905971885) (lf 139100905971885)) (node (lf 105785658228184424395685918) (lf 7231763265011608305676) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 16980599003) (lf 8781587012478017601562) (lf 16980599003) (lf 16980599003))))) (node (node (node (node (lf 548871) (lf 139105067180253) (lf 9445795899922336022554) (lf 548871)) (node (lf 88521357631641) (lf 13087703092) (lf 140750776959046) (lf 88521357631641)) (node (lf 12953575611) (lf 109962706780188) (lf 12953575611) (lf 12953575611)) (node (lf 70925010329681) (lf 8781343810401557757964) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 110512261111941) (lf 141303956119745) (lf 114360215797796) (lf 110512261111941)) (node (lf 26940786663433) (lf 107214062059566) (lf 26940786663433) (lf 26940786663433)) (node (lf 1026930679425286276) (lf 9371810772940340330536) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074085041038983332) (lf 8707800028486463782924) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5838675991) (lf 3473719) (lf 127556503011396) (lf 5838675991)) (node (lf 131404458745999) (lf 1144037463741677664) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448463) (lf 9371981940512506298464) (lf 14027448463) (lf 14027448463)) (node (lf 1639378441399517284) (lf 129751902421006) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 103914386186381) (lf 3408231) (lf 7305793462074738245692) (lf 103914386186381)) (node (lf 16711688377) (lf 16644407416) (lf 16711688377) (lf 16711688377)) (node (lf 16846135515) (lf 7231916385199915925512) (lf 16846135515) (lf 16846135515)) (node (lf 2056403) (lf 8191093043734633545754) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1597587) (lf 9335178535360133824700) (lf 140748226822176) (lf 1597587)) (node (lf 11208532131) (lf 15302418532) (lf 9445723872015111913552) (lf 11208532131)) (node (lf 35738221944865) (lf 9297996768450533867548) (lf 35738221944865) (lf 35738221944865)) (node (lf 141302345490593) (lf 6936714439023520940044) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 147335430619140) (lf 3260685) (lf 107763145932836) (lf 147335430619140)) (node (lf 92919941079177) (lf 139651064365182) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466157489704943750) (lf 1135009372222488634) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143297191) (lf 8781650055176219508748) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1261038684137005078) (lf 3227973) (lf 129756331606096) (lf 1261038684137005078)) (node (lf 11879702697) (lf 11544002588) (lf 11879702697) (lf 11879702697)) (node (lf 15101206729) (lf 8190984947447971807240) (lf 15101206729) (lf 15101206729)) (node (lf 13503584176538450182222) (lf 8781532962685419290638) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 18144022454287) (lf 3260783) (lf 8191345264005464424508) (lf 18144022454287)) (node (lf 1548349) (lf 138550948364346) (lf 1548349) (lf 1548349)) (node (lf 12839366271999406669852) (lf 8117504215927661133832) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16712114389) (lf 96767358402586) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 13221601413) (lf 1153061709118554302) (lf 8117450185926272122912) (lf 13221601413)) (node (lf 125905692565667) (lf 1116999920173121560) (lf 130856782774366) (lf 125905692565667)) (node (lf 106115557171361) (lf 8412724189696705167388) (lf 106115557171361) (lf 106115557171361)) (node (lf 15772475619) (lf 120955675049996) (lf 15772475619) (lf 15772475619))) (node (node (lf 927837190347636870) (lf 3195163) (lf 129753378816036) (lf 927837190347636870)) (node (lf 8560118009301034123428) (lf 1008911878976176192) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1044949476249731208) (lf 1035951071141085280) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 128108608659625) (lf 9445426598155821203470) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 85232590957988797898440714) (lf 3244369) (lf 130856782774366) (lf 85232590957988797898440714)) (node (lf 134702859460773) (lf 95668115193886) (lf 134702859460773) (lf 134702859460773)) (node (lf 1531287650685304900) (lf 6493947543058389352456) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 17248936173) (lf 127552879132686) (lf 17248936173) (lf 17248936173))) (node (node (lf 88521357582479) (lf 3539321) (lf 9445624786226239815748) (lf 88521357582479)) (node (lf 106115557187741) (lf 17047289982) (lf 106115557187741) (lf 106115557187741)) (node (lf 1135028616763703452) (lf 8707863076682223829000) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1153058410180968632) (lf 8191237158922709663770) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 10134610055) (lf 14167680482238421467200) (lf 130852622024736) (lf 10134610055)) (node (lf 3154452519) (lf 1116999920441557020) (lf 8707908159957497610334) (lf 3154452519)) (node (lf 581699) (lf 8265006123018195828766) (lf 581699) (lf 581699)) (node (lf 130307497681061) (lf 9445579719443640451084) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 14295474323) (lf 3440943) (lf 127555160834096) (lf 14295474323)) (node (lf 1062946280693858444) (lf 138551888470140) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1925259) (lf 9150539925943575281722) (lf 1925259) (lf 1925259)) (node (lf 1925227) (lf 90169483231246) (lf 1925227) (lf 1925227))) (node (node (lf 51129505521691) (lf 3277149) (lf 8191246178216592326704) (lf 51129505521691)) (node (lf 4362543157) (lf 123156577386536) (lf 4362543157) (lf 4362543157)) (node (lf 118211661586583) (lf 90169080578056) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248886961) (lf 6936696432321592819738) (lf 17248886961) (lf 17248886961))) (node (node (lf 8191210140627843072142) (lf 3277185) (lf 8781650085962545086532) (lf 8191210140627843072142)) (node (lf 9298023808194401697964) (lf 139653412798566) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 123710025162911) (lf 8117206980551277395980) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114816699) (lf 127553684439066) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 1138821) (lf 141304224719037) (lf 8117306070738196004896) (lf 1138821)) (node (lf 123705863954585) (lf 13087801408) (lf 8707908146763358076998) (lf 123705863954585)) (node (lf 12819325103) (lf 1116987276057837596) (lf 12819325103) (lf 12819325103)) (node (lf 53332555735073) (lf 6493974566855176880140) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 900812293645844612) (lf 3252619) (lf 127554355527716) (lf 900812293645844612)) (node (lf 57727649128485) (lf 107215270019136) (lf 57727649128485) (lf 57727649128485)) (node (lf 56630687948871) (lf 1117002670025932840) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273252903) (lf 122055186694156) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10671562903) (lf 3506491) (lf 114362497499206) (lf 10671562903)) (node (lf 1071961176731410574) (lf 1144050654123114616) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16040845519) (lf 9298276031209849946212) (lf 16040845519) (lf 16040845519)) (node (lf 139104127639781) (lf 7305703364793423233038) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 12684894365) (lf 3539303) (lf 8560172059089269456956) (lf 12684894365)) (node (lf 9150449853405299277976) (lf 123156980039726) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14967070875) (lf 8117414143935113560072) (lf 14967070875) (lf 14967070875)) (node (lf 8389599349) (lf 103364428267546) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 872488965) (lf 69827243663455) (lf 8191147090228696973344) (lf 872488965)) (node (lf 1351717) (lf 16912572540) (lf 9445732879214366670928) (lf 1351717)) (node (lf 70922862469153) (lf 9298023790048298139676) (lf 70922862469153) (lf 70922862469153)) (node (lf 141302345375905) (lf 90169349013516) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 85771370446980) (lf 3211535) (lf 108862657576996) (lf 85771370446980)) (node (lf 128104447402121) (lf 1008913530592428078) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035271) (lf 1035933478955040832) (lf 128107132035271) (lf 128107132035271)) (node (lf 1071984270166769830) (lf 9445777877827245113356) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 10268893321) (lf 3162439) (lf 1818718) (lf 10268893321)) (node (lf 12953460905) (lf 105563585773596) (lf 12953460905) (lf 12953460905)) (node (lf 6107619411) (lf 5682236760618164142088) (lf 6107619411) (lf 6107619411)) (node (lf 16040943847) (lf 8191246159524894654478) (lf 16040943847) (lf 16040943847))) (node (node (lf 34636831121423) (lf 3359091) (lf 9445723861019995635772) (lf 34636831121423)) (node (lf 33539064504349) (lf 125357211287616) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890978005) (lf 8781587002582412951560) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980549813) (lf 8781442897289941483546) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1105927) (lf 2105473) (lf 108862389141536) (lf 1105927)) (node (lf 125905692598437) (lf 878294296783290396) (lf 140753058660456) (lf 125905692598437)) (node (lf 141300197728417) (lf 9150611967044938924060) (lf 141300197728417) (lf 141300197728417)) (node (lf 1876069) (lf 130851279847436) (lf 1876069) (lf 1876069))) (node (node (lf 1812127763) (lf 3440927) (lf 8707854084876131860516) (lf 1812127763)) (node (lf 103915728511141) (lf 1116999922857476160) (lf 103915728511141) (lf 103915728511141)) (node (lf 647179) (lf 1035953270164340836) (lf 647179) (lf 647179)) (node (lf 136904835915977) (lf 7674566188674247294990) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 120409073885339) (lf 3375445) (lf 140753058660456) (lf 120409073885339)) (node (lf 516153) (lf 117658348077086) (lf 516153) (lf 516153)) (node (lf 134705007206597) (lf 84671522357256) (lf 134705007206597) (lf 134705007206597)) (node (lf 16040927441) (lf 8191345238716696985614) (lf 16040927441) (lf 16040927441))) (node (node (lf 122608365609119) (lf 3391869) (lf 122058944790596) (lf 122608365609119)) (node (lf 139100906021037) (lf 139652204838996) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690001951) (lf 9445777875628221857800) (lf 53332690001951) (lf 53332690001951)) (node (lf 2056315) (lf 9445615755937240875034) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13356032135) (lf 17249067261) (lf 8707854082677108604960) (lf 13356032135)) (node (lf 11745435815) (lf 878300893987373086) (lf 9445804944504986124382) (lf 11745435815)) (node (lf 1630403) (lf 1008900885806055464) (lf 1630403) (lf 1630403)) (node (lf 134705812644037) (lf 8117450174931155845132) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 14295474329) (lf 3211569) (lf 108864268189756) (lf 14295474329)) (node (lf 1433647) (lf 1117010368419266646) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 1135017070146060352) (lf 6376005711) (lf 6376005711)) (node (lf 13355992209000642732130) (lf 8707601871202370748430) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 33537319477261) (lf 3277151) (lf 122057602613296) (lf 33537319477261)) (node (lf 4362543145) (lf 138549740404776) (lf 4362543145) (lf 4362543145)) (node (lf 118211594469526) (lf 96766150443016) (lf 118211594469526) (lf 118211594469526)) (node (lf 1153052362330144944) (lf 8117288053041151606810) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 35736342749209) (lf 10470121500) (lf 8781713136357328388164) (lf 35736342749209)) (node (lf 9298023808193998979228) (lf 774704908015468568) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140202699612319) (lf 9445372553860781031436) (lf 140202699612319) (lf 140202699612319)) (node (lf 2072701) (lf 8191345245313766752282) (lf 2072701) (lf 2072701)))))) (node (node (node (node (node (lf 90117) (lf 70926889361469) (lf 8560289133987883630618) (lf 90117)) (node (lf 53330676293661) (lf 11275427880) (lf 8707800060372300988486) (lf 53330676293661)) (node (lf 8523358271) (lf 9297870667660967264284) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918371161129118) (lf 6936669403027247153164) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1188972292462395396) (lf 17249050873) (lf 9445777888822361391136) (lf 1188972292462395396)) (node (lf 11745419399) (lf 1008893187278503966) (lf 11745419399) (lf 11745419399)) (node (lf 1459212463387459588) (lf 7084360464600666636328) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 130307497435301) (lf 108861046964236) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 954848893111255172) (lf 3391797) (lf 130854501072956) (lf 954848893111255172)) (node (lf 61026049777679) (lf 1117015862219309152) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302181903) (lf 9298194946625347829824) (lf 5302181903) (lf 5302181903)) (node (lf 16846282987) (lf 107761669537806) (lf 16846282987) (lf 16846282987))) (node (node (lf 10805813403) (lf 3514795) (lf 8191345257408394657840) (lf 10805813403)) (node (lf 8120639513) (lf 12886310976) (lf 8120639513) (lf 8120639513)) (node (lf 6241869907) (lf 1114120) (lf 6241869907) (lf 6241869907)) (node (lf 958547) (lf 90170288537626) (lf 958547) (lf 958547)))) (node (node (node (lf 1204359) (lf 139104664527037) (lf 108862389141536) (lf 1204359)) (node (lf 123708011454617) (lf 14228676692) (lf 129756331606096) (lf 123708011454617)) (node (lf 17114325151) (lf 9150395794262824747036) (lf 17114325151) (lf 17114325151)) (node (lf 12987084341976450596896) (lf 8191075021639542636556) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 122891) (lf 3178761) (lf 96768029491236) (lf 122891)) (node (lf 57728185999369) (lf 123158389948512) (lf 57728185999369) (lf 57728185999369)) (node (lf 118210990497927) (lf 9372080988917983051816) (lf 118210990497927) (lf 118210990497927)) (node (lf 131407277777123) (lf 8191345237617185357836) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 10671546503) (lf 3375425) (lf 129755660517446) (lf 10671546503)) (node (lf 167130062790702) (lf 11543969816) (lf 167130062790702) (lf 167130062790702)) (node (lf 184724396580942) (lf 6051162634893771505672) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104127590573) (lf 103363622961166) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12684861581) (lf 3195245) (lf 114361826410556) (lf 12684861581)) (node (lf 138001394393243) (lf 105565599039546) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718605909) (lf 107761266884616) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389566549) (lf 120956614574106) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 4630814725) (lf 14093884496544365527102) (lf 8191201133424225517600) (lf 4630814725)) (node (lf 10773348921001831055364) (lf 878297595049787416) (lf 122060555403356) (lf 10773348921001831055364)) (node (lf 96718788228420168508112928) (lf 1117002669220626460) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1153045214564843680) (lf 8781388846397831544844) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 9961448981879698046982) (lf 3391763) (lf 8560226089090658467876) (lf 9961448981879698046982)) (node (lf 128105521160357) (lf 1008913530995081268) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595131529) (lf 126457260376166) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500754985) (lf 6936669404126758780942) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 101715631349897) (lf 3162443) (lf 122060555403356) (lf 101715631349897)) (node (lf 1387172460931514421) (lf 125354795368476) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 14430134419) (lf 8117206978352254140424) (lf 14430134419) (lf 14430134419)) (node (lf 17114718415) (lf 8117504219226196017166) (lf 17114718415) (lf 17114718415))) (node (node (lf 86441664369572614550798358) (lf 3252619) (lf 8781695117560772362300) (lf 86441664369572614550798358)) (node (lf 68723839311901) (lf 14228717652) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890928797) (lf 129751499767816) (lf 123709890928797) (lf 123709890928797)) (node (lf 2039929) (lf 8191201130125690634266) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1543626759) (lf 70927023808577) (lf 8707800039481580060704) (lf 1543626759)) (node (lf 125906229436549) (lf 109964250284060) (lf 8707863122861712195676) (lf 125906229436549)) (node (lf 7121298999747529801888) (lf 7822176178857304195102) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 57731139018789) (lf 7231970430594467725324) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1728659) (lf 3326241) (lf 8781713118765142343716) (lf 1728659)) (node (lf 130304007577741) (lf 116561655914580) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794255) (lf 1144052855360962684) (lf 1794255) (lf 1794255)) (node (lf 136904835899593) (lf 8781370833098833657870) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 8043492070650799079562) (lf 3359063) (lf 107763951239216) (lf 8043492070650799079562)) (node (lf 1515687) (lf 139648580960286) (lf 1515687) (lf 1515687)) (node (lf 1761367) (lf 8117288043145546956808) (lf 1761367) (lf 1761367)) (node (lf 17248919785) (lf 8781650056275731136526) (lf 17248919785) (lf 17248919785))) (node (node (lf 122608365592731) (lf 3383707) (lf 8191345268403510935620) (lf 122608365592731)) (node (lf 106115557073053) (lf 126458870415456) (lf 106115557073053) (lf 106115557073053)) (node (lf 105785658228184424664186958) (lf 6051171644292049518604) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8523833403) (lf 8117504225823265783834) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 90119) (lf 114852675792889672658288700) (lf 8707908122574102265882) (lf 90119)) (node (lf 10625756967207516225564) (lf 11678081070) (lf 127556637229126) (lf 10625756967207516225564)) (node (lf 4228243487) (lf 900812294920142876) (lf 4228243487) (lf 4228243487)) (node (lf 53332690051153) (lf 8191048000041778364428) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 110511187370119) (lf 141304224555201) (lf 103365099356196) (lf 110511187370119)) (node (lf 1384489) (lf 878297596123529256) (lf 1384489) (lf 1384489)) (node (lf 117111478853765) (lf 900825489865179176) (lf 117111478853765) (lf 117111478853765)) (node (lf 8707908163813707907236) (lf 8117504218126684389388) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 954862087519273092) (lf 3359031) (lf 1605700) (lf 954862087519273092)) (node (lf 105015240155279) (lf 1144037459110920203) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027448519) (lf 1135043458961997944) (lf 14027448519) (lf 14027448519)) (node (lf 1639378441399517284) (lf 120955809267726) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10537361549) (lf 3457381) (lf 8560289146082511536176) (lf 10537361549)) (node (lf 16711622837) (lf 15033794656) (lf 16711622837) (lf 16711622837)) (node (lf 6376087579) (lf 129751499767816) (lf 6376087579) (lf 6376087579)) (node (lf 2007267) (lf 7305649328194964455450) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1335435) (lf 9445872513900345131196) (lf 127554087092256) (lf 1335435)) (node (lf 1008911880453079196) (lf 15033172035) (lf 8560280156475442823248) (lf 1008911880453079196)) (node (lf 35738356162593) (lf 8264979100320919928860) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025212065) (lf 9445453618654073847820) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1269899) (lf 3178765) (lf 103365099356196) (lf 1269899)) (node (lf 89464347826477860678582280) (lf 138550008963196) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7896134315035445444742) (lf 864793394579767354) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608413863) (lf 9445723834631716569100) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1253401) (lf 3547567) (lf 120960238452816) (lf 1253401)) (node (lf 106114751783085) (lf 139648178307096) (lf 106114751783085) (lf 106114751783085)) (node (lf 22549364817) (lf 7674476113383164837896) (lf 22549364817) (lf 22549364817)) (node (lf 61030076833839) (lf 107761669537806) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 8117414157133615939724) (lf 3342701) (lf 129754989428796) (lf 8117414157133615939724)) (node (lf 1126004373065261210) (lf 125356808634426) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 68725987057693) (lf 9445615746041636225032) (lf 68725987057693) (lf 68725987057693)) (node (lf 7852433461) (lf 130852219371546) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 13221568645) (lf 140204578824415) (lf 9445579730438756728864) (lf 13221568645)) (node (lf 99517145063587) (lf 109964250251288) (lf 140752253354076) (lf 99517145063587)) (node (lf 141300197744817) (lf 9150539909450900865052) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504023779) (lf 108861046964236) (lf 15504023779) (lf 15504023779))) (node (node (lf 113811198828687) (lf 3490073) (lf 120957285662756) (lf 113811198828687)) (node (lf 128104984289417) (lf 1144021520219095098) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560226109437932765320) (lf 1026938374328189014) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621361843598295080) (lf 8559982882616152113166) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 85231410240267290920763402) (lf 3342667) (lf 140752253354076) (lf 85231410240267290920763402)) (node (lf 12416622757) (lf 139648446742556) (lf 12416622757) (lf 12416622757)) (node (lf 51132995625029) (lf 5903651732698609958920) (lf 51132995625029) (lf 51132995625029)) (node (lf 140203773452463) (lf 9445669792535699652622) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88521357615247) (lf 3449251) (lf 8117459212916736180292) (lf 88521357615247)) (node (lf 11658900736126696718364) (lf 15436677222) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1008927827197329564) (lf 8707854069482969071624) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1693419988130267192) (lf 7305793443383040573466) (lf 1693419988130267192) (lf 1693419988130267192)))) (node (node (node (lf 10134560903) (lf 70926889394241) (lf 122056528871456) (lf 10134560903)) (node (lf 8412526037914533249156) (lf 1008913529384468508) (lf 8781695135152958406748) (lf 8412526037914533249156)) (node (lf 9445602264933327044768) (lf 1008900885134966814) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108474425541) (lf 8191201122429109239820) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 10537345171) (lf 3375401) (lf 1441840) (lf 10537345171)) (node (lf 130304812884109) (lf 125357748936804) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925315) (lf 9298167918430513791028) (lf 1925315) (lf 1925315)) (node (lf 15638012073) (lf 6936714440123032567822) (lf 15638012073) (lf 15638012073))) (node (node (lf 1286173) (lf 3539287) (lf 8707746005082144538672) (lf 1286173)) (node (lf 1368215) (lf 105564391079976) (lf 1368215) (lf 1368215)) (node (lf 1540278906820018198) (lf 6493992579054663139336) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 17248919729) (lf 9445777878926756741134) (lf 17248919729) (lf 17248919729))) (node (node (lf 8191075032088930599054) (lf 3539327) (lf 9445723865418042146884) (lf 8191075032088930599054)) (node (lf 139100905971869) (lf 138553766936676) (lf 139100905971869) (lf 139100905971869)) (node (lf 123710025195735) (lf 7305550241306580729868) (lf 123710025195735) (lf 123710025195735)) (node (lf 16980598971) (lf 9445669799132769419290) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 548883) (lf 139105067180221) (lf 90170691190816) (lf 548883)) (node (lf 106113677910173) (lf 12483387450) (lf 8560280150977884684358) (lf 106113677910173)) (node (lf 12953575599) (lf 954857689472204828) (lf 12953575599) (lf 12953575599)) (node (lf 53332689952801) (lf 9445426597056309575692) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 110512261243017) (lf 17248821441) (lf 1343524) (lf 110512261243017)) (node (lf 57727112241161) (lf 107214464712756) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670170696942895236) (lf 954873083440300072) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 8781587004781436207116) (lf 1892455) (lf 1892455))) (node (node (lf 2080563219) (lf 3522871) (lf 129755526299716) (lf 2080563219)) (node (lf 855780697969049742) (lf 1035953271707844708) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14966972615) (lf 9298276029010826690656) (lf 14966972615) (lf 14966972615)) (node (lf 200119438647396) (lf 130851414065166) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 121506572230797) (lf 3424615) (lf 107764756545596) (lf 121506572230797)) (node (lf 12416524441) (lf 16912842876) (lf 12416524441) (lf 12416524441)) (node (lf 14832853147) (lf 96766150443016) (lf 14832853147) (lf 14832853147)) (node (lf 1859795) (lf 8707601877799440515098) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1597603) (lf 9445872510601273245884) (lf 7674638256163890004000) (lf 1597603)) (node (lf 15235063971) (lf 15436636262) (lf 8560289163674697580624) (lf 15235063971)) (node (lf 70922862567473) (lf 9371783744745506291740) (lf 70922862567473) (lf 70922862567473)) (node (lf 141302345474257) (lf 7231862344203410636812) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 147336437276682) (lf 3293453) (lf 8117450188125295378468) (lf 147336437276682)) (node (lf 128104447402149) (lf 878300895061114926) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614661) (lf 109964049088576) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071984270166999238) (lf 9445732841830971326476) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1261038683667218440) (lf 3260741) (lf 130855843250256) (lf 1261038683667218440)) (node (lf 12953460911) (lf 95667980976156) (lf 12953460911) (lf 12953460911)) (node (lf 123159329751240) (lf 8559919828922833928200) (lf 123159329751240) (lf 123159329751240)) (node (lf 13503516619794991923246) (lf 9445615749340171108366) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 34636831121435) (lf 3285391) (lf 8560280145480326545468) (lf 34636831121435)) (node (lf 35738222026805) (lf 139650460008506) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839492374438441861148) (lf 8191291192222633558024) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16712114357) (lf 8117360110635189665818) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1351813) (lf 1153061709118423230) (lf 8191237162221244547104) (lf 1351813)) (node (lf 125906229436579) (lf 1144021517937393688) (lf 140752387571806) (lf 125906229436579)) (node (lf 141300197728441) (lf 9150593952646429409308) (lf 141300197728441) (lf 141300197728441)) (node (lf 15504007331) (lf 122055186694156) (lf 15504007331) (lf 15504007331))) (node (node (lf 927837191354310794) (lf 3277083) (lf 130852890460196) (lf 927837191354310794)) (node (lf 8560081976655523119240) (lf 1008913531800387648) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 647235) (lf 1117015864433901664) (lf 647235) (lf 647235)) (node (lf 16712016103) (lf 6051252710184853962766) (lf 16712016103) (lf 16712016103))) (node (node (lf 87421711769747) (lf 3260753) (lf 140752387571806) (lf 87421711769747)) (node (lf 16443220149) (lf 102265185058846) (lf 16443220149) (lf 16443220149)) (node (lf 121510330785989) (lf 6936669400828223897608) (lf 121510330785989) (lf 121510330785989)) (node (lf 16040960209) (lf 129751902421006) (lf 16040960209) (lf 16040960209))) (node (node (lf 122606352326807) (lf 3187075) (lf 8707800059272789360708) (lf 122606352326807)) (node (lf 103916399665325) (lf 123159530176596) (lf 103916399665325) (lf 103916399665325)) (node (lf 1135030266232471708) (lf 8781650052977196253192) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 140754200461496) (lf 8560172040397571784730) (lf 140754200461496) (lf 140754200461496)))) (node (node (node (lf 11208351879) (lf 14167680482238421270592) (lf 140748226822176) (lf 11208351879)) (node (lf 6912548903) (lf 1134992877333479452) (lf 8781695136252470034526) (lf 6912548903)) (node (lf 680003) (lf 9150539910550412492830) (lf 680003) (lf 680003)) (node (lf 125909316706469) (lf 7305793435686459179020) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14295670931) (lf 3457327) (lf 129754184122416) (lf 14295670931)) (node (lf 1062952877965025420) (lf 1008923977362178134) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1053962173398139018) (lf 9298167921729048674362) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 7449976939) (lf 8117306060842591354894) (lf 7449976939) (lf 7449976939))) (node (node (lf 33537051025421) (lf 3293533) (lf 8560181059691454447664) (lf 33537051025421)) (node (lf 3825639465) (lf 125355600674856) (lf 3825639465) (lf 3825639465)) (node (lf 122609976533143) (lf 8117306057544056471560) (lf 122609976533143) (lf 122609976533143)) (node (lf 15638077617) (lf 7231844337501482516506) (lf 15638077617) (lf 15638077617))) (node (node (lf 8191210140077751713934) (lf 3309953) (lf 9445732872617296904260) (lf 8191210140077751713934)) (node (lf 9298023808194401697948) (lf 138555109113976) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140202833862815) (lf 8559928838321111941132) (lf 140202833862815) (lf 140202833862815)) (node (lf 16846250171) (lf 129752707727386) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1204357) (lf 141304224653533) (lf 8191093047033168429088) (lf 1204357)) (node (lf 123708011454623) (lf 1638411) (lf 8781713137456840015942) (lf 123708011454623)) (node (lf 12819325087) (lf 1135001674567352348) (lf 12819325087) (lf 12819325087)) (node (lf 70925010313249) (lf 6936696424625011425292) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 7379454317793297612932) (lf 3318163) (lf 129753378816036) (lf 7379454317793297612932)) (node (lf 31338833158153) (lf 13423370412) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027664488512300269574) (lf 9150593959243499175976) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61029808365639) (lf 127552744914956) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10268893319) (lf 3522875) (lf 1622086) (lf 10268893319)) (node (lf 8781505959783715618958) (lf 1144050657881211000) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966972559) (lf 9372063007504822370404) (lf 14966972559) (lf 14966972559)) (node (lf 139104127639725) (lf 96766553096206) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14832378013) (lf 3211625) (lf 8781532987974186729532) (lf 14832378013)) (node (lf 1531963) (lf 102266661453876) (lf 1531963) (lf 1531963)) (node (lf 14698569883) (lf 8191201120230085984264) (lf 14698569883) (lf 14698569883)) (node (lf 8121131109) (lf 107762474844186) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 2483101701) (lf 14093889002893577404510) (lf 8560081971703559094304) (lf 2483101701)) (node (lf 55528088969251) (lf 16913031292) (lf 8707908152260916215888) (lf 55528088969251)) (node (lf 96718788228421268288241712) (lf 963880281889751068) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1153045214564942032) (lf 8117306059743079727116) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 94567463469188) (lf 3244303) (lf 8117459195324550135844) (lf 94567463469188)) (node (lf 101716705222821) (lf 1026927929101942830) (lf 101716705222821) (lf 101716705222821)) (node (lf 114912455614601) (lf 1116998272247857216) (lf 114912455614601) (lf 114912455614601)) (node (lf 1071983720075411622) (lf 8781713105571002810380) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 88520954929289) (lf 3211591) (lf 1900648) (lf 88520954929289)) (node (lf 864788446912544936) (lf 13423050780) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14430150867) (lf 6051171642093026263048) (lf 14430150867) (lf 14430150867)) (node (lf 17114718443) (lf 8560181040999756775438) (lf 17114718443) (lf 17114718443))) (node (node (lf 52229017165839) (lf 3391859) (lf 8560289152679581302844) (lf 52229017165839)) (node (lf 68723570860085) (lf 126456722931776) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053766869) (lf 9445669789237164769288) (lf 139103053766869) (lf 139103053766869)) (node (lf 16443547861) (lf 7231970438291049119770) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1006706695) (lf 70927023841401) (lf 9445624766435030515744) (lf 1006706695)) (node (lf 125906229469349) (lf 94568470110236) (lf 130857722298476) (lf 125906229469349)) (node (lf 106115288670369) (lf 9371972895929856196636) (lf 106115288670369) (lf 106115288670369)) (node (lf 59930162520133) (lf 140746884644876) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 5570256915) (lf 3490079) (lf 8781641061171104284708) (lf 5570256915)) (node (lf 97318390243469) (lf 1135012668542779456) (lf 97318390243469) (lf 97318390243469)) (node (lf 745539) (lf 1117018063457157220) (lf 745539) (lf 745539)) (node (lf 128108608430249) (lf 87970459942926) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 102815008776339) (lf 3391829) (lf 140753327095916) (lf 102815008776339)) (node (lf 516135) (lf 123155906297886) (lf 516135) (lf 516135)) (node (lf 14832804037) (lf 8117261021547782684680) (lf 14832804037) (lf 14832804037)) (node (lf 16040927409) (lf 8560280120191559106574) (lf 16040927409) (lf 16040927409))) (node (node (lf 87421577519247) (lf 3416479) (lf 127556503011396) (lf 87421577519247)) (node (lf 139100906021021) (lf 123159664394326) (lf 139100906021021) (lf 139100906021021)) (node (lf 69825498701855) (lf 8781713103371979554824) (lf 69825498701855) (lf 69825498701855)) (node (lf 8523849851) (lf 108861986488346) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 7305658333200028598407) (lf 141304359002305) (lf 8781641058972081029152) (lf 7305658333200028598407)) (node (lf 11342766215) (lf 878304192522305566) (lf 8781713156148537688168) (lf 11342766215)) (node (lf 1728707) (lf 1026915284315570216) (lf 1728707) (lf 1728707)) (node (lf 134705812644005) (lf 8191237151226128269324) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 12147957893) (lf 3244337) (lf 1540156) (lf 12147957893)) (node (lf 26941189316623) (lf 1144031966183538774) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449747535) (lf 9298122889031309770816) (lf 7449747535) (lf 7449747535)) (node (lf 16040960235) (lf 8781388847497343172622) (lf 16040960235) (lf 16040960235))) (node (node (lf 51129505521677) (lf 3318163) (lf 127555160834096) (lf 51129505521677)) (node (lf 4362543129) (lf 139649252048936) (lf 4362543129) (lf 4362543129)) (node (lf 122060220711062) (lf 103363220307976) (lf 122060220711062) (lf 122060220711062)) (node (lf 1071986469257216176) (lf 8560009910810986151962) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 53328528793625) (lf 10469531676) (lf 9445804930211334963268) (lf 53328528793625)) (node (lf 1564735) (lf 774706007795548188) (lf 1564735) (lf 1564735)) (node (lf 140202699579551) (lf 5903651734897633214476) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889607277) (lf 8560280126788628873242) (lf 70926889607277) (lf 70926889607277)))))) (node (node (node (node (node (lf 155653) (lf 68727329366109) (lf 8707863086577828479002) (lf 155653)) (node (lf 53330676293657) (lf 13087604776) (lf 8781587036667273412678) (lf 53330676293657)) (node (lf 4228341807) (lf 9371657643955939688476) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918370892693662) (lf 7305604284502109274124) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 1188972293469052934) (lf 141304224751809) (lf 8781713116566119088160) (lf 1188972293469052934)) (node (lf 15503581351) (lf 1008913529518686238) (lf 15503581351) (lf 15503581351)) (node (lf 1459221259480481796) (lf 7084387486198430908456) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 134705543946405) (lf 8707754992490189996044) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 954862087519273106) (lf 3473717) (lf 140750105870396) (lf 954862087519273106)) (node (lf 11142328850567662002214) (lf 1117015865977405536) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7449862223) (lf 1035953272043389028) (lf 7449862223) (lf 7449862223)) (node (lf 1126030764565946594) (lf 108861181181966) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 88521223397517) (lf 3539297) (lf 8560280138883256778800) (lf 88521223397517)) (node (lf 12953526453) (lf 1638572) (lf 12953526453) (lf 12953526453)) (node (lf 8255152219) (lf 120955406614536) (lf 8255152219) (lf 8255152219)) (node (lf 811091) (lf 6493992588950267789338) (lf 811091) (lf 811091)))) (node (node (node (lf 1335431) (lf 139104664395965) (lf 1310752) (lf 1335431)) (node (lf 864779649745649816) (lf 14362894422) (lf 130855843250256) (lf 864779649745649816)) (node (lf 9371810785588751483038) (lf 9297969746852769595420) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 12987084341976316379168) (lf 8560009903114404757516) (lf 12987084341976316379168) (lf 12987084341976316379168))) (node (node (lf 221195) (lf 3211529) (lf 8117360116132747804708) (lf 221195)) (node (lf 89464347826477860678582308) (lf 125357413204068) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 127007083520135) (lf 837768498280611892) (lf 127007083520135) (lf 127007083520135)) (node (lf 128108608643271) (lf 8560280119092047478796) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14429708439) (lf 3408193) (lf 130855172161606) (lf 14429708439)) (node (lf 1369129474381430824) (lf 123155503644696) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 184724396580942) (lf 76974940848136) (lf 184724396580942) (lf 184724396580942)) (node (lf 1135037413930598572) (lf 8117414147233648443406) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14832345229) (lf 3244397) (lf 120958896275516) (lf 14832345229)) (node (lf 138001528610971) (lf 13423296570) (lf 138001528610971) (lf 138001528610971)) (node (lf 51133398294557) (lf 8191237149027105013768) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389566517) (lf 122056126218266) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 9463472261) (lf 141304358985951) (lf 8560136014899087638560) (lf 9463472261)) (node (lf 10773348927598900822020) (lf 878304192119652376) (lf 127558113624156) (lf 10773348927598900822020)) (node (lf 106115691421857) (lf 1135017067730141212) (lf 106115691421857) (lf 106115691421857)) (node (lf 1153045214430625952) (lf 96766418878476) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 9961593097067773902854) (lf 3375385) (lf 8707800041680603316260) (lf 9961593097067773902854)) (node (lf 128104447385737) (lf 1144021519816441908) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035209) (lf 136352865026168) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500738601) (lf 7231817309306648477710) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 828750302635278472) (lf 3195211) (lf 127558113624156) (lf 828750302635278472)) (node (lf 1387172460663054372) (lf 126454307012636) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 14698569875) (lf 8559928836122088685576) (lf 14698569875) (lf 14698569875)) (node (lf 17114718383) (lf 8191291195521168441358) (lf 17114718383) (lf 17114718383))) (node (node (lf 86441664369572614550765582) (lf 3375481) (lf 9445777904215524180028) (lf 86441664369572614550765582)) (node (lf 11658900736126696767540) (lf 14362935382) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 139103322218653) (lf 130851011411976) (lf 139103322218653) (lf 139103322218653)) (node (lf 1693423836756607080) (lf 8560136011600552755226) (lf 1693423836756607080) (lf 1693423836756607080)))) (node (node (node (lf 2617368583) (lf 70927023611969) (lf 8781587015776552484896) (lf 2617368583)) (node (lf 6641602578041397330052) (lf 954870333855924252) (lf 8781650099156684619868) (lf 6641602578041397330052)) (node (lf 9445602264933595545776) (lf 7895963155152276619294) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 64328745918533) (lf 7305757406889440149516) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 10403111059) (lf 3195173) (lf 9445804912619148918820) (lf 10403111059)) (node (lf 103915460010125) (lf 117661167542358) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925327) (lf 8264979113515059462196) (lf 1925327) (lf 1925327)) (node (lf 136904835899561) (lf 9445453619753585475598) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 8043618172539944263818) (lf 3408215) (lf 8117450194722365145136) (lf 8043618172539944263818)) (node (lf 1515671) (lf 11544100904) (lf 1515671) (lf 1515671)) (node (lf 52232641470535) (lf 8707583853505326350344) (lf 52232641470535) (lf 52232641470535)) (node (lf 15906709713) (lf 9445732842930482954254) (lf 15906709713) (lf 15906709713))) (node (node (lf 122606218043535) (lf 3408255) (lf 8560280149878373056580) (lf 122606218043535)) (node (lf 139101174472877) (lf 136354475212896) (lf 139101174472877) (lf 139101174472877)) (node (lf 105784551419033653416149022) (lf 78074720927756) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114833147) (lf 8191291202118238208026) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 155655) (lf 141304224768221) (lf 8781695098869074690074) (lf 155655)) (node (lf 10625756967207516225560) (lf 13087653934) (lf 129755660517446) (lf 10625756967207516225560)) (node (lf 8523341871) (lf 7822176177757792567324) (lf 8523341871) (lf 8523341871)) (node (lf 70925010329693) (lf 8559982881516640485388) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 92919001325701) (lf 17249018081) (lf 107763145932836) (lf 92919001325701)) (node (lf 26940786663461) (lf 109964250382376) (lf 26940786663461) (lf 26940786663461)) (node (lf 1026937276696404162) (lf 8265006128515753967656) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9003056068993060733092) (lf 8191291194421656813580) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1237015) (lf 3408183) (lf 120959433146436) (lf 1237015)) (node (lf 131403519221903) (lf 1144037459983581280) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966989007) (lf 9150612004428334268512) (lf 14966989007) (lf 14966989007)) (node (lf 200118431989860) (lf 122055320911886) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 12684861595) (lf 3539301) (lf 8781650074967428808752) (lf 12684861595)) (node (lf 12953526441) (lf 15302230116) (lf 12953526441) (lf 12953526441)) (node (lf 14967087323) (lf 130851011411976) (lf 14967087323) (lf 14967087323)) (node (lf 2007251) (lf 7674584209669826576410) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1597579) (lf 9445872513900345000124) (lf 129753110380576) (lf 1597579)) (node (lf 1008911880453079192) (lf 15033983072) (lf 8707854109065387671632) (lf 1008911880453079192)) (node (lf 35738222010417) (lf 8412553052910864777244) (lf 35738222010417) (lf 35738222010417)) (node (lf 141302345490641) (lf 90169349013516) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1155085) (lf 3195149) (lf 8117414159328276348964) (lf 1155085)) (node (lf 89464347826477860678565896) (lf 138551552737404) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8486430125394151096454) (lf 1026922981165400122) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143526599) (lf 8560289126291302236172) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 18143619768329) (lf 3178821) (lf 122059750096976) (lf 18143619768329)) (node (lf 11879702701) (lf 86871887822876) (lf 11879702701) (lf 11879702701)) (node (lf 14027448521) (lf 76974940848136) (lf 14027448521) (lf 14027448521)) (node (lf 69826438324271) (lf 8560172033800502018062) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1302559) (lf 3162479) (lf 130854501072956) (lf 1302559)) (node (lf 137451571470490) (lf 126456320278586) (lf 137451571470490) (lf 137451571470490)) (node (lf 68725718556701) (lf 108860778528776) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980582645) (lf 140747824168986) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1155205) (lf 140203773386943) (lf 7305793446681575456800) (lf 1155205)) (node (lf 125905424130211) (lf 1008889888743620632) (lf 127558247841886) (lf 125905424130211)) (node (lf 141300197744801) (lf 8265105201110486532124) (lf 141300197744801) (lf 141300197744801)) (node (lf 15772459235) (lf 114358605185036) (lf 15772459235) (lf 15772459235))) (node (node (lf 783713206178758790) (lf 3522841) (lf 122056797306916) (lf 783713206178758790)) (node (lf 128105521160329) (lf 109964250579008) (lf 128105521160329) (lf 128105521160329)) (node (lf 1044945627757707400) (lf 1144031964640034902) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638257893) (lf 8707556835206096961550) (lf 15638257893) (lf 15638257893))) (node (node (lf 85232590831888008332066826) (lf 3178833) (lf 127558247841886) (lf 85232590831888008332066826)) (node (lf 134702591025317) (lf 92369580261406) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327672045637) (lf 6051225685288554807304) (lf 64327672045637) (lf 64327672045637)) (node (lf 9372022478413690945710) (lf 120955809267726) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 105014166282395) (lf 3473785) (lf 8191246189211708604484) (lf 105014166282395)) (node (lf 106115557187765) (lf 16644636792) (lf 106115557187765) (lf 106115557187765)) (node (lf 9298167940976811344028) (lf 8781641045777941495816) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1693423836756508728) (lf 107762474844186) (lf 1693423836756508728) (lf 1693423836756508728)))) (node (node (node (lf 11208302727) (lf 70926620958785) (lf 127554087092256) (lf 11208302727)) (node (lf 8412526040113556504708) (lf 1035913685531148316) (lf 9445777921807710224476) (lf 8412526040113556504708)) (node (lf 9445602263833815416992) (lf 1144008873956327454) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108474425509) (lf 8560136003903971360780) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 12147957907) (lf 3457321) (lf 120958090969136) (lf 12147957907)) (node (lf 846773498580074636) (lf 126457260564582) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1925339) (lf 8265006138411358617658) (lf 1925339) (lf 1925339)) (node (lf 136904835670185) (lf 7231862345302922264590) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 18143888236557) (lf 3178845) (lf 8781532981377116962864) (lf 18143888236557)) (node (lf 104465954029718) (lf 13423149096) (lf 104465954029718) (lf 104465954029718)) (node (lf 1540282755446259734) (lf 6936714436824497684488) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 15906513073) (lf 8781713106670514438158) (lf 15906513073) (lf 15906513073))) (node (node (lf 8191210140627843104918) (lf 3178881) (lf 8560289157077627813956) (lf 8191210140627843104918)) (node (lf 139100905906333) (lf 136354877866086) (lf 139100905906333) (lf 139100905906333)) (node (lf 123710025195679) (lf 7674485122781442850828) (lf 123710025195679) (lf 123710025195679)) (node (lf 17114816747) (lf 120956614574106) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304224719085) (lf 6936714450018637217824) (lf 77978150488493595035746308)) (node (lf 123705863954589) (lf 13087752250) (lf 8781650087062056714310) (lf 123705863954589)) (node (lf 12953575583) (lf 1008900885000749084) (lf 12953575583) (lf 12953575583)) (node (lf 70925010329633) (lf 6051252709085342334988) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 756688309476966532) (lf 9482770506747171569856) (lf 120957285662756) (lf 756688309476966532)) (node (lf 31339370061861) (lf 102266125246522) (lf 31339370061861) (lf 31339370061861)) (node (lf 1026937276495052932) (lf 1026930677478359080) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731273482311) (lf 9445669791436188024844) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 5838725143) (lf 3359035) (lf 130855037943876) (lf 5838725143)) (node (lf 1071961176731410598) (lf 1117018065000661092) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040714439) (lf 9372063005305799114848) (lf 16040714439) (lf 16040714439)) (node (lf 15906726117) (lf 140747018862606) (lf 15906726117) (lf 15906726117))) (node (node (lf 121508719730843) (lf 3457383) (lf 8117450201319434911804) (lf 121508719730843)) (node (lf 16711622825) (lf 17047060606) (lf 16711622825) (lf 16711622825)) (node (lf 14967070931) (lf 8117360100739585015816) (lf 14967070931) (lf 14967070931)) (node (lf 137455329886418) (lf 9445471640749164757018) (lf 137455329886418) (lf 137455329886418)))) (node (node (node (lf 7158066364012550996100) (lf 2089087) (lf 96767761055776) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 16644137080) (lf 8707863116264642429008) (lf 15235080355)) (node (lf 70922862567457) (lf 7896071240443822080028) (lf 70922862567457) (lf 70922862567457)) (node (lf 123709890896033) (lf 7305649320498383061004) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1206980094170578948) (lf 3326221) (lf 8191237164420267802660) (lf 1206980094170578948)) (node (lf 97318121824393) (lf 109962840858670) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595147973) (lf 1008911881190768704) (lf 128106595147973) (lf 128106595147973)) (node (lf 1071984270166999206) (lf 8707908114877520871436) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 10330428900450345598984) (lf 3293509) (lf 140751448047696) (lf 10330428900450345598984)) (node (lf 11879686313) (lf 98966515908636) (lf 11879686313) (lf 11879686313)) (node (lf 5839167571) (lf 8707493781512778776584) (lf 5839167571) (lf 5839167571)) (node (lf 13503584176538449985582) (lf 108861181181966) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 52229017165851) (lf 3309935) (lf 8707854098070271393852) (lf 52229017165851)) (node (lf 35738222026781) (lf 13423345728) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839492372788973043740) (lf 8560226073697495678984) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980549861) (lf 8560081968405024210970) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1613957) (lf 1153061708313116862) (lf 9445615759235775758368) (lf 1613957)) (node (lf 99517413531813) (lf 878288799225069596) (lf 129757942218856) (lf 99517413531813)) (node (lf 106115557105825) (lf 9298167905236374257692) (lf 106115557105825) (lf 106115557105825)) (node (lf 15772442787) (lf 127552744914956) (lf 15772442787) (lf 15772442787))) (node (node (lf 7600842271574514024582) (lf 3326235) (lf 140748495257636) (lf 7600842271574514024582)) (node (lf 8560118009301034123400) (lf 1035935129564659776) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 745551) (lf 1135030262943416416) (lf 745551) (lf 745551)) (node (lf 15638257865) (lf 87970459942926) (lf 15638257865) (lf 15638257865))) (node (node (lf 102815008792731) (lf 3293521) (lf 129757942218856) (lf 102815008792731)) (node (lf 16443154597) (lf 13423067166) (lf 16443154597) (lf 16443154597)) (node (lf 14832804051) (lf 7231817306008113594376) (lf 14832804051) (lf 14832804051)) (node (lf 16040960177) (lf 130851414065166) (lf 16040960177) (lf 16040960177))) (node (node (lf 105014166282383) (lf 3219847) (lf 9445669822222513602628) (lf 105014166282383)) (node (lf 139100906021045) (lf 126458065109076) (lf 139100906021045) (lf 139100906021045)) (node (lf 1826911) (lf 9445732839631948070920) (lf 1826911) (lf 1826911)) (node (lf 136905574121656) (lf 8707745992987516633114) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 13355835527) (lf 14167680482238152835136) (lf 8191345248612301635616) (lf 13355835527)) (node (lf 6912598055) (lf 1135014318951071772) (lf 9445777922907221852254) (lf 6912598055)) (node (lf 811075) (lf 8486466131094915432478) (lf 811075) (lf 811075)) (node (lf 130307766132933) (lf 7674728317161321299980) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10537345157) (lf 3506479) (lf 130853695766576) (lf 10537345157)) (node (lf 1062952877763625100) (lf 1026938375871692886) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1695823) (lf 1008916280579457088) (lf 1695823) (lf 1695823)) (node (lf 8255283307) (lf 8191093037137563779086) (lf 8255283307) (lf 8255283307))) (node (node (lf 51129237069837) (lf 3342685) (lf 8560226095687728234544) (lf 51129237069837)) (node (lf 3825639449) (lf 126455112319016) (lf 3825639449) (lf 3825639449)) (node (lf 122060220809414) (lf 8191093033839028895752) (lf 122060220809414) (lf 122060220809414)) (node (lf 17248690353) (lf 7674566195271317061658) (lf 17248690353) (lf 17248690353))) (node (node (lf 1318945) (lf 10201686040) (lf 8707908145663846449220) (lf 1318945)) (node (lf 9298023808194401632412) (lf 139654620758136) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 140202699612375) (lf 8707502790911056789516) (lf 140202699612375) (lf 140202699612375)) (node (lf 16846119099) (lf 130852219371546) (lf 16846119099) (lf 16846119099))))) (node (node (node (node (lf 1335429) (lf 141304224653501) (lf 9445471644047699640352) (lf 1335429)) (node (lf 106113677893785) (lf 1638539) (lf 120960238452816) (lf 106113677893785)) (node (lf 17114325179) (lf 1144008873822109724) (lf 17114325179) (lf 17114325179)) (node (lf 70925010214945) (lf 7674566187574735667212) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 900812294652502150) (lf 3514795) (lf 130852890460196) (lf 900812294652502150)) (node (lf 57727112224777) (lf 117660831809622) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027736546106338197510) (lf 9298167911833444024360) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029808136231) (lf 129751768203276) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14429659287) (lf 3277117) (lf 120959567364166) (lf 14429659287)) (node (lf 1450033) (lf 1144052853146370172) (lf 1450033) (lf 1450033)) (node (lf 16040714383) (lf 9372081021903331885156) (lf 16040714383) (lf 16040714383)) (node (lf 16980484325) (lf 8191147080333092323342) (lf 16980484325) (lf 16980484325))) (node (node (lf 103914654638221) (lf 3309929) (lf 9445615774628938547260) (lf 103914654638221)) (node (lf 1414197357364871227) (lf 105565196386356) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 16846119067) (lf 8560136001704948105224) (lf 16846119067) (lf 16846119067)) (node (lf 8121131093) (lf 108861986488346) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 4630585349) (lf 14093889002893577404478) (lf 7231970441589584003104) (lf 4630585349)) (node (lf 55528894308389) (lf 17046790270) (lf 8781713142954398154832) (lf 55528894308389)) (node (lf 96718788228421268288241696) (lf 1008916278163537948) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1013431976714698912) (lf 8191093036038052151308) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 94568470126730) (lf 3260687) (lf 8781541981979301953572) (lf 94568470126730)) (node (lf 97318121808009) (lf 1035935128356700206) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595147913) (lf 1135012670757371968) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 9445804899425009385484) (lf 1908841) (lf 1908841))) (node (node (lf 10805780617) (lf 3227975) (lf 1933420) (lf 10805780617)) (node (lf 1482805) (lf 116558702215196) (lf 1482805) (lf 1482805)) (node (lf 14698586323) (lf 78074452492296) (lf 14698586323) (lf 14698586323)) (node (lf 16040943791) (lf 8781541969884674048014) (lf 16040943791) (lf 16040943791))) (node (node (lf 52228882915343) (lf 3424627) (lf 8707863105269526151228) (lf 52228882915343)) (node (lf 68723570860061) (lf 136352327729216) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733455517) (lf 120955406614536) (lf 121510733455517) (lf 121510733455517)) (node (lf 16443547829) (lf 7305757414586021543962) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1543577607) (lf 70927023841377) (lf 114359947362336) (lf 1543577607)) (node (lf 125905424130181) (lf 878297595318222876) (lf 140753327095916) (lf 125905424130181)) (node (lf 141300197695665) (lf 9298275991627431346204) (lf 141300197695665) (lf 141300197695665)) (node (lf 55531981545509) (lf 96766418878476) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1234031379621265427) (lf 3178785) (lf 8707863092075386617892) (lf 1234031379621265427)) (node (lf 130304007577765) (lf 1135014321366990912) (lf 130304007577765) (lf 130304007577765)) (node (lf 876635) (lf 1144039661221429348) (lf 876635) (lf 876635)) (node (lf 16712016101) (lf 8117288046444081840142) (lf 16712016101) (lf 16712016101))) (node (node (lf 120407194820755) (lf 3424597) (lf 140753461313646) (lf 120407194820755)) (node (lf 516119) (lf 125354929586206) (lf 516119) (lf 516119)) (node (lf 16443482325) (lf 8191047997842755108872) (lf 16443482325) (lf 16443482325)) (node (lf 17248936145) (lf 8707854072781503954958) (lf 17248936145) (lf 17248936145))) (node (node (lf 122606218076311) (lf 3441021) (lf 129755526299716) (lf 122606218076311)) (node (lf 106115557138605) (lf 126458199326806) (lf 106115557138605) (lf 106115557138605)) (node (lf 69825364451415) (lf 9445804897225986129928) (lf 69825364451415) (lf 69825364451415)) (node (lf 8389615723) (lf 8117459189826991996954) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1122313) (lf 17249067257) (lf 9445723845626832846880) (lf 1122313)) (node (lf 15503532199) (lf 864777999202385950) (lf 9445804952201567518828) (lf 15503532199)) (node (lf 1859779) (lf 1035922483570327592) (lf 1859779) (lf 1859779)) (node (lf 128108474179749) (lf 8560172032700990390284) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14295670937) (lf 3309873) (lf 120958896275516) (lf 14295670937)) (node (lf 34637904994319) (lf 1026943873429831776) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436465167) (lf 9150593972437638709312) (lf 5436465167) (lf 5436465167)) (node (lf 15906726115) (lf 9445471634152094990350) (lf 15906726115) (lf 15906726115))) (node (node (lf 51131384602653) (lf 3375457) (lf 129754184122416) (lf 51131384602653)) (node (lf 8120705081) (lf 11678351406) (lf 8120705081) (lf 8120705081)) (node (lf 999917328870719638) (lf 107761266884616) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153052362329948336) (lf 8707583863400931000346) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 53330676293663) (lf 13087506460) (lf 114362497499206) (lf 53330676293663)) (node (lf 4362592315) (lf 7895918118056491204636) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918371161194702) (lf 6051225687487578062860) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 68727732019293) (lf 8707854079378573721626) (lf 68727732019293) (lf 68727732019293)))))) (node (node (node (node (node (lf 286725) (lf 68726792364093) (lf 8781650062872800903194) (lf 286725)) (node (lf 10625612834976808796184) (lf 1409163) (lf 120959567364166) (lf 10625612834976808796184)) (node (lf 4228341791) (lf 774711505353768988) (lf 4228341791) (lf 4228341791)) (node (lf 9371950412022486253726) (lf 7674539165976971395084) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1188972293469052932) (lf 17249050849) (lf 9445804910420125663264) (lf 1188972293469052932)) (node (lf 15503515783) (lf 1144021518340046878) (lf 15503515783) (lf 15503515783)) (node (lf 11953940565910645915652) (lf 7822257249148155150376) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9003074085041039229124) (lf 8781541968785162420236) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 954862087250788484) (lf 3506485) (lf 108864805060676) (lf 954862087250788484)) (node (lf 11142328850567594819598) (lf 1135030260728823904) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6375989263) (lf 1117018065336205412) (lf 6375989263) (lf 6375989263)) (node (lf 1941613) (lf 114358739402766) (lf 1941613) (lf 1941613))) (node (node (lf 103914654638235) (lf 3375461) (lf 8707854091473201627184) (lf 103914654638235)) (node (lf 12416622761) (lf 14228488276) (lf 12416622761) (lf 12416622761)) (node (lf 6241869851) (lf 122054918258696) (lf 6241869851) (lf 6241869851)) (node (lf 1666398940121808978) (lf 6936714446720102334490) (lf 1666398940121808978) (lf 1666398940121808978)))) (node (node (node (lf 1597575) (lf 139104127525053) (lf 120957017227296) (lf 1597575)) (node (lf 1008894837821505688) (lf 15033171979) (lf 140751448047696) (lf 1008894837821505688)) (node (lf 1581121) (lf 7084387479601361141788) (lf 1581121) (lf 1581121)) (node (lf 123710025212113) (lf 8707583855704349605900) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1155211) (lf 3227913) (lf 8191147092427720228900) (lf 1155211)) (node (lf 89464347790445215167578120) (lf 126456924831846) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 127008023044231) (lf 864790096044884020) (lf 127008023044231) (lf 127008023044231)) (node (lf 131407277777095) (lf 8707854071681992327180) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14429642887) (lf 3440961) (lf 140750776959046) (lf 14429642887)) (node (lf 167130062790696) (lf 125354526933016) (lf 167130062790696) (lf 167130062790696)) (node (lf 22549241934) (lf 6493884492663606050824) (lf 22549241934) (lf 22549241934)) (node (lf 1957999) (lf 8560136005003482988558) (lf 1957999) (lf 1957999))) (node (node (lf 14832607389) (lf 3260781) (lf 122058407919676) (lf 14832607389)) (node (lf 104466222637210) (lf 116560715481146) (lf 104466222637210) (lf 104466222637210)) (node (lf 68725987057749) (lf 8560172030501967134728) (lf 68725987057749) (lf 68725987057749)) (node (lf 7852564565) (lf 127553684439066) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1122437) (lf 141304358887647) (lf 8707709967489032486944) (lf 1122437)) (node (lf 10773348927599102173188) (lf 864774700667502616) (lf 129757136912476) (lf 10773348927599102173188)) (node (lf 141300197744829) (lf 8412670146501176623132) (lf 141300197744829) (lf 141300197744829)) (node (lf 1859683) (lf 103363488743436) (lf 1859683) (lf 1859683))) (node (node (lf 9961593105863866925062) (lf 3408153) (lf 8781587017975575740452) (lf 9961593105863866925062)) (node (lf 101716705222793) (lf 954865384912748602) (lf 101716705222793) (lf 101716705222793)) (node (lf 1044949476249747652) (lf 139651399909502) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1621353597059760168) (lf 84671925010446) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1269787) (lf 3244363) (lf 129757136912476) (lf 1269787)) (node (lf 103916265447589) (lf 136349911810076) (lf 103916265447589) (lf 103916265447589)) (node (lf 8043744303020015894674) (lf 8707502788712033533960) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 131407411994799) (lf 8707800029585975410702) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 86441664369572064459407374) (lf 3408249) (lf 9445795918614033694780) (lf 86441664369572064459407374)) (node (lf 11658900736126696767516) (lf 15034024032) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 139103053717661) (lf 140746616209416) (lf 139103053717661) (lf 139103053717661)) (node (lf 13872528070710125199416) (lf 8707709964190497603610) (lf 13872528070710125199416) (lf 13872528070710125199416)))) (node (node (node (lf 4764852231) (lf 70926889590881) (lf 9445669802431304302624) (lf 4764852231)) (node (lf 8412526040113757855906) (lf 963877533110681628) (lf 9445732885811436437596) (lf 8412526040113757855906)) (node (lf 9445602264933595545760) (lf 864785697058848798) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 59930162274341) (lf 103363488743436) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 14161207443) (lf 3227941) (lf 107763951239216) (lf 14161207443)) (node (lf 130304812884133) (lf 123158724870155) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695883) (lf 8265006135112823734324) (lf 1695883) (lf 1695883)) (node (lf 16712016073) (lf 90169483231246) (lf 16712016073) (lf 16712016073))) (node (node (lf 8043618171440365453450) (lf 3473751) (lf 8191237171017337569328) (lf 8043618171440365453450)) (node (lf 1564839) (lf 98967321215016) (lf 1564839) (lf 1564839)) (node (lf 52232641372183) (lf 9445453616455050592264) (lf 52232641372183) (lf 52232641372183)) (node (lf 15906709681) (lf 8707908115977032499214) (lf 15906709681) (lf 15906709681))) (node (node (lf 122608365592719) (lf 3441023) (lf 8707854102468317904964) (lf 122608365592719)) (node (lf 103915996946589) (lf 138553498501216) (lf 103915996946589) (lf 103915996946589)) (node (lf 105785658228184424664121374) (lf 6936615359831718608908) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16980599019) (lf 8707800036183045177370) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 286727) (lf 141304224768189) (lf 8781713113267584204826) (lf 286727)) (node (lf 10625756967207516209176) (lf 12080734260) (lf 130855172161606) (lf 10625756967207516209176)) (node (lf 8523341855) (lf 864785696924631068) (lf 8523341855) (lf 8523341855)) (node (lf 53332690051105) (lf 8707556834106585333772) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 110511187370117) (lf 17249018049) (lf 108862657576996) (lf 110511187370117)) (node (lf 22542605918217) (lf 1008913530189774888) (lf 22542605918217) (lf 22542605918217)) (node (lf 954873085387358340) (lf 9150449844055423057960) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9003074083391570215076) (lf 8560226075896518934540) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 2080579607) (lf 3424567) (lf 122058944790596) (lf 2080579607)) (node (lf 131403384938639) (lf 1144037459110920259) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730831) (lf 9371972933313251541088) (lf 16040730831) (lf 16040730831)) (node (lf 200119438647402) (lf 127552879132686) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 14832345243) (lf 3359079) (lf 8707908134668730171440) (lf 14832345243)) (node (lf 12953526425) (lf 15436447846) (lf 12953526425) (lf 12953526425)) (node (lf 14832853203) (lf 140746616209416) (lf 14832853203) (lf 14832853203)) (node (lf 2056419) (lf 90170288537626) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1335443) (lf 9445872513899808129212) (lf 130852622024736) (lf 1335443)) (node (lf 1008911880453062808) (lf 15301959780) (lf 8781641085360360095824) (lf 1008911880453062808)) (node (lf 35738222010401) (lf 9150422815860589019164) (lf 35738222010401) (lf 35738222010401)) (node (lf 123710025113761) (lf 6493992581253686394892) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1206980094170578948) (lf 3244301) (lf 8781496945983028166692) (lf 1206980094170578948)) (node (lf 97318121824421) (lf 139649520590974) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466154191170060422) (lf 1116994973712973882) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 127008828350631) (lf 8707863078881247084556) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 31338296188937) (lf 3195205) (lf 127557308317776) (lf 31338296188937)) (node (lf 106114751783081) (lf 92369446043676) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101206735) (lf 8117197971152999383048) (lf 15101206735) (lf 15101206735)) (node (lf 69826438291503) (lf 8707745986390446866446) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 18144022454295) (lf 3211631) (lf 140750105870396) (lf 18144022454295)) (node (lf 137451705688218) (lf 136351925076026) (lf 137451705688218) (lf 137451705688218)) (node (lf 12839492374438441861204) (lf 8191246156226359771144) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16712114405) (lf 7305703371390492999706) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 11074117765) (lf 1153061709118554334) (lf 107762877497376) (lf 11074117765)) (node (lf 99517413499043) (lf 1008913529116033048) (lf 129757271130206) (lf 99517413499043)) (node (lf 106115557171377) (lf 9371909845535072895004) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789603) (lf 1146892) (lf 15369789603) (lf 15369789603))) (node (node (lf 927828394254614662) (lf 3162395) (lf 127554355527716) (lf 927828394254614662)) (node (lf 6789194545579406164104) (lf 963877535526600768) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1044949476249747592) (lf 1026943871886327904) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 128108608659657) (lf 8781343811501069385742) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 85232590957989897477251082) (lf 3211601) (lf 129757271130206) (lf 85232590957989897477251082)) (node (lf 12685058213) (lf 11544018974) (lf 12685058213) (lf 12685058213)) (node (lf 1531287651155091538) (lf 84671522357256) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16040960233) (lf 122055320911886) (lf 16040960233) (lf 16040960233))) (node (node (lf 122606352326811) (lf 3506553) (lf 8560181070686570725444) (lf 122606352326811)) (node (lf 106115557187757) (lf 16913072252) (lf 106115557187757) (lf 106115557187757)) (node (lf 1135030266232520860) (lf 8560289124092278980616) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 140754200461544) (lf 8117450182627737239578) (lf 140754200461544) (lf 140754200461544)))) (node (node (node (lf 13355786375) (lf 14167680482238421467232) (lf 129753110380576) (lf 13355786375)) (node (lf 8412526040113757855876) (lf 1116978478823964700) (lf 9445804943405474496604) (lf 8412526040113757855876)) (node (lf 565315) (lf 900822190659158046) (lf 565315) (lf 565315)) (node (lf 130307497681093) (lf 8781496932788888633356) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 12147990675) (lf 3522857) (lf 122057602613296) (lf 12147990675)) (node (lf 1062952877965025444) (lf 136352865214584) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1794187) (lf 8486457139288823463994) (lf 1794187) (lf 1794187)) (node (lf 9150634525732254580904) (lf 7305649321597894688782) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 33537319477275) (lf 3195229) (lf 108863462883376) (lf 33537319477275)) (node (lf 1515577) (lf 117659019165736) (lf 1515577) (lf 1515577)) (node (lf 122609976631495) (lf 7231862342004387381256) (lf 122609976631495) (lf 122609976631495)) (node (lf 17248886993) (lf 9445804900524521013262) (lf 17248886993) (lf 17248886993))) (node (node (lf 8191210140627843104910) (lf 3211649) (lf 8707863109667572662340) (lf 8191210140627843104910)) (node (lf 7084401006900703232156) (lf 138553901154406) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 140202833862871) (lf 78074720927756) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114816731) (lf 122056126218266) (lf 17114816731) (lf 17114816731))))) (node (node (node (node (lf 1106053) (lf 141304224719069) (lf 90170691190816) (lf 1106053)) (node (lf 106113677910169) (lf 12886040640) (lf 9445732873716808532038) (lf 106113677910169)) (node (lf 17114341567) (lf 1035922482765021212) (lf 17114341567) (lf 17114341567)) (node (lf 70925010313297) (lf 87970325725196) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 900803497552822404) (lf 3195139) (lf 122056797306916) (lf 900803497552822404)) (node (lf 26940786647049) (lf 107214867365946) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630279) (lf 1035937876733116456) (lf 1630279) (lf 1630279)) (node (lf 61029942616135) (lf 120955675049996) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10268893331) (lf 3440955) (lf 140750642741316) (lf 10268893331)) (node (lf 1071953480082833550) (lf 1135043454868357240) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 13893165199) (lf 9372081019704308629600) (lf 13893165199) (lf 13893165199)) (node (lf 16980484331) (lf 7231916388498450808846) (lf 16980484331) (lf 16980484331))) (node (node (lf 10805813389) (lf 3506535) (lf 8191237177614407335996) (lf 10805813389)) (node (lf 16711622809) (lf 105564793733166) (lf 16711622809) (lf 16711622809)) (node (lf 16846151899) (lf 103363220307976) (lf 16846151899) (lf 16846151899)) (node (lf 2007157) (lf 96767358402586) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1089541) (lf 70927023726687) (lf 8117360113933724549152) (lf 1089541)) (node (lf 124255955353763) (lf 16644595832) (lf 8781650092559614853200) (lf 124255955353763)) (node (lf 70922862534705) (lf 8486367050803601473564) (lf 70922862534705) (lf 70922862534705)) (node (lf 141302345474209) (lf 7674584201973245181964) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 774704907278172292) (lf 3162383) (lf 8707745998485074772004) (lf 774704907278172292)) (node (lf 128104984289447) (lf 963877534318641198) (lf 128104984289447) (lf 128104984289447)) (node (lf 110514274869385) (lf 1026926279700283456) (lf 110514274869385) (lf 110514274869385)) (node (lf 1044962122311188646) (lf 8781695091172493295628) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 10805780631) (lf 3342661) (lf 1802332) (lf 10805780631)) (node (lf 12953460909) (lf 102265050841116) (lf 12953460909) (lf 12953460909)) (node (lf 6107603027) (lf 8781280757807751200776) (lf 6107603027) (lf 6107603027)) (node (lf 13503584176538181550126) (lf 8117459183229922230286) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 18144022421519) (lf 3482023) (lf 8781641074365243818044) (lf 18144022421519)) (node (lf 68723839311931) (lf 123158187999296) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441811996) (lf 8707800026287440527368) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980549845) (lf 8707655920994969059354) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 13221798021) (lf 1148555359906676926) (lf 7674737335355692335136) (lf 13221798021)) (node (lf 95119098552453) (lf 756690508633669660) (lf 130857453863016) (lf 95119098552453)) (node (lf 141300197728433) (lf 9371954881531346681884) (lf 141300197728433) (lf 141300197728433)) (node (lf 8634112179769926238370) (lf 129751768203276) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1204243) (lf 3490077) (lf 8191345250811324891172) (lf 1204243)) (node (lf 8560118009301034107016) (lf 1116998270033264704) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 876623) (lf 1144037462198173792) (lf 876623) (lf 876623)) (node (lf 15638257833) (lf 6936696425724523053070) (lf 15638257833) (lf 15638257833))) (node (node (lf 120407194837147) (lf 3342673) (lf 130857453863016) (lf 120407194837147)) (node (lf 1098981675520925860) (lf 116558836432926) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14295916741) (lf 7674539163777948139528) (lf 14295916741) (lf 14295916741)) (node (lf 17248936169) (lf 140747018862606) (lf 17248936169) (lf 17248936169))) (node (node (lf 122606352326799) (lf 3375485) (lf 120959433146436) (lf 122606352326799)) (node (lf 103916399599773) (lf 138552693194836) (lf 103916399599773) (lf 103916399599773)) (node (lf 69825498701911) (lf 8707908112678497615880) (lf 69825498701911) (lf 69825498701911)) (node (lf 140754200363192) (lf 8781532969282489057306) (lf 140754200363192) (lf 140754200363192)))) (node (node (node (lf 13355901063) (lf 14167680481138641207360) (lf 8560280130087163756576) (lf 13355901063)) (node (lf 11342766243) (lf 1144021518205829148) (lf 8781713150650979549278) (lf 11342766243)) (node (lf 1614019) (lf 109962706878504) (lf 1614019) (lf 1614019)) (node (lf 130307766132901) (lf 107761535320076) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 12147990681) (lf 3178801) (lf 107764756545596) (lf 12147990681)) (node (lf 8707709976289488437388) (lf 1035945575126450262) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465223) (lf 1117002671636545600) (lf 5436465223) (lf 5436465223)) (node (lf 8255299691) (lf 8560027918612425900046) (lf 8255299691) (lf 8255299691))) (node (node (lf 51131384569883) (lf 3162463) (lf 120958090969136) (lf 51131384569883)) (node (lf 8120639541) (lf 136350717116456) (lf 8120639541) (lf 8120639541)) (node (lf 122060220809366) (lf 8707601867903835865096) (lf 122060220809366) (lf 122060220809366)) (node (lf 1153052362330144976) (lf 87971265249306) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 18144022470681) (lf 13087473688) (lf 8781695121958818873412) (lf 18144022470681)) (node (lf 9298010295745849426076) (lf 139654889193596) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 122610245099679) (lf 8781289767206029213708) (lf 122610245099679) (lf 122610245099679)) (node (lf 9372081034554964132026) (lf 140747824168986) (lf 9372081034554964132026) (lf 9372081034554964132026))))) (node (node (node (node (lf 1597573) (lf 141304224522429) (lf 103364830920736) (lf 1597573)) (node (lf 123705863938201) (lf 1638595) (lf 122059750096976) (lf 123705863938201)) (node (lf 12819226783) (lf 6862999529118679597084) (lf 12819226783) (lf 12819226783)) (node (lf 12987084341976450695248) (lf 87970325725196) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 900812294652502148) (lf 3547567) (lf 7231916400593078714404) (lf 900812294652502148)) (node (lf 31339370061833) (lf 123156845821963) (lf 31339370061833) (lf 31339370061833)) (node (lf 113812943986823) (lf 9371954888128416448552) (lf 113812943986823) (lf 113812943986823)) (node (lf 13208364209916567371814) (lf 130851279847436) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 10671546515) (lf 3309885) (lf 122059079008326) (lf 10671546515)) (node (lf 35737416622121) (lf 1144052856904466556) (lf 35737416622121) (lf 35737416622121)) (node (lf 8781650092566125265038) (lf 5239505895649074839560) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906676909) (lf 8560081961807954444302) (lf 15906676909) (lf 15906676909))) (node (node (lf 121506840682637) (lf 3441003) (lf 108864268189756) (lf 121506840682637)) (node (lf 11585104751533025091610) (lf 123157382692916) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9224371956933029675162) (lf 8781496930589865377800) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121131061) (lf 114359544709146) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 2483134469) (lf 14093889002893577273406) (lf 103364830920736) (lf 2483134469)) (node (lf 10773132748219717271556) (lf 17047249022) (lf 9445795929609149972560) (lf 10773132748219717271556)) (node (lf 96718788228421268288176160) (lf 1026930676673052700) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1153045214564941984) (lf 8560027917512914272268) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 774704907278172292) (lf 3293455) (lf 114360215797796) (lf 774704907278172292)) (node (lf 128104984289445) (lf 109964250480692) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107132035269) (lf 1144019870012129344) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500755045) (lf 6051225688587089690638) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12416458905) (lf 3293511) (lf 1949806) (lf 12416458905)) (node (lf 1387141674337476644) (lf 117658213859356) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 14295916691) (lf 6936615357632695353352) (lf 14295916691) (lf 14295916691)) (node (lf 17114718439) (lf 9445624756539425865742) (lf 17114718439) (lf 17114718439))) (node (node (lf 52228882882575) (lf 3506547) (lf 8781650081564498575420) (lf 52228882882575)) (node (lf 35738221977629) (lf 138551351017536) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053766813) (lf 122054918258696) (lf 139103053766813) (lf 139103053766813)) (node (lf 16443416757) (lf 103364428267546) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 2617319431) (lf 70927023841345) (lf 8117504229121800667168) (lf 2617319431)) (node (lf 99517413499013) (lf 878307490923020316) (lf 140753461313646) (lf 99517413499013)) (node (lf 141300197695649) (lf 9372062967922403770396) (lf 141300197695649) (lf 141300197695649)) (node (lf 59930430971973) (lf 8117360102938608271372) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 1237139) (lf 3211553) (lf 9445732855025110859812) (lf 1237139)) (node (lf 103915728511117) (lf 1144019867797536832) (lf 103915728511117) (lf 103915728511117)) (node (lf 12175328519692063621130) (lf 1135033561478299750) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 15638241481) (lf 8191075022739054264334) (lf 15638241481) (lf 15638241481))) (node (node (lf 120409073901723) (lf 3473749) (lf 103365904662576) (lf 120409073901723)) (node (lf 1396149973103722518) (lf 136350046027806) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 16443416773) (lf 8707556831907562078216) (lf 16443416773) (lf 16443416773)) (node (lf 17248936113) (lf 8781641049076476379150) (lf 17248936113) (lf 17248936113))) (node (node (lf 105014032031887) (lf 3539325) (lf 130855037943876) (lf 105014032031887)) (node (lf 106115557138589) (lf 136353804124246) (lf 106115557138589) (lf 106115557138589)) (node (lf 69825364451359) (lf 5682236762817187397644) (lf 69825364451359) (lf 69825364451359)) (node (lf 8389615675) (lf 8560181047596826542106) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 9740061028098481635332) (lf 17249067233) (lf 9445732852826087604256) (lf 9740061028098481635332)) (node (lf 11745419427) (lf 109964250300446) (lf 11745419427) (lf 11745419427)) (node (lf 1613893) (lf 1116987276863143976) (lf 1613893) (lf 1613893)) (node (lf 134706081079493) (lf 8781532961585907662860) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 14295670941) (lf 3326257) (lf 127555966140476) (lf 14295670941)) (node (lf 61027123601455) (lf 1035951066443415563) (lf 61027123601455) (lf 61027123601455)) (node (lf 6375989319) (lf 9298167925027583557696) (lf 6375989319) (lf 6375989319)) (node (lf 16846266603) (lf 96766553096206) (lf 16846266603) (lf 16846266603))) (node (node (lf 51131384569869) (lf 3440993) (lf 130853695766576) (lf 51131384569869)) (node (lf 3825541145) (lf 12081004596) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 108860778528776) (lf 1794139) (lf 1794139)) (node (lf 1153052362061512880) (lf 8781370839695903424538) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 35736342732825) (lf 10604339230) (lf 8117504250012521594950) (lf 35736342732825)) (node (lf 4362592303) (lf 8264852999531353325596) (lf 4362592303) (lf 4362592303)) (node (lf 8265145767599913156766) (lf 84671790792716) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889492573) (lf 8781641055673546145818) (lf 70926889492573) (lf 70926889492573)))))))
set_option maxRecDepth 524288 in
private def p39234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a9c25a84aca79725ec47e53c983ae17fa9e3c04127114f1623c928b06da12b4257827709ce144c01a85430aed4f0e166814101354f0602a855b091d4efe0e881d506d94ef60258490a77709cc93f53b98c3214aa9dbc97b135118161c981448c0318142718600a67f139427685fe8e771d0c39d84f2a66b04842bb4b1d883a4cfa58bc3d306ae0e9c029824f01c200d2581c39505a92b7e38f826105dd2b6e05593a495af2c5c56b8adb10b62b7a56bc86310d22c7245bc8b713a6228a0f7cad703de4cd45814e199c3205d481b53b586ca0d840f953b3a6ea28d29d8c62b0b9d252e4a584dea75f24bc4a753ad80824eae05893a98a4a4e9e45a892112ad4e9620d83a6a6ef22bc04188a79386229a9a0ca3510ce28a2534ca6914dd2b461c886e70fad2a563c487d294b7296c1de8a94948f13bc2738603148e17f24f0d37713c12a0e4ea89a294fb4d041a14a4d872e4ada523c0ab0152105409281e8948329045688a831499290653e8a41148d29f61028a7ca747105c440846aa74305ec7d9539f82920e7a9cec36506c207a24f1c9e313c12b5e0f78ad6a7370e543e853998b1606f40a6539786d211aa9cac22108d14e4e9c380b0a72302bc002814c925f2754497538fa53222aa9c4d389015d4e36092938b8a7615e29c4c483270f22d44908936a70b0064014822f07c2040245dc93d138622ea9c1c97713a62532494c9291256277a9c0c9ff03f227d248ac9e3122929060fe8a40950707e41028a82a6ff02ac05480a71c4637ec0de8de0a6e71b5c9b9537d81560f54997537b8dae1cfc16b5379942e28d44318a3ca6e709f435b535b88264d6a9b3cb0706854d6e13c832f06251b9637287d0a6b30ddc9ac5305872a1eb437487d0a5ff1ed49ad52a9871a105c19c846494e729cc97f4963a6ee258a586c2a506be4aa447548d986be4c1446c4a73a6ce2c32534ca6910ce29ca484c41d26e50bd638f82f4913f227c484495b93b6256a485c35f0f96242c9bbc9e313894d8e1c09362a6eb28e44348a1691db26dc476537381564dc63f883aea6df0e14232536d814e0cdc17980a70056006419b871f04d60bb29b5c721105d2c3656f886d1619249e49389c99396272253ec1fb14f94da644e89cea6cf21844318ad0a69702ac9a553658fca20aa9b1c2ab26c31f2c9afc8ed136e27329aec72105e54d6e38e882aa6b31f2c1a08b079206271a0f7c1ef160e21a456841ef90ce21b456d41eb83d60da40f75357915a4d564ea88dea6a71ed438e86870f1e20a29a8c7b910594d3e44f8928a0ef3fec752816d20ed4d3632586869193272c464534b88220e9a9a4c967132b26dc4ca53478f660e2c3e849b9918a04c2450c8a113721e1a9a2cc8511894d0e32586b6a6832494481c9db12054cfe3f88852a67b2284485835e931f278c4c7533b82624ce61af92a91189232e14287410d71227644e88ca96331fc43ca4b17962e2c6442f8ad6a66f1f7c1ce533590d62c5a999c98f13c62312998c98f13c623aa642c9e312c50c663f28850862f0c5c1b38318990708c414448338b26058a417c8330f1220ba604cc0919060ee4642532f8fd60eb2648c11d191f14ec2bb49238f6a20c43c786888d231edc418444187fe11041af92a912451a2e14086530d6911b6345878b0d2111a6236836108d132366488c8d10c2323a996c39526571ec43ea532981c2058a993c19f00a202e2992c7bb0d0d4c8e20b8852a6430e4c16a531f809e4b6a98ec19726314c6e07c9319814e013405c5317871e085c0a2531588ba112c1b6499d926a1b1c44dc89b133902ee05382e9009e02ea989d2d525b24c464d2930f938624c2986c38d05aa0d9c232530b809a069405c530987221f5a983c05109214c164e5890e895b11e42565303814e014405d5301872a1f5a97fcb191606219456b52fd871a0e4c11652fb8e7613cc2a085f50fde15dc1b48852a5f31e243c88560a5ef0b6c05d48f3936e23ca16bc27d0d710b4e169836305ad4bd61ca87d4a5e70e5c3eb52f1872e1f52977c0a901a14bb63178604a5d70a14974c64b0d694b9e3d787cea5cb04942fd84230aee1e4442952e3807e4b86058832125bf22b44ea88f8a5bb02a406780d10132025c092841f07264a2a96dc0a701754b66237865f25af00f42424899816222bc44c893109094b5632f870ca5a722c4968c9b312e14b3e237866700861212966c53d0f294b2e01d829d01054b2637d84f2a58f24d4474c97b11d14b162ca8794a5870c0406352c18b3213ca949c03f252602c295fc8070e2102c605080b0a57b010c95dc2972573018404152b78f5a1f4a063c0a3018d4ad61658098a5670e4c16852b1871e11aa957c5690f0e25944ed89ba9273274c49c52ad804a007404c52ab86be2404954c9e312154a9e15e8098a54b00cc01286a709594a8e03380c6a5430b1404c529f91564a764e988b6a53704ec1b6529993a6233a94bc8d113aa22e294ac9a912f622ca949c243115e239e4e188e6a5231444068528f8cc21c324c0c98313014a3629a856881d703ac07a8034a51709f41b65289883a1fc41d552878a3a035212ec24d04ba00d2942c40103fa11023a5c74b25070a1435d528184fa1ad236dc27d0db6128435b42c9823a15da15bc2c9056e0db221dc371076610ea93fc6490d3d095e12482570069) (q (ReplayFast.packedGroup 6 0x15e43c6853b105617429ffc43127fe489aa01c4f720b93d2e053804d06460be406a802300e250bc0844f45a2363d2427f84f70c52487a76cc6090a0613dc18e8f450c5211a4a018ded1e8e3b647a5817908622ce49ffc80127fd500e3048f450c5213dc27a9441086250d47488179299a500aa1ac4f70a0218247a28629288210c42c68503063a13d426b94bf035a0784a1a88010e1e268c4d489d512f6237c45994032916533e0b78e06a97f11a4a4680a90efa0bcc54c94689e8b140c27f84f709ea3a347a2906102f210c4a5f94cd916622b44bd89d511fa237c191820b05f252f60d6948c9e93446c7a494bca99713dc2818f06a993172c3db9364a98f13dc89854bda97a5316053930aa9870354013873aa97b140c27b84d7298652f46f68f471db23d2c40093d52805530e27f84f709ae48e491a880127aa52faa5ec5010a0613dc27a858d288210c492094bb9d22500c459897b11fa0c8c17c948d035a07848328fe6a48310c4280850309ee135c92081ad03c250d4400870f1342268c4d389a913a627544d9897b119e23e448e88b328060c9c1918e0702de520e13885010a06136426a83c707960dcc202814d01b250c2a1ace9520ca3faa920c4310a0213dc27a84d7291a180c17c924110021c3c4d189d5286949063a29240a88302a426b906320ce3874400870f135225ec459943902d605cca208f74a87313640594f49a23613dc7a49130a0cb05bc21884d909aa500c45988ab115a25ec4e989d511fa233c46f8323064e05340a7820704e2101406c837f28613d2688d85010a0613fc27b84f5290652ec8328f451e92163442394170bfa0494a1c5065a97a135c38789a7136624744d189d511f2237c4d089d3119e140427b84f520ca530c21884f509b21354191832705f251246dc8297218e013ca6281ad03c23fa40b7814d0796081c06b833d0256069408054c5814e034a832c50109ee13d483294c3a82e0794a1c54bb89ae520c38789a912f622cc88d850309ee52fca5d8ded28063b62a5fc4ff09ee3a34a019060a977446c26b94830e1e26a44bd88b3297613dc27a9417035a0784a5f94031c99530626c84d52806381c0b7814d0796081c06b833d02560412a5fce1d1eea05cc9c854bb8a0213dc83294031d25520e3fc911b0a02140c27f84f709ea52ec7a28f490b1a520aa5dd11b0ff2140427b94bb297b13fc27b921ea97713d4a499224a973010432f8898a93718d42c6949b0b9152de2988bb4a96b16c4a59d433129d52c64d189d5129d52be17c8322a927505c0f29492810f02ac0e79400810b021c0008084a95311dca5485c8a95b15642a9948ea713010426c84d30b9e17240b5854927114c5e08c9316a957136426b804125aa4a5405a54a98ab2154ca4a54a38bfe15e408e81212945529e2fe94a5824a15e2a51c1f50bfe180c2bc884510920d94093879508c611f452084f30caa00d2a50c2a127d9527e4e4897ea93b09e418a54278152509aa4dc0a90b1a189c0eb94278bfe033c29d9426a933212429d80a90af20dac038831501a95136053819f28994e36423938ca89b51349fe53b18b1a4ec2a4bc95711c724844715495a91e13caa49c58d0c52211c2e49491a71617f2a47c7030e021e52a37c1d728dd523605480d2a91710c410554898ab6174aa43c017004a52161798268a907505c42385c9271b4e342fe548188d251fe1798b82a8fb09aca3dc34b06d94816a3c92050a0a4802a3cc4fb09f248529b2c58d282e4d9430154778336172aa3ac6350a6551ce1508082a8e304ac081546f8c624f9aa36c84d0c0551ae3ae9126a8d31cf42795467883651963f583a8a8c711f43ca5461808a02e2a2fc1850171517632f8484a8b7156c0815459871a11929c8c4d909aa4e42a2bc14106d9515609e8096a8a71fc41d45451827e0db2a27c0b9289b02f402782eea89711dc26093c0a89301a49775447819e005c05c54458a9216d2a21c7f3075151060f0940ca87f248445a543d827a040aa01c4d9280550ee26c84d502da4e42a1cc8470b1a069431485cb285e17f2470c9b311c150de30e9126a84b5094487543591f20c8a464c8c911e150ce4ea896ea863243c4e588f1060d243e487835ea85f15542bc542d802e0094a03542b8cb21252a14c631108e180c3008595019e509e03885789327264ca12c9cb13cd508e30094218b2a15e2a0fc0a927fa005c067541d934e506e96885b2a833163430154178b1a211c3148602a82b1edc4155405814e5012a09c17d0b65504623b80510cfa1242a07c0ab281b0384419540b81525012a04c03927dd501e1e5833d05e60992a02c069019d500e0bc80b2a80303842cc8162a7ff17145df53fd81524fee0cf80b8a7f31cec3be53f7807202c29fac52b27e70c9c9f8d3cb12a94fbe26b93de933b267424253ed815e22ac45689d313aa233c452814d001a020a9f5c0390105484e330921291a726cc46948d98c3249220e2c1d7039e3b22089c14f02a2044c46c81c4a7d3186482753e7908e180a407c80f10321e529f2c06f096e12b29f1c66121614f8614c92e2a72326844d489d312f6233c4599390a7bf4f5405853dd85b20cea9edc80702fe4f66387929501654f5e3878973a76e25ca22fc44d08be0db29ead2950e1d4f4e921861920d54f4627e8f4ea79f00e415092e0a79b) (ReplayFast.packedGroup 6 0x3a324cdc16b13363a2c0bb94011c0d266e0b5817302fe33ea2e6c5cd02d602a44cd8e8d02e650347f2499b815236cc27a862b0b1a505ca368c37133536ce0b58e9102e650347f34c3789ea135c400870f281226ac61b88ff924223fa6d8c22b044e0e3c2324c3781520c74191832705f20a2c14b80d51c6e005c012807300e20db41798a5f869609924cdc16b1d2a05cc61b45cd89ea502c21985cd1a5636cc6dd817f282e36c22e6c3c3086613d44cd85cd14be50240bf922c94bf3a2c74a817728de1664703499b9d1a502491a45cd89ea505c74a9409247d0f1627a80bf2816446c27b8c3509fe136426b83c51a5636cc6db85cd27b636c22e6c4f52816136426b94171b7610b640093d8878b446c05f83c5085a13dc61a80a9063a13d426c899b245a3a4405988b312f623f448f8323064e0be4145829701aa431400b8025280e200c2e6499ba23602fc1e2842d09ee02a418e84f509ae297c4cd442d89ee30d427f84d9085a3a3491a940901662004459923912f623f419382a10eae48ca216c4f7186a02a418e84f509b2134c315858d282e10b47488039016622cc45a897b124223f448f893706460c9c17c828b052e03548628017004a501c3fc94a923a6121432c9484885b13dc054831d09ea135c216899ba8121c3c4d189a713aa26cc47c891d06460c9c17c828b052e0354a168e36885b018427b80a9063a13d426c84d30ff2200474a8039016652a445988ad23aa25ec4ea88fd114a22640418323257a196414582f92192521c06a43c589ea02fca05911b09ee30d405484d909ae10b41e28d2b1b624f6c6db43c5a23602fc0548c3509ee13d4a05842d09fe136426b83c5223602fc0548c3509ee13d4a05842d0866109c2e69131017e446c27b84f509ae135438789a3134a269c4ea89c3136622944cd893112e2502474585b50a923a54318884728de13a42cb8db910621ed43ab8e8f05424b6495c8e75006e12526dcc8950eae1f0c74782a125b24ae43658e75006e50aa2e6c4f709b236e44038e91247e00e405988ad0eae27542e6923a9b7313dc26c8e8b246200e405988ad0eae275491585cd914a26ea216c43309fe13dc27a842d1b66505c6dd442d885210b4219842709fe13dc26c85cd1d1a48d491c9409007218dc05983b7115622b44e989d5119e22946dc8fe5031250326dcc4ff00c207d428184d909aa3b622e6c061085210b421981f50a0613fc27b84f509b21354269862b0b1a505c91f8e95281200e405987f9076e22d445588ad295224844e989d523aa24dc46788a50906020c2a482910b9a044c0c48fea986b02a428084ff09ee136426b923d1d2648dc0eb93db245e36e40b58173186936e626b84f70a0248f474984f509fe48dc0eb940b1b7200e405888b312f626a43868659115a275445288ab13a6233c47e940909b24f6c91780a9063a37b4191832705f20a2c14b80d5290e431a783c53b0f2937b627f850109ee48dc315806103ea140c26c84d5084e10b41db84291bda3b66089829100fe04ac0cd82289bdb3fa40c48c3490770b040a08094817f446c05f883a98cf507438749bb85424ae241dc4f72345071e4dd8786817f446c27f84f7225a446ca6381c7017e446c41d8c672995340e026818b01c20422633cc6709ee0784681816f02fa3f8a681cc6703c206b427b84d71a061c3c4d089a3134e274c4ea89b3119e237c47c891d08620f2c1e385010a0613dc27a8323064e081c17c94491bda520c6ab4ded86e610162028271025a50c2681c8072255319e053850309ee340c6338f069a0705ac0b7817d19f750047f14c6789ea501428084f709ae13548998a5f0e1e268c4d389d5136623e44b8912b0b66186c89a84311b020c9c1508c0f8eae44ba52fc80714bd2fe6012826894bf13dc90e49ef8046033a41dd4032235071e05f911b09fe13dc26c84d7038e0f169148e8d27b648d20e3c0bf2236140c27b84d909ae071c6f68f4327b63d1a0e3d11b09ee140c05f83c50862140427a94bb223613dc05f8503078a2fe4218850109ae13540e381ad03c206ac41d88070e1e26844d189a71352274c4ea89b312f6233c46f891d12e222cca2294c090773a2c8328fe2838f446c27b8501017e140c1e289ef01522fe421884ff063a13d4a46831105e6297c0e38469105e32f440088072461071e42c8847038e224c60741c78356051c2cc80e10c0e05a41d487910fb215e4086836508c6319c65f840f1076071c4f488db9306236a52fc31d09ee14041e289ef09ea5234179831117f210c452f81ab0b324f9c9204bf982f205f47454a5f981e2fec60a846303f60e3c5fc49ef89b2135c91793db1d250f1626c84d720c6417c9ed8e1c817f3d247a28643223613dc911911b0a0613dc7a0911b1e923b647a2831d08d2500c30484f714be05bc05f81e11fc102fe0b7816b08621634053911b09ee13d426b8c3710021c3c4d189a713aa26cc47c89ef123a21cc41a8607014e0c740268f4b017e0cf419183c505f20e6c06a842500e601c4a3d82ee986f50347f54c35a81a3fa252fd11b1e923b647a2831d08d2500c218858d014e13dc27a877d27f217c467d8a5f186a13cc24c8739186d33ee05384f709ea1714913880115ba33ec27984990e72340a9fcc4310b1a0c7423480a727fe297c27993f90e7a1c0c30380d500e2))) (q (ReplayFast.packedGroup 6 0x32e49858e28997302a40b581731efe10b60f09328880b135c26a880718cd081e20280bf040e1d7418e8469085a32e4218875d105e456c5df8cbf9006451a65cc31d017e081c202842d0eba20bc23484310eba32e465dc801177d32e6218914b186f201c5df442d817e081c202875d105e30dc8378433063a1d74234842d177d30de3ae903095ab1e3c38186b70e9912662fd873b0e7e2b3c24c8ad4880b53142024c3597822edc4308bbc981f034c5d6c7450c05290630d85b2934702a406780d3004e51a2202c31d017e081c202875d08d210c42e6c31d28fd10168168207017e446c2808503063a101421889a314822eb42e680bf0eba081a5d6c1ad08620c740f081ab0eba11a44178c391002201c7559065200129062188503063a29043ae85cd88d220bc2e68a999002201c7b04a4188620c7427a8a410c5a11a44178431063a17344008807249529063ae8469148216640d58b3894832eb430149a3880a081c05f911b0a02140c26b858d0c4e268c0d68a99181e290427a84d70ff220046fc943920ca22cc768897b015626a4a54870d0eb23ccc32f8f6a981f189c2c684f509ae211c2fe81250af214ec2e487f914812a664d180bf0c4e16342028431040e0c7427a84d7015207943ae84690eb2134c3fc870f135225ec459943905e632d454c84f30e761c0c39c8cbf10564bfc65c87ad196e32ec43086bf1d71134e2c685c90aaa134c2bc85fc89a702a426949a3817e189c2c68405040e446c281831d09ea135ca0b85ff0c0611a44258bad1346290638789a912f622cca1c8dee934713d43fc85c90b9e03e452089a2975b02a43a294c2934714ec47ec55d0f2a523c23e84f2880b081c05f911b0a060c7426b8405134623f40d681e103561d74234882f085a30e438784331f024e4471549a389b2135c6f093db1db923f627a940b0eba136426b88fd1ac64f6c69048fd863a11a4417842d281238ac21985cd85e632f2216c801100e41f2202c207017e446c28184d909ae10b42028de127b220043ae8ee4880b06b4313858d09ea135c05481e103ca1734202870f11fa01a406889938e8a1cf42fe84f3126311ec2bc48fd9a424e446a544058c4e10122e6c4052812385a202c0a90b1a13d43fc9493080910b6313858d0a0613d426c84d7282e180c2e68de1085a3b922e6c4f509b2135ca0585cd1a4210b46b345cd81520c742348405281238ac21984d385e62a6439d440589ea1fe44008e2b29524e2482a4207817e446c28085cd11fa496c2818501063a40bc21884d31eaa40bc0d681e1040e1012269c5010c5a11a44178bab0a6233e2202c4f509b2135c26a853313261c3c4d089a513a6270c46789311b1a13142608405000a05347d5440589a6495ca2e91de840f264c21884d70e1e268c4d389d51366237c47c891d040e266c19383c7025e101256fd3910e1d23f688d85cd298a14042818f55035a0784280850320e23a7c8328ff48b9b446c28085030b9a23f47aa80a70a0213d406982f915be496a5d5c801100e49ba56fc99309ae1c3c4d189d511f241c44cdc4310645264e403924891fb173488d85010a06136426b88fd1bee3db49ed8f5e91fb446c280925b0b9a446c28088fd13263a7a47ec4f5281602a4280831d09b2135c403907b1d52373421880b3116625ec4d488fd0e1a0c8c193865905f20a2c14b80d5290e436a2e6c0bf2236140428184f50b9a3d54053858d0c4e180c06994270842172445ac8790631173627a858d017e189c88d85010a060c7426c84d70b9a37dc7718f6d086202cc459897b135223f438783270ff220042e48f6f116a35242c685ff0a76011c2ae94a2916b0a843b78f688b9b13d42c680bf0c4e17fc88d850109b2134c054940b0b9a421475d8ddb086200e405988b3116a25ec49088fd123e24dc191832705f20a2c150829701aa49ec8718017004a01c44cd87f907960cf413586590cfa12148fc499ba71617222e6c4f5281602a488d850109ae134c2e6870f134626944d389d5138626cc47c8931123a264c7148d3708620f2c1918327067a0be414582a1052e035475b8e43002e009413586590cfa4b5c73f499389ae210638789a912f622cca1c45cd89ea02fc2c686270c0617fc88d8501063a1fe440085c90b9a526475e45cd89ea02fc313858d0bfe1fe42e488012816180c88d8501063a1734a4c8ddc8b9b13d405f86270b1a17fc3fc85c9100202a4301911b0a020c7426c84d7016622cc4bd89a911fa1c3432c85cd210e10c4191832705f20a2c14b80d5290e43922e6c31d293102fe88d84f7017e468a1e2c579109617f205fd11b0a0613dc7a080bf223613fc27b85cd223613fc27b84f5281644b46c0911b09ee14048998841223613dc05483c5017e13d406982f9283e135c19188f913aa268c898870f1002201c4c99230908302a41e280bf09ea033c00b945f01a60c4488d84f70a0213fc21988411335264e0549428908310a421983a705f20c7426b884113261c3a4cdc0a9019e01c491f8631108e508ca3749938866268c4ea88f906420a84607913490830edc1e08b8117360bbc3a2874104aa2b7c5d98bad16d22eac42086c104e6264c93f43c5817e446c27f84f7078a17360eb912c878b446c05f8c35015213fc27b84f528160f140b5899b0b9a34ac0b9940d1aad266e4cd922902fe) (q (ReplayFast.packedGroup 6 0x471c21c861b176d136626b84d5207e43f426c870f134e26cc4b885b30c3646ba26cd0fd0ffe4412103c4d709aa081a24cc4390ffe2efa0e2c1c501524c2a1e5c47b09e507160438e47010e46ac88d80bf010e0714074875d079614c43ac8498840f41041038c668933136426b80b3116622b44bd89d513522294387870d0932247432c866109a611dc9de849100ae35b21e5c4f50a661d6426c84d7016622cc456897b13aa26a4452870f0932247426984c1079524761e294ab0931210623b80570921134e01c89ba893347143ff91b2885b10e48d743cb9b421ffc6cc43c5a32a1ffc8ce4207a0961ffc82041c5810e446c0748207038a46aa103c4f50b1a02a405f8627181e07943ac831d040e1d7423480872236386c73884391326126494885fd00e64e2c56a85c910561eb461a41c589ea163405480bf0c4e446c043820701d2303c0f2875d09ae07143fc8840838b0c74234858d09ea0f149c481c509a50f162c6855b0b91071681e8439233903a628091ac810f446c216808709fe140c7a74087863a0f2c0b58165079605ac21680e9017e446c280850309ea24741e281c502fe05dc0438dde838b05ac6f88173038a3b24671c0ab28010f16317858d19c64ec42e5875d03a60f1254ccad315c2218456c491d82d637dc0b9817f1d9e3d7c05581cf28190f2e074931d0795233e2c685ca879710b488d85031ea634c488d85030a0202fc074842d1eaa355c0d681cf0796379431784f509ae14cc3ac8d390ff24ec454c43cb839e06b418e84d909ae135410982111aba37e46ef843310021c3c4d089a713a626cc467891d12e205341e580d7067a066c4178df1197a16d417b854900a6041a6aec62f09ea135c29987591aba34e63879409272234e476584c129563b126aec19b1531355e317831d09ea355c6d88369109a3284a364d578a0637bc31784f509b2135c0cd8a990e1e50244d4897b116602d40208d410a6613047954d31a236140c28080bf085a1d747aa43c58f6e20ac3c883c499c718bc2c694c9276110b607480bf2236140427f831d09ea10b40b585bf1aae338c0b28db7039634c47578173200934c60e58d670c6a1d640b580a909ae36e49488023002e01a40398d5d1a623ab49df93131cf604fca2d4d5d82e635748048801281136e60e5816b05f20c3c7298db9027a352c9df838d045d36e60b98d5d279e400a6dbc16b0152034c0678311004636c431a8d6702c2058c6d9c59d0751338e671931d1d61355e3ae8d5693df27bc0b14d679ace3a8c0bb8e0a9acf05cc0bf8ff89aaf05ac05484d724ee338c75880b90ede011402892731ba64c4c8f84ce382d602a40b9817f200e499445ac1cb281916fe054862f03ae034c06782270456104c039807128a110b605f80e9223622d4216931d0b7d2b7e3f788528b7f13fc28092510b7e02a418e84f51aae01a4a0580d1035a07540e582f30eba20bc3a28adf1002338c10a8c1a95bf135c9338eb32012201c56f4d63900e1c3a6abc4ff0a0249442df875d1b7e13fc74c84d909ae50249ed880124cd16fe2df914e997700e415080b125be0c9a2dfc4f50eb21d74a3a831d289a135c2df940b098206b40e58cbb10021c3c72989a912f622cc26c9391016a01047e84cbb9d6649d4a5591f28b7f18d43ac875d063a513426b85bf035a072c65d8d311baa35744008ade997732ec40094091ca532ee26c84d51d6649d48048039294116fe27a831d289a02a406989a305f20c443a282f31b6216fc6718cbb1ba9338e18e8433100232f46718cd508ca21841c88ce099773acc9e79274994700e49f64ca18b2a15e49764bab994232744308ca2916b03a498e84f5017e03a418e88b50c5e02a40eb80d306221d74067807100e6005c011874525da4e2ca28822d26de041a45ac0a909ea03a40eb80d305f2502c88d8501116a2eac75d927d1bb610cc01c80b125be0c8a5d5c8b509ea02fc074820703ae502c88d850117563a7ca048dc4916b13d405f80e90152075c06982f92816446c28088b51d76376c9e7876f24f522d627a80bf01d2081c05481d701a60be4a05911b0a021dbc45a8e9f09ae13649ed48b59d5237349e7926a840f02a40eb80d30c5e1634a4d8603181e108445a40e981d2446c27f924f017e446c27f850101d2081c835831d1aae11a44178431186e10c465d92669aaf1d749284d4b80d234de02380949a5751942e74207863a081c0d2816499f7106c1d5442d89fe493a103d11b017e03a427f850124a2081c218831d0eba5202103c4ff20d503a605f911b0a02140c18e84f5040e05ac216862719f603a40b2c0a7289d03a60b58d211a6e02ac2cc81e102c6059401180e901ca4a1c2bc83110c0e212c1d4442d863a10b467d8d2b1a6e35260b593189a6f34dc0bc817d1be134de76e817f1bc134ae0b580a91a56513c690cd2102f205bc0be8e089a5716640f080a902ca180ca3694529a4334840bf81771bf5348671081731ef133ee0b58cfb1a4234ac771817d1ebd34ae05381e1288d3486690816f02fa3ffa690d07b02ee3dfa67dccfb20f605fc7144cfb82f205f4754442d82d616342e785cb0f6e10b49b2938d10561e4442594a69973212ca48442d8b1a05ac65c817902de10b46fb8ecf014e0384419816703c65192216c58d01524c2c054842d1c2132e62c68ee30152) (ReplayFast.packedGroup 6 0x5234038830b06d94906067807106d9439628490e4a47f16042d8523d82864a6a91bc573025148d63318484a46719fc39287b7092924ee49d922f840e02d2916c7b7105948ae49c88a2a40b013c16d80b6a3ab0b1404a51d3896e01bc04b51c78fea33ea8e2c11f024600d28e0d29d0189234e46988bd018946fe3ff8712a37b008c04b51b98d4e12a28d8c5192581467606991978f761a228adc7ff0e1d44c608187bd04c20e241ab512b9aba0252882c0510171439602d92c28cdb08cc33650e3838e264286dc95d096a005c24950c983063de2863c231006943162c3814ea10b155c3ca507b923627aa832c0550929418e387904b89ba16ca824c1831db11a1633986850f2940260df85be9c13014c7044feb809601bc25b80989fd34a642c38fe90299054694c858702a23fa600988c29fcf1a5c24e4fe18e663e064da893e9eff012415e80949ef303840b14db3889236ca7bac039016934de09e8d369ec301542ad84949ebf0c349774f4b80b603127a4c13728a11a8e28a84aa8cdb19b435186569e8f0c347a2c51d29193d0e02d80c69dbb145c03a80d49db303840814ed18d520a22765c7f1083a0ea2764c3011d253af60de89ad1d77003406247358de60c0439a4d9b8d4e12b2586c07512b927ce15a82c706d927c628b8075019d276e02d88ab253a031a4ecc0391619044e0528112933b11bc4ce49d580d24b723a1c74325f5274e05093c6939706649c248998082226204fc4f7013d270e27b8526938311bca5c49bf8f3e4d624dec46f1b3526de02393c293671464a3649ad814a4e624c1c0a725ed120e2378482890f11bc243448188de1202242c46f0909052e052814a82a302940a8414f814a053a24ec47109390536052814c8193028c06440c38146030a062c0a30189126e238849a88770ff421d40b3814202ca05ac0a1016922d60c188b492df260c4b749a98a3626a24c1c4f728f1257628a93cc92571464a0b491b9256246a477c92b11dd233649588cc9287272c4a1490f9396243a490c9cb12b9235649088d491832484460491193aa244200ac9d5002923964ea88e492d3260c4b449619306258246bc98311ad262e4db898a838f276c0e340dd93b603724cfc9db13b126264ed898892f725ec4f9491f92f6247a4bbc9b313e124f64e1893c9187274c461494993a626b24a3c9d312ed1e1e4e08786928b26fc3c34943937a1e1a37cc99f0df1137e4a384de9223251426f490d9292137a461c94309bd0d7e488835e912f24341af40dd9186037200ac89700293ac605580a903d53a8e0c280b89d27140c05192a29d23012c2484ad1911e2b42747c54326691b961ca86e49ceb22049544833815620ca0b0c0ab02c1059e055816682d302ac0b444b188f212c2254c4790951033605480cc9ce302a494340d5815203520b1c0ab02c5151e23d8546817b029c05e40b7814e02da257c479095d12ae23c84aa8caf11f432b448d88ee123224ac4770929124e23b8492892311dc2484e6b8a2a4a92067c0a9019d38de05492908173029c05c4dfb88ee37ea068c51d01a138a623b93c09c431444a054e1d91064c12708c477260d26c62a485ca92f326c44d989789c130db409f834b020137ee02b85590d0a12526f6c51509e525ce2c88972865f04f46a582c7056a4efc1978224916b02a445a4de189c6172a6efc30919053776184836c936b25ec4da4dd58cd619e43ca4dbb88ee133c2484db9906e1cd26dbc51b0b1a18ac9e4432fa77e02a4224832f06da01c40664d31827a34c26d9c45b1ab9368602982689b37010433388989abb01ac6ae409f8142027a6aec06d06d934c669881029aaf029c9fd4d398de61cd2586d3eb01020dfc5864d3180460252695d331054932e6988870c9943029c0cf9460813f00e404f48a9924222a204fc09f0a4d02be0539326813f253c10380ae813b027400b809e98cf201c2d94c0f80c24faa56ac2c306d909be179826784de007413340d1815201cc18780d093df0e1c08049a383b60db24b9c58f0f2925be90284ff0a0248da48ec9730e21244e0d58b30859b0b341b648d191a205e4a6748d19c3a05cc7ba45bf86be24ac489448f93aa23420e2c02f020d05969aa896e81d30bcc13740d388ee123a043c0872236140c7918087017e446c28084ff063a13d405480e902d607148de91bf02ca39ac2df891d236205d47e181cb01c2034c0b18161062236ca48ec16b0eba1d648dd84f50c6a0c7448e8d9b281604f40ea822f28b2352a48ec4d728124c4c3fc9489232d16fe27f816b01520c74821816d02f63f0c8d880e10b2620cc0b381df1a5618cc8e0846912390716074816b010e02fc88d8501063a13d42df816502d626a40e289a312e126a6054859903c227ba4d1c58d0c4e172c3ae85cf0f6e268c41581e5197107160b58e6f209207140b6858d0c4e172c7e481e1284d25c64568e1b1c0605c473448ad915a05b40bd8fc0915b41040ba8f70838b39bc8db817b209103a6043911b01d2071226cc8a5040f275445641c589fe469a074c0a9010e02fc88d84f501d2071431781d701a6033c607874500e232820e2c0bf2236021c0e284d923561824074831d0eba11a44178971040d264e1c9836c92e325c424c91ae92e346e448ec439296d136605f911b010e0714074831d0eba11a426c9047236a)))) (q (q (ReplayFast.packedGroup 6 0x231c64289030ad21e0c1a155a7806a09fc1b647e78fce1fa427955a5881a20f2ad1c017004a09b2ad0c31103aa52326cdc4bd00de366aa96c03f0cc254b244cc46f1131567e3cf87caab3b1f8c1cf43ab88220eaaacdc7a30b5a202aaccc0750a2e4bbaacbc7db10794da643c84210e8a0c62684c79d02624da43e44d07880610f2682c73f10a9326639d8850992f341464c8c970d7e3252682cd070d8a1b0c6824d079a121b04683559589f2148c9c185e2924f21a41be87c9124e10f2ac9d2d926264c3cac8c4d712a2149aac7c4fd0a4e551c063558d8fca214aac5c58d0a3213caa9ac0572a69562601f80b0ab0f149c26b870cab0b13ec29354f188e253c2ac1c0612b033f9cabfc93d138555f60bd95332a7d55ee2118856aaf3185c29155778ff21722abac5cb0ba615fc3fc9573918626843874983809e260aab8c4e5267e17f42118850a8e3229ca38458380c216042c1556f91da2412a6cd4d91ef126364c68668aadb13b42e5556b809a069405b55698abe4212ab3c5992acb062c7bc556380a219f415f849505b6099c07f80b6aac3557c9d3953eaabf00e4aaec17b0169556e06e8524914747044515559a5a216baaabc183039e3de2aaac6751ec1554e28d81d7019d55463c98704aa9f1bfc37e85590aa61e52aa6d1c11299552e30c81b12a9313f4aa18524aa8f23044ab554591862532aa1c94d253a3d2aaa0c1b1018954fe30c8524a9e33f9c37994f0aa7b2534291553b80765074a9cc9c301bb22a44ab4015802a037444b551faa3e1272a9bc81b0b9154d63418dba927b24f44a85533a74e02d2a98d4b30b6d54be4aa8526aa5b1c34a95d295016154a601c9527938654969d380b0aa47161c48855219e8e0c349df845b05760ceaa8fc6c12571547619080c911ef4a7447b551b88f2193c3258035095e12b42898e8eaa3318a42e755178a2612b2a8ad29d29e5544e2cc81f084c309840825511925e120a898c051226153be3de94eeaa1f0b0415882572a1b037c1b6550b890a24d449b88e91152090ca84c00f0105541e25a9410aa0b133c708550387521fcc27955018fd60eaa963d2c7048553fe01a80ef04d953f64548082a9f75214a7cc1e5019d518607f9460a9ef165c2ca866e921b4edc48654f58086199c24354f380ce140c06254f1927a137aa38c03d090651c404045838b0a160c01e849b01020444a7854718a9251c2a78c483090a126c24e854d0c924aba898c0e11a0644c405b54ef84c20d5a9f6c4c327d953b6a02841f289153ae28d81e7280953a62f285630955539e18080c8a9cb059ca33816293ab145c03784ad13aa12aa961c5092585538e3ff861b0b6d53861bb87c6a9bf0dac18a54dd8b9e172c3db87e70f29536e2a48482a9b3106c0b354d78a360784a0254d585c64b6aa69c59d0b3619be337867f0f29534691f942f299f23044ba54cd936a22faa65c1b11e95194e1408653046d532633394a0a98f12dc71454c38a9253069878482a95701a4a4289f3295552fe2bf88c2a977076c0ef89f329730db4a55c1411a95528e092857aa9431bcc38642cd85720b32a4dc50511855266070803504620db40ef830b01995216067948525dd2bbe54686c515dd524e187831106d952462aa9388a91301a47bf548783ce0db2a42c41f1bb9520e0248069254d52062a18578a47f183c91f547f85f24bbaa3cc18f28df03840b3544389e6510c0b3546d8b1a1722a34c0e328cb15bc2a354618dd6099aa2fc2530069246e48d8786a8bb0d840f6545b84620db2a2cc1b50b160532a29c51d019d3f9e2808fe69347077c4d149458a9e25844a25451a71213ca4afc5350c92153c334898b12bd256e29a85690a9e256c4b2544f8b7e25ac2b4928d0b0616c2469c5870362234c0a6544d804a09aaa23d48f236151164238644a88304bc2df896aa7f311e49fc48bd91c222f276cc18f1db150e609c836ca86b01e41b6542f8a0e06ec062542d80ce140c0d8816d2857031494f80b4a85320842ae85d0a84f1bec8d8c0ab2361508e2e8946702cd507e3418f60a83b0a7495c541787120512a06c05b01015026020865f270f4e1c05a5407893a22ec0624d9b8a2a366aa01c60d0b5d500602280b8a7ff0ba49fdc04f016d4fe637d8deca6531ecc99453ed8cea3a429c8d3911d25475602491d4a7cf0e3416853d98a0e06f406453cd82021efc0814cfb8fd633ea9e4c1d70a36502a9e3c51d01a24efca0553c38c6e173a9e0c38706ad3d7e28e8f5ea77b01049ccc66301624e1e9c38484a72322e49c6c20701614e2637f86fd0f294e16080810326df1efc1ab410b821608fa9b2c9730f2a1bfc279535988ee13ca9aac6b5266b1e4c2bb53318516020a954c50725514ca61c587d2a64f00bc134530b8d062102960d2c1181d042e19e81058216006c0825307852e4c169fb84d927d54bee0079292a5ef19bc33f848912e6174438c84f2a5db166c3ca52dd89b202c24c8c64904e61a7c3d389899322262433443cb904220444b983cb0f29134e96084d2a5af4af4960c4d927ed2636466898ca55306f406249438a3a501237cc9430df1474e02591d2a54b01a410881d503a24a8e4f98094a53712dc3418e90a523012c09e91d2a50f22e410380b2a4fb0b8c981526f80ae1a0c24a47f1883a1fc442b435f932a0d7a935d3bf019e) (q (ReplayFast.packedGroup 6 0x41a2b86c16d02f63fb24e5d70d13964092b87cfbf02da40fab85c1791eed272eb8587bf02d65c2405580a9139608bc11285c10c5618dc9da87d3276645024e5c16b2e1e5c241c284ef0b9e272c1138415014e281c19b846510360bcab87d71104365c3cb7f5711879a4d2ab85c16b2e1200640148102ae1313bc05580a701fa03dcb858fa1204a393c4fc8175226e172c10c862b2e1227fab87ca13029227fab85d70b2e1b02ac0538fa102da393ab85c0f713f15c260548f09037a44e2b83c8a700fd5c1620c83a6ae071e444285701ae023b6c0da8f4eae0306f40d8906aadff02ac7d056fd88f211ecb1456fb945a28a401a56f9883e025c04c95c7028209e41b656f7864e4b7c05956f58f624bc2b79c84903b2180a45dc8bb1fcd5bc61b48576addf4bcc980809caddb0f8c23448f7819223dc19156eb869e54bab74c80310e55b9e0bd80b2adcb01241a382c104c95b8e190837906455b860d496c8adbf025c3758094adbb13f402d82a12d315b5e2c6850d2dad5b6e14b8326adb316542fe40d981b2043c0a656d78c4e180ab6ac18b26315b4e87283012da157fe94e95feac33141cb0c56d191ee0c82b64c04f2d915b3e02796cd85ca4b6ab65c4eb0e995b2617280b6ad8f0e3423556c580e60c52b61c0dd0a555a6e030969aad8318bc299569bad36270ab5fc23700695af614592e2acf701d44aa967b136a137439856bb80de0262b5cc56309615ade0338fe6ad6b52cc2d956b38dbe11b2b58c30d2b315516aa28522ad5f018c0db80c4ad5b0384864859b10665aae9e6856102055aa6068952097f3005c5fc56a7804a1a2c256541d807650727f0c5011fc2594ab52c50b09765a8e03784acad43192c359569f835a04ac304822cad3b13f402d85272d37037404156998a4e03749f5569780d238da95cc04525b548ae03092b924563f9ab4ac069058e0ad49df80ccad27067416f80b6ad23064ca0040e581ca07240b1568f833a02dab46c17d29155a2e1a78264ad1306344d45687833211641fc5685856208c4132568381be04e4083568182ea0532969d2d3016559fe34086710f2959f628d80ceacf7145c4aa894d136a251c2f385e3035a158c06a84b105f21a4c39b56798c1613e4294567788b211543bf567589a2142c2665673900e1bcc9ea567184e659b2b37c02f04623822b36c6490d4159ae0dd88a2acd306e47a556678a3a01d435684acaa3f00f44a7894d12a224bc49c88a72a3e1212b32c4fb0a5156fe28195be93cf279c41f55e9abd24a5ab31c2eb017959862188326acbf161c0b8814cacbb05f4307858118cd596e01e8482acb30104241565789863a42aebc6490cbe1bd4871927ea9d316044a3929d0c1e50bc0dd805929d156fe49c929d00ce56fc06285632bad595627687170ba1594e030849caca31fe4385564f8c4e14ca4d8c16b136159360928576ac9712cc06955d3aba602d2b24c1d713e154de2c686292a6d591e0bd95d3016559161ba8130ac870454946564186ee1f22a1ac077286958fe75e88aaac7b014424a563b80b613f4aadd55b010158e6017801d020d071602981c504d9153e29a854eaadf0a94ab78344ac6f0ea40b3563592a61492b19d3a9016937b623c8dec92171b14148890aac63016c27e8f4b116e5822b17c16d2b5958b603a8517095546e628a91b8ac570d1448189c72b3d119e1c78466ac5304742bc562786d20d840a2544d802e5132b12cb070689588e02981072c4300bc135561f8c261492b0ec5032b7d586e27e8524ac3306f47a556178a22033ab0ac1a70209584e3ce87c8ac2317043db88289def58447768ef70cbe3be2b08d6110cc6199c7b356119e5e1984796560f835202daa8bc5792a2e15dab06c383021e243a65ec0930dd6133a658c23109d213bc024806d006932ae3428ca980ae1252451c05b1146020a653c1a107e932966528cbd19520ecc6584ca5994a32ac1dd8ca6994b0edc1e08ca492b717644ad41178236045c01a560ba75e1492b04c03d0101581e02080b0ac0b1d0425656038342207c2e9560184aa1f02affc94d0a4d3af694c929d0a0e3af2afec207129e149a94bc65f090948be9ec929711720014917538780824e1aafdc0672b1d57e60908034abef1b0c5e655f58d5a12c275ac11f006938fe71f86671d69030e02d80c2abe71f6cacb880b133e2792af8c5d72519110618f8271088157be27e80c8abdb198464a55eb89fa149aaf4d3af0a4d35de15082991aed53863cf94e0abcf227c4ef55e5922a275aaf1c0412726120aaf0c05b0105577e03b84acabbb016cac7552f80a6040205fc323017e4f2ca975297a7b226b694b89ac8d9f1b3c9a1550d80a6543408155db8de613ec46151c180b6470445555d9835a158c2f455d7835a17faaeacebb0299574e96985b0aba3160427c8910ab9f4e9cad655cd89fa3d2aae5c0670939572620f8314ab8f048c08c8096ab8b0104aae55c3808a5352ae0c5110a654f569ea80b4ab7f019c24d55bd809612dc4ea55bb897614ca22dc13d008e112422a845b270a357406f92a2ab73072c06755b7828256d61a48100ab67018424d55b1a75e120aad7c1752b5b010405a55ab8a3a5122ad4c26504d21b749a34a9590aa213c1b08a94a5eb1bb497a49858e820a1435a48c7826a188c46689848f0704441ba8131118a) (ReplayFast.packedGroup 6 0x132c50f581788aa0fe2935d26b04ce568c15782bb301a4902935c34b24d660561b5981380e65212c08c07513e20744a4251b7a36e05cc0bf8ffea36f3f240ba91b6acab5954392580f8a761582c06c30b03aa0332c05c4fb09f24992c04d23d0139601e09e8d4a9b5f13dc27c8daeb00b0104a92d5250a4d600e305861720fd3ad604895990616145cbd994aa8123566418589f10a2e01a41638eb5012212b4255812525153ad616382cb2b320c2c18489f10a2e11e4b60806913aa5eec258868b1d69600603480472fff131c04c57fd82f648fabfdc5012b655fe627b97f780c2547abfad7992c3d5fce2c588c2afe30714133812b05160212bf7c0611fcd5fb62c581b5029d5fae30c861322855fa608f81192a5d5f9e309861d24cd5f9606781db29095f8e28d97e183c2033a419c189039620ccbefc023019d5f761608094afb70ebc20c92eeafb303840c68053069e0422976c59d25d95f5e0349454afab120cbe9d3af0a555f462768724af9f253cb3c57cd89a212b2be5c51b03ae52327f0c6971fc15f2628d80d4af8f0d1c13357c581c205a2be1c4e50e495f063de8356af7f1e243c7868caf7b5eec2585241a77e4902bddc12506d95ee647989ccaf6f0fc40aa83f8af6b198cbc653b1904e06849d84db98a0a36e275ac069015227cc0488eb4af6704e46a557b18c7608aabd7c485275e59e2b55c34f04cd1cb626b872c82430484b5552c780864b1ab56c1832d59249642e892491a705c44694151814a05427f4c0a51fd115b63cf856ca70305d49c0443d90d210f2b35c5072cd55eb627b953e9a130e0c6845131a26258f2bd5c4fb2af14f6e05093daae3f0ddcb8f52a3a5ce4a8ab79c6312de556de02395b6af53010c91a523780ee48da83dc41520f55a0e0239682ad0b0124b4255cb8a06572a99cc409267156ee28595baace31b04b3855f58a2a57d2b01c6372c05567e1bb959eab3b1024ace55a18a3a56829ddc6c1277532e665c8484ae3b0f84b8e57a780a2034a336c7010cd91b963d786e4af4b1214bd1d3af2bd55e865fa8bc110d22fdabcfd7990a4d4a8602492a0af3b11e4279579b8b2637b2bccd3af09095e5e08c81f0af2b164c0c485ceaf271fe42e8579188720c8abc7c8272ef15e36242978ba75e5612bc4c2c501395e1e2c085e4af0b1bcc399472d8b02182c39696792706179ab55c11d0ae25aaa940cf4902014126023813d20911b4632586d125015e0e7a495b4ad1718ac2e5565980a65a2a4d8d659136256b24e9c46f13a55e0602880b6a81f063ca07577f896e3a42bbec4c11d2158260309608aef713dcb2957798b2606542e85777839e16640c38162aeeb0bac96d5455808e5152bb9c13d1efd4a9e02492a6aee30c04971576f872e1f4abb6d53f274e5b9a95ac04b09864ad2bb5c50b09555da61779302aecf144c279576582c6138c0675763873a179abb0c4d901095d7e0768034ac3f13e4b0f547ba18e51eabaec05b285d202e2c085b28b13162445089d710155d6e279946388f6518abacc2a129fa4b62a11c1a501c2164ca119564aeaf0ba43925755831626a2ba9c7b10f9d5d46a198a830b621374386574f801e090aa4ac4770aa616e4a4a574d897e210633e8840ae9719642464dbb80aa36eaaabc5992aad5d2625f8675092158d62d884f925a258d2a74c50729d15d1e02584b701a55d1614e803b2d39550e27e95432a7d471e0af91c6a58f4b1c242574389fa54faba0c507018953f6a7e8936ae7f14ec2ba549b8b02526ab60c0691ebd590628696c0a0f7085c233456d822259044b1856c873b10243f1839d20f620f2b8fd71f160e5382b9ec0e102c1431e23c8079218d3dc67b881bd20855cee3ef880aae7334844b857378bb2590ab9ac4ef09ce291c10b8602ae671e6c362973187021f1ab97c3832c255cb609281f2ae571c4494a80b2ae5304440985727922a2402b92c9dd13921f2297ac7b125e924a63d28342887b0df43cc83b70fbe10f44948808ae471e243ea57218dd24c02b8fc79f06815c761c2971b8f720d5a2e2c5c50c895c660548ed4ae2f21b4b8ac79f2c815c4e3d687ceae0b02acb8257118fbe0e7ab84c42110a95bfe3ed883ead030fcc20c83aea54700ac00c9329260209aa8e0c1d303b24a8a4efd1c11ee924963ed84031202240c44f89e3124a277c41f843d0c1e202a536c6c314d94e3eaa393d88187029c0618e4e924f1e6449353818b0e5a049c780b2a6fb207c2e753398fc620fa917c1bb1fdd272e3d989ca921f018c032890e93970e2c3ea490987161ecc1ab4441a67204ca06cc3e90ba1030e0548f09139627e406183e7140d030e4e59709014e006401080c3140e242404a8a031b0600e402d80b511564a7419b82f321d64b0c150913f0e9e44ea061ca072e1227d450b837b21f65bfc4e580190042030c1ff8909012a280c6c1844104e20c7c01c805b142602d41db88ab14721c8494e9299227a03649ea86f315b7243c478830481b3043c06c84d5018924260538255066a0bb2061d6ff13965c2405380190042282c0618d83012a095419482ec818748bc89c8039016a22ac94e80c31e8606b40d884fd204a44a4317822c888327d41bf80ab12124d2c9be8adb074e106451e8a1714724e044ff8a0b10be043c22049cb81563e844e58175226d5c36b868f7702ea))) (q (ReplayFast.packedGroup 6 0x547a4c6c951131a229c95e498d807a253c49784852cb61e9c4a888a7129a24e403097f92b661274b0480830222192414f898d0261547e01e80832b661274b0481112a3d631643d8318b18724bc24058c18f72174ac5fc0a908f2145cacc89f103aa4efcad38285317b3a3c25851d580d25f7402491d5012a145c4f882b103aa4902beec04902865f72c5dc27905a162e6a588712b16f104c23258b5809201a4c03813d05620b048ea93bf13e1036606c9128b16712149888710b1631bcca4d58af8866419ac56c7f90ba562ae29d82c9020160fe0d1834f307e62a6017952eb14f1bcc28088c2a55f1bcc28089108a9b15342a592aeb14b0d3c0d1804f020a0424095802f010a0a2cc1f4e71912611a2681c8071a0520ee20b885484df39c41a5985104dd036641d80d91c9d628e01e95e8b143253c9dc4d2ba77609cc0978d2a81b30364875589fac720992c4ec4f331371fcc1d65893895612c435384d0aca71ac4258499180c213dc01e894f129a2544bfc892f1272229cb2d84852ca62644041587d89f257a206cc0d9204961a607081ecab275644865551fa51a4d249dd5509a12e42747c184f930d1036606c913d297b5644849547baa1208fa06ccd83227a52f406c951f2b0a4ee48a440d9a97a0364ac2913e92c308cc32b40d9a97a44f40278d8308de253c4a68a83125e596c2a480d9227e1bcca3d959281b311bc4b086f301b2564e38787f9312615fcaed80a51f4125862d08961224952f689e8d83297a564c9dc9136ab2752f4a8fc03d129e50cc541892f2cb612142a486592a3e44dc30c906321f552f6a5e852b0c3a564c89d8757228152f639385a112c25b844a78957125e238cb2d8549297a43ec89c8613309603647d054bd92ae238c4aa93cb129e2a0cb7080a90b1a61f4218899b05f252f43fc870f22361bc46f654bd8ba205aca5e587d8b1a626c3fc90f930fa37b2c4dc58d3125258627b806112c162662a49622b11b05bc1075519814a6232220c58d2a310bfe218817d2cc2266cb46820f052a0a3417f810f0881625e379870ea0c7201c0be9062b12b212c3fb5893834a1742a8fc04f05ca547aa5ec51d0b921824a5e820aaa3f068c1a78109005e09b2a37c18b28dd262632489890d3d265e4ca89cc92c300f44e1969b129e2534a8f8291125e24e424184852ca656cc3d3927f0a9e25844cb589192a2587ac28c1a7069e120c24285490cb2614408483932c4120ee41d9128b11f1bcc899586585f2266aa43c14130c939c6a498e710d52521a593c28b0d8d20ee5938e4f107644f2c46c5872bb520ee41d9024a9bf0da4a6f588b926a4edc38951d5812e47542635889882a0f8c231560bac164b3ac42c697204520ee41d90eaae3f0f04b8f587f8cce616ab66c667214520ee23f987f10765b34c43894f125e4b3c4ab88e302561af4a62940130ae18f40b580f7041e62145e35887ac3e149c27b9208a6bf4d7c3e35885973e1b9c21884392e3e2f92b66c47f30fe011403496de907711fcc3f80451076135c27b80872d9a42e4c15c0430cce32e241dc527129e24bc96790930a3660ac034804529d653e4c4180930dbe512441d8045310a09ac1188314b10b03dca00483b8a3660ac034804529d653e4c418093280a034441d5883859a0252c3fc4c730fd620630c9182b0ff60ac28e877ab0fb1bc4387521b89f613dc90d587b808a500496d987983520bbac3bc52727e20c82c3ac1a3016d61ce023813901be040ac38c14106925852c37c9c3275f4ebcbd4483da84a20f2c36c2c105620db2c35c55d0f2961660c68166b09f09a4135834f05e520eec27883b30b161a637997f2b0cf04641b65865869654bac31c9391fcd617e09c80df0251612e0da984c9773069c2e54b27b096393c02289d5097a617c8be8517289201144ea84bd30be41bc23f846d24aa434402182990cc62dcc242809304f20b441c6930f164e2ee44a882050a55617e89d985f21256186a47874cb0bf197c02195e909ae32e2c2ecb072e29564696780430cce4c3cac88cb8b0b71bcc65c584bb096393ac2cd7b303d9612e28b982b097a6164c25877ab0b3145ca249405305612f4a76851700d21dec3a080d1096220ec09281ecb0af184c9e9584bb09627c4068984eb0ab106418a584f809201a40f2984e90770124034883b1345297e02482c114bd614e0178264b0a30d3cb0a584f90760db2c26c16f2915612e0f3831186223b72a3dc0a9031e503c070810903b6077ca3d57df8a360784bef8168b08f161cc23557385f25662a11d3b7237d340e379957281b3340c0c585932ad60364a115849869e0fc2c23c1710b61611621c86150415610e05285872a7e6106aed894cb07f0b94b2c4ad585662b52c1ec1933077164c2e8583983220bba354c6a9190560de0da858b0bc960d6c1a8326a7af597440393d6b06b2a0c47c583381c2062c081583181c20634a9757f3814a5fcabe2c5992f8960be333870ca9bb537427955c993e25724acc582d882a118ac15c069008a5014b7c9448b053062cb9e582782fa183cb2e8165291560964a489a0a8f3164ca3c58238c3610d4105582180d201d4266545f84c6517a993c01b264d607e15d834b04cd4cc602c933117f1348694184b90d6922b60568d21115960760bc817f20bd606ebe281aaa9f301c4a7c581988f2) (q (ReplayFast.packedGroup 6 0x4d1c66d59118e0e1ddac86d9013219643e6ce817f1b91643644c90998cce4262c85c6350336173a84cc65f21316426379870a829706b40a559078c1208bac82c0a130836104ac2401d805e0074084590389fa57acaa380c8b2031dccc8055758ffe43f2a6dc041014211bc379870f27aa26940b5930f29b655d2704c0e11c1156fe2c695beb2033c24c7fc04130a244a2c7ec66731164b3a67bc85f10b633dac7dc04130a163d640082d9234562fe9fb84d9281962664ec93f6b1270b64b55588f900205cc9ea588780de4a9a789c7751e25619686198869e271d7c3b88f1300826144c32865f310f623c65c586580824884c28c4fd2a4960c632f985a9e271d7c02098310cbe3c4ac27c06f098d60ee0208485126e50fc9fb49d98a12016c45588af253a229c06280c713b20202a95c0412a5560c63b88f50aec3431c1b656f987822dfab5dd2ed02d159ce2b9836ca1c71f8487155f38a9256c6ad88526aa2301040ca913ea95f13146c1546d897a5aea789d85b1e254f1e0bf96728b47168c46151ad8a9254424ecc10f08160c0c4ec4b2b840e24bc4d84ad580ea12aa520c17b13231ffc5204945869e60c2405c0692d2e5be47104567831e60ea215c62728d9021e04390ea88531964c4c426f82da54ca0cac4fb2a49042e007810a8313617c2ba878d0a7661ccb41819906ad053e03497dd00924f24c5f4113852e5d84ac440db89c6146c6f098f50ba10366307880a810f44a4c7d80db01b2021c0fa8041018202c4a9295e32a4e22cc455820709aa13ec27c854927964a644a7925b241e494429593ef00ea4f2430485a70ff2159c6e2924905f263342e983232dc60c848d6816b03120edc214829102263fd2043c041227a02c4a9295e32a4e22cc10384f927de15249e5894f0a56169c30487f9010e44e428e81d71dba1d5c17c832310d626449254087a40e633404340f580d25f749e340db81b244f4020952527de1fe4af180b1040e253c29585a70c12152427c80db20d251b483540db81b244f4020952527de1fe4af180b1040e253c29585a70c12152427c88990cb61994ac295272b2222ac94c88b32796036c07a90cd28da432a06dc7f90b4e18242a484d524a2492490785d315aa05ac0ca8ff5029a053c06d87df128906560f081951dba61948d640f581b2010489e80b1040e253c295861d2a4a4fbcaf185a709ea22643329585115e4c3c45993cb31f602b423f826f00ea366cc4989f12b32049417c8323133610ac10182052be61d145958b4b172a1d5c07a814505e66144925426f81b263ec89e80410162081c4a7852b0c3a54949f795e30b4e549c457930f310e4844137920695ab06b40fe94af1db909be0298041090a1964056892b03ca079c56a984f004a09bac7dc0d9008244f405888af261e4a5c89d58f9831e26a2c7bd2550cc64342c7ac81f0c8563ce0b9816d208d63c637992d4b0d3037cc3458ef8336174ac76d0c3113163ae150922ab1d311f41198034b1cf0e0c3e550c38cce197c86158e5868e0e62c71c4fb2f09637e27d9804b1bb0104af458cd8342174ac65c38506d962d636b877aaecb196444c56b98c3a14aab47c04f2d1d547e03a8517095a5426acc82852b9152f6bb28ea281b30364894521b8a0a5fca5d6c0e30ac1286e315858d13652646315858d175926360cd8e088acf146c0eb80d481b3036472798b521d626342b3804f2979159e4c685672a12263450d85671d4601f4237921b2a3e2644ac2551fa4a25924907521b931a286c2b38ea300fa11bc4e1951f132325544a689b52a3226447f74a1b8ace2634a84856727fa263403e92492b0a25544a689b52486264627d847f08de146c0eb96492f96132417c8a1b1a72576c3be88350afe18c43014567931a00f403e81f508fe1c9cad080d11322486c2ea84f90c1659e4af497d5129e152449784850cb6159c0cb851d223601d4c498f493195486e06895a10a3a1c9cac8807d08fe547c0cb921b219a4824920807531260d947478e08a437065cb24955329f242e40118e0893234ff489b498da2fa01340fa899109f22634c6e860b2cf2486c4a68075128e5ae24c6c99109f2175403e81f508fe1474ad080d131ba59e44a7898d125e4834b2d807531261524c6658dda7fa491ac66ce8f032e63324c8c1f51322486cb24924ea437486c906925b131a56124c8d24f2c921c9c4c8920cb1a7065c05b5509807a13e4293894f125e121432d894d128e2a0caf485d52b2207d42378ea327fa6374305950931a6637c37995191ac66386b678f98b1bf159c89258dda2921bccbf98fa29a13043c6845765802e006c0e581852ec9634e03a96b98a2e27c4acc95c9035a0a14b5c9786a6674b3c33398d28acf59e44a6893909f256ccb3c8951114e253449c803d2d365decb048567053e0a44999869eaa3f018401e84f71386253c4a68951125e24e4453965b2a3e1212c6dc0cf004604041c28224b1b30d2c0824991807a5a6c4e18297132162d606c8e4f227a360cc6c93c9316a44e2c6ccca1226d635ea588522b16b11fcb3c894f125e4b3cc5a9092b1ab148c4a7892f259e425ac41d23d31055a3e172968eb1a7201cc4558098a2e12b44f886ab03aa07441669808b1a31a5c36358cf8c2e14aac66cf490205632e7478102b193201c0bb85b2a6674ccc09858c780c2) (ReplayFast.packedGroup 6 0x544e2688b3a9893544c0b34c0d981a31243618c4a936356fc31388ab125a26c215dc2bb055e0db2c08cb2f0d822d1275dc1b11d76597a823d04702f205fc83c5047a08e05ec8da5801afa644eabb5c06f09765daabfcc6590a925952be9c76728f95e7627b8524af073d8c6cd8f388507569c141836caecb01bc25d9454aceb59d4bce84ccae070b8493555bf8a1a189cadf569586fe016c7a180c504e24cea821d1af0c3a1844821568b8b1a066cb45552b89da17426d9c4fb1ec5116e09e8db308b54cee087840b267554860bd9136919f189c467551181c2060c08054db8362597aa60c3d5021151f64d2913ca8cf12f425553dd827a011c04e984f01294efe09c912aa74f5f4c2425101934a44029c6c8270e494c460ba8f82a4d7209cb2a5225837653ca8eaceb5223146ee99487d30f5e09aa8aec041271944be0208195300a13f47aa40db834e036a861c18d1ef1430675a9800a1231dcc89d4fe5ae864e9cae24eef9b363bba4d2c9c113493f8e3b0902e9fbf014c012807128f93e36a07947928ce159a4d2d13b0ee6269278ad89321f526964d28e09938244ea6efc04109fa57a489d4cc582d6059a65cc4fd2bd126964d291288d5301cc35449a58eb654424c6c9bd211d24de27e894f129a2544103929d114e3dd47a581f7281921c641a8c3510c621945f244df8a2e60420eac4df134a0754b4a980683ab137c4d28069301a0c2443881d509be2694b60898d1bbe11841848069301a01043ba8cc51e2a121465c8937261e135ca1f8951226602d4291923d02d6641a6efc04122ba60c48ac4dc5830e089254ac667212526964d28761134a1d7c54a4d8fab42034428e9240952b137c4d2830d2b3207546c791272a5244d24d2c9a50eea2a540ea915c934b2a544d281d5152a1dc48ae4daf82fe05cc7f14a95808260c454a913a99d3167c2794cc5913201040ca90c2952b1dccc6f9128934b3634899915725b24c3c4a884df0082270c6749124931b07543b8914090e348f4a4441d5934a1d8426f89a50a22010454a81d510e2197c2428935276e1c4c4008cc510020c2418591032482115416c83471b5d21c643891568b4b060c70441d5952a137c4d2851110e20104379985b0cbe377c71b95992f965234011807300e2072c0ea8dc505b2169440093c7311e3f7c7fd850129b516964c685a49b8b137c54a8ddf134a1444a4681d51c6e01cc020985b0cb237145fc4ddf8082616c32c84df134a14449354dc5857649022d2c04130b6197c8dd91b30a0a1692662ce37291a01cc8818cc5277d36be3fc87ff07f206848a44cc58576331254ac8710e0e11fc23684df134a14440208daf1e2a121449a8937276e50fc38980b5100205ac54a8e37291a008c00b807300e20754881978306d92a5640088592206115454a4daf808232de84c985a952b0cb465b49a5952a21c426f847f1b5e5b044d2804130c936be4388a951b5e137cc76912f1b02197c06892d9126a4edc38998f52a4136be4388859322133a6b249599061a455cc3e9150952b21c442c84df0e0e33a426f88711bbe2a540208dc5061a5664be58daf2a49377e020847f00fa601426893ef01622e1419b8207176a253c435852a99d35b043bb4cc7aff2270a54ac85910e21c1c3938776934b520c8ea84c70276053a4bbc801312d22d6c7189b512aa5612438c77310e116963ff8041014211bc379989727aa26844d288c3261e169424148718eb644fc438897709be1ffc2378a950cb25c0c89c88b522512a560208485262264224bbc87109be25dc3ad8a949967199cc594a958ffe63f486949778ffe0104050846f0de6616cc4b866727aa26849db816b02ea526c4aa90c12f5626a47c648b58b026412438c75b0ee6216426f804110e21214c2d8cb9261e135c4a888b52a56494245ad649298121c684882bf09be11fc438806929064754024980d02761b546ef988290e3137c84886592e065d944b78871300a4892438c4df21220afc32c847f10b25c0cbb284c9196633144b780410de660148d1880127aa1c3c4d089a7129225dc45a88370e621a4c37787c326522a5443883bf19d122d645a9228998b11549ee48b5916a624c7f2988f234532ce42c832d06160ccc133885519664ca4663886319895d9626f85172b3249ae196926aae070afcaa997cb065a2fe2848c7730eb64242a95d4c324494246a95804130b6199c84854c1a9824522a95c9bd21394306c6f90c0a123065484854c38c22148aa60c62b2aa636dc0eb858d0a365f2c03885790c060c2cb8150e1aa561c4a78ac6670cbe4382789c7ff312d36d692c8dc71b364842257c06f095d34c63c888288e1350d42b984b089bf6434c808f131e2a27040209851322a2264bb291590082028423798511a621fe438488010ffe470c8d191b30a12066c31a991331de15fc2a494c109bd34c60208d3102d602d445993b7312e455a698d25700a60104c4b8db5134a0af4a618d309b6b0104c2886f30a12625c4d593d5287e4fdcc878db529b718d4a6d576580825d94c289914aecb0104bb28239063a624c8ab82bd3132362278acf130082605cc45865f090a24d49db8f150e262004780588bb2023d42c0bd90d3202010416c8199069e605c3fc8f0f0cbe622c2424db39b663dfac8ac761225d644e31a85ce996f1fe465b981710d2))))) (q (q (q (ReplayFast.packedGroup 6 0x402aa8c2eb016d53ee081838902112b5603a851708f202a456a84ad1d1e1aacb5f54f9ab1253c694a94a0a9770a7404254b1859212c2005c00b0022576aa55c0e107466162065c17d0195526603a85172fc15226a4d88aa908312d442054858aee1e44aa85483991e1742328c6510d6948c6918860f24715096387880721f5336e0488cdb1b054f5ea8c894c90e7200c21a8872a58f60c4c78800130c6268216bc2d72d421a2c1344cdba58e0134a6a9875298a44a489e9585129e2a0c66d9896a58f44a495ace4f254b00e40ca526181c206aa49fd2c7127d484e15f867d3125480e1c78144a4030134c3a51ffaba25f3a8fec0911b11475616f9302a247253cac250c18c3254f206ac1e101a942ee28d94faa0af209c88c4ff99bf6015c24a86590ce61c2c4b995769fcf1964b284fc3af5652c47894eb58cea12322dbc03b0b6d37760488d7099b743ec4039136998b26947274b99a98a393a593c58702e226424f9c061115b1404a7845b7853a48aa19dc807235d0cbe3ff990886530e0415240cb900e16da048d8650122032c03497728123024406589831c9d0b1e05d91dc8123032c04880691bba0af4a4483292b0a253c1038cdb02720b1ca5580cd03da105419d82dd05b256fc0594329819602440348ddd057a5224ac2894f040e2a0c66d8139058e52ac06681ed082a0cec16c80b3294222b432c8f6081230ca40488cdb221d0ca66ee8091209e032ca44812b057a024403486132c3e255c47194ab019a06b4104820d02f2109c19d82d923250bd62179424858f032ca448141027202a40348477009252620c4c18b2209036ea4b82088197619404880691d6a011c66d80db01965314ae1832930ea06248839105256a05ac163911f2246408cb0f894f28662a0ca5086592c7a152491f921321750b1e82b920123fe480c8d186f327ad062606583292b86531406d8cdb00d2062488292b5031644a416393d305ea453c28084710a46253c4a68a832a325284930866121ad0bd68018f91200a5994330987c858f4094ae182c7014a162c89e84712c3e629c4a642c7a20a062cae18ff3220a062c0b594c52c3e253ca198a8329421964b1e8549247e3fb215ad105008e025c07c97a68313032cae194c501b6336c048940103464774379988b23b1032e06d80cb19b63ad490480db01963ad474180db01963ad415a818920b23ad47ed826f007e42e20c4c0db0196062406d80cb3132475215ac0db19b6011c75a80692d8202a407082c7031211dc95a80350d160ad46a597b302560504a4294f909c6520c066863d035a47f482c850530ae63b48608b9912ae1cbc4718be904121fc466242c7ad2e388418494ba83133ad4048910681b7336c0238eb500d26034c03832f13e60b1c95281888197336c0658e9919b6032c8358cdb316601a4c3f92b50196493417a9585129e253410389391fce000405a816d02f605e47fc80db1f850bd6c3f98990196336c89640db8ab661c406d40cba04a61fcc5998f50d2e1754c4c8069256a3774309966505ea25547b080cb1136196459342f58baa3ad4b60863d05ea0b5cc7942f59d6a01a4b6097b305ea175431e81ed31e60d9c35c4dddb0fe626489440cb9ec201a46a597b30282521406d80cb05eb377406640cb83da105406582f50675036ec4c80690ab6069c06d9873290963d603492b52275036e2ad80dab16761fc7278069008e038423b80a9006a0ad46a581412f66521495a96c10d165f8cc4c98b32906453434b906b0c7a487cc2b8be2b16701a495a96c108ee011c05480e1006a1a2cbf19899056a352cbd98141290a53e4a41863d31664094c79c697225263b63098be2b16741b431e80a10a0211c4910861321822e645f1894f0e56574492254838ab6036c7c6426f84de587a15ac2b5058e011c03480a901c2268cbf280cd09c2138ca41830b006a3de411b818d0f1e0ea2c4cc04b0982202ac48c03f2a49623e3c8882ab117413c8c993d723ad621608e857ab107587c8ec587f8122442ac3ed4b1294161d616f9874925b065ca004329ad2e4ae4184830b065224b2a7cc0a90616569aa55c30906160cc44964cdb8a3653e4a5540918122260c8498cdb30cb5b0489f585b8cc649a2c27c51b29f15ed602197b499b7613c66d913caf175e2c967584f808661faa55d4ab2891605e0218e38aff35ea49879890afcf5ea474d40918122393abe9ce6d02de389266dc09119b3570c7274c7b99b231ec3618cda812351f43b68090829f07440a74dc583963712a5cc83717d10246048947ca2330104103892f016a1214241816b2ff14306c2b8524925b5ecca5c4091925a11fc8608091223152ae18594aaaeb72084bad50c188fe1d9c8604dddaf66352c0a0830b1bb9520e27180cb02d14b1e4da8730a2330b2c26350bf823207b2496d7d7125a0cc4c0b499d847a433a496c06925de146c27184f52fce24b44ce95e3275a152430486130c3a615c2e4881b24a52676acc97d329065b04c0b828b205e0104836899d202d24b6acc97d329065b04c0b828b217e488433197a9258e24b4007893922323f9c8995817afa611fc86057e7afa6520c4d2847f08da63dc5e4499d8cc662144ce52298c325f9a8dac61b2451410e82191a28e331c642e44fc79f8e05cc0bf8ffc9f8f3f1c0ba91b4ab7f63cc7e381791ef9) (q (ReplayFast.packedGroup 6 0x2ca4c4e8bb088bb2f3c4c1920112122e8418e845d0dc655bc3d48bea88bb260c900804d2daa4b6ca6a845d066a2de222ec45d0d122fac3608bef0eea1d84c8d468988da1dd4cb0445d92122e84867823d17d611b43d799610d121f543c7845d075a2efc5d883b3235155be35e86ed0dc61b645bc8beb17de0dcc11e82732add2ca602692db066e2efc3ba80b924024c745e7853117ce21b48d79031076608145d080f71651598e0d19662b33f0e9c1d480e10b3a510accec2ef25b5228e0de88a2aeb300f4bac545188ee53dca2855038b325594a3781e32d92540accdc4fd1d765d0abadd4f32a8e5e72683c8110e2e5d6a040d6950101335e286862f03ae613ca468cd71a0e15e249dc0391276572aca6c6fb0a324d62a38c92f28e1618e02a9862af6705b4ca6426f808209baaedd5db2f65653675e88ab2c5d4bde27192f6b0fb019ccca571f882a1192b1fd87d2cc9556e030955aabcb199ca7c55758a7e14f40b354e1b20205d4b1f4d078f221654ca6860299af17fc30085973299268e18789a2999b57941cf4cc98d8a08f4b8f4cbf870e5c6a221c38706d910fe2218359087d29f61b88a7d1a0d31b66369575235531b64008cbe98d71e7c9b394e098d331a46648c6b0bc2335a634cccd18d2175c6364ccd8bb2176c666599986c60dac0a2599780de12dc02591d30132324436884aeb283012cca05995a85e551cb0f52bb80764aeacc9c04b096e01bc04d5889b112664614b996b8542433ac44cd9d053235b2720c8631c811aa615986a8b007084cc44579b81565e6a690c619300510f61428d2087fb0ff421e5131831644c239ac5090e696476338996aa9030e44a4054d981c25362c2fc7ab323951a62ca94689437076450d406b80d6617acadc12532b502fe38380beabaf1994aeb54438156510a97bc47725ed4f16a1a93c499470294651567b8a0a59eaa7fc05329fd663e3f684f2ae0f1cfc2fe5293852e00e4ac49293115e003cb83598d8a925342cc5c1cb13e1430627b90c11d916626070818b0b3206b40b159878bb2469acc2d29f2abd660e28380a3253a230c008942eb30302748de938532ff0954080597d81a2568492058a788e2629acbdc207129e14aaa93c0412a4d4a8603792a0b2f3130ca085977817661d275dc94f1d762532cbad3af0a4d65ce0218663274d65c617c8320b2df00ec14b8082b2db0144c31596b84661ab4c8659698a4e0374a065967832e4812cb2c95d002e618aaadc4f72ab52436379890d2941658e18093e0b2c34b9cba99064b2bf156cb25c0552c95657625f8e28a9cf1424a7355dfabbe323a419c51110654f0612593c0b2b717c4647595989fa57a4000958eb2af1ffc19d51bd803646f2caac3ef07f21fac1d75953827a06641124f81ad6e3e04ca8c6970de61404399594fa64a1eec3c98560b29b1d142108850b297641c18a58f7a13263dac5dc413083e08b2720c85b10c233fa71fce411c7d38ce72091dd0cc238ca720c65f0cc639029dad3b525f95b46b6880c686630cc4c5d5949808e5ab2ca3c0832d2a503299ad62d00ea144425689f11c6e049499a8984b28b164c0c785ca8e8f1d1c1428650a9a35ff40bd94d112ea0004ca1d43f2ab952ae2ce94aab2835dfc25b806f2a36465aa60d4c12ef14f0e40d93c2b27f1964b1e4723ac7a5e0439185d0b27b012c74880d30f76193434448478a321d344238780aecf166405584792ecd64ee175960e9d77123c94e8ebab2734a749615937aa9e4d62c9ac513326701bc25686d101312ee63138bb8b263155c2a3592f89825902b45c55b2d152766455929d21ca2762c96c1a3263164aebf181e1187264a603998552919649e3798d62ac9f1434b27592583c2180aa56d4ad3211456e30c953f129e50cc541906294835b9c45988b1276e4b448ad84dd14814a5694a96e6a32f5dfc8cb9746ad2f27c4ae085f12c5924c6313858d309e02a4b4b87450e7a17f4498958ab247189c2c68827034e173ac90d4f726b1647e0ba8f74b13b0eb43fa989cad930644b6457c980d25f22825c1b129e51c468258710a983069c07094c128f1520644786dd0fa1047608e84a1028a520435b808b011e0a0401a571f90d25c7ac8ec3750689646e36987cf0fae1e2c1b186b4b2331b74973563781c2521c05592f900923574b1b80fd02720db4c36823104d600d43dd9462ac6f038497c93cd128a158429e9636b22f1a0cbbe591580a60d3c136411b8232046c067590fb21e492c3059226b227216c5df591190e22fa2c87c60d0c22487290fd253243e185c921590d8dfa195ac84c4772b15641e977841f019d6416341805704d164060ba80b4b1eb05cc05a574180b65d02c79c7b10fa563c601f9850aaff55fcbbd5887896e621ac76c03f2a5a135ca9258cd80ea145c25658b389fa3d0ac4cc8273199624eac2954721c9622e0ce9662a5c70a5c971587f8df6562ac3ac091010d61c65d48b9f07762f9a0c2c185280161965098a0f0766285ac31c675096a1242c2cc9951209615e26a953ea7e34fc4295583182ae06aac06c0452ee95f860d49104afbf0a84b4d4ba3973a2e8c1dd8bbeaf9f00e4a9250c1a53a4302bd9c94d2cc95456a8a88aa9d6b12d475a5773809a535261cc5992fbd309e61c83bb184d5b065d48b9f07662edab28cb37166a0ecc59c5577828a) (ReplayFast.packedGroup 6 0xe24076826302b60ccc73d833901fa088c4498467082e05842a781c717a1153e04582ae838f009c01088930446119c1b3907b0d7a0514048806f2686071c2bc87910f26150497f85d10c8a1db40698686838f105c44986bd01a6071c34387150e3a1db436789730c89071eb9e8893240a191c3c7864d0ce220ac29784f3038e16842c6854f17aa1b0c649454f8a9e23ec63286c318e9153e3ce85350a9e23ec4ac8c6f0fc622820e3c63f1c4e1754606879d18521f8c61d8535038e27944b293392c86216c601452f89c614bc2e886448d9f151c3fb879482c3224c1118467082e0d9c83d838901da03dc4b886bd01fa051495385310c8a190c2c686cf098e11e428999970c0e13c425085d10e3a0582367c38901da03f423b926f15de665c3bb86cf1da3139c278874c823b04747685655882e632a68ec86110ce3472993c08b094a01ec7a286b89cf70cdc5c84c49989207a2713c41508925cf4b9c4ce18ba6378444487e725fd0abe1118144823b25c408e82af19c211242214ce1823a25c415e9416823b19644b880fd19520472577c4b702890586199841708961d343bb411d866e25c4029865912e24c9c5fc90ab19c22bbc35e80fd071209a4c74803302c20d544498467082e41ec19988930a62191432184c712e651a428993650c0e1ddc08e986082c325c432c8269046242ac6708aef02b64c5483d8467082e03dc32c8bf9264e63a413480fd071248140b08e272caa6304cd14e2780661af4345811d0eaa39ec7578e490cbe46ac707ce0f02de389a757c60128fa31a48d3817920a539ee3008bfd1cf651f48874e7b9cf6197c75759a3acaa60464b985caacab5ce4c084ce192e2112432c833719c14c5e60390ad8c0231a46b350ab979a1b145b64d1998161b146214ce181f632be134823131952bbe32c8971003200ac19b826892e3030c0ad8aef12e2632a619c85b235d25c619c80f701da10540b0838906ae1e2c07d971d12125f0435e80fd12e21adc23c83370ca65d7c2528b8492e3112435e8337016e31ec6578c3312e246ac33099a31c6205b47c34971acaa25c2619cc190d7e305a577c0fb01ee0e24be0890901da03f40ad971d06ae1e2c5778b4505020cdc05b83671da230cc657ccaf0d7e1b1463e4caf99c230641de8cae98670cdc619822331de11848d790ab23561db48d18d191a37185c8d24d1998f21b146694c33866e1af423388930ed6174c8d58661334642b4718817b338130be6158c2f10c230ca686cd1b1a3221746864ed1866e2e32624cc4902c10a06140931695df0ce4019802715de0ccc1444aef88ee00cc01384790d7a0a1435987611da2132c5778aea82b70e24208815b338e0d5aa2dc38908f250d4baf5317850e5d7a659c17d100e32ca626c039317d056e208838901ee31340ad8d5d262d313e2d685ab17a5056ece8934b071210441b68c4f08c603dc62683a702b603ec86382bb08ce516c14499d3866e1dc43af96a11b4167461c48411189e0ccc2314a7194b2299453a8a710f464d8ace7c8071835313e10b821d189b10446268f79074d313627184e9333d3016baf84e91ef23fb25ffc41107512ff65fe8bff189a178462b4bff8bb617646274bfd97fe2ff42eb8c04ac2f01ccb0b59cd80e60c2406659cb81da03ec07e975f2df6288c4fe99c98b524692ce3c78907516716ce18b410b4e2cf2ce1cb4917ae16a45f34ed185123b4435897feb383305460d85a71825665ea2f97c0a203399c8809192aebf03ecbaf4b4584f62d12cc0c04f017165264e1893d2c3946f609e994893df02748de89ef330164d6c9a9996926f00e449b59bf8e8a0c523a4c4ed0c0e4cfc3a484210c5a2142cdec70309e5650eca18974b37718b43bc59b980026652cdbd46919551c66aa787192c79581603a850b2c0a56624d8c58d136166d6c008e6cb36713f40d89325818a4a744a69742932706eca7347cd8a3a01a406880970132641c08d899287d32d1c1f48b430f361f221f4cb4733662d1c3de87cd336e0e1c1ab83e90f912d1613b803487d31e645a483e916611f365a3825b165e1f345a386bd0d862cec5a2864b336a1224992871d16921e643e459b5b36a2d1acdbc7bd165e2d1c3e686bd0d862cec5a2864b0d1a1224cdad613167966ceb8a8b34b3631fb442757018b1a206ca9b85cf0a9205ac4e9431b84f20c6aa98c4b31b594b26054851d259151ee30c95312a7d380e6f38e031cca386c27e81b10a4e551ca79522f934a43da2bdc9f1019e01c42bd48fbae023ddc9178ec6848f00ec47c88fb11ca229ca3d4241807601fa003c247000e0902cb5d9af214a65ac6b959afb35e461414b8dc8b35f0a6414e8d94b35b199c33091e4b357193434387890e091176cd2845d334e201ccd4d4c5226d669e02694d522794c6e98d97a6b34b480487d50ab8cc242aacd1d0450cc24052cd0c47908ee1332c8dd3e323b562762af963c8c9f193c11b4ceb99d60ecc67f556f8be2528aa0dc7930f1e167a388d43315061c42674c61b0c2a490a659d2cf196624cc26e941a9967010c6594655806608dc3c9878f0caa33a27b8c7930f1615825f5c47917d53b5e0dd81b120052fbe7b88ed697d7142c279445d809a531490094d508ba1dd44174b299d1e00d425381270af51a2603e814488bb2f3c22e8bf314765b5490080a70a5a))) (q (ReplayFast.packedGroup 6 0x457c0bf81771c010cae0ad811d2caa0ca4c658415089a0cac994813d02d65cf407e86bb2f965cd430096fd0db216a437688a126a21e443f385130af122860b58bb1338605247f646ed8b561bb41de8baf0ddf219c92546ed8b5646bc7e0886702922eba36cc60126522ea45f28be90db2180c2cb935117ce0ef461946d9adfa03b407e83890a26143403d999720ca13245e346bb82d65cf435d931d0d691aee22482c90f1a1e4441686bb17522f4c5ad8be7029216b41de8fc08d7716a42ed8bb317ee05241de8fbe8b532d5c5af8b630b522184925444992ca11245b185d716b11ad66b391a6865705ac07e83890ba61ee4b8d832b04666042233d1af234e18448d1432b82d603f46f0948d027a0caca3b44498bb2176c5f0432b871205ac07e85d32e361ee46f08b872ada13bc3f4858f12e65d7c415967f0cae01ec25286a50d5a14cc3bf43298826632a15dc31328a60c52157c217082a07b2153cb4102c3643c90f411d82c20e2415d80fd2f82419407b9319023a0caa0b0c0f705765c7407e838906520474153833706660ce43b88467055e174c3ad876706ae1e244848161028a11244288c1518322284433852f90c23182233c38906ae1e2c07e971d121203b407d831d00fa022c09e846706ce030c29796be8d57216c62b452f94e229741388a5886574444c008e54857f01e428a965285770cac3e1823901ee0a9c08e831d01fa0aec12d83330ddd0aee061832b0f8608e407d80f7054e0ca408e831d01fa0e2419b82bb057e32bc20986ee857f0afc049824b33425d7a15dc08b17f2051422482ba86570d5407d8329071239ec4e586e30dda1f4c36c8461262a05141188bd501160cac144444b818600d20b0c15b071203b407b973d042e112c0b042d7812237ccc008f2c854f0a9c0ad947905ad0a9e19b816b1816047415387e3044611840b580fd0a5e256415bc2b71c1a39b40bb8ea48a5f0ce408e82a70fc6088c07d8449066e05ac07e90650d6a66d4c008e0d02ee632c7528bd52e3a174a15bc6bb21fd0a9e19b80c302d60ca40ad80fd07121b7c3b9877120f6302cb9e86ab01f603b47b082a70446112409e85d309925d84b8d42a782d60cdc605815b056e0ca436f877120f65cf43558f610ee61d9c36a833301fa0e2423388d1082e0a9c2e98de10f725c6c415948d17f21e442c8860305923abc2588e0318d2382c0b78e22854f1dc4233841702d60cdc605815b056e0ca436f907b2e7a1aac7b080fb0ee61d9c36a8333023a03f41c48609055e190ca36858d054e0d5cb8e878d0a5e58a430342a7812201f411c82a7300256fc917817902e63dca153c8d1063a380c4b88b7d16ca29a42958271054e253c4758a83131e625c5c793bb1719302e07d80b68d570e240ad877120f61dcc3ad8767066e04acb9c8449027a20bc3558aab235e39a48d591a31f8639ba355c82f1f8e46dc55591af0d563f0c8d14bd5846209a25c3c4e90b9525c6adf8e0e856f0cdc0b5815b01fa0e2415f8cbf05960abc07d85d3016e389c15b46ab86da3664ce68039317e3c9216bc16b02b60e2407693191c4e0b5cc654329823a0c7407e8389066e0ccc19c86ab06ae08e44b8941708c24ca4194497184720ce41998337063a4a9c5fc948106532d945be8b9106522e1a377cb2f167a2ccc5a3832984e20ca41c0879d26c11aee0b9817f1ff51aae3de86bb01f60cdc07b80b701fa124c08e815b0d561bbc73691b312e241ec3b5910092e35cf47e2817516751bbe35587bd01f60cdc07e84930ece03ec07b80b722011aae3d987bd0d7603ec19b80f7016e03b43c4878d0672056c1c48c111c4e632c16b973912e2088c10b84610eb61bbc35588512c5242b216bd73d02ce085c16b816092e31aec08e80f7066e25c46084aef987a310c4338c448d771ef407e87b30f721e2c19c8337023a056c1c480fb01ee51e4a6285d30446224c233836718221f8c3ad86ef0d7651b40a24aab972629a61de8b8091a323448d14a5b8bc2590a4f2ce3f1cf925c69228ff102ee46a24b2cbe917b617845ad468b895e12ac28a868a8fc71f8cbe98e0c8fc71f8c7e281791ef51f8e0b9816d20891ad67e9919902e639f21e2c6b5078a46aa35ac8031002479a225c0910289047635e89cb02390b5e2719812838f431c35a4161882a312208ec9710d7a056c07e811d01ee48140b081c705ae41ecb9e8959089649bc38e876d0eee5ce48a08a69071203b426884c7011611e4ccb4777827a1342225c0fd023a03dc0b081c705ae256473d844b20f625c40ad8333066e0ce43bb96550fc525662e992ff0b22172a3f1d73d105e1f8c450d1af24ba492c7fb8177339d1f8e6368bab0d86337a3c7c60117fa469a3bbd205066e320c010802719c220bc8a08c6d1c9e43ec60d86b782fe44da225c7bd07121af42258449027a632ccd080c30501191e52d8aaa8897192c23383670d6a1adc3aa844a85af071c4b8811d04a61ef419c86bd071211843b582d70c96674c225caef0d0d0b5e230844b038e25c41c48333067205140458c833195071e19b8e7b0672071c08e89710d7a192c32392a705ae1124b1342d792e21af408e864b0c8e1ef4076826304a60cdc061945f28b611dc16b87550d0d191e14398cb0d6e112403796268a9f302c3618c40838f31dc3618cc282c325c408e87bd01ee) (q (ReplayFast.packedGroup 6 0x388447d8b4e894702241f080fd07be174224fc3590446505a225c2b117a90d6604483df07c203f42e942b389f265d2140d0771fe205c40ba8e2484f7349c730829d1c5d09de36c99c484df169c936426393ba275c4e4891504c656745fa8b7b18562f62131cbaf16d230ac5d3415b89e21c9208ec1611715023603980ce81175f0cbe88602811304741c4808906ce118c1118217043a022c04680fd0ba609dc13d80fb01da056c13186d908964c640168e97180a05ccce5426381862d14b7e8a6514aa29d45358a671836169c08a895a82b7242415989ca811b02241c4811d0119022e1c4811d0112022c046c36711121192045c389023a02241b38465111e056c04682631762056c5d7808b02b62da41c4811d01120d9c231822302b62ea40ad811d071202241b3846508c607d410b85ad16a6216461589cf130218842ed8389023a02241b3846502b622045d94263811a0e2408e808906ce118c045846510b2085c13785ad0f460ef43ef826313ba275c4e4891506560a0408e838901120d9c231821716bd0cae203939e850330acb098359073e05245a6426f87120474044836708c6085c5b0808b02b604741c4808906ce118c10b821d044603f42e9973d1141023607e8bd707120474044836708c6087411180fd0ba62f4c0458389023a02241b38463043a085c0ad80fd0b5602346398cf102920ef4b9e8fc0811b022c2d58389023a02241b3846510b2118c10b815b01fa1e64046838104de1b0c140972504c50a0607e8ac9158e0a0467743298bb6103cb7f426f90b216ac3cc9731138e267c5d38263877a5cea046cc63190e101c0a483bd0fbe3334b9d408b87120474044836708c6087407e8b3d07120474044836708c608741118263011a022c232821702b622045a08b470ff2306c4454263811a022c08e808902b60e241b38463042e119410e822301fa2d2443d8b41165a2d62046c389023a02241b3888f08c9022e35e89cb01160e2408e808906ce118c10e8be081171af41c4811d01120d9c232885908c6087410b822303ea056c07e97c104a653bc13180ed027a272c06190c7110222245fe88d1050e153c2678521180e303460c8c151856527c311408984de1af44e5826f01ee03b4195811d01161af41c482d1264202340448093049629845318034811709bc07b832b17c22d6c60580f70a5e03f408e8b630ba609bc35e80ed0656632c20a83292caa056c1c497c129de1aac36787bd0f8a2564045849f291a01ec251878f18324c5c3618c16893f127c29684cb24de1dea4acc3892f82094c07e88d08f8b29bc5368a568f7b0e24be080ed31961054194965501fa1ef43e287e91da2517a3f4c4e12d951f160458f4500f51ef63de84790a2a1d3427884ed291e517c25185468d9f1ef49a1864b25d211e425284a10e72665c27786ce8d570e243de97c104c604745b1852f04de1af407b832b01fa034c2a7934d25d21d44234813d15de30722e5c4a531d114be08e86ab04de03dc076832b3196105419480fd111211a429792ff0e3a1fa42e5882e8a5f03f406186bd071204f416a8a69334214bc83284d08a5f03ec1c4971b0f7203f43e2852d0fce4d42137c38904de1ee44ac852f01ee0cac07e8b2d967a1e745a34959910a1f4a066c069019914be08e826f0d5614bc07b832b31961054b2a815b1682222e5968b4b166d1f162e58de10a6616444b98959105663a41198765264e6432355c223111611a2297c32b01ee2d1a137c0fd02b65954c658415065603dc1c4852f29de2fec3e2826f185a300462d8c4718b231442ed8c1b16ad09be3e28bfb01ee0cacc6584152caa056c07e8c1304de30bc6018c110d56314a609c79b0f4e312a5accb37165a2d1c5a5cb57169509be3e280fd02b65954c65832b16b6302c07b83890a5e53bc5fd85d3023a3074609813d06ae0bdc23487970ec61da48328e9b20da3fc4922922123b618641378b58980731846018c5516ae317260ec0f701fa174c19598cb0712051422699c52495304e07e824f0186234409e806f08d2093c07b841517fa304c300924d0ec60bca609c0fd310a5cd4468808b16752ff62ea988517f92fee08e8b6296af21845ab489196922d2c42d8b468f8b0e243d9888f0fa514be07b832b3196595407e8c130f8a088c22698ef182a4ca460c8c290a5e45023e2c0fd065603dc609811d08d21f144488c1501fa174c5a485a7226d1f1608e846901fa0cac07b8c13319610541fd9655183621643e28bfb183a176c4498c1498371e743d18c5c93c3278c99c47c59836307460c96ff13c21f12615c3812c2530a62d3924b1823219c42e8c5e981703dc98c4c0398aa300c2ed8c608a9f153c6214be196862d1c3628b2e96b703dc5ad4b878c1e182c8194b63844639c2596cb41165a176c5a54b5b82b6632c20a973c96b3314c6158c5716af1f14538c9e1267129a668c8c3e8657632c20a815b02d65cf4195822314d2632c0b594012c4d0cae0b598cb082a056c195973d1a9229a65348a7102de05cc70b4a71ae1637fa534d70f1c8d25c64b891ab02fa05dc7be4a59afd641a24b8d1ab20f205bc7fe496584661e52468c35501da03ecbaf98e909d213acb7e86ce8ddb2344376905102de3f3a468d1951f7605c481e46ed82fa05dc7b946d982d6313cce146bb9ab634bc0b98d988b53) (ReplayFast.packedGroup 6 0x62c05b4f7f827248da12fc24f04be00d27bec365272d3dee0379466984f309c618c3b3078230c27b9c0ab0b264fe245ec78d311d13fe27f80670376031445e948a975b04145d6810099ff52dc67f4f4580b650aa792c5772ece15e2768c4f9298524ee34b893a910b22145ac4ebb8b2e59fa757cc6309211f863f0830100024b82753c4b5237139f63908883105d2d3e1c98b4e86bb175c4f18c852dfe0d74af84e7b8b8e48b273cc4150426118a738c38d06724e8a737c85b0fb6566a730c3e111120e1419998b69c1f0e0c3cf8e0e9c670b94bc0400b8016625a52fca5f005e521a156d35f055938be2cc851b3249389e8bd91fd1ea134e620a841329191f2e3ce87ca8803043c200933c93df1e6443387c893170444b2246918b8e1a421edc15508360f6a1ebc3d715dd241602389ee92031ebca4046a186f21924139823d0f520d044808905131e262c47693bb0d4219a462286f30a0234e4c12870e9c4b16342e74e21abfa02ca707d85d06853266cc78c98873f00a400c8100829305241cf4e0b86ea24a2701d2ab125138063cf93672b3d37de1c283dd08c904de09b80889bc314c436f84c69b434e74c164d9989fa3aec2944cf18ffe185c67848fd8aaa23f26b3d1e7335a42ca6adc43102f25bda6a4d0991719279671989e493c327844be4d2f86024452693c04b01a5347627185329a33185cc6b91be9a2b4e3cb3c4d0d82f23efa40ec81d069e0b9cb434b4f84f22d3a5fecbfd2a552596409882324de1a0c2ab896518b5340627e93aa99e34fbc9d54cef8c6e4df2670d3a92b11337eba385530ab25dfc03784b7009613bc2c8951b0f29333694e86f31186004496142878d72232c1438e36998720dc282893f8d2e24fcbf74caf906e2dea649c97329b93236413881f0ef1321e058929f258512362c785911baa12342ac84e309da25cc3528657004a12b263bcd151a2e21a46804c758d5a2582639c9730aa6523c9ac4c6f86ca0d840f845c5843e1712635c79d0bae2d5a634c3f1194a457a632c0550ab65302631d4f73299318628584bb3265317e1c2838d04d5317619e800698b70b9cc8a4c5986ee31aa385c4dd0e15315e2c087ff2805315601e950a98a70a5c01d88b6835306a49354c5183220b7cbc04c4f8fce5052625c36706c20b52623c5f72c99246613a872f24fd0e7e203839f0386236c48c4c4584e20c7c1524c4387fe249a620c43306451cde41b8db90e6e137434985e30ac612ba61fc4fd264930f6000954c9877182c2c09544986716640b14c2f8c3a185c8204c2d8c161604b1a4c2b857a4ab404e80f704c92d6e2598b5a98531524ba54c1d8de654b24d5d4a1134226ac94e943f258600040584c1b840e628260cc06f097a026a60bc04b32690906b4f8240982b1344b334c1381c2062c0269470982317dc4f84c0da9e6551c4e14c0b85425a725f1c69717c5301e0718053034e0d3c2aa8108980b14342ca84f2980714c45f24c0190c621b462b43e99206271c1f44bfd89da50a4a484bfba232253a5f0c6292e012f66c8381ec97af016cbac4bd380f21ac42564523a96a148a5d9c55b1ec21964339871312e65e4a5d8c51d0b7922de02d95e1116e4b0a4a4c581237e1ffc3069559134d23fe18089a113564edc005894911fe255439a832310ca59925d5c3b717492e9e5fc826701ee3dfa2dec5c30b7a171ca544ba1807e4b74a0e4b878ab252525bad77d0c96465a5b0c055092a51a436c4b5bad2e4cd252dc1ff124d258e3ce8a5b12c61f225acc3910fa12d4e20b8ade969f107cc334b4d8f4a0f041a049099b4224225a5c7b12edd2cf62cb85fc826b044409a4b2d8bc2103c52d96ff12d227a2577c1552749049e09395f89593044429a856b268a04ca563c53b2a2d0f6e1ed950094eb41b414e901694df0b2ca364a6d8a9264fa535d30330f24412534c4fd09f637da533c5c10ac1252e37985091295299694f974094c7086c0674a6180ea145cbe64a578a3618ac0eb941894ab145c03a962d0daa12c24cec6c11339276e4ed93f693cf0c54a4649dd991a2eac42f886910d634524ebc03931d5272668e8d0c92b753c49fb495985e22df2487c8ef13a25cc23f0c3010a125b422efd3b72941002e27d89a1129226ac47f929d06021cd496180c906465b8c201800b0bbe243c3f089e6922b13ec94e83010e6a4b0c06483232dc61f6c201800b0bbe243c4f348d180ce64e2450ca3f10c628da445d573279d21ee5bb8b750d7e2dca0cec19d22091f165d083b317611ef64598487276e1524c5687128f1f257400b84b523721c0c06984910a763752377c40b021e4cf236cc67f28a11b3e2fa8ade8d572f945f3885b17d1188681c8b87206d121e0209393090d174e3fb94628a9f216c5bd452faf02598c236452d88260ccc23544f190b62e52251c7ef2589127e28d808c811303f4044444b8092112a157cea71cf2199c71d4277808a02da07dc8930f01022607d808907ba2e1207dcad101f5098e27e996881f703ec157808907ba0f7c1f0826304460512131cb93172209dc3778b8a828b14c432240fb855e02241c48459028a03ec049889311020f741ef8459079a0f841d88277016e3a5c8348859166205b41318b9317022e443cc973a86b313bc2748034855f0d6444983590446127c04484a30b26163415783dd0c86)))) (q (q (ReplayFast.packedGroup 6 0x26042d58b0116222ae43ed8a8c8b57052442c85d70bb2189454385ab1cf229da0c2cb1b0bae2c120aac183006254ba09ac3830f9104360fa814914fe1d74290847d06b611ec013822d021a225421181350baa554c42281cf06361e543cb83af029221640c2887d146e1f244e789810c4628b209ac35b14fe05243ae81f5021a22541168a4b144a1384299876914f211f423b87f12af61e243438155030a21f409a87990f422c5243ec38306f62b6209ac1f5030a052442c81350f9228da09ac1f508ee11e44e7889d026a1ece03e84cc830b29245288a4514860edc621415584f2242a086c1f514fe1384299814910b229e41ad84eb09d211f423d8479072a4bd443e85c902aa1fdc3ca87970f6604341b496f30af229f45118033003e009c0188a3f157e5bea086c4e10a666684116822f0a42043454d8185030e231e1768a08821b01f411681f502922164158986d2f7604344634a7d95f62b3c56083c114f92afe2eb85a72485231e019801f004e00c450c8a3f13ee5bec512837b0bae231a54dc4e908f6009c270847905a20cc41b592ef0af217f40f94155845a08bc20d8155075e0e54b914a8d8e5e569253dc033003e009c0188a7a94ff29e483b4a7b94325bec10289f694f31bac50f4a4b88f611e4a5249d9812666821adc35b133b0cd4504435b88ee007c0138479147605243b8899c84e3052442c847d08f20d6c13882730e9628345198a3f25061c9cacb499d8eea48ba4c5c7c3140a0c7423e84790ebe1dd43599037146649ac03e8b1e8e9711f423c827104e628343a58a32926329ec1dd8a78922f13b4ab8490b884266fa484c0df1efd23d61df8c3086bb21741ae48ef834233ba0d4c2eb03511eae3d58342919b11ec602437986f23112345c06f0d15227e0488d96910b1304a98482b87065ca23e5c58d17710ca642e83288f0f0e0c3e547098a2256e2354c04d30650c3e18786a88dd31eb444246dd8982349a2f9c541188d160e28a8bd28a5b105cc6241498ff2052222ac4d50b0502fe29080be880f144449843f7807227621dec29f121504fe09f98da87171bccaeb437380e63f7a1a0c3650e110a9623892ae851305f4c11421b947605268a08341029200cc00f8027006228dc43396fa8293086c0a48373071e14b450f84790a6232f4013803308ee131c36a82890992190c23d9629054a28fc20b85f300d60db21b9ca1f0a62086c0a48477003e009c23c83731ce246e21a0c21b15a2287a195c1bd1eed052610d814906820caa1b9c2a5147d0d06110838b0062007c11181028657052415284e908f6138423c832b06d2105c20a8411068211145888acb150e180c3d9857d158a2bec1dd998686570cac0a4839108ca007c018837307c637dc97f437383320a940a4837326520fda1b9c031156220ac1b9432b88aa05241c88033003e00c436e83370672242419598f3020d0cae0a486dd08aa00cc19b83391212085c10e8149003e00c41138b4b0211086e47a8a18829323d450c9141146e219c1528033003e009c01896fb2282219c374816b03ea13a4018821b0446058c5008a3f13ee05241b98a148293043c20b87df077a101c1958149122e1754b06883b1a0a1d14519827514191ba67f6822113f9174e12c846c879b10441c283cd08c90dce20b9370854b0a9451d911922810d0627584e90822174a152c99d15a22bc436e914110ba0a9457e92e115d50a964ce8ad1228221741528ae907162b8a152d14110ba267423d847915d24c2435e86d30dd22bb4546827326522afc1b9823d054a2b942bc96fd2ade04345258a7f30be103c95542a5847a0dcc139914110ba2ba43d087db0a6a1e1c44f88ef119a0d041528a4b07620c745b147878c921e1a466c89f119a382c4c58a9b076207d4956499d906a23d48a08ad325c22b3247ac99d14750e2e00f8031169663cc47a838b02012a3e3739752933b47f48a0886b15c22c24b908a8f133a2bf436ecadd0db92a3e3738ae8933b19645478033003e4d1c8db826b1586267458046dd8dca1b748804ae1a5d247f256ec71f262923d623b847b0b864b1246dc8db11e92b4e5848ae115ba217456952ff82122d2c0804a99a5fe2a62992c7b7262f11dc23d856090575ddc58e43d58f721fac1ea882aa62b11f423b87af0dba1a1a97fd2ff1622218c58252ff90da219458d52e9943e4b8623b84790dce14c426351fda3fa4502962c7b10ac14ab619b8468a54f02e417951b788fa11e48db526b955a28ca917d7ff3031298e01384e114c548b63738a1ea44311f423c874125052c7e13993629613488458f886516114886435885f1621487eba992f3020d299e3db8a669a5f3c0c69790e6a3fb21a451b51b9812a13228dbc73f0d6546ce3f29462969b0dc45a6519795521afc552519589d61384738838d0a5a1d3288cc85b146d41de23b847920ed2ab65568a04a20311f423b8033003e56a43d7868ca15b06eca15507b8aea2892556c6c3146d2a5e54b83bb1559402600f92db07c602e2148c291053e00f4bd18483090a019c27e89c32afe563c4a6895127760bf494e8939114e631c4cc90091e9541e637788eb054941de2638a1ea07b0a2c0958094a07311dc23c84c9143d40de23b9818916f0a8445b4ffda1ca4a7c9fb4fed8066007c01380312df53f3e28d80a90b2e66f27e3c0471f83) (q (ReplayFast.packedGroup 6 0x2a620a4c149006600c400f80272df60ab419c9141021a11f423d880e867300b450c810d10ca46cc51f42ad805a286408688190f5a4504138c86d146d052608684e9006253940a4802d021a00cc00f8027006208ac67d8a15143227f4b7d83b5264a67245114149ae7227f2016c339021a052451187b704e20ab400f80b909d611f401684e1262e0f2c1798a08867304341f28a08855b007c13880b90292043423e847b055a118422b8a2313fa1edc3ca84e900621fac40681672e710ab608683390f6e46cc51f82ad070228b21e1c10d08ee11ec5334381821a11dc23d8a6706710d6e992810c867305245114271821a052423b847b14461edc2e385608447321494641498292043411182710a590cde3d68a3684e31c9c08687e5051611f423d873f0f2a28cc3da87ad0f722ab45188a3714224eec4cb959e844728fc086847d08ee088c3da871d0d0e1b7c50f422384e20ab451692e9146e052423b84791462287c36285310446283419b891914661b542634337a5d228dc0a48a310d8a04344c789c50f0e28244fb833707ca2d8a111c27125d228dc0a48a310d8a1e74145810d0666104c73082231422111c4fb985f160e639a156d141021a218451b922d0dd109c6444810c843715f41f14149940a0524086852d147e0ce44448e1d228228dc50f88610dd628b4298877e82932814086847d08f24dcc4448e1d232a450451b821b029246ca10dca3f0fd221849ad8a631459052608687b90f6a387423e847926e614b473a93690e4e0ec41f28aa715262a44552919706ee09d43d5985924fd0436138810d003e009c0a4809904361b9c51b42aba2c65b348be42a9ad9e457a10dc2ab04e2043400f80270292026410d82a908ee11e4263875d055a0f3c1948a3702920434019801f089a272c13542ad8556086c086801f004e052404c82a90ba50aae086801f004e052404c821b07ae28ca138c10d003e009c0a4809904360f5c1548a3b10b201f41ad84770f3209c42d583810556458c8be83c30d7a1b7c156866716250f0e154847708f2131c3ae83c287af11f423b84790daa1acc3ae84c685570e0413986c3121e0aaa1e1c47908ee45bc8b1917d22f64b1c8bf4271821a007c01381490132086c154827114090e2ec3a8ef08653433c869869721710aa623b84790ec61da42634271870209c41e187c30436109c44a874b021a0c7c506922124d6052403e80330062007c01396fb14760254b7e8a2513de273447682a9047228cc04c84e908ee5acc518844701fa288c2e4838a84e31f0c10d8a1904e21af43b18329043509c6086801f004e052410d87c3013211f423b8479098e1d74359926b043605241c08a3b0f32216403e9731138a27344f188ed07ae09c415443d7843611dc086801f004e052404c8479098e1d743b483cf8472476c92a9257008632da1c5c5a70a6a491c8eb838b30550f0e086801f004e052410d809908ee11e444985311bc2131c35e85ab1432086c51d8381021a007c0138149012a28c41e18cc913fa03dc50843c3878621643cc87c7138e267c43f8a3f080639bc52d8a2313ee316407e8a108653216451b8a3b0f32043450283810f8e27144f1835b0066007c01380311102224c51f96fb065228042be9339142a282400f83cf07ae4a9a0a4ca3b029240e43b799a1143d174e0868a050d822ab498a8a308afb17542eb857d144916ae0868a048447088c95844638f3e0552226c7af003e009c04c80950dc64bc2223ca05142208f451843e38bb62802086ca3b14fe04342988a1e87570f04494431b86ca0dac16a41858af20494301410d8292061418d8a7b1102223c0868a7f0eba1da453c847d08f24dcc1ad83ab14120e34223846307c60bc400f803132fd111e22382f287570e3427084e9003e009c05c92db2012600c23180cf0c060d9c20984110c4a0b443e4825904aa23ec2ec8931150a2a1c2eb91a68637043453f81490eba1da453c847708f241b48389059209e4b1c837418594fe13842998a7913b105561bb96252e29043653f84e10a6629e423c8477021a024c266410d83ea29fc27081490eba1da42908a7908fa11e49b9835b09d2009c086838d111e2204226845907561f6c0678603063618940aa91a7030a2bec57985db150105561ad8a7914fe138408684e9029222043ed86030c4a1d742268027019e0c6c11381550ed2223c23e847926e611dc2d585d90ba62a722d5c3ab029211641c681f50a4206142d580ff0fe24c7417947f1952e2a4a3edc35b021a0e340a4845902aa220427584e90fee11f400f847b006239e49e687948afb11ec23c81250af91f26274803102d239e40b3462588f611e42ba415586b629fc0a4810d08b20554440876908f2007c23d86251d461f242ba82f315391f2627484e1039e180a312c149021a113422c83a68bb32bdc57d8af315f22adc57a8a810e5e1afc2ed927282ab29e40a48a7f0ed2043444783ab089a1d741ad949d02a90eae23e84770f2e1e643d086871629055627084e90292043444085630bfa1164447838d03ea29fc3b4852108fa11e49b9835b08ee06148d385ab02aa0eacc8592f88b5713a42e49243100e493a0aac4e908ee11ec0aa80ff0f7e173c2b04155829204341ad8459003e3a8c0aa88c6830b061452985d7149d06160c2814910b204d44e289cf13c6) (ReplayFast.packedGroup 6 0x2544a19892f114e121424192bd052a36746a2817d111215fc2d988030ea2376237cc2d332d62db2377d43302e2161c48c85b30fba1be214ad7ad129a24e494e8067332a30fc74995cb0f565872146c1ad0362559c7ff4133886259844cd968d041e0a5414686ef021e23140994919814a548a360c4ed0d824cfa489c0e33261243e17389650e49097e3f3859e803f007c12f490b803e3f3a47fc01f192523c600f8c9891db007c62748c7803e4712141c01f0505049e00f81269143007ca814893803e2d1208bc01f022d223e00f975e9113007c9644881803e2ca243ec01f333d21e600f942690a7007cc3f4845803e517a41fc01f26c91f9e00f87e69063007cac54817803e569a40ac01f2885203e00f94fe901b007ca874809803e511a3fbc01f23611cee00f873a8e87007c3a1425d803e0972279c01f09e503ae00f80ea84af007c12b4035803e00d23f8c4230fd717e422b47e99a4241f23f2d73912250b2e16584c3263602723edc2bd174d1f264d692a88f8f4f5cac2474b89fa1d2a3dcc9c30cc262e23dac3012b1d1ebe37888468f57590c17d934924fd1e9675e894c8f3b200c30b96b52c351e6632f98b90a4d1e1ebd588030c2e5ad23a5d5ff1d911c8e00f92c90e9e163c2c8866f2a091b8e3fa83ac8da31514b3f46c1a88a181a21dd5dd181a102cabf869900c256044e18951114e255444d843b060a0a8c47880852c1a1b2a359c4cf2f4d1a86abf82752d36098c1bf90788d1f10cc19346878ea24602334ce290ab606947b092f70e45088ebcf95b10f4e2622088c4f713865e7cad8957f129a25443d3864904e624e4453866913125fecb0489870222088a312c17f18cd100e08784028c071e342cf45dbb19e10cc9f945d9a6161d3c26745d3827202222e3c1832e7917160488f2a8b87467474845af837a141c0ba942a8b5745dc22e8e968a871bf49ac8f70838f15042a193f9038d15f63dd8f068a6b5dacb52977d0dba1b4464899928a5b0694ab580a70b26048a275c7ff09d61524296870f09ae137429494b30b5d14b64d393b725a22554c2b85ae89d758f432c98b92d71048e00f80e1009a51bc0b194d903e231bc08c8123279a2c5c08044e990be218c5f944e18b8617041fc449d835a06ec619909688fb019c28188d3000a50b223dd547132511e6bc78f8c88ef54ccb5c4461ae7a43242ce8bfe87730eec1dc8b4888af007c56f998f10a510061bd840113710cde27b83371385113614c8d770cbe35ba223c16d250e412a21fc43f02da4e8221fce191eed10ee60699492bf60454201c40b15b50faecc8918b05420a7485343ab86e20eaa1f1ccd1199e1b0463c43db80724ddc7ba43d78de623fc38643cf9a5e638a1e1d3cb06490e060bd90ac86b761d47a9433989ee5e7419bc93d09390a4690c90811ece49c4c3e923a84e300f4131421b8a4e30f4ad84203aa823e420aacd5f1b963594ccd8d4682930a44b4d410d86ea3802019c7a5169a579c404403183225542016c30100824e42013c3011a29007e01692e9004e007c50f4027878600b200fc47708f200b429884c7099201f437586bd070228dc5118033140a1e7400f874b063e4d8a00fc10d23661ee49b48835005a14c4018847708f2131c00f802709925b7c2e286d50dd61af46f083810ff22acc55e8abb151629741df86a080670e0401888a1228100c60168887021900b60168a190066007c01380312df60524086833910da0cda0a4d141021a0524406881728c50526086801f02924b6c05c83ed09d200cc23d802709c200c423c96fb0e4239f41568a3710b221e40aa8a1104365c543f583db138a1a445008603190a288cb9b907a82ab0524086801f01724b6c1568879147e00b450c83ed1cfa28dc42c8721006600c401396fb0f7203dc07f883113ee288c3ec83d72e5d0526086814902aa1eb41e78883228105560198031003e009cb7d802d14320c74086847d08ee28dc436914102aa28443dc876b0ee21a1c518899d0f36262a0aac02d143228dc1be886d021a5c544e8934f250a10ec5008a1507b627f410183bf087d0526138914102aa0524086847d08f2220c43c838106b64dcc1f1802d021a13a423d84e104360f6c116860301f20b2451b8a3f1402288c2268a24843700cc00f802700625bec51b8a3f142a086c5088a712e290f8e016810d07d603dc65f822d04b60f6c019801f004e00c4b7d8a37147e285410d8a3114661e6c35f8b5686b70f8c1c08271228204340a4847d08ee00cc00f802706b61ee407b8095080609a438e86870ede40e2201c10d0f72450443c888308fa11ec20187950fb22aa45448ab115462a941eb973286b70d6c223444d86fa258a223c2712282055423b801f09c200c423c8107027a40e4299876f0999100e23e84770e3a1a3a1f1c10d02920fb49ae43d7880627144f1821b107d09c601683d7143209c451643d7821a1eb41e742ad87da4daa0aac155055a0f3e19c8a2c855b4504156810d110628da156c155055a45041e79024855b1f0c15643cf829200b453d80f901ee28b450c8859021a0df40fe8a231422584c500879d138e0f6c4818a1507660d0a0aac10d0f5a055451b8a2d228200b44368a1882ab055408687b91421055608687ad146e043440a881910b21e5c0aa823905ee28221c0c02d14310ab6016810d2366))) (q (ReplayFast.packedGroup 6 0x36224dcc52132ee40944dc86191b7a175411c811093731484cbb851b0baa02a411c979d129e50cc08887ab0cee271445089b8938b4ffc0b584dd0de25d5c3fc85b31b0926e627b84711a9e24646c249ad863a020a099c1331c9d269e30e86131d6519a6053866893473774778499f8e9e3d4a4c8c6130a52525cc25498b8cae25ca088c03d02225a6a350c74b2f1600f43504133a98a04ca4c3ccdb010d1eaec3a87ab010d258e14b9660886b10b48c0843522bd257e1b18282923b029c38dc58d0a3613ca388c71b17f914e630e861324f113ae30e861321bd0b2e03084f7007a5e7419c894f129a24bc49c965b090a126c3d3895e852b201c0be871084eb665472941338266393c89d90250a7244dc89e8275052a13acb2b84c32f4e258c1658c5121d50b2eb2b84c32f4e258c32c82cb0c32457cb1f891d130e45e487a86f10fed258e2a486590c3213dc18e8529129e5d440b5978113160bba275c2cb09d6666c7d844ebb336186486084eb1f5a1d5c7d5429584ea44f481291370a720a544b18f5101225004c1c92b892c7258c787809121e1258e30c84f70a52255c4718955279611c47878fa702e2610c104851d22ad0a5681284f70986595c15a97a7052a456c4c58f00852b130cbd3854909ee1864294894f2866611c7604275a27a409489b853904ea0a524a1d567214d09d6812909304ea442a14ac94312c60a544c882951e05264604890e6852b199c14a494392c656444c889991e06186427b8529129a456c4a185810baa186429098a7133b18f45134943a22a43dc4a195ab03160384adb89a29333443ca6b8f029323258cac88991036a3e6a4c8d5910c3213dc294894f091e50cc4a6915b08e23e6c0b895190b0e24644c886f11331082602280692892501417c81ad064240f41044999808a3c0c4cc80b90346469a4ccc0a700d2146cb3e84f3035a17b42fc90c5073a2fa20dac47109ee1864294894f0b02255c471894d128e123c8ad81712a3206d4bf698452ec5265685a98751de9258e290838b2161197616f819104ed1156ccd8c3f035a258a13ac4f72a7e253494e96af1d2624e4033999501461864238829500860ce4bea961d0cba09d4946854d12ce16144ca84552a89265e03386192eb66654ccd81ad24ee559c807498f80ce1864bad9995333606b44b242b5898601a415a498b8aae52ac6ea498986b6444a4c0cef930ea42da29cc5391302433c6c490252f5a03744a78a83125e455496791111316649c4c491a8931718648ab90f10ebe13ac8ac4989a3aa43c24c0c53924891e1623f909908da132c5e44539a04a14e43c289811b05247640380512f4e12442a48659123a032a4c3d225299e59724c0c1f7212512760c580e1093925ae7c49567216907debd6894d253a3a4c49c977b04ea13dcad98951114e253ca199543036e06e403399950c3200ecaf0940d053607dca2749659f26559c86e49639faa559c8f74785a04a14e43c28d82918b201ca0947858a42424c3c288c519b63c22462c75b227d1e1606e90ea8d3f062c2b4c0e129b2205229cd025118a432c6de92471386019ccca803b014613dc4a68951253a24e44538e932d5e59a4bbd95b32bc209d414d85bf133225ac2b487850a72629c34f48c5a19623147a6852119b61d6c8a448c5918a36f2498d63d313a4212462d539257645da3e6c43131191eae66d8dda8107018401e955b2ef6020c69584848d43019cac2894d2b1e4a7435094f28def5e2c8a444ffa882590a22ac6f70d3d052601e8148826704ccbb98e4e852b5eb40219798826740940998295226e13fc22a88c51ced13fe81287ab0e9e45ec27f980d235113fe0be861909ee54fc4ab88e32d1a06b44a18f5109fe666c92688791fe11eae05390250c3213dc290874f219e133c49889632f4e54fc2a4894f12a250cc45396630b6205f48af92bb1b390a560999025226e0a543d587cd118b4fb472a47cd826644dc14a8e488f5744dc22ace391cba03746964295852a0bfe88593ed22750a568128295118a45ea14ad0250c3213dca9f894f28660a5417f916300a219d424a8549308e5b547d842ffa04a03746c1429589ee54fc4a794330c32434c85190b12182014433a8ef1092a598c2a490fb308e05f47c7923f2eaa4332099c13305fe0a543a78e9a852b4094bd6894f125e1c9c23f85210e9e433c2638043090a120c8bd82950f561f347a842ff82661d3c9224133a04a0bfc8a28e9b22f6598c86780dd2f5a255c4718955279646a44b2817d02650bfe22a82ff301a393a17fc45500fa409489b86192f5a25544ab93cb11c6260471c8e9f1cce0bfc72e4981a1d62596bd6895711c625549e590930f0e5eb44a7892f0086121424189650e963c224b2c2951ea91e1e30c96d521f63e84b46899b036a06b417c97c922710a36146926488ab1e1cb3184548f0f148423f84c9204a3a5c30c8bc70ec6191222ad02512ca5eb44a7894d12a224bc49c88a71302457c0be8d9322fe11543c3876323012606812852108fe13244b286190ec619142348cf5085b10c42164965a19645dc4b28951114e4af46c24965ab0a49224b1c57f0b0265348c580dd1b9d24c68b491e501ba369a494c6530069231686780dd1b1104ce30c96630266367206ed7ad01ba4aea3e6c0450f991eae86796630e4e1be430c97ad129e) (q (ReplayFast.packedGroup 6 0x2447a64083854a409404180cb0c32030429080bb05225d6cccd81ad2ace402a152d0250106032c3a7806709ee54fc61f999b129a06b494e89391d26572c17c86931f520646ab296cf3052138c2768ecb0e99032e06589d081b3165c38184f28107020c4cf8f0e81074094041861909ee03640c8925511124ffc937857f02d6152429141918a3a19f427b953f129e50cc336874f054a06448d542a5ac7a152430c80a702fa16c42bf84f30e0624c206cd0250106148415280d932ee0ad206cd0250c321c9c11c84f72a7e253c4a68951125e24e445382cb0eaa47d406c8dd6859702ec13a42a58e9e1d6c13ac521010e4772041c0831eba1d3c7ad4083810609d4cbc89d084eb020c29080cb0bb249a2065c74f248d020e290808305d24ae40654083a4d21d6c04140cb84721d3c6e491e5059618743a8926c8107021c8f3400382664094001808305ca0a946f78e970c323a7c8609665129e50cc13a8e451caa015c33e84c30926152406592131c8d09d68608e451caa1864b32894d253a53cc0d68e9312aa25ec03399b31a4a09d46ff957f0e5e484cbe28e471d96201c4398be917ee221c72d42a59bca394474f86192cca253494e94f3035a028c4a782a50afe019ccd98dff21861864b32894d253a13dcb5780a3129e0a942c289392866019ccca8e490672587434d8e470a9a032a172d0250d420b92395c70b14da032a172cf0f0146019c8a2861933660b94b32894f129a0a9494e857f29e606b4ab28fa685cb186403382e5201a5d6ccca81ad19c649ca350c4f7204a1a8433e8ca90a921cac03387ab0c3266cca9f894f2866032c3e690c10552481487d816b18a21dc4a718fac8f9b5b3cb6a8fc88f57019c05192492b0a563c4a7894d06020a9494e857f209653cc0d695632aca3eca395c67d1952152427b90251e9a18644dc953e8d431cac3d587cd22161864b32894d253a53cc0d680a3129e0a942bf8067218266cc3508997009e55943ed8f96932f55946a747cd8f9a1eaa3edc2db240a30ac36f87da930f3ee4ab3918c8f9b13dc8ad96cf22051eae39592490146270c4a7894d054a4a742bf904b29e606b4ab28fa28e573d34264c4f722b61156b678f0082235b3c79040838266000c0418e571caa04cc0018083204a3a5c6f78e590ece43047224083a04a04440418455099249ec7b390c11306463a264c5210d06455c7a890c121e2570ca8244558c3213dc33e9979017658f42a4953f129e50ccc2382c708aa4304ab190f288ab062476642c79bb63db48078061187e66540d6956724ed044608882c7204a02ec0da84f708e25eb44a6929d12723c440518067333630fccca8e932b9640140d6872b297e5592163c111204a02ec931987d1eb9044608882c701050b967b4999b03164032163d025017606d411182c705b63d4cccd8fc71f510b1e30c8f1121825d6cccd99891f6d088e30c8d472eb606b4ab38154836b265c7b641afa7fe062c76041118baa08e481280610106044405d84551e5d020e05d9246800704cc0d78e4f204a44dc041800309ee11c4bd6894f286644fcc2181b52cba43ecb648fa0836b456c8d38191834638ca001c7070c3211c4290800303221bccb328987129e443c4ce95d08323148411189cd0e0e13dc290808722da1f340da82e51fae06449fd4223a3e265dc6e940038e0e186423885212f5a253ca1982230de6261c887965d2ba2000caad969b02560a2cc1f90f684475eb44a888a7129a24e44a7892f0e0e186411c911501b314844d68086810744dc04180d9058e65e46e1867d19521524cbc93ff02d630b46df40d98106148403e80d92a6a455206cc9cf2279020e89b90250106036429080bb0f56477206cd0250c3208e427b84710a425eb44a7822301b213244f18659222227be01e97f493c74ffc4e2818b1f4d132608891ec8447261c88940d989ee4094bd6894f286601f430c823908e214849ff867702d6271411180d90ff25d5c3b186f10c8230ec2648ae6844704440c58fd08107148404180bb0f5647e2041c61904725eb44a7894d12a224bc49c88a704460c7404180bb23f1088ebd6894d12725dec11c852113de278c8fb803d09ee5a6c139822293c719dc4f149ef810e47e24f1d7ad129e186427b847127fe27144ecc18b1fe9274605d9268939f4ffc174867d19525184a0841af826606bc72749cd8122363227fc4f708e23eecc21919a835f06bc81284ff248a13fc27b915b2d9e5d544e6470b900e1c2c46249cd89ee11c48e198431f8913fe27f867d1952152489b86192f5a26e64a7943312e3032c34ed6cf21f513fe34e85210e0e13fc27b84712d9e5d543e6984322b63eea3e6d15b23351a762908707221a13fe4c18086835f26e40d782c78176495215ac0bb23e906be81281af0c3a18649238763249506be0d782c7056a360a0d7c51b015213dc81281af0cfa32a42a484ff248e54fc4a79433308e22847f944ff89ee14849ff816b226e54fca3d894d0ff224e4bab95b30dfe1d8c2b18645122d06be2ea84f7204a14844e691f923ce336ca9f916b129e25344ab957f286624e4471869d2b665b3cbaa897123563f54a4587cd308e06bc0d984fe939b19dc28d80a909ee11c4295894f221a27144508fcc938b50cc9ff816b1232161c37885b30ff25d5a4dcc9b90a4265dc2ea82390222) (ReplayFast.packedGroup 6 0x132c21d80d5178e03ec4468bb5179a07e43618084835f055409980030992148424b81f5032e06bc6dd8e330cb207dc4e18c0d2bf6253c4aa840b15064f2c44d8713100e457c6bd82a10d96249c19341f7829204cc0fa917d13866524afd8955129a254417d93cb253a229c6c594f30542045422d41afa1ce270c4a888a712aa4f2c03383370d32652460681151afa0a8404281f5071505560a480670006132427b8521092e06bc0aa931d204a1864a9f9995187e666c4a781ad12ca50cc541896b1b761cac87d82df034614ba0aac1af0292019c0608003099213dc2908497263a409430c953f332a30fcccd81f7129e06b421d8dbb0cb2126c0c581a31aa60a540aa449b8c325e0416f849b052a35ea24dc15519c6374221dcda52ace35520d7c1330292000c2648521092e06bc24d8d6b213e36ec32c843a8937019c4e199492bf6253c4aa894d12a20beca198a8327964a7445394f3035a126c8128619332a666c4b29063093a64b47c3449b822a07d46b484938542116e042838b88020c9a1add43315061caa0d7c4c905a604cc27b81af0a4e0ce64a888a7283a35e2111d53b1b2106be099814900061324290849713860a64ca495fb2e8a253c4aa894d05fa0bec47293cb11364a74a798115035e36ec32c80070d960c9c3cf8377112e240c1a183ab0762248c5bc41af899636a423695ec8293000c2648133035e02ec0a441af80ce04ccac0966309ee570c49690250c3254fc33e9995187e666c4aa894d035a4f2c4bd929d12723a4cae582f90d2606bc8af89870df645e428c87510e9a10d48c088352dd106be03395812cc60a64b3091a7220621e47cc414980ce56040268521092e270cafd833712aa253417c869312f64a7411180b7035e052484641af8a425d140d74223acc6019c0cb818b204a1864cca904b044506be02680b71afa052638f8dba826702b424b813282471d448ac40038a420524091800330ea3c2c09181af036b0a9481241af89920524091874b035e11fc2908497032e04f4b47845b04ed06bec3790948007048c0a480bb212a02b424b892d30de000a091c1b5024605240d784c909ee65d419c90250716124c0918521029206bc1ad438b8a420e2a19cc52108fe125c0cb813d04ee126c27b852130ea65d423f846d13023bdc4e187991686253c2d698c2836b048c2908149035e61d42648f0e824705240d784f70e96048c900892d204a54fc4a79433150624bcbd489830c32263c87d865f0e15048e033874b035e052427b892d204a1864a9f8c3f3336665419c894f129a06b43498a83125e4a74bd490932d9e409403395810a4261d426484f7024606d48ad910282475b3c81284f70a42048c0c58fa90f57456c7cc41239d260be402680b702461eac37884ed25aa55947d447ab8e9a211c76598291f49048e05384e30a32048c7d2474b829202b424b892d0005126eb47845b898e2412172c45b044906be27b8149125a125c812953f129e123c0568003125e5ea433e85210e9665dc9ff816b129a50cc49c861908e21eac0d7858712322714c2385b30fba19642428001000a0cdc24d82e52cbd1eae9ff816b0a4265dca9f894f125e123c30c81af138a516432c800509091d2e496902509ee54fc4a7892f2f52424a37cd40102d6082233ec4f72a7e253449c929d12aa25ec30c966300ce666ccca8e932d6e572c17c86930cfa4ffc0c5822393b23e947cc86fb0a321d443a682231f591a864a18f848cfb13dca9f894d1272572c349929d1d260be40339995333625544bd86192cc6427437d90970a321d4443c874d1f2a3e1c111c83510e5052605684f7092e4c7400181490446628c6c24223829202b424b931d000619f46638dca8293052418e80ad092e4c7400190250cfa13dc30c953f129e2534bfb9433150624bc49c82230cbe57a438584810002560419c849b0d321a8469e9201113d1a86a9f894d253a30fcac799952d5e06e4946830511e6259a111c0ad092e000c81284f72a7e5fdc6c54149815a125c98e8003204a19f429084c908fe132c27b808702921864a9f8bc7129e2534bfb9433150624bc49c82230cbe57a43c2870b09020004b678781110e126c69f885910fe2f3c61f8b2d17a1088e27b80ad092e000c81281492a7e5fdc29080871a8e088c03399951ba105266638521010e11fc6ca8d430e9605246e6469bb1b2543233ec4c9009a1a6ca6a84970a4211fc265867c8d3702b424b931d0006409427b953f129e24bcbd497f70d350b9634a82e48d3702ec6b4467d81761be2336c57f0f3917663058f4e8b0b021c78440e581ca169206cc51901b115362cb84f28a471bcca1243c5878a47aa264c0ad092e1af4099d31d0005035623484351769020e28d80d4800704cc00180831c9d0b2e17396aa832319142348435176d020e89b902501060b2c03399b30c3213dc8ad8529129a4a7449c8e9329e60be40d695cb0d260644c7042cb9306409489b80830596132427b915b2d9e43fa264c4f72a7e253ca1986190cfa58f42a4897089871484cbb8efe8413255c47189552796147410444938a4265dc26442cba26e409404182cb09ee456a165c70705950b9608a854c85971484b6782b5a1ee021c78042a580ce665427b8527129a4a748a1904b29e666247d141498e4e443487681491b090a4601e969c8197)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2447784135a492182c92841338006424c27b9890825b00fc30b8d008007000c72741158b02182cb5a9678815f02bc81241118542598207dc619204903760ce9768819b1e94b3c40cbb3223ed205fc0670f91000ea628002800f4f2c30989550a55000e264800301f6001c09980bf0196132400180fb000e04cc05f8983037102fe27b80bf2b86024490085c5263a4094a9f894f1e022a0ca1981151ea502fe05f931d204a5dcc8ea898321f613dca9f8951114e253c5419433022a426ca0e8d8a817f13dcbb980bf32ce4094a9f894f28664814900818b23ba43dc30c88c50b0e3e6a05fd7730a42125c265846d17924f8c8ee4007800e044498e80dd01765b3c096940102d645dc8d28497204a10c492389c3017e255c17c88e32892033428d81ad14b2522a096c00721da001c06e96cf21fa001c099931d204a36144e182a103ee255206ed92d263a4094003813322ee432c14c80dd2cc243f2088c00701f63d3206ed3cb12aa270a003c0fb0006132427b8133000e0444b6780bb01ba457c98e90252a7e253ca198a8321e6045630c872a81bb14842648007000603ec09981110176270c08a931d204a186406e86f90ef5037698e902501765b3c06e89c3129e2a0ca1986190529037698e90252d9e46ac4e1895711c618640be8431041e5a3408789552796362c150958301ba55fa08ac9c3129e2a0ca1980bb2d9e4c7481286191ea61cac7804111a1ce13dc05d8111125a5b3c81291dd22b643da088c0bb13862544453894f286613dc29084970996045430c811104ea456c87b8d7d0542629404285490256611c4a28f9a82233cbc8ad8110822b148481281971e0652f4b678b3b056a05dc7cd40dd825e04b2003c13301f6000c26480dd022a001cc9682ef2571001e27b8521092e36ec32c8007263a4094a9f83392111001e98e8007204904b634c81b4800f270c4a888a712aa226c9e5894f11ca2a0c27b800721a23464a5087131ad22014150957f010a1b2c19383210d3204d41ff97b9060d001e14c9661000e1b2c193879f06ee0d0c21c985c822b045487384f71e0624b4812940102d6062c0d1812d216e456c854412d8c32270c4aa93cb053259848d5820909fd045608a8223213d0456290849709960b4c2368bc916da0a8422640dda1d6132400180fb0266045406e909309ee4c74812953f12ae238c4aa93cb2cc60a64b3087871e450376b3180a70a42125c6dd931d204a4c640b5818b01ba422427b953f12a2229c4a794330c32148424b941d1aa2611c2a486b281bb13dca9f895711c62544453894d127225549e5894f091e186423880dd02920a84ac197df2ef602140028699025e04b40da90af1f0e318ca2c91a6836b1864218968d064a102ca1841499a7635b46a6984b123235d4378851b3241037627b953f129a251c4aa889b2796253ca1986190cb21c1c238829901ba5984c6886c71b3e354c34a8c630b0e611c8d385b30f4660dc2b286ee822b598c27b9319032e4094a9f90e7211a25549e582992cc243da07dc0fb022a0524cb381b4829304540a4813301f6019c001828d181a5604152931d204a06c4882818b1f450a9685991e924021d7c1e287b8822b03ec87680fb0266019c4e18c0d2b1e65244aa8951022a0bec9e588a7054a409449684931b090a3607d8149228d07de9e5966083734254a9d8d8482930134a6a80bb01f604cc0a4892d204a598c03384f72b0266542938955129a4f2c94e94f320960a340dc918310f23eca0dcd09521fa06de14c9660829305242648521092e06be6dd81558e3e4c0a0a4c0fb0006443207dc003029204cc07d815500ce56040d789c3181a6524afd8337129e06b42b1869328662a0c03581b7263a5b3c8128619332a666c39591a70372062c7cc41b9ad9e338c7cc41b785f2019c4969025332a666c7cd9829031603846198f79290e32c48f884e309da0db420e874c835f019c98e9025332a30fcccd81f682ab03ec09981490006132427b8155240206bc0db931d03124094ccd87aa836f270c4a78a83286630340d681552402019c98e90250c326654ccd896b0cc21c2c87b41afa402019c09995810292000c05384f70a4246ac8ee931d220a0624812816b2a7e665461f999b129a40140d6900f12721464b0e85630d8214643af84f30cda40420aac1af00ce560498e9025332a30fcccd84f72a7e253494e89392b961a4c0fb894f28662a0c30c872b1d260be40d68155130e1a84290928f0f5e43ba0aac4f72a7e253449c95cb0d32255444d93cb129e23940338c3f037206dc849866102aa1ee20fbc1ad03ee0b1e0c58fa883ef3ea4671914e835f019cac085212226270c60699492bf60cdc4a78955035a045420582f90d261a64a198a8311ca4f2c44d892d204a1864cca999b12d6198438586610e261c34378815522da211c8b3415585320c9c00386cb06fa380a07dc067026656040a480c10006132427b8521092e055407d996705b6409430c953f332a666c4a7894d28662a0c49c961d0ac606bc6dd97812d9e062c0fb82958e5643ea0fbc0a7058e401406c86850b2a244a0d7d967204a666c902818b1f3503ee0aa81330292019c00184c909ee06bc81286192a7e30fcccd96cf129e25344a89433150624e445395cb01f606247d4872b1f3103ee0d685212d9e019c24b9025332a) (q (ReplayFast.packedGroup 6 0x1e37f8d9b0d861f3405395c3008a001c0ae85c51ee664ec42982b31e1e06de0db81f71dea3afc77584f9132107de0218663246a0a64bfa893503ee469a159ced31dc20acc76f45c582ba1bfc6cd8f510d86001c0ae8edb09d665cc77844eb8c323d320dbcee92ff23c720aec6ff0f9a029c02295c31b361b0c0ae8f733276214c0f581b709d63b5c2e286ca8ddb237c46e848f253a5752365c0a710a6366c92645c590a6184c3a8843508d21712275c1b70d861bfc0ae8f730f9a029c42981eb008a64ec27e80072b8665d43a8843508d213ac2e281b103763e422e2c64318e1057637f8d9b036e05742e2924533363fc22e2c6ff1b3605748a286ff02ba366c43c924d036e5d0c2e2894c82bb06dc27e800702ba65d486584fd32ea666c7c746bbb3365d0c9d78f8482bb06dc27e80070dfe1bec3e680a71bda0114ae1851500de1b0c3d1887932ea149c4a6929d128e1aec86b861302b91aee00381b709fa1f3437f86fb014e37b42bf87a310f2149c4a699750c3217148d3817d0d761d4486f45c5836e18644a3929d0f9a21e43d186ff0df6029c6f680452b86145403786c302bb18f40ae41b78dfe366c361906d09fa001c3619975202d001e37f87cd000e1bb479540078dfe1bec3e680a71bda0114ae18d9b0d8617147b9993b10a6337c810800722d23f4c8cc91ed1dae05bc3098ebd11ba6132003c6fb014e37b466f8853008a64ec7b984fd0afe1b2c00381b13106253c4a6848f253a5504006814d02de43da003cfd1000e06da365c6fb014e37b466f95c322c517163e686ff1b361b0c37686cb0b8a479430c86ef1b323f4a377c6191b36570c8b485150df6051c3d188790f7246640dd817d291623844a997428b8b1b0c37f87cd0d961bb42e287a30ddd171636186ff0f9a1b2c37685c50ddf3f34ccd91d6836f3e240db8fba8b8b1f3443c86c30dfe1b2c37695c30e16255c47186ef216642d485485c5213d1bbe3e695c30d861bfc37686cb0df6029c6f680450a2a01bc37745e589fa06ec30985e48e175d0cb0f91e28ddf21e431e97eb0a5625544a693cb253a251c0ae91a7036e459a0aec4fd0afe029c37d81bb2bde179c17c88350ea21d3421a846918e2057449446ed814e01143ee86ee8d97029c0228847008a1bb4aa8816b0ea21f6c7bb86cb20a61c2c82a46ed814e01143768847a09e1f7625b8eae8ddb1f6c7bb86ef20a21bb406690528ddf1bec0538ded2b86366c0379747096e14f437786a28fb71bec0538ded2042534cbbf47cd8dfe366c36187cd1ee61f6c42387dd10fe3d4444393bd1d7d221e0b6962f270e1d441038663129e5ae477e487f80823b4c9cc8ee0908f1f6c43f47dd9bde1f6e72798fb0fb6442a3e6c6ff1b361f3444387dd108e3c2c020955d115e3bc47a8930f2469221e3e6887f8fb63caa423c7cd1bdd1f763e686c31db51f3637f8d9b0f9a1f7489b8fe5108d21ce02384ca908f5d0c4a7892f2fce38e23eec7cd0fb6475c27e8e770fba42c2416c65309611ee68f687b920051f7601f957c8fb71bfc6cd84b70b061d548e992b31fd51f3636190248d97366c0379747096e1a8c2c1853b0eaa1b2a3e4c36527091ee624e977e8b8b18642e247af8c3a184c90b47aba7e259823d2c0432fe91e8e02280308e97011cae3806a8d8724b436145458a8a167c2a082be8d8744a437f86c31c9e1d2c6cd8f511e564ef4778474b9c9e63ec3a547878cc65e7a10dc047027a5ab482481ad0a92086a3a5c6c322151cae2f984b08e1713f43088ebd2a791bfe2ba911a8df313f4cba46ef8b061b2e648999305a20d942bb46c78aea392a361c5752522446a360c4f909fa3ce2297c52f1a651aee40196b52af11ade44982d08d670b9cbe346a18fce4d4234dc58702ea574a34cc047277d1a560bb8e06865706ec195468d88d22daa33bc67705ce0c9401799148b8f072c2e3467d81c2060c9c2467383b226ca336c4390c36082a301c60d1d290f1637d9233078a1c922e2c1bb2d1916b6ab484948aeb000c894456585a62d922a6d7bf0a9915162cf86550a8a00d22a6d41b0b3e1e34346452f86ee0a6469144ff81c603842cf44f78356132e05580e1006913263f386031059127605594d309e5126ec44915e892f468c21a98af2065124e029810724c21a6a21dc43b1b01116e02692da887766448ba829d21410ddecc8827a826700f4a7e84848007000ca94813285b302ac070805705b20d3c22d98e90ce6568a1a1cd5902ea1aea19bc1751ab104ce0998d82813f027c0014325869e0664a974133864a10ec0b581331386253c541834306ee0cdc89b43779bf62eca19bc00309ee5db4812813d087605d40bf90fb026625147d04325a27a04cc192941f06850c96192843b000604cc1bb86b721f50c96099800308760c94886817b02ea05fc8128f9b066e43da22dd4ab2ad25f621bbd26f0abe155c9c48376889b652c977443b800613dc71043c58fce1d44416437d8332316c1a7813d31510dde341890e86870c948854339898e5f5a19bc13d12890c96a938002860f1574a4842df980e5f64a55986a856b00ac0618264854b0b9c9c6429581b21e52146c555033650f213acd2501ea3792111c5873191083e00d962084131bfc2a641c38dfa25820dcc5410ae906d618288db0385068e2c884f2833b3bcc0488d728293) (ReplayFast.packedGroup 6 0x1d44b248755002a4254844999105c640542ed901c85c7186421a93f4819b033400a80071ad103363a780cd018e4c0c00a82e321290a3e218828e85c7031c1718357019a00541ac83132cf24332189c955129a4f2c94e9097062658647c143138ea20c4a1abc015018e4c741c182e3214666441ab43838c16186480d43578fba14aa066c007002a1d5486780cd21664294cb590d7007a302c27c8ef3036f1f7429340cd8f92031c00a8755036e4c7406643139dd23bac1898efc819b4c64b6a8ed3203605ac0668f76836f433c30c96d506ae06dc01e8c0b0d750d5e84f90a933221eaa189d9910d1d005606396630029091e4118794802b005400385751afe031c00a8575223a43e43aa90e9052e091c98e9024851f184c9fa4247886218649fa4015802a1d54003874f1b0a365c6c98dc10532176c1474235a30205dc3ce40cb83b221343004015818e029c9fc8755002a19541c1859501b2145400386fb08b61b8c065866f32da24c4c4e82d30d5a64343a88721004a08d4cb095f50bea17ac3a682f906260d8420983570f4610244ee8197235e4604604832111ea091a065c007018e029c9fc857f0eaa005432a87510e9e032c331440988d22da45bc8b6b16e20fae43583b7235d032ecc8996b053a032c24d918102ee1e7478f43838ea2031c395996d32c2058431d80a70a2a4fe400a84c9000e1d5416980510caa0e0c02c83eb08125b0c965440985a6221c385996a87d7506c3f7815512610e0e28a84c90e4e15143ec87ef0fea14ac4a68951253a229c1f5829d259652ec6448c9f193a326c02e805f0706102442d883c87d7221ccc887cd07d5221e64f8c9d1936216c8ac472b8caa00543aa80070ea21d3c331996b053a1c2e065849b02ee1c2a331c03b0e563154b4e86631e1d19563e480c7014e1954631890b27f201d44988c112be9151628a854490ff4f4c3058a588f93001c3a795990e82298232ac0c7263a013405380150ca91c2ecc8996b07d6126c38591808cab01d428a80d113e2171432a88c68f47664414e90f0802b031c00a8359814e4fe437d818b226210042af871f25da0d64356802532190d66028859b0b3a166449884ff2bea0b243e48f24802b1d3c3a880c7014e4fe43aa800706b200543d1872ba2224434ba28f331e2e176c79040158b32051c00a8401809a3f0200ac2d300761c843958663002a66bc43f40158076005414b8b792d3a3c9c4018f6a86b3031c05393f90a2a221c03a84010b3616742cc84ff009a4f341ac86532961221e06380a727f2001c3a78c1525d921feb4e8f5a8f47664414e91688e57315414e8c55332265ac00acf1f002a462a200c15713e107e60fc84008ddf4bb49fc46c796fe2e041d98b8286ef1d04395433d89a22db2063c0c72251044e2f99358818f044c71c8113000e35c408980c7067a00e4c288ef0867b02a442980392a4a13e484b4123886618449fa41138246044c37741238e9e044c003812331e23502091c0c7000e044c0548853111216442c781231b9e4ef46d2866f1ec1044e08986c70e9e0ddc19e80c7022613e47b9803b1caa0a743a8887f1da2254445387a290ff37e44518e1286ef001c089833d2d620ddc3a88e5d1d423b443eec955279655cc190433d8226031c003875505a60ddc50188531d31044e3a78113024713e4c484113867a031c003857502261d5416987dd02460a7450188531e725b748b84123a2e6048c79d47dd8aea02a444488530b22163c8e6866f1b75044e063875502250cf63ee833c8f9b3ed4b0c8f1e867b1d3c0638755000e0cf4169887f053a280c42993d10f9921fe43f8a03052e43c243fc8532499044e003887f277a044a43fc47f10a6211e2688a1c82270fac089433d867a1f7627c87cd8076549219ec0c70eaa1d3c054885307d60cf492680750a2a1f3432c8f6122ce51fc9f0433d8152214c9de81138076462cac48113260e22ccaf1812b001e4f2c4748549047e1d4419e92752c2a0c9c21991a68f9b4bec98245478b1a1e542b786a30a8e154c2684687929e081cb1743058ea218ea063c0c721250a6e01c9850818f031c89b428f8ea2371a063c0c7000e360a063c6871c9e031cba2829b0c2e1d447ab40c78e9e031c3058e4f0d0e00fc6808f50826304c44648304818f393c34380c70e9e3d4402d930722f5048e14b805b2609031e06386170e9e048a063c6ff0d0e393c39387cd03ea44eccb2831d30023c0c01f84fd00b658ecb0d894f129a2544103929d114e640406280c72bc2043c205828f03691f3637f86871c9e60043ee99651e061f3481047dd9e1e40ac3e6c9372c351a1e343860b09f233847274687800e1a1c3e6874f1b811f3637f8e4f0d0e5ac489c874f0f9917ee2fd84b08f9b27c40d680752fc643c47d382970fb91a1e37f8e4f0f9a185cb58959905f24f8434347dd82ea1f6e2c38ca28f9b0a6c72745e38ac6178a3dcc74109611e8eaf08de48e17200c08a46ef800e34b2365c57524110a6ecbd95888477016c1c0401588de00ec02d80a30c1659e4aa4894f12a206fc0e0892f114e596c24295e10a960a6c147823b00291b0e98896328567306cae241f7807e07dcac44007800e0acc37f45c597b2033a159cd9b00d21474054940b25de4fe42f995f5130a12c20fbc8af261e48d489d4007800e44a20aecf71046d))) (q (ReplayFast.packedGroup 6 0x106c2118755000e014c3a88469323a031cb9c8033260219145a38b3918021952019c41b08460d84003875104721c1c13386450fae1c841bb8032818f106c211846901c207740f181090f6219040b096c103e101e637d8755000e014c035806f25361d4423485db02d606ac05580e110e6431c0d780f900f21fdc32080c704ae61b422d92f90f6e0ea4be8981a818f152494d826725f2058439083a90d821aea03cc00700d61bec21b85da80d71d440038755323a01ac1aa834b268e031c010807905aa50d49fc92ed0dc606ac1fd841f0289031e3a8806b268e001c1aa8755323a031c6258493028a06ac07780ff01565aec00f83a50f2a51a408e414588d2058c0a244938eaa031c625875100d64d1c0038355323a1bec20d841f07f610de0d59831015637b21fdc46903ba5ce459c8b43165e2d1c59984350d8a0c7c81d41dd81c24bb40b340c7800e01ac02980c70496095426587e4818f1d440359347000e0d2c3aa8053323a031c0ee81ab01de03dc05590c7003e0db491b811c83bb11a4153973d028b5ce459c8b43165e2d1c21a86c52055031e3a89347000e0d2c3aa80530a2a1bec06381ab306203bc0559359218e5eec1ab40c7800e0d2c0898751323a031c0a281e92e72037c4fc801f0fc905161a5835508d2014c05580e125da431c00f94e502ce0db476581dd0c820ddc5988145002a60742a241458c822e2a063c34b0226468c8d78c2f07f607a4b9c836b1682051406343fba34646bc617834b06aa11a402980ab01c24bb4863816706da3b2c0ee86413221044e28a959901a21d04bde406b8eaa1d4423480070a2a01ac62581130046008403c932116064fe4249952f0356191443c859d02b2115c0b086cb03e364448d741138eaa01ac62580070ea2647437d811313e207c40d580ab01c2095c3fb811d8c8204721bbc8712f4107c623482a72e7a5ce459c8b35166e125c1d981f0854f0ea41d3878902c703840b141f1a2be11a4b9e9739167210d476a8d61208a5b7470d41138eaa01ac18d8c4b0df6044c0f887f703d1044e28a86fb015256643a084b102262982035c00700a61d543a8846904721bec133826b289a1c84017802b04624fe403583fb054e06ac0ac81470fee1a34320904322be46bc5db8ba9173e2f9c21b833f2e4e5c42153c36106d2180c003406ba7f21d44003991d06ee1c2c322806b09a249bc2af956925da03640d59739054d01ae00386450eaa11a428a86fb261601ac0d581590fee1a34347c68f234501ae43e973d00d51c2e8e398312fd231221bbc515019e0ddcacc4617a4b2185c92246cb82c239ec36046c783a61b2c36386ba8d972034c3286ba8d831b046758cf28d831b041e083bb19d91b0667283b719cd1aee8d191a709f230b47108e688d2b469c8d7861132211a3e8d391af0c222f1a346cba30f8a0edc1e08b9a8cdf43ec5da8bab179d16f62de91a28cd3132c01a973913f1198e59a83b9166d176e94d866330da01bc02985da8cc7014c135802f04620404a4394388beb46bc1c185f480672cd459b8b491672309c3ef80328cab59448d7460380a60b54135802f2aed0e0e30183831d55180e0bf8173200117d66138c23184230941fe8c1e8bb7037c09081392fd204a2035c0532e7217d42ed806a8beb5fa41b685dba90e544a2decdaf0d2a3a2a21dc7770875151674586031d19058e976816289930e3c04a449b8afa0d5a22dd80f025110ee2c18f4888131edcc07438382ee384a1acc053218e01ae1b69435024212ac03584d086af134425542c9b01e1a8a0d7d6392d06515a091ce23270e414a063d7bb286a1a8a00ad2290fd1001e3a780c72cc61d540638015000e10ec169931d0ea2125c34640158e9e15d4164908f0592031c00a857502461bec175938d0cb2583c02880370ea2029c429988b204a1ebc9d3910682470b2400385751afe001c2ba80c7002a0b243aa80a710a600ec1ab86c1035e448414e81230d8245c47d788a31e3106be2ba82c9018e029c00a885306ae1b0401d80070eaa164c0c99121053a0d64091d975223e06bc2ba919102461d448e84359a2e23c64b3595e1204a229c9e189511da246021abc0070aea031c00a82c906ae13e41ac99750e46441a1acc575059244821abc0c7002a0b2405388530d950b263a780c72cc6001c1ac8d69018e029c37d80152f36001c3aa838306b20b4c429908933220b2420484f906ae3e2477695ff2c310d5ecc88356881342d41488ef487070d640038d6906b2031c05380150eaa214c8449991212e13e43aa908900ea14542938955279665c49774359818e598c20480c7014e0054003875506b20b4c4298d7b1b120a64164875105320e0c6d281231b55102600383590eaa364a1c1d97509f2361a164c0c7014e4fe437d80152f361d5437185150b1e164442980510cde12543a885590b7a2e1c2dd897308121ab4c8680252bea0b242f985770e8608a41b298b70e990d6606380150cd2001c3aa82d306b20a7419e4359800e1d5416990f1052e0cf200ac0c72cc60052171c8230e49033642d839c802b15d400a80cd211d08d63fa83a8819b1d3c00a80071ad2005484a801505c6031c066875504690d5e01e969d1dcd08d605393f910f215fc3a882353322422c2ed90d4862700f46054235a2be3ba411a8f8485c700540038d69019a) (q (ReplayFast.packedGroup 6 0x1294337426f84aa093c9a3801f2df628bc5018a35144228e4362934104dd092e0378095049609540ad80348443095c0198221042a001c00e80ff24de03bc3a8934706960d540fa991d0df60c14a34923709a2160c1b68795109a165c14a8dec86272ebc5f983b717790afe15382bbaf4213a4c898bbc854f45645c88b650d8a2e3214ac9ff146a28844fa93791a11095e3aa87510066001c00e834b052a095c1824295844e5c7c117425786960d54029991d2aae095c011802102064fe406c92cc84af1d44c8e86fb03b2089403583cd03de1e520f9cbf516be17845ef41f196f2153c5bb41e9966e2d1c5a483fd1671078e66a8cd310d232d20c8c06f032107669d281d903a607bc1b687950ade0afa0e2d1a31e46399cc7d91928323145439f92e50961031e211845680d714542b7859509621cfc303401d80661d44003801d253604f40c8806b0e42071497c8e7a80d701ac3a8801d260201bc019945503220a2c063800700a604f4a8887552536078c0e292f9075a07ccc5d8751000e647428a86fb03d239d4109874d01161b6c0f841f38c120854110863b109a109417c868d2346457c8d7852b2f42255427483c283c70074037803328aa01ac3a893010322031c003813d2536001c3a8991d0a2a1bec0f198bb03d239d410984110e9a1b6c06581f188920584c3891a683d308b4577842300f1078e00380532a2207d4c8e8707044218ec0f180f125f2095c1d68a35142e284c1fe8a3883c7041c3e0946900520a520c8c06b0516031c00380530066007409e95110df61d5494d81f5073e54bc082802f04da1c846f686e325f213fc2ea81d9044a089c21386090bd606442de93f50b5245da0c8cb35166e2c8459f83b90f0501ae019806b003905168d191af1a36044a063c00700a600cc00e813d2a221d5403787510bb60e9c0b5806b058261b423296830a92031c363822c818f0854484863a80d701bc69b401d80661d443aa8007003a01ac62580c7043a588cba9800700a61d540358c4b04d600ac13393f900660074063821d2c4614f42a486fb0826145420b874d0ea24e54109991d0e42060c37183690aea0644065859703d1031e3aa806b0a2a001c625944d0ea200cc029801d04d6099c390818300564fe4371990702d61a340f8915f018e03e411684232ea601e2063d1a300a609ac017926f020e1ddc0a292f303c501ae019801d030605ac3aa800700a61d4428a83a700d6031c98689f103e608b40f895a304da07140159753078a134425686a30e7e102434691af2f4213a45da41f18ea21c8434681f083e7001c07c926f087507c63aa915f2346001cc8e86fb0c12051493795690c7607be2cb9894828b14ac4a78207016639b46948e630626379a063c06b006600740c1800700a60e9c37d87550ea2647428a857504ce09aca268721005e00ac11893f91e92588c2a4853d0576031c9ca846506ca0e440a2874d0322036430081e9aad212840f486ab03c64424af18e4c83d346bcc38922703c7185c8558bc8832306440eec1610d5506462bb816108922f6c5f28b9f0ada2c920a2c5150e7e1b3c25840c7845a5d4c1cc836d246e18ea035c033003a060c00383a70ea21d5410a8213042201ac18d80c703e65c843a880530a2a0514ad1826d038a00ac0ac80790fce39ea0acc5150e7e17ea0a2c7510df61c8403c868d0bf246bc0f78dec818f00740198213042a001c02987510eaa1454054807525de03443a087451606031c1e28a60818f1c8403cc68d018d01ae1088213042a060c0038053074e1d4428a826704d6588c390802b27f21a348d787eb2ea60dda00ec6fb0eaa001c02980330ea21454035807906d2312c133826b0e4200bc015801d02024fe429e96f5028a1b8c0ac841716c6104c3a681910c0212840ee8bcf179a216c5e841dda35e0e0c33141918aee058422486b51681056634690fa828b555c23097b080f301ac37d8755000e014c0198751323a1454153807904da09ac390930d1b620894990843b0d6209e493795690c761d343f7989480f3014c0178231250101ae0198751000e014c3aa806b1896108c20d841503b2099c1358721005e0074346810123460864b7a869480d7001cbf4875500a600cc3a8806b074e59bc136826b0e424c34b9080072fd201ac0fa87510e0e17d403c81f327664fe42fc85ed06ed01e628a80752b321d045a784b1020a656c117406b80a602ac07090c70b4900ce003805300d601bc0198079035603dc439824b012901e603c80070ea200cc1aa875508d264740a281632e722ce421a9024828b4d1c1aa841b03ba051412a87e4828b106c20f83fa80f3001c035806f00660d2c0298079035603dc439824b2255044e63b8e411a26217c67e40798a2a01ac3a88033268e001c1a5835525361d54c8e807902265ce40a289f930da037c1ac4113800e4a6c03c9739069601bc029811303d227e434c824b118d01e61a5805301560384863836d2c6e61ca019c7550ea2001c029991d04721bec03c836100661f5c0f181ab015606440ac8dec832306ac32284692f8a0584b608191207d078e322846903c65ce45a18b3516722d045a383710f520d1443683e883c7191423480e12e7a058c619810102123b2c3db816119220ddc0c8844920fd00ce37d8437006504763469301018f0ddc8d7403380f2) (ReplayFast.packedGroup 6 0x11140f486fb0112048cc368ded03a600a491b41e9888a099209dc00703d2099c38e86fb00de048c6f6802904b60b9c1fc83f1043e085491b806b0275099e17386fb024637b4015965883d3001c173991d0d02012428a86fb03d2096c158871d02b2048c1f8967f0ce62c64b398b3c83d30b9c37d8123056a37b20f1c007003a1d44340801b02c61f440f4863b000e0124037875104ce09340b081e303ba00a4b7d41e3800e0b9c3a8816104b61114044871d07621c9c10c868125360f440f14267888a001c132c04900de0b9c044809481974fe43fa80ca83d31c74003801d05ce0d3c0cc83f8838b0124c8e868103d20d3c173826507e200ac1d787f527f1058e97382c1068e11440a18398827759fc1d0986c811304ec04496852479006e00e801b038a1bec00382e70e4a204c411991d0f2a16540b141c58036001c34184d1143a048c9fc41598a2a15bc2ca85ff1bda17f401081588247165475d4077871a1aca00dc7510c761d5403b8007003a0b9c3a885150df6006c392881307c24c8c134826680371c74003801d05ce1d4403b86810d061d5428a86fb024607149fc8b53069e006c134c38d024d048e003801d0ea201dc3408b59076208e439383d107be048c9fc8b5302c208665f48ba90d560e72091ca350246118c50741c580520d3c1374123a68228e203bc7510c761d5410c8007003a0b9c37d81230e4a204c03b81638df6001c6f6802b18b5048e38e8122802b00549189066824700740038123009e5dd2091c007003a0b9c10c81c504d21d44341865902460d3c1f887f502c60eba091c34f07f20fc40b581990fea2c740f5859f0a821124091923924ce3acc15991f284d3001c00e82e704af1bec125ca071bd90866003801d05ce647437d80ab27f2166c2ce92ed2cfe0b8a0e2c755000e007417387510df6086439288231026071412593f900ef167c2a0853d24de134403b4253986a21c4c88886d17e901de35180172b4601dc5fc834718964f12125c019005629cc1348c4b2b19086638e8218843b1854306905e8433001c34184d1179e2f1c4358bb484271874690861120e907169a3939b04cd058e20d8310824f312c18d82d5251609e43a640e38c42184cc40401d800e02ec00e40cb80de012401a86d127f1026e037804901361a8c126812730d90076071806f000e012400e81630196174c12d80948197038c0b1851500de001c024801d0d021a0c3aa991d0df61d4438e8469027a03d469b97dd28aa2eb49ad8e7508ca4e543a684110db6032c0b098710389078e0248bac82c7038c0378007009200740b1825b04a6025469b80f701da19a20b1c51501c601bc0038049003a1a04341991d02c6084c3a8871d323207a40d5813d03c600a4083980f09621cfc0ec41e38ea2078a109c04904b2094469b84f682c7038c003801d0d021a0cc8e87510e3e1c740f48a5f0fa2058cb9c89f903c707740ec4163800e012409e8bac81c71d543a880e308d24c3400e89010e3a1c7c00386810d06647428a86fb03d2058c9ca824b043a084c0f1834b08ca62dc20b874d140e0d6442241e3800e014c341991d0a2a099408380250056126c9fc87f501b21fbc12b814482c74c3400d834b079a119420b80fd22be46bc59881f1056e0a841a18d2881fb2aac598401b803609ba071c01d01c61c7c0038681323a07a40d580fd069603dc0778a070ea24d1c00e800703ea647434081e90e3a1c7c37d870727f22114371943503c6213431d830481fb001cc8e801d0d0207a438e871f02c6007400380530e3a1c7c3a891af01fa00ac9ba82650dca28d207ec75501c606ac0fa801d000e014c38e871f0ea21a04c8e870727f203f4012826518961b9437181e309462b7a07ec01d27f2038c0d581f5000e1c7438f87510d061c1c37199190a2a078c39f97cc81c7007438e871f0ea2001c340991d0e0e07a407e802901c64fe4b3f87f50fde08649a382a703ea078a10cc01b0dca076207ec007323a007434081e90e3a1c7c3a886830eaa09bc9a380fd04322cc476582bb070503f638e8751235e4ecc38e8751235e0aec003871f0d0264749fc84a30c7603f2153d739166109be029810909a254bc2c1932104ca009416441298ae204a212bcb9316fe0eec5c0424b81de006a110ca13141e0eec51c401b8036614a10ccb3117020ed45c141e981561bba0f1c2bb235e0c4c5c18b9307fa2e020ecc2bb03b1077603785150e7e1d0c25841d9a35e058e5c196f91725056e2248344828b46bc23386aa81fb46bc23381e280671c843508266803b1d5428a800700a61d44019801d06aa0d2c9a3815b01ee04dc07e813d24de13442c18f4905aa0514390935104d200ac3f3414583ea001cc8e86fb0e0e058c11584230836073415d8145070607a20b1c2190c76058ca34884d0f2a0aec0f79181235e0e0c20c8b3316720c7c597415b8ea2007428a815b26a2030c3f3415b8ea200749a3800706960d5401980530eaa647428a86fb04ae03bc07f818324de092c110826f02b65f4486382d517f20d5c0ec821308ca105c4d981dd054d076628a997d045a0764b968423057d09be0038053003a095c077824b044203fc01981830ea24d1c1a585150df609bc010943527f262ec37183050426105c3a68359894e1124300834582c21aac9294305b176145411684230e9a)))) (q (q (ReplayFast.packedGroup 6 0x5fc0bb8e0480d703bc10740078aea001c88d402b9cca3ef40ba91a0803b0b046ae880c803703cc1074019841e54ba00acb9109e22e4a003c74f002a006c42980070032204441080290b1a647437d879528ca17040ac40198ea2005400d88530152001c3aa80a7003a28e400c929b00d64a8c50b8a3510d200ac24b84351dca38acc7d905480570b9c503401d802a001c00d801900de3dccbee875114364ec43aa846501ed006e3aa85150032001c0248015323a1bec00d801d1042206c408882707961e54234802900561c74390826d026e066c049401d80361d5400e875100d700640038015323a1bec393846907620b9c1528681323225cc9fc802b2dca28e451a846b2746104451e80cd142500763a8800700320124037801500361d5400e93f9005201ac9a597dd261211941b48417082a01dc5b19395012a520c0448255073d02263238aaf234e46bc0f9885b147101de03797dd08ca105c984934b0b9e17240a280ff044101ae173844501120c9200ec01b0eaa0064037800700920054c8e86fb0b22163c4b9967f054a1c94984801d16c616e4b008094803b001c00a8019003601bc2c8858f2cfe4c243aa86fb054a5f7423283690aee10545a980f519424a6c224801d1d6647cc03b9238803b1aac00e912c80371d5400a8f730036032c035881b0116006400a806b1042001cc8e88110f2a032c01480490519024e2aa810280d71d44065801b01ce450400392a309de01ac00c80150a2a2b5c0c8873f2d46024c0cd822481cf032c0038019003613bc03580e700560124061826a80d71d54035801481cf032c00d871f000e1a043e7801900de00547b98d3704b6039c65293b3235d039e94481d88197006c28a8019000e00547b9991d0df60f2c6f6875103ba039c2c8858f2cfe1c9437189730c86032c12a811c8197190c37180cb06aa01e2073c0150df6145400c806f000e64741e58ded0b22163cb3f87250ea225cc02497dd0fae039c12a801f01da0252073c0150aba1f02065c5910b1e59fc02493470fae5d4c135836306c206ba03bd8fb1ec900763088e991e9e63ec8ec401b800e0054c8e86fb05ce0a9434080ca8033006c00a801d10a61d54010802b003200a4003991d0df601dc073934b03de151c340875118be11a450d846481cf1d449d880e680371d4400a801d10a6001c00d8dfb108d006e3aa801b002a00744298a17086a001c03b8021005600a47b9991d0df6151c0f783a718961f3c4238123320903de42993b10c56286c51483a71426285c51c875107d501de00a801d10a600840148007323a20844088546803b1d440038015003a01dc073c6fb0eaa11a4152868105ce6474065c97304ad01de3a88755003a00547b98007323a145437d801b00ee0f2c045ceb113fe285c21a97191eee06f48144077800e00547b9801b0eaa0074c8e806b12e61b8c6fd864309a21a3c1aa868c80d73dcc9fc88891d6228e450b89ff086a3ddc9bf8bef02e60f041db89f9141e284c9a380f701fe4a2414a401b802a001cc8e86fb054a1a0c340801a803b00740358721002a00743a880772612001c3aa86fb054a4c3428a808b0f1a1e246fd932309a2032c2328369082a15dc255944d0f7e2f445aa8bcf179a2f0c5e2885b1659022e00e86fb002a001c3aa82a50ea201dc986806b323a25cc9fc941f033600849b684d10ba237dc3518369191d01de003801d00d600547b986fb054a1d440fa807710424cbc045407780ee0d8400a801d0ea21f5c0038755189601ac37d82a503ea3dcc38381230f1237ec1d684d101cd048e00380151ee664744b9808b27f24a24b828ad71416280c50b831f230101de003801d00d600547b986fb054a1d543a881f5323a1454091825506364c0403b84ef0b1e25cc56f83cb0aee37ec3e0812709a216e4b1693b480ef3dcc1d3870700ed048e003801d00d600547b986fb054a0e9c3a881f50a2a1c1c04588211bf6134406587d701cf2e945da8bcf07fa2f32065c78d06ca0d342bb944d0955022e0038015323a1c1c4b987cf00ef4fe451a8a13142e0ff43908a3880d7001c00a86fb323a14543928a070795007600386810d060054c8e801b8df6134450e89731bd90056003991d003a0b9c00d806f01961d4409d80150c8a039c03b82cb057a11ac20b84150246022c035824681cf001c3a886450a2a6474073884d024604a43ca856f2db104a6173835110460fc420d808a81cf001c3a8864502b60b04173844b0a2a01bcc8e836d0ae60d04255809302c6208c40987950b2a039c09481910bf9058ebe8970682b70b2c0034015800e00743a8813b002a19041738b8a8277001c00d801d01960df2091c6fb10260e840f740cb803a032c00382e70df6048c12540cb8276001c00d8681003a1d441d887270c82032c5ac801502b60af4160816308d5056e003801d0ea204ec00a868101962d6432083b10e4e056c0b1c411082e1c7410c4015802a084c10e91b520c1056e003801b00921d44065813b00de1d54264846a8197007409d801b02b61d4432081610e3a001c173824d04b60fc455080ca82b71c74003801d05ce006c09d875102c605843208aa130921454003801d0ea2006c0ee92e7009204ec320991d0df610641d0841b0e9a59fc0e3815a82c71c740e280068277001c00d801d05ce1d440b181e30276) (q (ReplayFast.packedGroup 6 0x6841be413b81da083a00ed31d003904de00191ca803b007409b9599077227c40e480070275072628b806901521dec3a0873d096217cc6f6413b80d2145cc839599293a601a09bc01d082a0ce400e413589fa59e42c081371299007600e910a825b184409d412180c602c2013d29f29cd007689b8135033204f40239129025a0b24037801d082212f436b8120803b44a4096813d026a007410e800714d237bc0cc840f2cee149caa38a69027a086c0e481ad045218c401399751bfa0bdc9ec8e3c8393539c1d6401d826a066409e804703920c941a78029005e04145d687b70f766454107801d088a0fcc20d9952839304b409a8199027a011c894825d039207340378411097a62d4090d6a3095e144c0908e8f158e040a12ece3f04ba13f42128df484bb605cbcf41cd80063a146f58e87049a38d20e4c0031b361d5c7428deb1d1238d427e86671a3104b68948003026a04f402081cd000e087412e8763039204b479a41c9827a011c20884bd05721b5c0e4412da42204b485c425d827a0874003834c843b19dc40e840e839b04d40cc813d008e44a410e877b039a0d3c1628bad0cf600620e6c77b008204f4023825d082212f4c5a82b903935a8c28981cd03920ed212ec003131a097210ed129026a066409e83df043a3d444e08f52843b010427e821d069e57cc08243df800601f435e8d9b0eae36d41f5825c843b13f4020821d081104d67279129026a001c89743d1ab0a3d521a6c041032a0eb217bce430602378a013cead004e3ada13ac2f708da352209ac13d008e44a40018275069a481c6cd84bd06a2104436b92472d4613d428983df0082581c9d588b3026a0f442ef43df87f637c21e8c667026a018c779434d84ea04f4023912907a201bc6cd84bd06a210444db86d70cfa5a8c25785131d1e4e140b583df1cce0d3474e43df80820ed40e6434d900e0d3408a8e9887a344a4001919f04ba0b241a6c17f100e106213ac275248e0f7c7284275882e1dec894807d04ea108c8d5427587a2201c20f834d04e9107e0bf841e882f44dc89483d1213210dc4038416886f4264870834d084b56446f14423a3522704733441f900e10641a68dee883301049f78e20882f2264ac88e30843b08749d5441580d2011c09e96de8827144cb514411808e04f460c440f8f02001c3bf40639166018c455421da1320874870440d8cbe4e9a204d0d10df249521fec4f90c22338209dc13b0a510fee71d824d1d510d3627e834c87d7010467843e980063cd21f0c24b227d0f7e4e0924487a33a74c7d8f52879b11bcad78587287e039a1e5c6671f1d061e0c3822a874304f41d043c58006481a1e1c0031d0d0ef60019120877700fc05a43b980d212f4c0443b789fa36ca0e4c13d008e07220e6c00324123d3c928835118320c04b5e90cc839346f4a8881cd0392110a1dac4f90c16338436143ad9eaa495c37c90d2804f3a946f980271c190e9eae7958485eb5454059425184a258f2064c5070c1e1604b2e80c912da1bcccc140c983761604b2e817d12da25d494e89473306238ca1796af0192179c37a820b00ca569420682f484ef065c09e890504ed0e966cd917e87430664117439f89c623ba1ced77f096e012cca085c309ce192c9f24383800645ba1a0c4f906810df63de960686e346146cd918886bf201c08a4063a79626d494e8062868b184c1a24359a9923d521abcd9b1ea90d363cc8e9a82df141c2c5816f06990d461628c18869b1bb4c26434588f659921a1c2471b363cc21a0d9b92bd10c4e0018e72829f053c4f843119e9a018c924423b8a0e08ea12ec003241903e603780f101f20972130d78104c258f2182c0750a2e5724a8498bd218d08ee01c823a85c710c410642cb8006446a164c0031d050afe330974f25950396a6c80e4856f528c2bd42b5b32214ba158c06f0a7e14ec3458034854f3a3cc558108854b05fc9698624852b06ecc13428d8e8e12c2139c6f32911042e095810a84df0dac327426d89fa6372134d48f18e9097612e999284cf65ec9fb4265897a4a8212dc55d0aaa23fa12bcd63234d095625a86a70a2a577c753400b92aa002c4a6424d8cce0f5a125c30131c5091e02284bd13a908d628b84b500ea12b4352884100a22b52112cd9b2319002e00593cb136a2452110c0032411018e37983010a1226ac3f092c30e6a3b24a7396e30e6609ccb388063081e0d7a10fd4e71182039a10ec5a7090d047608e8eb50a2e64da07ad77f01ea5d1a046c08d24810866003925683e705e40f942158a12532a109c03d2f3d07ce020847683df66c442787ef09e504ee4aa894d136a251c09d41e38a2e01d441b84f90c2225340f1967b128e0be43498edd2bb212c20f4c0072229078e28b80750c22141441b8955129a59ec4da89470d2636e425884dd0bc50776001910683b3562496f8c4083a7001c89f41c7800e3d520e2c03f1a01070e53293f6835f08d41d380ab09e50646ba9926e82e7138c3f541638a0224fa0adc0ad087d04a63cf812882b319c40e14145814e1cec3ae851d0e8a1fc4a46413b8a0a1cda09bc0a3199904be3cd83bc825304bcb15412781522ec2091c4ed0e31047625a848c81ef0dd456440f58912305a073c0a3129503365ba96a4819718244e4409381562282045c4e50e91022684c991a80ef592466b402b8056) (ReplayFast.packedGroup 6 0xb6c0f1913e8447105c7d5841721f6434c967893325a2088c30c902e882f11bc3e3978b1f05105620583df013e100c16d914903c700f427d95850426254432c88a7303e4cc485d408d87be48041ef9967013e0f7c205808d03c652f401e84152f5e59e4333894f21f62a0c40398972139105620a90072f163e4220ac46f0f8e49420f1c03d301657a4a5e800308de450c20a8fff1fba56140f190010ee23fea20ac0a50b1661048a4408daaa6005cbe5830b03ae146c0cb813f0119102e2058f08881b00f4206440b813e44dc1ef931d0816104e02d887f2c3655244a78951182623ea205c40b082313f401e9567035a58c47a5812b117246b4354440fae86405a205cfa133364092201c6f721290f7e290809f07be393c003947c87fb11fc29083fa876b0ed472a43eb89a23a0cb2483ea87bf44fc27d809f300a393a1dad7b51c590ea6662809e853b0a74851437fa7ee081c4a788b3276e0d367b086592b0d098e4ae84b5002e008406994ad04a9027e04f90ea8263298426883fd2c590476054811d0a2e0f7a04fcd830262027ccd44261869a09820dac04d31a504c6098800323920ed4b5881b482630b2c1da8131076a06d404f8e4f04c60dfcbe784f922710dfe1868edd035a02a40f091370b1a6424a5680d90de20dfcc7683a908063e840b6943b1eea081c4a7852b0c123fe48494403b36e404a1d4c5270752253a1bfcb0d2275098e29096b10eb6133c7af801701a21d6cb5883c501a612442ac85532686523c20541b5876a393c0da82631e110a4e27c8f4e84c700e439384fd2bba57ac131969d129a0dfc149929d08063d2a205d5a11e8e0c3428e80a926b21d343af81728813016c74c99951c3d0ff628b80a90b1a13cc37e87471dba0c1c1dc43fb89a20fae26f98cd2c5a0d941b19354877316341dc43df8b1a4d64aa786fd0b1a145c03a80a92b3227c43a384b1077315bc2f8883f104217221d4c20715063dd40b583a8876f4a947aa43b59c9e0eb6952913e8753156c7b08fe70ba10e7e2ad994482a701d428b89f12b325724c8381db02a6257a1bec1e32d7109a6981992d05dd098665586850abe09a4ab440ed86fa03bc07680f304c10df600f88452f0203fcb1e425180a23a3c2bb80350a7609420bbc17d02ee3dda1add50909610456a6f851700ea02a418a8363050a04521acc01b31d10b1e625949c822b12c47478282813f027c87540c982fa04540644275a53a09d204fc09f1b0509d60dd82750e5a57ba04fd10b058e027a0dfd383037d09763f9825c858f148466d82c6838319fc0e041af87521fcc0d7433984122d842a19568858f3c2495a91d505964ad41639585129e2a0c29142c7858e65b489e42c7a63a49f419c9205205a666c163434d8aae51a219cd1552e8a426a151c0031f3907069c4849c813f44fc04f96b1059504563ff8114837f13e43059786813f442c784809f227d04c629080c5800e44f204fc131013e07d406281b58eb644ea062c03900b613f4af595dd036a2534b4e929d05260a8c06281c1037e2b6a0dac03900b613f4af595dd129e2534131969d040e4a74149991f018a102c08781b4813f027c7274131813e3c24098907109fa558474f4131813e3c24727833902621d6c83641318072016c27e95eb2bba5a644a6826305460a4c94e80c50816043c098433989fa558204fd10502d64c0c16d8f09227e027c88d82f722765d148494325aa96409217bc4b51c2219acbd380a71d4e095406c857c857318649dc835b129d0a962cc869e82a31bcc2c384fb2cca576c4a7894d08ea11cca1981510b664cdc40287fd123509d62c0998284db5fbc49e966484bb1fd4279424ba13211b45ae421d8a3601a405494eb2892500418a949d1a9609fc07541c99b360e720a7c6ff25220072096d3db09ba0a9200ed0eb2216007410e80410392021c894812d029e4f24003896f2a490726096912931fe072413283e883930724894801d081e1dec0208be1032a549410dc4f924a1076627c83b6839b2fecac241c9b1fe44a400181c91b363c120e4c00731fe26244e08f50825b007465081c91c92072437f812d2b320ee417c908d27c24442096c1c91e06072437f801d0436097469784fd039a092c25e8763222a423488b812d03b2443c9d890f68497445484699632221073637f81c9003a328410d825d0ef60bc43be824b039909760038d9b23ba4234c769110843744240e4c6ff003a086c0e4821d9942393a10dc06f2792021cacc83b90a2e27c400394df081e542431b881b096215dc2f981f78a7617220e4d0931e1244a4ac488b3279607dc10d87630392007489f8301043a4ec48a08c4121f5086e0fb81c900821bfc00e877d0162086c773909d00c6426a125c637097a06841cf960308b2207c7bd96a30a76329c1fc86d30d4a1efc58c889483ef0724894801d081e1dec31b881b2f2a07dc773909d1f060c045f09903037a425a0e4d1290dfe007465080071b36103c0e48ee7219e09b484d41c9808202c4457930f0c6e48d40e491548453092c8ef41cd897a10440e686d708250876ac48207129e63ec10e96651eae18447a7421d9ec60ff47b7421b808202c445993b70c6e086c1ac8f528437086cbb8828b0821086e92d866703360df20e6c4bd00de011c09e819b136e10449c286d71d1e12ba0e4d09904ea))) (q (ReplayFast.packedGroup 6 0x3ce2cc84f280cb1d1c279403d9b0644f401e80bb0a42001c0798033013e44fc7848c53212500f62908033013e03cc0038065007a37ba091c0750a2e02a46c7959926060d9412887b8822b0c7417899910ac903ce89e80f3011a00cc04f831d0a42001c03a85172b32641c02a8114823b341c2e440f3823a02ec08e808d32da00cc04f80f30a42001c18e9137123a048c314877e81e7023408e996d0066027c18e82d3332259240288521000e16840ca819f12aa25449e5889b114e021409583270642109c17c8edd24ae07940f385170152082403a833916c255a42fb84b10d26194c35786c9006a0db43e180f30731067e9dc9070832b0234019809f023a5664cb6999105f213ecc3b411d8a2e02a404682090a42001c019809f063a566408e868324de2104163805700ea02a41ac9568823b023408e8033013e566417c81951ca24b8c84a41958a42001c03a8517015200cc04f831d0b42033ca8484b10bee0ce2097c03323bd042eb698f02811b00cc8854065807261441db403d80b61ed474f40339b060194019808d021606540d494c5033e10240cf803d2f46121402d84fd0baa3a74ac7829104e2149c17d82fd063e25544a6897b253a3d2c0d68e9f1256043c14f812f1c3e3a842df81fb10ee21d44f587fb108506a60858033011a0654290831d035206dc0438412836f104489b83251f4106a60858e4f033f13f401e9524832b0234085805b2b1e07d4148829f05f609c427e8527129a4a7499d8f4a827f18643098f58821702340198521063a1612032cd8300ca13ec0198521007a0234ac2831d129e021cad88a830a9204fc0858195307a1fe4c4b419580ca1484046831d0066021c09f810b0de600f427d95b10a9256144a78a83129a624c393846f0e1e1fe4760921b1e1a148418e858d0b9218a43be410badaa042a09fc521063a021cc498f528217564401e84fb2b621524ac28951114e253c541989308de3c2c3e399271d7e62947614065821600cc29081f3063a021c09f8d351a3e0c04cac80a3000613ec23795850f6a610445a8955000201944da979f2b621cd4332865b2cda14dc871413f806614840f9831d010e042c020813f0162018c6a0413f8066042c6c54027ac5e06c4013410b89f600cc290808d31260c7404398051bdd020e0678017027d00ce6c182cb03a600cc0ca808d007a13ecc4982132b6219642a48083021606a46f2410b836e02ec0db8083011a00ccac28951114e25549e5894f11ca00f427d95b10a92624c7738223033e042a0dbc083011a624c11f4083811a020c05d84fb21260a5c0db410b852e65bc0858084847f06546f240338066074a111ced51e02258c7734033811a624c784803303a5044e0039070806700ccb318083832a393a019d0fb0a4202340ca9585129a25549e58083047e13ec10986590546145c054831d000e11fc43f863d05b6424c1748a9f198213443758a550ec61b9c36a856308d207bc019811319a2452c111915285b756144aa93cb052e598481242a3ab320be419184311c2d08fe0ca814ba63a393a041c03d011a0654b2480832b0a254445384fb2b621524109865900ea145c05494691c9e082484993ff05d2203c119879506aa5fc2041d58512a2229c4aa93cb129e239424784fb00ea0a5cb30996f064e61dc007800d05f208fc0418edd077e0ecc0a58f7684db001c90741d38a42074a111c46f2936182c2c087292b2906562908007227e00f40ca421b8b26063c2b441f3811a360a0f1d4df0b8907660d287112ad504c62c6851b015213cc37e89f100ea542418383b909610236875808d298a04c20aed0990e2504c60ae808d013e00f429081d9000e04c4111800303c625bc3b587af0a4a253c103892f090612142a48659059256b4b17816b02f25c0c7c68fbc83c7088c0988521000e078c3b581f30a72086c9d641f384da0df40f996b9234e253c170905684db00f48918207125e56b4241848502d605e42a486592e0646ba0f1c22303ea04c4290847f0ece1dac4d381e2844704c4111826d0a42001c4b7980484db14840038223078614840038131204a1d9c3b5847f0a423a8474c86111d3609b41f5422382621484003876707fa40bc29080070262088c3b3876b07fa148423f864309a258b4ac289f1129e17cc595422382621d9c290847f1c3e001c1fd4131844604c416d8521000e2f8400198f9286e000c89284fb05461a1c29242db800604c474142238b1a14840038131204a36dc52b862b2f96613c9c585c9061654dc18c41318a4211fc3b3813083b30ea489e415d82ba5314046415d813e05740ec8e4e83c713443218bc683b31484a3e800703b260120aec08d013e00f42908e4f28fa001c5f0829b02ba637c7718f6f0c3a5ae4bea894f0a92081c23c962f1d9d057629080070b1a18ac595894f07a102361ef99a700060f7c205809f0a420234b58822303c65ac43ad815d05b65aa2111d6b10789078e07d840d0eb644820aec7070f0902361ef920107be260c04f83df081602340f1822308fe100c20a841700ea145cacc97e5061201d4026818b01c253ec0ae84ca882f000c8129215217a199c4f744158006029c0269125024b01d428b89f10b8a049441688c688075e2cac290fb129e50cc809965d212d088e4c1840283c702341ef840b013e105490097550446) (q (ReplayFast.packedGroup 6 0x53b4a6b94051f96613c0d68171059a02549dc812b01b5002e2908033029e064c2ea805d036e002c81280af00de144c6cd84bd095a1a4c04d834309f6456cb32894d00ba00cc4cc803d1d89026e02e84fd0a5225544da8228801700cc02e8de9013613f46cd8529001639fa0dbc5210066053c0c9805d0006458403785131b3612f4256916d0d2659944aa89b5079d03ee04f814901f606cc0cf8e4f0a42021c89d86192772253ca198a8320c624bc94b80011e12666c61f81ad2ace63820d9c521021600ca07dc09f02922e64ac980fb0a42021c0d4861932e6424a0d4c5210066053c76d86f9202d05860a7903481f75644867409f9c9e260c0198e4f008a05845378149173206cc81281b701f6027c65999a4813f00cc0be90fb0cba06a404f41b78066011453783c4836700cc727804502925a4c0d990fb2666424a0d9c0331c9e01140b08a6f17320f120d4d99b00063e2a0b0c1491c9e2e640b09137334a057640398fd006601f40ae93b712aa103c4d141619c9e00cc022969300ba148413b8161098d067e5cc913682c301bc0228160826f017409b419780ba42320cac05d23ad064e02e93e882c304f40cb91c105c9054602e8f2a82930174885412380865e92088c1930b9d03e602e916281db0ed404640af80ba077204dc05d0625023602e8e7680bf06fcb3c405d80660b2cade8033059603b4a63805f011a01747a6408d80661484046814f01da3b6a02fc033059602bc02f809b1bde03b6290805f01da031204dc51527ca1ab403784b70d46366c02580a71c225e9c2be82b101b23244b78809a81db00cc08880ed0596531c02e913681db0b2c07681231c9d03b602f82cb006614549f286ad015e01bc25b86a3009605240538e112f4e15f406c80ed01f20a9a0a4c2cb022213f40a4915b1ccd052601994c71d2d048eb6780ae82231484019808d0217053c81240dd8a4200cc0a79028815f00cc02f8d9b0a42001c1ce409f829200ca046c033011a621c165408d8a42017c003803303920b2a02fc00300be446a005cfc30015017e07a803280bb1864cbd96e6807b05c401e40338066360a01ec4fb0de602940a881b31fd100ce019809f00060234057803d00ba39cc8e782a12f9e5b749e7930509ea048c794405d8066027c06e803927ee22bc10388a7129e042c1508cbb2dba4f3ca399585010a0dec1ff805d00be50c2085c03301ba044401e808d05363cb201ec033013e000c01e816102160654b6e8f04832b00f40cf4161807a00cc04f819f0542042cbe793cf260a13d4091c2f900b24bba085c03d015e0b2201ec03d022200cc04f810b01ba5f3cb6e8292807b00f4091837f01b9048e019809f0222042c15080dd27ee32ecbe796dd04ce22bc21384d50c12229c042812b024608b411781ad039e05ac6518ec6824713ac76d4111821600cc04f888b01bb393c057c2cb325a00cc04f810b054202bc27e852712aa4f2c0b08951114e02144a6929d2b9a043caee82fb071502be78480af0222037402793fd03c902be019809f0246042c15080af12aa4f2c0b040af806602bc0ca8111011a1484b0f910f014e20c439c8a6081bb0234019809f063a0372091c08d0066027c18e81112dc2037616980af02160a8401e852101b90446057810b0066027c150803d03520444b24959905f20c84c3b88f909ae13e4541825723c5044608580af035206dc019809f024625549e5811121ed06a6057810b0066027c150808d063a14840d4968f05a60cf20f2c0af036f00cc82741a9815e00cc08596cf204200cc04f803d024606a4846412380664ee488640dd8e0e11b42688089192902be09180af01b9048e0858033013e0374150803d0246058447c93cb150625541a64123afc20376019809f063a00f438381b7024603720dbd02503ca06dc0858033013e0a840ca80a7007a43ec15c828f2486036413041e5ad9e06de89b803d021600cc04f93b9212606a64a888a7129e2394150803b057d048e0ca96490245067e04683bc832b148401e8707011a00cc04f831d0ef50586019809f2cc243ea085d13b011b0584727810b011904be3ab8f3e82170b2ca83810b0066027c18e803d0e0e29aa085c4b52f4e042c12a810b025e12d4a8381951c221964019809f007a44fc0cf83d71e99067e7088659007a182cb1f41958066027c8a89097052e5b4c786412f811a042c11a82ca8217042c0b08e4e82170b2c08595070119042e165810b05ee0232085c195035200cc04f812f033e0a5c08541a98066027c01e8707063a09a20bed15b02fa10120cac1950119067e01990b0832b0b2c03a851300a212d424886cd09590586165803d0066027c046819f035206dc42093f7115e229c455929d11664f2c9db80390a42065412a90db04c6196438684d727561d5c0b04195a4a2434c7aa975d032a41c20dbc1a9033e0234019809f007a4fdc103894f2cca22ac94e90e50e4e22cc4da93cb0bb20dfc18841a98066027c0cf808d0352210425a851327ee22bc45388ab253a22cc9e581b70d4e3a9c735856f03ca0be43c7874d1096375486d86572ad1065614b96db084e06520f2d8b325c63bc20dbc0391eaa434c27e8d011e960a5cb6d81fd084e065483841a98066027c9fb88ab253a4394784419f811a2c341d64195807613f402d8f4b0482340201ec03d0595) (ReplayFast.packedGroup 6 0x27c005800f01920b746f781cd074e209c0bc8f22813f1484019809f02c1036e019804901520004290800702620c12064c0330002570c005805d05ae01f4bda89a2813f00cc048803d80163c22007c03301220544005c5210002001c89f803d1c9e002cac2894d253a027ca7381b10002003c17484011f41027e04f90ea815f5a9c439409f803a0524020800f00660af4005978d074e19640bc8f148087148410c8000801f003c04f403f800600c6290826d0001003e021800b09fa02bc018803f008255f4064800f22ed032601884fd001600fc020957d015e432a01fc031015e010c00584fd00ba065c01f800f2afa4592018c0af0086002c27e8001006643ac1808e4f008a44dcccd953f12aa4f2c4cd8fa1006243ea057c043001602bc84990eb001f0714ac488b311564f2c94e800e815f002c05780c9068a44e2064c04321d502be000858d1c9e029c165851303b213ca04fc1d3000102362908001000e434a021c149003a02340a4801d0082002c0218d010c3a435200ec01d0065026e0898000811b010427e87873001017e02e852103d20002005c03d0015010e3b58000807b63ec0a4400b8016409200eccd90001002e019800100ba148466c801c800344f401985210002002c0a49875007a010c6cd82651eaa5794778404382921484001803330ea002c79a403d800205244e080330a4261d47a8800b800213f4005814931ba00cc16582652275003e18094e703fa0c8a005c033059600040a48ddf1b36424caf2913e800300cc0218e4f001e00041238f088003000400781108003393c000800f0066002c290808d30ea0fa2007c0330086000402f800b1c9e003c01e809b0596366c89f409b81360d14057409b806614840a780dd026a41a201ec00f0002002c02f80331c9e011402196e1007a06cc04d86130376587c4ab88e3013e366c1a8910302560b8a04fc6130376000c06085210066053c87c816f0a5a3e7204dc0030066447c6cd9150807b393c00096e1001e13f4005830101f60d148d38431133623dc47c93cb03622a0c4aa98970a521fe4304809f1f49003e000800b00be00cc72780430d7a00f4001809b001e03dc06d837101920aa2007c4fd0a4200cc0a780e30a52253400790ee8137000c02f80330086026c1d2805f21d103de11291708137017c727809b08de00f405180c100161484019814f22f2184caed858b0a5a3e5a06dc05f0705026e02f80f88003017c2908033029e393c0218001204a048cc3a80db2c3e253c541813706ae010c727805f0002026c09180330a42053c812800330ea036cb0f894f150604dc07b866709f23cdc79e8d19025d04de019852130ea532477340db8016010c72785210066017c0a78001013640940919875027e000c02e899501b65e0a091c003006601740a88247220d044602f8521006603e4c3a8efe81ef3bbc77d409b9c9e017cc3d8032801f09d487640018136030402f8033008601f400180fb0c2606eccca961f001e00044a7894d12ae2a0c472892f253a251c47195ef0222048c09b80f7006642746cd908e826f43d46cd90e8824701740198d2f1b36441a088c1bb2bde184c060805d0e4e0d14b1f96cd1a5d03ee019852100be042a07bc667305e091412194f509ba0c7c2f280f7041900f6019805f0079027e2c981108137002c02f80430066026c07d8d9b013d03ee0058220813f49448bc824d2199017e0198e4f0086011453782ca808703ec00581491c9e027c02f8521006661d4021913b0682048c22a961f129e50cc1a0965d1e15048e1a096e102463c0432f961f129e24bc240854912ae238c1a0861309f2612c3cc87f9307a3b02091c3411e3503ee00581491c9e027c0d9405fa29a00cc2909875013e010c06e8f0d09fa32e42938001129a4a74aa0805f015f02bcb6791a6815f13f48ad914280bf197c293894f125e12042a487990ff260f47d240438a4200ccc3a80af1e1e02bc867809f008603ecb0f894f125e53d484c8a83129a251c94e861309f2000c23780a303765abcaf781230b0209d48ff805f0a96179c37a856b12d227a48df95a4824702bc8a280af219e1484019809f029e61d402180fb2c3e253c49794f50a922a0c84c87130ff260f40f5815d1ea103ee2908033029e40aa057c04309f2027c019852130ea06a430983412c163b9a021d14d2132027c290803330ea010c05780fb2b223bd207dc0fb0c3213f4c6a404380661484c3a809f01f6053c78684fd1972149c0008043129a14b494e820281f71484019814f2b22406a04fc983013e03ec09b812282bb01740dd824a826f433c84c87a52055048e92680fb9306669407d84f9013e5314b6a887f2c16048c0bb835e824700cc03e90190682067207dc0fb2402469a07dc65f013e00cc2909875298a0574057cf590246435a04fc09f066a06d204fc05d006614849ee408d8a4200cc18e814f00ba409400191cd013e04dc04696cf2321027e2908033063a053c812961f12ae238c309800300ba5b848c8984b2d223f2a04dc05d23b1023630c817c8017027c2908b9901f6002c0438033011a026c0cf82cb00de144c6cd84bd095a1a4c0578f0881b7199cb1f40af89fa54fc4aa89b507c1026e04f90ea811b027c0d9403d8a420582005c5210066053c02e81950326002c034851b204a000c0468045048e))))) (q (q (q (ReplayFast.packedGroup 6 0x4b4bb280ae805300a400780b7025900a6007809300524094061c75d226e29048a0402980f6003cb52804701f61d640c986270eba00a4061873f2282487c0e640fb8126010409680b11156003c03d851501821d6481280af227203ec25d816529d244da096d0eb134a024a07dd0251f425ecc89c409380f608fc049800f263a5d940fc8d2c812708fc0078093016f1d64057c2031b05024e007807b1c9e0694057407ba216090488d80b7012601ec0fa85032c0e22ac6c1929d25825a5462640b7812601ec00789bd138244ec0a890928127052c03dc093016e01ec007911b204a03ec09691d708fa3f32096c041285a3e8207dc0fb036226c47e64093816e21e489e9025223601ec00780b7221603040b2859901c2010409f812d2c0e024c45981ad123e5f14619839b02d644dc0f590fa825b1664020813f00ce140c43c90fb02f202d4a1588b3035a247cbe2839b0412201c1e381fd025904fe0338503218606b4a90942a816f02dc09f8167800e41ba09fc0b700f6059c09f80c111f653cc45c8207044a58bc0038ff282cf02dc03d800f018205940b380072419059e1128041000e019c281924f0702491a0b2c0ab0a1e063c2c986fb09e502de81280c1016e23ec03d80fb027f08348e440fba9e622e4103910b2c5e3e8205bd025001e1c1c060818f00f602dc04981bb227102de0079207148251aa049c2f529e605ec45c915d23ad01ee8128e4f298a01ec04980b7001e446c053850f0a0644f437d84f30afe44dc7d081b102e21bb433681f2816f003c22e917d22de04fc7d896630b0e05c410990fa80f7024c11a800f018221e403d8e9c8127409411a8e4f01260304007807b298a1d748a0913702ca3e82049c0fb001d01ee02680a70a1e062c0708599012603cc0ce9401016e059c38083d30202666411b807a846b08d4120c007227908fe11490ea846b08a472790eb22724094a6281bb325a44dcc1390fa8453003c22e8e4e844b001c8ee40bf986e46ba002c17500ce16bc00280be8447571481242218a06019ca03421d93c2026a10cc2b504f5084e0d885030eba1bb41449180841b4824bd98fda841351f48bb420397ae44ea0fdc759001d07e65eb87591d3507ce3ae914083d710c440383c682a304f40a841e9b1361b8c27941dd8f1a34c2010c04b09820774c9e85c3027a515404e802100da0b4427983872a22506a0f2d765029d0776260947483b30664ada41d39806342a0dac03927ee0a8426c95e0815f06d425d80ae839f1d7439d81950bfa22f429d842a834b0694a0041cd948e29ca0e4c0ab0b2613ca0e3c25f09e5070602a850b0966592c2488557038107162c980ab09e60c1c23c41bf88d21a320dbc75d08d106d605395bb2d4a5dac2f5873917d506ae0d59739167105960d88171164e059433640af8a1e02bc29941978eb21334b27418f832e063a0d9d98d0db90656313858d294e5b5a0c7c50f0156164c0c780e1281e51e4a6c881507465e5c47e8195020a159c31983d4832f189c28780ab032d06a638187010b59067628c82a4832f03640cac593015623f4ca2419390621ce4b5240cd9b360332057c75d0c7d01be28584bb00de02ba0bec0552e9105de36e855709825df402a97490a165a9429a92eb156a1b620b9c31712b103ce28680f282271434089416fb30a43920b0c17910024f520aed2ed17d500c626086bd16da57dc018407b815601ec2654153923222e4aa04151898a5e220a4c0671159032628680c8821f043c0fc40db8972036a09fc5ab001504de2778172826b0d8cc0a40078ea6001a03cc89500f104c62ac8c7281cb060c072402b8b4200aa097c039116d04963f3882882471e343c4855f1955045eba992e7195101ee08b807a822766ec29941118cfe157c832410b835a503c19540fb88ba43aa07cc317076207d40d88b511b422e5a07bc6f32625038e6e180e31b5903b64c190ea81c70c0476494cd32a103763138e2481b7142c36684a88193189c46788ed1c49027e28584b928e90006000861e81370004311408d8002488a02fc0011f3d0176000910880870004896403f800244d201ec001226500ce0008f4080635df426096a117950076289858d09e5003e00091288017000490e4003a0ba00062908001000e44fc00198df0291000e019803d0006393c12382ca8007003c021800f0006002c00e803f0a4200040038033012200c41599148807f002c01f800f000600cc048801d01b64ef404640318a4200cc0a7809a8007003c0008521000e00cc00e800b00ba000c018809f00be032204fc09f0a42000400388d932e5032629080330122053c0548001000e390c022821d2daa049204fc52100660244085405d801e017202fd9771d3d01762908001000e531474f403f801e00fa005c521001e002c0e38000803b017c007c14931be05242908033001e037401e400f8192003c00e852100660c740a78001000e017404f80a901da011410e94010c7a5fac5e384c702a60492064c149019200f4019852101bb65dc72740c9a98a03b204fc14900163c3cbda8ee6803b1484019800f063a042a007c01d09f6003cc02809e801f032400e800f0016130c01940c9803a003c005803300fa389cbda90a2813f003c72e401d80ba458c007c09f001600cc04880c9001e00741598f0a819300cc00095c30122) (q (ReplayFast.packedGroup 6 0xf66c9903522ee45ec01c817b02a1008600280c3018a008418090d1219e3e0485c4031ae9a031439380ad018205cc18090ea80530154002800b0a1a031439380ad018212cc24885330c5a1de4ba686cd01b60bc40b985ef172a1cbc5c74027800a002c286802d004e0154259849100525c3401c80c5016a22ac94e8fa1042a4092014c005001600e406285090e4e03842cc97670c9a1c1401487f30ad205a40b581ad1e8900b60028d82804f1dcc0134029a9561c12013c0272e1a00e402d80c50a1202d4a1588ab127207ac0d88178804f00e4002800b015603cc378802721f600b43ba8028805b00e4062924724aa411c0b24029816e4f7a013c0c505b20442004d2950399001600480cd0009002600780050ee644ec004910b008e0014393977d18c2009c3ba9919212600c40024027800a1db411c81f28013003c002947d0eda001600790eb000a11fc014913f000a00f4013800908fe00a40168fa10eca01ba016c02d000900f600290252eca00b6016911a8013001407d800521d644f40208120800b0014004806d007a010cc97925100ce001c9274043800a0024875814b00da010c02f406d8126477a02fd06f00ce41c2021c6dd0aae04b4bbe86dd0f76496c02f924f101205ecb73875d1fe622c492e81b111c219b2004d0eb001e002488583010e4e05dcc8b93ed21260086ac49963115623449054009a2165df432c89ab227900162ea800f000a458c260977d0dba512c32c854922ee02bc2c081e528aa45bcb9f874b00da00248bf802101ea45f2010c00922fe028cc5389a1065e07348c090fb0c72117c1d0400980ce1d4c8be4005801e0024021910b09825df404080e5000a04f404e8259170900160a581e52efa196402584c10042434c9079589027a0014459809d1fea23a41458c5d2a210396838806702cd0206007910b2efa196400489ab010241bc9f6991720da658c80b4081a216003cbbe86591356020489e40438086024c8ef91d70012413c007819b0c6a04f41178427044e06b4180850711ed010e004800f2efa196402189ab00be0204a2590688103130407a4043a8964924033800700bd002600780090102019c00380428103477c36e944b0a9253449244043a3ba06cc02f4009801e010c4c988bf136a4f2c45c8a83040e0c040dd85072dce017c4d580b1312e266c39a97852f2200243d088390c92162410f405fa3ba512c9234043801e264c45c82072dce017c07280430101039614c82fe810342c4a2590ca80bf0c040dd85072a39010ec8b910a807f00e402d88a51172651a005cd83018a1c9c085800b007e010c7b0865900be256c927405f8a1200e402d93f7189a22ac457929d114e50bcb4a95e08087016c8ec93f711564a740c792a9035a503c7e6403f8016031489e93f700b622cc9db8039190e003c89b90eb1e261dd48a0400b818a042c39380c10016442c0be98632aaa010c28f805f01561d8c01f990f0c7607bca5c400b8016042c885400b818a002c00791390072016c284872702b212cc07290cf065242e4bf7922b044225040dd88a911820202072c0c5001e44e40ac84b301c905660628e290016067400781c10223424c072d13b0b6e446a005c0c50222015401c805b0a12507c98581c30086002c02f84cf070202ac07090c70006039497685cb02b1070e98580c50eda44ec01c81c3116e053a0e1c9d721d5067601c81c282170314284819d021643aa0e1d13729c23e8202fc0390016538402f410b821606f63b6800e8217042c0ea913c8217042c89c9025047644da085d139018a3ff4085419d8602276a085c1c3035a06f4085940f00be3ec40ea819d1fe50316062913e83e744f460e909282bb02ac0ae41eba0b25fbc8364031857a00c20e6c6f3257d06de3b0913e818b019c120403d807a019c06241b5990e43aa0d2c09322fa3ec48b19177079a45fa0cfc76d000e43ac872913e833b1db47d8418f9e965d04284925082f33fc4bf78fda80f701ec8bf41718de6330a0b2d3c7127648320a8c0b5115624e4bf79163029f12cc8b740cd819a44fa091c2a1053903d63b487652dde1db4b20875301ea5df4b50871f0e3a053c091916f230245ec41b8697179e2fc45f6886910762eea0a7c30122822df4b8480148297003c3a9913e827f55ec44a412d80ce44fa091d163325e45e207dc47f005244fa076c51b325500ee14b803b114e239cba7996e81b3649c2189834819b019c3aa913c8187428c6c9916f174245ea05bc70718da0cec92540af81f640d2033c707012602bc05680c3016e003c87580670042360c0fd811480cf02bc05b90eb001e030c0568707204a019c6c187590229019e05780c321265624455929d0126003c38380cd0982446c0338447285e3e8489c80ab01e61d64c9e40c3815e024c05b80ed01b202dc0618093029e5df436e992f0eba19642a49137227225248a040c381b2003c81280c3015d03ee8bb94d122f1036605780b701b2024c076c00f2e9a44ec6c181b521d50366049944b001d02de3b0800e8043143cc978759004102be05787070126003c727876104d102be0a5819f001e393c8128093014e02bc06c87070b4203b44c1875d2282186c3ff843902465b3c0db882919fd02be076902522720a5434e4093a21600a60038029227901ee003917c805301ec00780290eb2) (ReplayFast.packedGroup 6 0xf43b9845d0a22072437881350ca206140488d8316b6058492a924f24b6330c9064161800a00f4288877316b61db4419845d03921bc409a8651030a05dc42a80911b0605840c39209249a1a5c5e58531073d058600280911b063a7c838803902c2319487d4187906e061c059906c830f001441b8b5b02e24164059c6150165061600285110122360c929925924ba497c75089a5014247845ad82b724221a5c0b189f30bba2f720c1ce99134a47620bece9f134a477a038c00500e2076c06741798c1a41aa0bbc0050a220c2c0ef948c82e70754885416f8d0619d416941699ace4264c2d90d882cf001425c969681db00f404580ec82cb04841f840ed81da00120afd84f0af1022e002808b0b32003c39e8110811700140f0851b291900f6007800502be146c0f0948d061a1db400280a903c21664011816900e201d428d811104ba00f42bc808a82bf5f8c00240f5a9320012066c0050152613cb2786270a36163425c876f001203d42bc403d81521e4401e400382be44e400280a900060594418847f0199000e03b800282cb00140548193080d057e921807720d102a6054800482b312ec6c140ad815a01f408a4155815614ca0a9c6270b1a14340e7415188da1c542a684f2829b1eb43ea412fb20e205c71b40838a2204bc0e581830106363a0a4c30f00a6038cad08d8f05e63d24161834b313d04fe0e5818681a712fc02a80d281c7363cad080d101c504be28885c70e12072cc94412d8836057c0f640bf8c4e1dbc085400d906e141428880a900ea27c4acc8773035a0be405f89790019048612e83ae823b1dd4313876102150446054851109e5030641b80c0821f409403bc0770009042e286858d0012011401e8579032a0da442840f5917a07da03bc00f01ea01da07dc46f115e4c3c4558039014214042d1848281eb146c07d800f2c92613ca1096f30eea5f2c0eb961701ea0c5207dc10b01f6554a085c775001d03ee31881d70c02212407a96c52f9503e61c68443194903d6007875d00ed00062d385d706ba25f400040f3809e260c073c0a90609039628880a90239038e22881991e92038c31c822e81c7114428881991e920d246e2822f020a017c97c92ef2c225a0206dc51128e9033639e9599032d031661c81e11c5e1074a46849f0629030e1b580710899030634b8d10801720dc37985050b42160430687ff16162c3c68b800b26a6343a05fc5e70bd215fc2b1828d2ce902dec96804d08ba6672040c85103ce0202059cbe90a622f42057c4d9044502ae00780a78a220012019c51b0a1a00ca012c02518be119416a8bf907ba5132051c1a10c6a1de464688ef088211642c88d1d014604fc11540a383422b4411792f32dea580a02dc00f0312001402d83b1014e14440f481552c7a014405c80ff263a4c0c93e805b07621c843b481be8137108422b40938a22078c71b408daaf6215c040c421291901fe03a835a80df113403881ed13cd00fe3f388950fde00fa036d9432ff9019e054871a8027004c26d814c800b0014784406386aa083a019c0050065017e0118017020100b625c951e801300b42794005801200145cc4009801244da016c917008617f2008c707063a07d42d0882f08d210d424c80be80130024033913d000e002689f8011001e1174875802d001210c402f8301028e1c9c06080f88013004402d805f005a002489e405f80225b547d0405bacc643ea022c7910b2e010c0c285fc8087165c01fc7ed09e500f63c98705119900c60228d82805b409498e8010804f11bc238904c8017230c48889ed135e002a010c96d13420cbc6148c5680230014727400d8de636e2005c7310d7e21ba004c00b00221424004800b8b0e1bcc284815301ce003446a94da8013004c4694005801e00243b6802d007200840628005001644dc87590e51172081caaf9901204a555c7d04021800a360c002800b0a1a002401c80211172081cc9181c521f663d47d04021833e0026010802722fa0024a3e91dc8013009c0028dc300b60024005808d0c4e0314b45995f073e6574837920d1fe6495445d8214804f003c06286f30012001400580271ec2156c32c842b119e1fe40b5972a804f008401490ea804344f406289ab0cb200247b080c50a120c044ed831d000a368c01e96068013003c89b80090042001400581f5018a142401380390062555c7f99901040e00fa018c039000a002c31795571f42075406286f303ea1424002800b0baa028c0ba8587320222cc45588b1276e230c9688473145627ec0cc90fb100e25dc0e685b501361e9c4bf89210aa1009e06280050016028c6e1955703aa35646d185872c8212fc44281491b8100860048005001600840138dc3007a555c19b80b2804f00e402d81b5018900860628005004d00260628005004200c48128009004f36f47fe91768013031400280091b8605bc8be4009818a00140048da322c6018caaf4009818a1bcc0bd8509000a002c051846f0082571445988ab115e247c94e88c3114e4c3cb57857f007a016c4ef90e51e8659a496c81ad034a0c0cbe290c3073643ec0048807004d00f6062800500c6364a018c021005351f48854027878e0f24217810f267a01fc475823d06f1008623f8005018a1c9c0058027005200c40898021047200f40218dc120da0fdcaaf924480870314002812f01c5))) (q (ReplayFast.packedGroup 6 0x23207ec00501521444097408d800a002c135944d04621132045c005001600fc65480572b8212fc006851109660a1c04580c3011a02e417980f997aa2fe4226408d800a1444046990701fe5132061c0050016030a046c00501520db40398c8301e2205a045c005001600fc006851106c60d841b9844c807f001400580a91952015c00695c1097e14443bc84b32efa0c6c625932d018a110c16a838d011603a4ad182f3007e002c002910519520034ae084bf0a221de4bbe8691112a023403b809081d3002c00280c5001a144422640c5800a01cc13c8e3681170014054800b2d9e0c6c9968c4b051614443bc8d8306c60e341c38393062a1134a46802300b2568c0ec808b018a048407483ed023903a6054889507e620d42fc816b09e61bc41ed913b1d3e058c741408b800a002c288894500dd0036054800500165df4288808b01b21d64093800d2b421d74068800708ae03a4169930106364c8416a805719524bf41c681cb045e03c409081d90152002c1c688ed05e60ddc07c91ae81d3002c002800d000e049c07e80571b1e045c1a580e8822f001405480fd00ae00343ae80d90eb2045c65480072b42022c2888d8f068e1144135944d027e639411980cf1c6e048410881310e7a0fcc0ee81c6824b2e345b28b910d8a44ea07ec0050116003428880d90eb22d6c3ae81272efa02a4002800b056e568422b8d8301fa44ec0918b7116ee2dec5b788610bae494a07ec0050152002c00395a11b06272c97993092e2608b40e58121022a0bc463440c780160d8c1b3846a80330a8489d400d81520014005812701b21d64045977d1b061444068875d000e2d6c7b090650abe65842a4812501360064990811b24060ddc9298135001a2dc4307924a803302a4002800b0136001c832855f024a1524cb08d83018e0a2c00683770d5634e4235838519d229d400a96ed00310036005918105420032063c00b227603f4002800b06ee04dc0f8409b81520014063809b291904de69c96c6826b002c8c0800d1c56134c82d4127800a58f488281270016001488280d90eba4c0c98e96ed2c7a38445478145055a0ddc8a0411d80160b4c99084432a5d020e00580830009022e04580d980aa14c4248408ba0ca02a43ae94ad000a02a400580d909161d6404580770a225d4c2af811d00b602e4981992d024a03fcb76814503d201e208ec0a900160014bbe875901b212cc2af975300ee360c2888135026e11a47be9203000e04940ab811d02c2002c0ad96ab0431055e003914100165df403b81371efa480c234813502ae0586b7683dd00320bc20abc00b000a02a4288977d0eb2157c0928077026e11a409a97530a92360c0ab815b2d5666420adcc791902219c63f4137815200143ac855f2ea61444003812522820ddc39d8745109a04dca464157801600e4045807702b63dd445892d122ee002c054808b00ee055c30d94e32c8e1a6c2bf994d1f6d055e0059034826b0014054800b2efa1d6406c84b30916157c2ab97531216360c288828b05a604d40b580f1000e224c09282d5071a06a43ca896131d201649bd837707b6047608e8eb8826b002c00280772efa1d6418d860518960b4c06c84b3121606a43ca896104fa110c02f812d800a232c71b411d801603f6908918109a63a8206cc0550921003675c92752106003493640c180160bc2025c0050096202a05ac95b20e102466c1913b01765314005902521d644f487d91370542004406c875d227d0196875800b837a002a014c0050152145cb1698cd2b3227c42f980648017003c005913d005205cc114400b8ec244fc060911b0ee644ec01480770eea44f400280911b0608a405089f3001644e42c581711fed00a600280a9045244f4050800b0122360c0148773018202d47bb80fd20da41644f985870b1641a408e906a81fb3f8c05ac1b70052030488d800b1f4200140488d8304521dcc01c816d016a22ac49c97ef227500a60148228818300143b98b5a8013001405485110c4e16340044013a532004cbf940b383a6218c67c406d86ca517201ec0a910ae1fb40d1400d807201b2005c00f0eea1d84002876d0a2202446c1800b0396662c848948d05f2003492e925f24221bcc7f0400d800a1db4848998b007a02446c19139227a446c0b8913e80170014054800d0ee600f428880710eda002c03a89f12b320ccc19680b30aee12c4b16843d0e8e1e2c088812502ae04b41fa80fd21f5002e002803d001a18fc3b9876d0a2204d40488d830d72002c929925924ba497c839924b2422183c2c080610d2e2bfc456400b800a1dcc28881350d7200f4006863f001641ac928924d241233a45f1400b807a003431f877302ee2154005906d24ae33a4a5c400b800a1dcc28881350d7200f4006863f02ee21543b6800b20de496c9068ce90181002e002803d0ee6003431f817710aa02446c18161241e481c0c3800a82c300142888071026a05dc0488d830eda00f43b9836d001a18fc42a8171249218343ff8be7105e5c4c227825282bb200c3ff91aa81671e343c887930e0a0572006c0050ee6144409a81c90ca21bc422e883302ee00f442a876d030a0584059817d0306003474d89a523b5003600280911b0605c40c489a51c3e00347414189800a024482791c9001b185400698cc8167493c837925b106e02ca0b0c0050eda) (q (ReplayFast.packedGroup 6 0xfc03c400d816a00fc6c1800d00320192006c065001a008401f8d8332be156c02a88cf0f9605ac0304055807e360c01c805502564b740424055801a01542ad8ed9007e657c01081f51b06029c03d81a70206008e01180df039901ee030816d1a1901861ed80611ab6467a01dc58d0371003600680a700f61a0c01d84b3032a061402a964b0aae06bc2bb826f033d00ee05a913b004200fc6c18039007626ec45282072aba44da01dd207001a01ec3418021007e360c01c86592aba22bc01d90b880f744f401f8d8301a6134c03d911a81a744ec05ac03f1b0602d400686750cf2196405380e9227a256c06c80d30aae44fc2bf948f02ad03a6ba6909281b303a405a80d9001a196401f8d83052e008494980392aba22c496888b3279605ec06985490b62081419340a98152054a005c0a902a10016002800b029101be005806f0009024e0058093000901fe005807f00090486054812081030204002402d801600b400241e380161134002411182220012051c00b0145038e071800481b7036c00241e1afb60012033c067000903ce079800481cb0394002410b8152042a05fc0a9017d01160548044808702a402141df856e0012089c00b0225077605481e883b702a441840c98152032200ec0a900390766054800b0d6d075e00593e683ab02a40f741d38016542400240e7800a002c07341d18152096a0a2c1450009073e6c78004839b171400241cb801610d206ac00b01a9071e00582aa838b002ca4e41c3921600120e0c0a911f906fe0058c8c837b02a447841bb801637da0dbcd39000906d605488c6836702a414141b18e1200120d7c0a90db106ae054888e8353222400241a58152341a0d1c57b0009067e0548880833b02a45f541979066001208dc11b00090656c6680048327641c0024191801661520c7d84f00090626b448004830f0dcc0024185ac5a00120c1d4930009021e002800b010d05f600595c9000905dec10800482e75664002417180165bb20b7c9f100090346068800482cb26a40024163a5de00120b0c00b0ef101ce039800482bf1474002415b801645f20abc0a909e503ae05480ea829f002c18a413f801611a209bc00b08d504d600582f28263002c176412f80160bba093c00b05a1048e00582d4823b002c167406980d2001208bc00b05a50456a468004819f033c00240ff9c6e001207cc1d1000903c628b800480eb01d400240b5816a393a074c0e9016a657474b40e9801a19d4074995d248d03a63ac803f1b06003432c895b32ba492206cc00b01b21dbc8c040d9801603643ac917e81b312fc00686592e9a19d405a80d91c52002c72f918729f2429206cc00b001a19d4010803f1b06196406c80392aba22cc9db832f22f903660058e5d016b003433a974d016d024600582a121d5022e2eb821c8043409498e803f1b0600847274079ad9e0242025c00502be0ada01fc4c100950086002800b0142003401f847100f244ec25f8675011640d48be80770ede036c8bc8759230245dc8bf98b10041022e00280a9001a01e489d86752e9a12fc32c85110eb21b843b7808b00ee036c0f780b521a2496c92e924f052e32ba05ad3f712b622cc92f94232491022e05a906e80f300fc02bc4d300c900fe02b803f2275015e002800d0cea12fc32c87590d9a6334907895b241900fe00286bd007e015c5ad920e80af00fc02b8079204901ee00284b32c5a00e40068659016222cc9e793b705f21c3476e86f10be6044203cc0050d7a00e400686590a2201dc3ae80d116b6026c9a18007241a02c445993cf276e0be438686f10e99015e005800522fe053cb02916e807f002c00286bd007e2d6c8b7403f800a002c35e807d001a1964150895b16b648340b7871f16c900d60058469085a06aa012c00500be0404c3480ce801b0364006401f992e44ea00dc2870009005e150887a801b0014ae084bf227600140058511001a005cbbe95c1097e12cc3b4801f003600d4061819100ae0a1c6c182a110f6312c06280e908860094ad1872105ce06bc03c4035800a002c3b482871b060b4ccc8913b16e22dec43d89cb26121f5c3e7971316ce2dac1b7879716f20eac1e08924803700140058511001a570425980170ed2007c25f9181003600d489d401f815200140f780450101006e05480050016005cae084bf001a144465487690322015cbbe803f011a006c028801f0e4201cc1bb8d3900490146002800b01f100fe002800b0a22003400b80c30ed2570425f819100ae5df462580c501d2110c01295a30e420dda01ac005002e570400587072efa360c03d90a30b6e053a00bc0050016570425f977d007e0b4c00685110ef212cc1438d83006a005c0289907019e0bc40458ad1110603c44e5811681e306bc078408b801644ec0918c7b18fe1afc63e4035800a002c288800d2b8212fcbbe803f05a61de424a803505de4c0c0458361035e0494078c00b05de360c4e58ad111060454634408ba656049201ac0a9000a002c288800d2b82125425f977d007e0b4c07f8e37089a09fc1b18035265603c405c808a822f02a408e40ff800a002c054851100e60034bbe95c1097e00fc07f8361062a52343bc8453325a0d24178811711060476bdb8164822f002c17882d3024903fe00582d3265664b4045c2f1024900fe002800d0a22015c01f808b069e) (ReplayFast.packedGroup 6 0x29c03b81df032605440138635032e07d4006913b003204840e2813500fa5accc7b83e319ba32b40458cca802f029c00080690326054400381c50002026400280db000201a40ac80f10c6a001c05381e302a209fc01e8769295e054c3eb8193032e048403b8027002e00ac1bb8ca7235e32949b7819b0165005e00280db000201a40ac80f10c6a001c05381e302a209fc00b871f026264340d081d1313100f605388210e2e1c744c581a48057029c03480cf042e0046023809480030014000800b8eca036c006807b0f65000689e800501b618d403b800d014e006401e8e4f30764fdc05680c10cce22cc3ac84b90ede1b9caf193b721a6077c04d8001312d001600280110cb200ac00581b1013e01640488132801701dc00880511c9e02ec3b2800d014e002a028d137002219649c381751f4100ae008876500ee01a40d880a7001a00ac024800a805701a4053800702a2064c0e2807e802f029c03480cf0326054401881630171004600880050ed24504053876900ee026c98e8e4f002e027c35e8091022e4ef45bd8007219a20dc8694017814e01a400ac151008e04bc0c98095000e0712008c053263a029c0418005000e030c008834f0332316c17395a3032659ba008c077014e1da400380e7018600440c980ff03c6054c0e2828504fe03f48dd813b012a005c04f40119c9e0164034809f00ae0244903802b07b5001689e8015227600b488d870700b600447278015227604f49fb88af261e010400680a72582120c242828b0a9219640028050802b1c1c02d800d0cbe0224383801481130044727983b009d016e38380bf010644dc0448175079644dc0bf817508de02843838077001a3fbc7df858101c6016c7fa408981122a54c1d4089801a02dca578089270d02fe0088e4e816f011c09780968167011c0978095020a03141c38126814b0c849f582f900b203fa04fc765227501ce145812b0851005600c80151c12393a00ac03d007e00b409e806b227e4fdc45993b71156028423780770de6625c89b98b101f64822000c7f917162e545c48015000100f601f8073013e028c01e813c813f01cc035910b007e036c0cb8635014e01dc00c813503ba01f435e802d0ede1b9c0ef81d51722578c5c58b81172a31ac5c4407d807e029c03b817701fe064c0e2807d0f660266024807f825e025203ec0ff014e078c14280cf018601fca4280b280e700fc05a875901b61ecc027406b8032393a027c1cf00430124010403d81b6029c00c809f0dd61d6436f8050804f1d1401e40218286052200cc00f002300643ac8010803f00348854011b25a44f400c801f263a029c008876f008600b409f81cb0042009c05f9136804f2f0489c8837227d008600c876f22810046032992d0ede004200fd92d0042531498e800d003200b4013913d003e029480f9027205e161c2808d02803f4c7400f4021a63a00640169022803f5b547bb401b838a026200cd4c5016e4c74006804f33025b3c0af801b0eba02d43d98155028a1824035800d0f6620bc09f80d5001a1ecc00c90308037057c006802101e61ecc0b08155111a006c05380c333024c7cb67804f263a062c01181cd00e601bc1b0868900fa007ca77994f020d00860af800d009e6604053811302ee1ecc067802103a603a20afd981009e029c0348151032605cc0f181c502bd05ce98f804f014e01a406780d102a205b60a6818282c70714108809481d3003408987b301d217dccd5811082bf09fc0758094829b05040a4c1490129027e00680db013e1eca085c069028203f203cc0790215027e04f80b50145047e1cb868882331d6484340d186ca047c08c81b5012a09240ec40b5816a05ca066c07101a20db2054c14d265610aa019c58d0c4e019c18380e4803b01dc019818f0d120d8c0548075003a078a054d64f001a02a43d98765019902361c7868880a3014c0408051049e02320a9c36306c2053a09ec049027a52bc04c4151814e01a40b1412380d2011c067816301322d3c04b40d982b200a203dc0a700ee18d4003807b01b101f603e8122823b01f408e411780fa045a04bc0971b05026604c8d82812b02546c1409d813a360a0a1c1431b0504e609c8d82828305046c141498582360a09ec2c51b05023e0478d82825f04f46c14047808e360a024c0491b0501a60348d82800b001400740218042003a01ac1f50069038e071800e8217189c085412d82be070200bc01700c902a600380a8815b02b4032410399760192011c0e10045010e02181d481e31b5409640b7816e003a022c033008901e603c800e80ff03c403f402d8eb200b207ac9d700c903be3e5800e812f01a404b409980d2026204ac0690129020e041800e81d301d407884b081ab07d406a40df871a04da059c075014e02ca05ac73d016901ee03d816e81b3029c00380e500fe030c64740d3814e001c2c980f500e20394647807e816b05cc0b78075014e1d04059c4b10be6067200ec1730e7a0072040c05300a209ac1a781348087010c040406b93965d4c97999192e4201ac0834085801a003a03dc5f300fd01e60d3881f01b9018605381a903c5016e282890c80ab04841f9403f810e0172010c0a7018603fc0f18193038a0d8c04680ef036500665e88cf70165003600c800d1c9d0066c9680192606016c0974019801a393c05a802103ea)))) (q (q (ReplayFast.packedGroup 6 0x1c00e863f006a01940118bb6807700049b54035800233a40bc800119d241a2011c859039610cc81f401d81da000442c8065006a043a003c001000600241d8801d0312001c032810f0872393cb86802316720f9c5ce40238006019421c8f751166040c9e596db227626fc5de86e71769001e00788590016003c0a8818f0046001c023816d018100ae1bb85ed0e7a0442011c859001e009c023802300360dda013c047014e009c022401b814e01a40c981510a62006a011c00f014e2164390802702c1007600e800110b218fc007800d014e094c00b87ad149a4ca495b83ed07b20d94082805f039a55d42b0401d801e029c42c809a802f005c5e08bbf10ba2eda00bc01717ee21ac5f4401790be21945f340038012003c053885902e206dc09f8017000606ec1f28391071e007401580230002216431f801100ca07c4355829719d2405a011c00f014e008ca97403785d60062015c00110b200240b8800f014e000c09f83e5002e0e441c7801d112205940db81bb018e0034c96805f020a004403281f101220a5c1408037175a04043dd806300561aac06587652e1a00fa01bc859001205c400780a7027e005c1c7992d00ca06dc0dd805f01fe0be42138037064623e4103803a807f000470a861b055d00ee0588e4e8057003c05380cf0bda0184060401d8016029c04d4009801e00ac5ca80091706219400e8b8a801300ac5ca8009001e029c42c801707222e145c888610a622e2a015c00f014e216404d800b814e010c42681bd0e8a17e408a4009801e029c42c80770012026c5ca40098002003c0028077001a20d40158b8b0012002c8f18759106e47a2015c00f003b14c45c2400b8002003c0028077001a18348ec400997162e54430886510ba2e445c186e91725000600e81a700120194a62800b000204fc01581cb0b99002e01e94c5001600740b58e4f2b5a22bc9878009006244ec96c913c80631dbc0074021801a413a00ec00f014e0004005802102365314344836306c20e4c018803b003a086c5988b6500de02443ac87e2807700c4010800b0002003c053811b0d120e4c1c4836106c602341f78065014e04845c18b6503920c7c5be873d032100c6010800b0002003c053811b0d120e241b0808d298a002401880c1180e014c01d803f119e008c084403f814e1574a478157039216ec02a403b8016000400780a702361a241c9836106c600240a7817d03c6061c08a8079217e072432682de8063531400481348043002401094c5026a008401894c5001e029c00080090076163407781c3025900ee01196eb018100c60108009298a04d4a62802100120304a62800f014e00040048945069e017ca9780ff0326024c01781c52c9e037404086df037d00ae007800d000200c48274021964600ac000800f1662008401d8b7f007e1dbc025403f800200ec5bf8b31004200fc025c13f17060efc81f403f801e2cc4010875d001e0034000800b0012413c837913b01ee41c201dc001001e02f40048e4f16620084006803b0ede413c704906e80770004007800916620084053813f01924ca45c1809b17222e54431907280572c8c598802b0016003c01d8021069e000480b403b80ca08e414b8b65018a0e1c08e402b8016003c591806507622dfc01d802b04720a5c5b280c5023a045c1ca86bd021a2e4201dc00f16fe0ec442c8633103e05541fc8ad11c1e2e42015cb23166200845bf85a107620dd419f890711ae06040a38903138e22740158b8307f2209401d87d317225c5c5c584e1020900ee5c18b7f001e029c000803b16ca0e545c8882b2e2e2e245c5862700da068a01dc28b07322e1437387ce8057003c05380010016000c00b8b65072202444df8b908043002c032800f014e00040ff820117062e2c0db8633000604dc5b28391070a024414b8b9102522dfa000c009010a442c00080868017011c0048085007e002c0258095018a01a405380cf01f2064c31a802b06da008401d404b825e002a022d2f32e420252015c0090056021401f402b801652bc06d400b801e002c014c0a7004f52bc091400b80d2029c0c98151004e046c014815501b200ac047800b03c6024c019c27f0995009e01380298c66189c03480a70326033c0a880090a62012c0b0873d0391009e0a88069014e064c06780090032055406c800b03be009c01480c10092034404a802b038900a65c58b89172a175c89c400b8012006403380450e7a054c0e280790e0a02a409a864d02490026005800f0eca0024a628e4f029644ec07a911a8017003c3b2802901a601d400580070066024a005c00b002b0004007400b810a01740058009801201a400780a7002900ee0978047033602540eb822e80130024007876501b10026034803b104e003c05387690012072418397788077013c01d40518ed2003a027c00f014e086a01dc069001e1da4004c007014e033c049803b0011012e85f806d012e027402483308077029cab7803b009614ec07240298a6200a201ec01f001d00c60009024805702d400680a70f6605dc0a8873d03b607240e64017836e04da001c1b701bd000601580170002054400281f50b42000c01880a700ee036c0ac81df00d2064c01394af0c6a003402796b3018263dc6678ccb0bae3372018c0311aad00ae00b800501b60004a57816110b2028c034815901e2) (q (ReplayFast.packedGroup 5 0x36006800e8037006c0074033815600ca004c0091975000e0078003023101c60a8800e80df059c007406d81fa003a033c0ab00e1018e001925280c302140e3405f8362003a02ec0ab0325016e0aa800e80030004b8640598eba003a02bc00904150156000882e80a702140019054809f02148ec404d810a000c8fd404b800602147ec4035810a00d2022c00906450106001905a807f000c893403b810a42c2017c00321a900b625c800e805702ac0674029810a000c740400b810a002a013c0032282003c3b4913c804b02148ee40098012003a010c02f004a4f349e0400d808e04e408540098012011403240098002010c0068027325a002401080650052045ccc8876908da2dcc4f281692abe22cc45793cb114e0292014c76f0085008601480a700d2011c0a88009008600b4010803b012a00ac075403b814e01a40c981510eba0712016c349005a00440628126805b029c0348151035600ae13f803a8043000401580a700d2064c0238151001264b4021800d084e2eb40a080210ed20304caa4021808e0082015c047014e0d4c01580e1031a01c4085810080570d4c02188190f12029c0348009325a109c0f083f10ed20302004d92d0012393a010c069032600b2004c043069e014c0538027001201a40a8814d03260084015802d819a00ca015c17b014e01a406781ad0326014c0a68151001a00ac0c7875d01fa071406b820f0cb24e1c9c08fcc805701a40fa875d01250086004813d00861da401f804b1382007e00092468013007c013834f005600e4004817b223600b40b78021227606b404880408073581c457930f114e00e4b0492c1090601ccc1d404b80024512022c027086243ea020c001248e274c2a497d90fb63fca015c7690085006e01580030002492c001804103ea55740bd88af24ba4844453930f2812006c09e913a8087000c8a0401b8072006c242960900e6120a01fc001001a475a019c0690066078a01dc75d03c500de0018001229500ae001802a806b000c8f0402b801a4782013d025000b003c000800d0009008e00190728043502489d401d8042003a00dc0af181d005e000863e801700048864009800244da001c001001e00340018005800a442a003c0190269000e000800910b2000c003803726d6003c00e88590016005c026818f006e006c15d811f057601940078531004610e45da401b801e029c42c806902a2009c067802b0035008e007853100022164c8c800f2e4201945e780230eca41bc0ae88012081008e42c93292ea62f44b11885f3322322a00bc03710b2005a00ec001001e00dc05388590c7e026c00bc03b002d001e000800310b2) (ReplayFast.packedGroup 3 0x2401a8003001200fc004807300ca001c96b802e800f009c00480370e0e004ccab8055000e2e4a009c009069e004c01a800300e6002400a80390081004e0048073069e000c01387070035002601880270e0e01ac00480648007019400b8051000600c40114003804e1c1c028801900ee00c40fd801700ea009c01b80630006005402f816f009a00a49fb804b035a1bcc28288ab02ea004a001c037004e393c029800301424fdc2378272802f01440fa802d00de00c400b805a80a3009c383800900d500de0288e4f00ca00dc004c009227501ce0288e4e806f00c401b4051804e1c1c00c402180a2010a007c0ab0041))) (q (ReplayFast.packedGroup 2 0x183c00d83ba8017002c00ac01900e60054010807300c24e1a011c0670001007e0768001808600c40108073003244ec000801f1fe6056c0128175002b56b445993cb00890006039803d002a197c000938680374d5c02b4013835a004a00cc2f90011005e003805c8027001c0154009800601c2003c0690007) (q (ReplayFast.packedGroup 1 0x124019805900850016005816b0002008c0038003000a005c00f804709960384006806d002256d4007400b802601cc002801f002a002c027803b003a) (ReplayFast.packedGroup 0 0x40048003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39234 : (runProg 6 (evenMask 217) (s39234,get4 s39234 0) p39234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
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
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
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
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h36 h38 h44 h72 h74 h85 h102 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have good : Claims4 f s39234 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3173,Z7387,(R u1 Z3 1)⟩,⟨Z790,(R (R Z3984 u8 8) u72 72),Z7771,Z790⟩,⟨(R u27 Z1559 27),Z5067,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2431,Z6920,Z2431,Z2431⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),(R u120 Z3299 120),Z7483,(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z977 91),Z4224,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5325 u22 22),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2585,Z7000,Z2585,Z2585⟩⟩,⟨⟨(R u74 Z506 74),Z3563,(R (R Z7585 u21 21) u85 85),(R u74 Z506 74)⟩,⟨Z1158,Z4656,Z1158,Z1158⟩,⟨(R u37 Z1970 37),Z5737,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 Z2738 101),(R (R Z7096 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z694 u10 10),Z3762,(R (R Z7672 u44 44) u108 108),(R Z694 u10 10)⟩,⟨(R u27 Z1403 27),(R (R (R Z4801 u8 8) u22 22) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2278 37),(R (R Z6810 u21 21) u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u120 Z2911 120),Z7306,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3201,(R (R Z7413 u21 21) u85 85),(R u65 Z24 65)⟩,⟨Z819,(R (R Z4014 u8 8) u72 72),(R (R Z7799 u44 44) u108 108),Z819⟩,⟨(R u91 Z1597 91),Z5116,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2458 u44 44),Z6940,(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3341,Z7504,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1008,(R Z4342 u22 22),Z1008,Z1008⟩,⟨Z1799,Z5415,Z1799,Z1799⟩,⟨(R Z2618 u59 59),(R (R Z7021 u44 44) u108 108),(R Z2618 u59 59),(R Z2618 u59 59)⟩⟩,⟨⟨(R u91 Z554 91),Z3613,(R (R Z7601 u21 21) u85 85),(R u91 Z554 91)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R Z4733 u8 8) u72 72),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨Z2011,Z6716,Z2011,Z2011⟩,⟨(R u120 Z2794 120),Z7118,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z713,Z3810,Z7699,Z713⟩,⟨Z1477,(R (R Z4836 u8 8) u72 72),Z1477,Z1477⟩,⟨Z2329,Z6838,Z2329,Z2329⟩,⟨(R u57 Z2951 57),(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3236 u59 59),Z7438,(R u1 Z42 1)⟩,⟨(R Z905 u22 22),Z4054,Z7817,(R Z905 u22 22)⟩,⟨Z1631,(R Z5152 u36 36),Z1631,Z1631⟩,⟨Z2485,Z6956,Z2485,Z2485⟩⟩,⟨⟨Z300,Z3390,Z7541,Z300⟩,⟨Z1029,Z4440,Z1029,Z1029⟩,⟨Z1857,(R (R Z5466 u22 22) u36 36),Z1857,Z1857⟩,⟨Z2651,(R (R Z7055 u21 21) u85 85),Z2651,Z2651⟩⟩,⟨⟨(R u74 Z605 74),Z3651,(R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108),(R u74 Z605 74)⟩,⟨(R Z1329 u25 25),(R (R Z4761 u8 8) u72 72),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u121 Z2102 121),(R (R Z6741 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2839 120),(R (R Z7145 u44 44) u108 108),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z744,Z3841,Z7726,Z744⟩,⟨Z1513,(R (R Z4858 u8 8) u72 72),Z1513,Z1513⟩,⟨Z2367,(R (R Z6865 u44 44) u108 108),Z2367,Z2367⟩,⟨Z2998,Z7347,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3270,Z7463,(R u1 Z92 1)⟩,⟨Z927,(R Z4150 u36 36),Z7833,Z927⟩,⟨Z1652,Z5192,Z1652,Z1652⟩,⟨Z2554,Z6978,Z2554,Z2554⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3472,Z7562,(R u74 (R u65 Z437 65) 74)⟩,⟨Z1136,Z4552,Z1136,Z1136⟩,⟨(R u101 Z1894 101),(R Z5506 u22 22),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 Z2686 120),Z7078,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z665,Z3713,Z7643,Z665⟩,⟨(R u91 Z1379 91),(R (R Z4782 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2164 u108 108),Z6782,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u120 Z2895 120),Z7162,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z765,Z3880,(R (R Z7753 u44 44) u108 108),Z765⟩,⟨Z1539,(R (R Z4882 u8 8) u72 72),Z1539,Z1539⟩,⟨Z2401,Z6886,Z2401,Z2401⟩,⟨(R u57 Z3117 57),(R (R Z7370 u44 44) u108 108),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3180,Z7391,(R u1 Z7 1)⟩,⟨(R Z799 u8 8),(R (R (R Z3992 u8 8) u22 22) u72 72),(R (R Z7777 u44 44) u108 108),(R Z799 u8 8)⟩,⟨(R u27 Z1566 27),Z5077,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2435,Z6926,Z2435,Z2435⟩⟩,⟨⟨Z175,(R u120 Z3305 120),(R (R Z7489 u21 21) u85 85),Z175⟩,⟨Z985,(R Z4256 u22 22),Z985,Z985⟩,⟨Z1752,Z5356,Z1752,Z1752⟩,⟨Z2589,Z7008,Z2589,Z2589⟩⟩,⟨⟨(R u74 Z510 74),Z3570,(R (R Z7589 u21 21) u85 85),(R u74 Z510 74)⟩,⟨Z1180,Z4668,Z1180,Z1180⟩,⟨(R u37 Z1974 37),(R Z5780 u36 36),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2758,(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),Z2758,Z2758⟩⟩,⟨⟨Z701,Z3776,Z7676,Z701⟩,⟨(R u91 Z1423 91),(R (R (R Z4805 u8 8) u22 22) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2287 37),(R (R Z6814 u21 21) u85 85),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2931 121),Z7310,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3205,(R (R Z7418 u21 21) u85 85),(R u65 Z28 65)⟩,⟨Z826,(R (R Z4022 u8 8) u72 72),Z7803,Z826⟩,⟨Z1608,(R Z5128 u36 36),Z1608,Z1608⟩,⟨Z2464,Z6944,Z2464,Z2464⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3359,Z7512,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1013,(R Z4360 u22 22),Z1013,Z1013⟩,⟨Z1812,(R Z5441 u22 22),Z1812,Z1812⟩,⟨Z2627,Z7025,Z2627,Z2627⟩⟩,⟨⟨Z560,Z3619,(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),Z560⟩,⟨Z1228,(R (R Z4749 u8 8) u72 72),Z1228,Z1228⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6720,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2817,Z7128,Z2817,Z2817⟩⟩,⟨⟨Z717,Z3816,(R (R Z7714 u44 44) u108 108),Z717⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z4842 u8 8) u72 72),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2342,Z6845,Z2342,Z2342⟩,⟨(R u57 Z2955 57),(R (R Z7329 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3247,Z7442,(R u65 Z64 65)⟩,⟨Z910,Z4080,(R (R Z7821 u44 44) u108 108),Z910⟩,⟨Z1640,Z5160,Z1640,Z1640⟩,⟨(R u57 Z2490 57),(R (R Z6961 u21 21) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z324 u8 8),Z3434,Z7545,(R Z324 u8 8)⟩,⟨Z1033,Z4480,Z1033,Z1033⟩,⟨(R Z1866 u108 108),(R Z5481 u22 22),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2672 u36 36) u56 56),Z7062,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨Z621,Z3668,(R (R Z7621 u21 21) u85 85),Z621⟩,⟨(R u74 Z1345 74),(R (R Z4766 u8 8) u72 72),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2117,Z6746,Z2117,Z2117⟩,⟨Z2847,Z7150,Z2847,Z2847⟩⟩,⟨⟨Z751,Z3860,(R (R Z7734 u44 44) u108 108),Z751⟩,⟨(R Z1525 u22 22),(R (R (R Z4862 u8 8) u36 36) u72 72),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2376 u102 102),Z6870,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R (R Z3075 u44 44) u59 59),Z7351,(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3277,(R (R Z7468 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z932,Z4162,Z7837,Z932⟩,⟨Z1656,(R Z5214 u22 22),Z1656,Z1656⟩,⟨Z2563,Z6986,Z2563,Z2563⟩⟩,⟨⟨(R u65 Z450 65),Z3495,(R (R Z7569 u21 21) u85 85),(R u65 Z450 65)⟩,⟨Z1140,(R Z4564 u36 36),Z1140,Z1140⟩,⟨(R u101 Z1898 101),(R Z5616 u36 36),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2691 120),Z7083,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z670,Z3722,Z7648,Z670⟩,⟨(R u91 Z1388 91),(R (R Z4787 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z6793 u21 21) u85 85),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u120 Z2899 120),Z7168,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z771,Z3885,Z7757,Z771⟩,⟨Z1544,(R (R Z4888 u8 8) u72 72),Z1544,Z1544⟩,⟨Z2407,Z6891,Z2407,Z2407⟩,⟨(R u121 Z3137 121),Z7375,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3192,Z7396,(R u1 Z11 1)⟩,⟨Z804,(R (R Z4000 u8 8) u72 72),(R (R Z7781 u44 44) u108 108),Z804⟩,⟨(R u91 Z1580 91),(R (R Z5092 u22 22) u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2443,Z6930,Z2443,Z2443⟩⟩,⟨⟨Z183,Z3309,(R (R Z7493 u21 21) u85 85),Z183⟩,⟨Z995,(R Z4316 u22 22),Z995,Z995⟩,⟨(R Z1761 u102 102),Z5372,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2593,Z7013,Z2593,Z2593⟩⟩,⟨⟨(R u27 Z522 27),Z3577,(R (R Z7593 u21 21) u85 85),(R u27 Z522 27)⟩,⟨Z1194,Z4672,Z1194,Z1194⟩,⟨(R u101 Z1988 101),Z5846,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7104 u21 21) u85 85),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z705,Z3786,Z7688,Z705⟩,⟨(R u91 Z1427 91),(R (R (R Z4810 u8 8) u22 22) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2310 101),Z6819,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2940 121),Z7315,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3209,(R (R Z7422 u21 21) u85 85),(R u65 Z32 65)⟩,⟨(R u65 Z859 65),(R (R Z4028 u8 8) u72 72),Z7807,(R u65 Z859 65)⟩,⟨Z1620,Z5136,Z1620,Z1620⟩,⟨Z2471,Z6948,Z2471,Z2471⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z3376,(R (R Z7524 u44 44) u108 108),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨Z1018,(R Z4368 u22 22),Z1018,Z1018⟩,⟨Z1817,(R Z5452 u22 22),Z1817,Z1817⟩,⟨Z2639,Z7029,Z2639,Z2639⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3635,(R (R Z7609 u21 21) u85 85),(R (R Z588 u10 10) u44 44)⟩,⟨(R u120 Z1234 120),(R (R (R Z4753 u8 8) u22 22) u72 72),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u120 Z2054 120),Z6726,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R Z2827 u56 56),Z7135,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z726,Z3822,Z7718,Z726⟩,⟨Z1500,(R (R Z4847 u8 8) u72 72),Z1500,Z1500⟩,⟨(R Z2351 u38 38),Z6857,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2975 121),(R (R Z7336 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3259 u123 123),Z7447,(R u65 Z68 65)⟩,⟨Z916,Z4112,(R (R Z7825 u44 44) u108 108),Z916⟩,⟨Z1644,Z5172,Z1644,Z1644⟩,⟨(R u121 Z2525 121),(R (R Z6965 u21 21) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z349 u72 72),Z3443,(R (R Z7549 u44 44) u108 108),(R Z349 u72 72)⟩,⟨Z1037,Z4526,Z1037,Z1037⟩,⟨(R Z1870 u108 108),(R Z5489 u22 22),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2677,Z7067,Z2677,Z2677⟩⟩,⟨⟨Z643,Z3691,(R (R Z7625 u21 21) u85 85),Z643⟩,⟨Z1351,(R (R Z4770 u8 8) u72 72),Z1351,Z1351⟩,⟨(R (R Z2141 u10 10) u44 44),Z6767,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u120 Z2887 120),(R (R Z7154 u44 44) u108 108),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z755,Z3864,Z7740,Z755⟩,⟨Z1529,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1529,Z1529⟩,⟨(R Z2380 u102 102),Z6875,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R Z3100 u123 123),Z7357,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3286 u56 56),(R (R Z7472 u44 44) u108 108),(R u65 Z125 65)⟩,⟨(R u27 Z941 27),Z4180,Z7843,(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5261,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2574,Z6991,Z2574,Z2574⟩⟩,⟨⟨(R u74 Z492 74),Z3539,(R (R Z7574 u21 21) u85 85),(R u74 Z492 74)⟩,⟨(R Z1144 u85 85),(R Z4584 u36 36),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1903 101),Z5677,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2700,(R (R Z7088 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨Z675,Z3746,Z7655,Z675⟩,⟨(R u27 Z1395 27),(R (R Z4792 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2211,(R (R Z6799 u44 44) u108 108),Z2211,Z2211⟩,⟨(R u120 Z2903 120),Z7296,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z775,Z3890,Z7761,Z775⟩,⟨Z1548,(R (R Z4897 u8 8) u72 72),Z1548,Z1548⟩,⟨Z2415,Z6895,Z2415,Z2415⟩,⟨(R u121 Z3144 121),(R (R Z7379 u44 44) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3197,Z7405,(R u65 Z20 65)⟩,⟨Z810,(R (R Z4008 u8 8) u72 72),Z7791,Z810⟩,⟨(R u91 Z1590 91),(R Z5099 u22 22),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2450,Z6934,Z2450,Z2450⟩⟩,⟨⟨(R Z190 u72 72),Z3322,(R (R Z7497 u21 21) u85 85),(R Z190 u72 72)⟩,⟨Z1002,(R Z4328 u22 22),Z1002,Z1002⟩,⟨Z1782,(R Z5379 u36 36),Z1782,Z1782⟩,⟨Z2604,(R (R Z7017 u44 44) u108 108),Z2604,Z2604⟩⟩,⟨⟨(R u91 Z544 91),Z3595,(R (R Z7597 u21 21) u85 85),(R u91 Z544 91)⟩,⟨(R Z1198 u85 85),Z4726,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1998 101),Z5860,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2784,Z7109,Z2784,Z2784⟩⟩,⟨⟨(R u74 Z709 74),Z3792,Z7693,(R u74 Z709 74)⟩,⟨Z1446,(R (R Z4819 u8 8) u72 72),Z1446,Z1446⟩,⟨(R u101 Z2317 101),Z6833,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2947 57),(R (R Z7321 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3225,Z7429,(R u1 Z36 1)⟩,⟨Z883,(R (R Z4042 u8 8) u72 72),Z7811,Z883⟩,⟨Z1626,Z5146,Z1626,Z1626⟩,⟨Z2481,(R (R Z6952 u44 44) u108 108),Z2481,Z2481⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3384,(R (R Z7532 u44 44) u108 108),(R (R Z295 u72 72) u102 102)⟩,⟨Z1025,Z4396,Z1025,Z1025⟩,⟨Z1850,(R Z5459 u22 22),Z1850,Z1850⟩,⟨(R Z2645 u123 123),Z7033,(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨(R u74 Z593 74),Z3642,(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),(R u74 Z593 74)⟩,⟨(R u120 Z1245 120),(R (R Z4757 u8 8) u72 72),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u57 Z2076 57),Z6732,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u120 Z2833 120),Z7140,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z732,Z3833,Z7722,Z732⟩,⟨Z1506,(R (R Z4853 u8 8) u72 72),Z1506,Z1506⟩,⟨Z2356,Z6861,Z2356,Z2356⟩,⟨(R u121 Z2979 121),Z7341,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨Z88,Z3264,(R (R Z7454 u44 44) u108 108),Z88⟩,⟨Z922,Z4128,(R (R Z7829 u44 44) u108 108),Z922⟩,⟨Z1648,Z5180,Z1648,Z1648⟩,⟨Z2541,(R (R Z6969 u21 21) u85 85),Z2541,Z2541⟩⟩,⟨⟨(R u1 Z417 1),Z3463,Z7554,(R u1 Z417 1)⟩,⟨Z1132,Z4544,Z1132,Z1132⟩,⟨(R u37 Z1881 37),(R Z5494 u22 22),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2681,Z7074,Z2681,Z2681⟩⟩,⟨⟨Z654,Z3707,(R (R Z7629 u21 21) u85 85),Z654⟩,⟨(R u27 Z1363 27),(R (R Z4776 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2160,(R (R Z6772 u44 44) u108 108),Z2160,Z2160⟩,⟨(R u120 Z2891 120),Z7158,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z760,Z3874,(R (R Z7749 u44 44) u108 108),Z760⟩,⟨Z1535,(R (R Z4875 u8 8) u72 72),Z1535,Z1535⟩,⟨Z2389,Z6880,Z2389,Z2389⟩,⟨Z3105,Z7361,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u120 Z3292 120),Z7476,(R u65 Z130 65)⟩,⟨(R u91 Z967 91),Z4204,Z7848,(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5320 u22 22),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2581,Z6995,Z2581,Z2581⟩⟩,⟨⟨(R u74 Z498 74),Z3546,(R (R Z7579 u21 21) u85 85),(R u74 Z498 74)⟩,⟨Z1148,Z4640,Z1148,Z1148⟩,⟨(R u37 Z1960 37),(R Z5715 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2722 u21 21),Z7092,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z685,Z3754,(R (R Z7668 u44 44) u108 108),Z685⟩,⟨(R u27 Z1399 27),(R (R Z4797 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z6806 u21 21) u85 85),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R u120 Z2907 120),Z7301,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z783,(R (R Z3978 u8 8) u72 72),Z7766,Z783⟩,⟨Z1552,(R Z4906 u22 22),Z1552,Z1552⟩,⟨Z2424,Z6900,Z2424,Z2424⟩,⟨Z3158,Z7383,Z3158,Z3158⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3174,Z7388,(R u1 Z4 1)⟩,⟨Z793,(R (R Z3986 u8 8) u72 72),Z7773,Z793⟩,⟨(R u27 Z1560 27),Z5071,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2432,Z6921,Z2432,Z2432⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),(R u120 Z3301 120),Z7485,(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z979 91),Z4226,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5341,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2586,(R (R Z7002 u44 44) u108 108),Z2586,Z2586⟩⟩,⟨⟨(R u74 Z507 74),Z3564,(R (R Z7586 u21 21) u85 85),(R u74 Z507 74)⟩,⟨Z1167,Z4662,Z1167,Z1167⟩,⟨(R u37 Z1971 37),Z5745,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u101 Z2740 101),(R (R Z7097 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u74 Z698 74),Z3763,Z7673,(R u74 Z698 74)⟩,⟨(R u27 Z1404 27),(R (R (R Z4802 u8 8) u22 22) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2281 37),(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2917 57),(R (R Z7307 u21 21) u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3202,(R (R Z7414 u21 21) u85 85),(R u65 Z25 65)⟩,⟨Z822,(R (R Z4016 u8 8) u72 72),(R (R Z7800 u44 44) u108 108),Z822⟩,⟨(R u91 Z1598 91),Z5124,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2460 u44 44),Z6941,(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3351,(R (R Z7505 u44 44) u108 108),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1009,(R Z4344 u22 22),Z1009,Z1009⟩,⟨Z1800,Z5417,Z1800,Z1800⟩,⟨Z2621,Z7022,Z2621,Z2621⟩⟩,⟨⟨(R u91 Z555 91),Z3614,(R (R Z7602 u21 21) u85 85),(R u91 Z555 91)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z4736 u8 8) u22 22) u72 72),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6717,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2797,(R (R Z7121 u44 44) u108 108),Z2797,Z2797⟩⟩,⟨⟨(R u74 Z714 74),Z3811,(R (R Z7705 u44 44) u108 108),(R u74 Z714 74)⟩,⟨Z1483,(R (R Z4838 u8 8) u72 72),Z1483,Z1483⟩,⟨Z2335,(R (R Z6841 u44 44) u108 108),Z2335,Z2335⟩,⟨(R u57 Z2952 57),(R (R Z7326 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3237 u59 59),Z7439,(R u1 Z45 1)⟩,⟨(R Z906 u22 22),Z4068,(R (R Z7818 u44 44) u108 108),(R Z906 u22 22)⟩,⟨Z1632,(R Z5154 u36 36),Z1632,Z1632⟩,⟨(R Z2486 u108 108),Z6957,(R Z2486 u108 108),(R Z2486 u108 108)⟩⟩,⟨⟨(R Z321 u8 8),Z3403,Z7542,(R Z321 u8 8)⟩,⟨Z1030,Z4444,Z1030,Z1030⟩,⟨Z1860,(R (R Z5468 u22 22) u36 36),Z1860,Z1860⟩,⟨Z2656,Z7057,Z2656,Z2656⟩⟩,⟨⟨Z608,Z3661,(R (R Z7618 u21 21) u85 85),Z608⟩,⟨(R (R Z1330 u10 10) u25 25),(R (R Z4762 u8 8) u72 72),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u121 Z2106 121),Z6742,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2840 120),Z7146,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z747,Z3854,Z7728,Z747⟩,⟨Z1516,(R (R (R Z4859 u8 8) u36 36) u72 72),Z1516,Z1516⟩,⟨Z2368,(R (R Z6866 u44 44) u108 108),Z2368,Z2368⟩,⟨Z3052,Z7348,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3271,Z7465,(R u1 Z99 1)⟩,⟨Z929,(R Z4152 u36 36),Z7834,Z929⟩,⟨Z1653,Z5199,Z1653,Z1653⟩,⟨Z2557,Z6982,Z2557,Z2557⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3475,Z7564,(R u74 (R u65 Z441 65) 74)⟩,⟨Z1137,(R Z4556 u36 36),Z1137,Z1137⟩,⟨(R u101 Z1895 101),(R Z5508 u22 22),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2687,Z7080,Z2687,Z2687⟩⟩,⟨⟨Z666,Z3716,(R (R Z7645 u44 44) u108 108),Z666⟩,⟨(R u91 Z1380 91),(R (R Z4783 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2170,Z6787,Z2170,Z2170⟩,⟨(R u120 Z2896 120),Z7165,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z766,Z3881,Z7754,Z766⟩,⟨Z1540,(R (R Z4884 u8 8) u72 72),Z1540,Z1540⟩,⟨Z2403,Z6887,Z2403,Z2403⟩,⟨(R u57 Z3118 57),Z7371,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3181,Z7392,(R u1 Z8 1)⟩,⟨(R Z801 u8 8),(R (R Z3994 u8 8) u72 72),(R (R Z7778 u44 44) u108 108),(R Z801 u8 8)⟩,⟨(R u27 Z1570 27),(R Z5078 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2437,Z6927,Z2437,Z2437⟩⟩,⟨⟨Z176,Z3306,(R (R Z7490 u21 21) u85 85),Z176⟩,⟨Z989,Z4260,Z989,Z989⟩,⟨Z1753,(R Z5363 u36 36),Z1753,Z1753⟩,⟨Z2590,Z7010,Z2590,Z2590⟩⟩,⟨⟨(R u74 Z511 74),Z3572,(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),(R u74 Z511 74)⟩,⟨Z1182,Z4669,Z1182,Z1182⟩,⟨(R u101 Z1985 101),(R Z5786 u36 36),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7101 u21 21) u85 85),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z702 74),Z3780,Z7678,(R u74 Z702 74)⟩,⟨(R u91 Z1424 91),(R (R (R Z4806 u8 8) u22 22) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2291 37),(R (R Z6815 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2932 121),Z7311,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3206,(R (R Z7419 u21 21) u85 85),(R u65 Z29 65)⟩,⟨(R Z827 u72 72),(R (R Z4023 u8 8) u72 72),Z7804,(R Z827 u72 72)⟩,⟨Z1614,Z5131,Z1614,Z1614⟩,⟨Z2465,Z6945,Z2465,Z2465⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3372,(R (R Z7515 u44 44) u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1014,(R Z4362 u22 22),Z1014,Z1014⟩,⟨Z1813,(R Z5443 u22 22),Z1813,Z1813⟩,⟨Z2630,Z7026,Z2630,Z2630⟩⟩,⟨⟨Z565,Z3620,(R (R Z7606 u21 21) u85 85),Z565⟩,⟨Z1229,(R (R Z4750 u8 8) u72 72),Z1229,Z1229⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6723,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2819,(R (R Z7130 u44 44) u108 108),Z2819,Z2819⟩⟩,⟨⟨Z721,Z3817,(R (R Z7715 u44 44) u108 108),Z721⟩,⟨(R Z1496 u89 89),(R (R Z4843 u8 8) u72 72),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2345,Z6847,Z2345,Z2345⟩,⟨(R u57 Z2956 57),(R (R Z7330 u21 21) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3251,Z7443,(R u65 Z65 65)⟩,⟨Z911,(R Z4084 u36 36),(R (R Z7822 u44 44) u108 108),Z911⟩,⟨Z1641,Z5162,Z1641,Z1641⟩,⟨(R u121 Z2516 121),(R (R Z6962 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z346,Z3437,(R (R Z7546 u44 44) u108 108),Z346⟩,⟨Z1034,Z4512,Z1034,Z1034⟩,⟨Z1867,(R Z5482 u22 22),Z1867,Z1867⟩,⟨(R (R Z2673 u36 36) u56 56),Z7064,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨Z639,Z3670,(R (R Z7622 u21 21) u85 85),Z639⟩,⟨(R u74 Z1347 74),(R (R Z4767 u8 8) u72 72),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2122,Z6764,Z2122,Z2122⟩,⟨Z2850,Z7151,Z2850,Z2850⟩⟩,⟨⟨Z752,Z3861,Z7735,Z752⟩,⟨(R Z1526 u22 22),(R (R (R Z4863 u8 8) u36 36) u72 72),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2377 u102 102),Z6871,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R (R Z3076 u44 44) u59 59),Z7353,(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3280,(R (R Z7469 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z933,Z4164,Z7838,Z933⟩,⟨Z1657,(R Z5215 u22 22),Z1657,Z1657⟩,⟨Z2570,Z6987,Z2570,Z2570⟩⟩,⟨⟨(R u74 Z486 74),Z3508,(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),(R u74 Z486 74)⟩,⟨Z1141,(R Z4568 u36 36),Z1141,Z1141⟩,⟨(R u101 Z1899 101),Z5636,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2692 120),Z7084,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z671,Z3724,Z7649,Z671⟩,⟨(R u91 Z1390 91),(R (R Z4788 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2194 u44 44) u59 59),Z6794,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u120 Z2900 120),Z7169,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z772,Z3886,Z7758,Z772⟩,⟨Z1545,(R (R Z4892 u8 8) u72 72),Z1545,Z1545⟩,⟨Z2409,Z6892,Z2409,Z2409⟩,⟨(R u121 Z3138 121),Z7376,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3193,(R (R Z7398 u21 21) u85 85),(R u1 Z16 1)⟩,⟨Z806,(R (R Z4002 u8 8) u72 72),Z7783,Z806⟩,⟨(R u91 Z1584 91),(R Z5093 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2444,Z6931,Z2444,Z2444⟩⟩,⟨⟨Z187,(R u120 Z3310 120),(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),Z187⟩,⟨Z999,(R Z4320 u22 22),Z999,Z999⟩,⟨Z1762,(R Z5373 u36 36),Z1762,Z1762⟩,⟨Z2594,Z7014,Z2594,Z2594⟩⟩,⟨⟨(R u27 Z524 27),Z3579,(R (R Z7594 u21 21) u85 85),(R u27 Z524 27)⟩,⟨(R Z1195 u85 85),Z4676,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1995 101),Z5850,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R Z7105 u21 21) u85 85),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨Z706,Z3787,(R (R Z7690 u44 44) u108 108),Z706⟩,⟨(R u91 Z1428 91),(R (R (R Z4811 u8 8) u22 22) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2311 101),(R (R Z6822 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2942 121),Z7317,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3210,Z7426,(R u65 Z33 65)⟩,⟨(R u65 Z866 65),(R (R Z4032 u8 8) u72 72),Z7808,(R u65 Z866 65)⟩,⟨Z1621,Z5137,Z1621,Z1621⟩,⟨Z2475,Z6949,Z2475,Z2475⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z3378,Z7525,(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨Z1019,Z4372,Z1019,Z1019⟩,⟨Z1845,(R (R Z5454 u22 22) u36 36),Z1845,Z1845⟩,⟨(R Z2641 u123 123),Z7030,(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3637,(R (R Z7610 u21 21) u85 85),(R (R Z589 u10 10) u44 44)⟩,⟨(R u120 Z1236 120),(R (R Z4754 u8 8) u72 72),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R (R Z2059 u72 72) u102 102),Z6727,(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,⟨(R Z2829 u56 56),Z7136,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z727,Z3823,Z7719,Z727⟩,⟨Z1501,(R (R Z4848 u8 8) u72 72),Z1501,Z1501⟩,⟨(R Z2353 u38 38),Z6858,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2976 121),Z7337,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z3260 u123 123),Z7448,(R u74 (R u65 Z69 65) 74)⟩,⟨Z918,Z4120,(R (R Z7826 u44 44) u108 108),Z918⟩,⟨Z1645,Z5175,Z1645,Z1645⟩,⟨(R u121 Z2529 121),(R (R Z6966 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z350 u72 72),Z3446,(R (R Z7550 u44 44) u108 108),(R Z350 u72 72)⟩,⟨Z1038,Z4528,Z1038,Z1038⟩,⟨(R u37 Z1878 37),(R Z5491 u22 22),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u120 Z2678 120),Z7068,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z645,Z3692,(R (R Z7626 u21 21) u85 85),Z645⟩,⟨(R u74 Z1352 74),(R (R Z4772 u8 8) u72 72),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2148,Z6768,Z2148,Z2148⟩,⟨(R u120 Z2888 120),(R (R Z7155 u44 44) u108 108),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z757,Z3866,Z7745,Z757⟩,⟨Z1531,(R (R Z4869 u8 8) u72 72),Z1531,Z1531⟩,⟨(R Z2381 u102 102),Z6876,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R (R Z3101 u108 108) u123 123),Z7358,(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3288 u56 56),(R (R Z7473 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R u27 Z945 27),Z4182,Z7844,(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5282,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2577,Z6992,Z2577,Z2577⟩⟩,⟨⟨(R u74 Z495 74),Z3540,(R (R Z7575 u21 21) u85 85),(R u74 Z495 74)⟩,⟨(R Z1145 u85 85),Z4624,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R u101 Z1904 101) u102 102),Z5691,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R u37 Z2703 37),Z7089,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z679,Z3747,Z7656,Z679⟩,⟨(R u27 Z1396 27),(R (R Z4793 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2214,Z6800,Z2214,Z2214⟩,⟨(R u120 Z2904 120),Z7297,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z776,Z3891,Z7762,Z776⟩,⟨Z1549,(R (R Z4901 u8 8) u72 72),Z1549,Z1549⟩,⟨Z2418,Z6897,Z2418,Z2418⟩,⟨(R u121 Z3149 121),(R (R Z7380 u44 44) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3198,Z7406,(R u65 Z21 65)⟩,⟨Z813,(R (R (R Z4009 u8 8) u36 36) u72 72),Z7794,Z813⟩,⟨(R u91 Z1591 91),(R Z5100 u22 22),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2451,Z6935,Z2451,Z2451⟩⟩,⟨⟨Z191,Z3326,(R (R Z7498 u21 21) u85 85),Z191⟩,⟨Z1003,(R (R Z4332 u22 22) u36 36),Z1003,Z1003⟩,⟨(R Z1787 u36 36),Z5400,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2606,(R (R Z7018 u44 44) u108 108),Z2606,Z2606⟩⟩,⟨⟨(R u91 Z546 91),Z3596,(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),(R u91 Z546 91)⟩,⟨Z1199,Z4728,Z1199,Z1199⟩,⟨(R u101 Z1999 101),Z5861,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2788,(R (R Z7111 u44 44) u108 108),Z2788,Z2788⟩⟩,⟨⟨(R u74 Z710 74),Z3794,Z7695,(R u74 Z710 74)⟩,⟨Z1447,(R (R Z4826 u8 8) u72 72),Z1447,Z1447⟩,⟨(R u101 Z2320 101),Z6834,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2948 57),(R (R Z7322 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3232 u59 59),Z7430,(R u1 Z38 1)⟩,⟨Z887,(R (R Z4044 u8 8) u72 72),Z7812,Z887⟩,⟨Z1628,(R Z5149 u36 36),Z1628,Z1628⟩,⟨(R Z2482 u108 108),Z6953,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3385,Z7533,(R (R Z296 u72 72) u102 102)⟩,⟨Z1026,Z4400,Z1026,Z1026⟩,⟨Z1851,(R Z5461 u22 22),Z1851,Z1851⟩,⟨(R Z2646 u123 123),Z7034,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z596,Z3644,(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),Z596⟩,⟨(R Z1248 u72 72),(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u121 Z2093 121),Z6734,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2834 120),Z7141,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z733,Z3835,Z7723,Z733⟩,⟨Z1507,(R (R Z4854 u8 8) u72 72),Z1507,Z1507⟩,⟨Z2361,Z6862,Z2361,Z2361⟩,⟨(R u121 Z2980 121),Z7343,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3265,Z7460,(R u1 Z89 1)⟩,⟨Z924,(R Z4130 u22 22),(R (R Z7830 u44 44) u108 108),Z924⟩,⟨Z1649,Z5182,Z1649,Z1649⟩,⟨Z2547,(R (R Z6970 u21 21) u85 85),Z2547,Z2547⟩⟩,⟨⟨(R u1 Z424 1),Z3465,Z7555,(R u1 Z424 1)⟩,⟨Z1133,Z4546,Z1133,Z1133⟩,⟨(R u37 Z1882 37),(R Z5496 u22 22),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2683,(R (R Z7075 u44 44) u108 108),Z2683,Z2683⟩⟩,⟨⟨Z656,Z3708,(R (R Z7631 u21 21) u85 85),Z656⟩,⟨(R u27 Z1371 27),(R (R Z4777 u8 8) u72 72),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u74 Z2161 74),Z6773,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u120 Z2892 120),Z7159,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z761,Z3875,(R (R Z7750 u44 44) u108 108),Z761⟩,⟨Z1536,(R (R Z4876 u8 8) u72 72),Z1536,Z1536⟩,⟨Z2392,Z6881,Z2392,Z2392⟩,⟨(R u57 Z3106 57),(R (R Z7363 u44 44) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨Z139,Z3294,Z7477,Z139⟩,⟨(R u91 Z970 91),Z4208,Z7849,(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5321 u22 22),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2582,Z6996,Z2582,Z2582⟩⟩,⟨⟨(R u74 Z499 74),Z3547,(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),(R u74 Z499 74)⟩,⟨Z1154,Z4648,Z1154,Z1154⟩,⟨(R u37 Z1961 37),Z5730,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u101 Z2729 101),Z7093,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z686,Z3756,(R (R Z7669 u44 44) u108 108),Z686⟩,⟨(R u27 Z1400 27),(R (R Z4798 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z6807 u21 21) u85 85),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨(R u120 Z2908 120),Z7303,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z784,(R (R Z3979 u8 8) u72 72),Z7768,Z784⟩,⟨Z1553,(R Z5058 u22 22),Z1553,Z1553⟩,⟨Z2427,Z6917,Z2427,Z2427⟩,⟨Z3160,Z7384,Z3160,Z3160⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3175,Z7389,(R u1 Z5 1)⟩,⟨Z796,(R (R Z3988 u8 8) u72 72),Z7774,Z796⟩,⟨(R u27 Z1564 27),Z5072,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2433,Z6923,Z2433,Z2433⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z3303,Z7486,(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z980 91),Z4228,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5352,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2587,Z7006,Z2587,Z2587⟩⟩,⟨⟨(R u74 Z508 74),Z3568,(R (R Z7587 u21 21) u85 85),(R u74 Z508 74)⟩,⟨(R Z1170 u21 21),Z4664,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1972 37),(R Z5774 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2748 u85 85),(R (R Z7098 u21 21) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z699,Z3764,Z7674,Z699⟩,⟨(R u91 Z1421 91),(R (R (R (R Z4803 u8 8) u22 22) u36 36) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2284 37),(R (R Z6812 u21 21) u85 85),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2926 57),Z7308,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3203,(R (R (R (R Z7416 u21 21) u44 44) u85 85) u108 108),(R u65 Z26 65)⟩,⟨(R Z824 u72 72),(R (R Z4020 u8 8) u72 72),(R (R Z7801 u44 44) u108 108),(R Z824 u72 72)⟩,⟨Z1603,Z5125,Z1603,Z1603⟩,⟨(R Z2461 u44 44),Z6942,(R Z2461 u44 44),(R Z2461 u44 44)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3352,Z7506,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1011,(R Z4348 u22 22),Z1011,Z1011⟩,⟨Z1801,(R Z5431 u22 22),Z1801,Z1801⟩,⟨Z2623,Z7023,Z2623,Z2623⟩⟩,⟨⟨(R u91 Z557 91),Z3615,(R (R Z7603 u21 21) u85 85),(R u91 Z557 91)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4744 u8 8) u72 72),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6718 u21 21) u85 85),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R Z2804 u102 102),Z7122,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u74 Z715 74),Z3813,(R (R Z7712 u44 44) u108 108),(R u74 Z715 74)⟩,⟨Z1489,(R (R (R Z4839 u8 8) u36 36) u72 72),Z1489,Z1489⟩,⟨Z2336,Z6843,Z2336,Z2336⟩,⟨(R u57 Z2953 57),(R (R Z7327 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3240,Z7440,(R u65 Z62 65)⟩,⟨(R Z908 u22 22),Z4076,(R (R Z7819 u44 44) u108 108),(R Z908 u22 22)⟩,⟨Z1635,(R Z5155 u36 36),Z1635,Z1635⟩,⟨(R Z2487 u108 108),(R (R Z6959 u21 21) u85 85),(R Z2487 u108 108),(R Z2487 u108 108)⟩⟩,⟨⟨(R Z322 u8 8),Z3432,Z7543,(R Z322 u8 8)⟩,⟨Z1031,Z4468,Z1031,Z1031⟩,⟨Z1863,(R (R Z5470 u22 22) u36 36),Z1863,Z1863⟩,⟨Z2662,Z7058,Z2662,Z2662⟩⟩,⟨⟨(R Z616 u108 108),Z3663,(R (R Z7619 u21 21) u85 85),(R Z616 u108 108)⟩,⟨(R (R Z1331 u10 10) u25 25),(R (R Z4763 u8 8) u72 72),(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R u121 Z2109 121),Z6744,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u120 Z2841 120),Z7147,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z749,Z3858,Z7729,Z749⟩,⟨(R Z1522 u22 22),(R (R (R Z4860 u8 8) u36 36) u72 72),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2371,(R (R Z6867 u44 44) u108 108),Z2371,Z2371⟩,⟨(R (R Z3073 u44 44) u59 59),Z7349,(R (R Z3073 u44 44) u59 59),(R (R Z3073 u44 44) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3274,Z7466,(R u1 Z100 1)⟩,⟨Z930,Z4156,Z7835,Z930⟩,⟨Z1654,Z5200,Z1654,Z1654⟩,⟨Z2558,Z6983,Z2558,Z2558⟩⟩,⟨⟨(R u65 Z443 65),Z3489,Z7566,(R u65 Z443 65)⟩,⟨Z1138,(R Z4560 u36 36),Z1138,Z1138⟩,⟨(R u101 Z1896 101),Z5591,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2688,Z7081,Z2688,Z2688⟩⟩,⟨⟨Z668,Z3718,Z7646,Z668⟩,⟨(R u91 Z1381 91),(R (R (R Z4784 u8 8) u22 22) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2181,Z6790,Z2181,Z2181⟩,⟨(R u120 Z2897 120),Z7166,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z768,Z3882,Z7755,Z768⟩,⟨Z1541,(R (R Z4886 u8 8) u72 72),Z1541,Z1541⟩,⟨Z2404,(R (R Z6888 u21 21) u85 85),Z2404,Z2404⟩,⟨(R u121 Z3132 121),Z7372,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3187,Z7393,(R u1 Z9 1)⟩,⟨(R Z802 u8 8),(R (R Z3996 u8 8) u72 72),(R (R Z7779 u44 44) u108 108),(R Z802 u8 8)⟩,⟨(R u27 Z1571 27),Z5079,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2438,Z6928,Z2438,Z2438⟩⟩,⟨⟨Z181,(R u120 Z3307 120),(R (R Z7491 u21 21) u85 85),Z181⟩,⟨Z990,(R Z4276 u36 36),Z990,Z990⟩,⟨(R Z1759 u102 102),Z5366,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2591,Z7011,Z2591,Z2591⟩⟩,⟨⟨Z512,Z3574,(R (R Z7591 u21 21) u85 85),Z512⟩,⟨Z1184,Z4670,Z1184,Z1184⟩,⟨(R u101 Z1986 101),Z5840,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R Z7102 u21 21) u85 85),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z703 74),Z3783,Z7680,(R u74 Z703 74)⟩,⟨(R u91 Z1425 91),(R (R (R Z4807 u8 8) u22 22) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2304 101),(R (R Z6816 u21 21) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2933 121),Z7312,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3207,(R (R Z7420 u21 21) u85 85),(R u65 Z30 65)⟩,⟨(R Z828 u72 72),(R (R Z4024 u8 8) u72 72),Z7805,(R Z828 u72 72)⟩,⟨Z1617,Z5132,Z1617,Z1617⟩,⟨Z2469,(R (R Z6946 u21 21) u85 85),Z2469,Z2469⟩⟩,⟨⟨Z247,Z3373,Z7516,Z247⟩,⟨Z1015,(R Z4364 u22 22),Z1015,Z1015⟩,⟨Z1814,(R Z5448 u22 22),Z1814,Z1814⟩,⟨Z2632,Z7027,Z2632,Z2632⟩⟩,⟨⟨Z570,Z3632,(R (R Z7607 u21 21) u85 85),Z570⟩,⟨(R u120 Z1231 120),(R (R Z4751 u8 8) u72 72),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u120 Z2043 120),(R (R Z6724 u44 44) u108 108),(R u120 Z2043 120),(R u120 Z2043 120)⟩,⟨Z2821,Z7133,Z2821,Z2821⟩⟩,⟨⟨Z724,Z3818,(R (R Z7716 u44 44) u108 108),Z724⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z4844 u8 8) u72 72),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2348,(R (R Z6849 u44 44) u108 108),Z2348,Z2348⟩,⟨(R u121 Z2973 121),(R (R Z7331 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3257,Z7444,(R u74 (R u65 Z66 65) 74)⟩,⟨Z913,Z4094,(R (R Z7823 u44 44) u108 108),Z913⟩,⟨Z1642,Z5165,Z1642,Z1642⟩,⟨(R u121 Z2519 121),(R (R Z6963 u21 21) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R Z347 u72 72),Z3439,(R (R Z7547 u44 44) u108 108),(R Z347 u72 72)⟩,⟨Z1035,(R Z4516 u36 36),Z1035,Z1035⟩,⟨(R Z1868 u108 108),(R Z5487 u22 22),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u120 Z2674 120),Z7065,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨Z640,Z3689,(R (R Z7623 u21 21) u85 85),Z640⟩,⟨Z1348,(R (R Z4768 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2134,Z6765,Z2134,Z2134⟩,⟨Z2858,(R (R Z7152 u44 44) u108 108),Z2858,Z2858⟩⟩,⟨⟨Z753,Z3862,Z7736,Z753⟩,⟨Z1527,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1527,Z1527⟩,⟨Z2378,Z6872,Z2378,Z2378⟩,⟨(R (R Z3077 u44 44) u59 59),(R (R Z7355 u44 44) u108 108),(R (R Z3077 u44 44) u59 59),(R (R Z3077 u44 44) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3283,(R (R Z7470 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z934,Z4170,Z7839,Z934⟩,⟨Z1658,(R Z5221 u22 22),Z1658,Z1658⟩,⟨Z2571,Z6988,Z2571,Z2571⟩⟩,⟨⟨(R u74 Z488 74),Z3512,(R (R Z7572 u21 21) u85 85),(R u74 Z488 74)⟩,⟨(R Z1142 u85 85),(R Z4572 u36 36),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1901 101),Z5656,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2693,Z7085,Z2693,Z2693⟩⟩,⟨⟨Z673,Z3742,Z7650,Z673⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R (R Z4789 u8 8) u36 36) u72 72),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R (R Z2195 u44 44) u59 59),Z6795,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨(R u120 Z2901 120),Z7170,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z773,Z3887,Z7759,Z773⟩,⟨Z1546,(R (R Z4895 u8 8) u72 72),Z1546,Z1546⟩,⟨Z2412,Z6893,Z2412,Z2412⟩,⟨(R u121 Z3142 121),(R (R Z7377 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3195,Z7400,(R u1 Z18 1)⟩,⟨Z807,(R (R Z4004 u8 8) u72 72),Z7789,Z807⟩,⟨(R u91 Z1585 91),(R Z5095 u22 22),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2445,Z6932,Z2445,Z2445⟩⟩,⟨⟨(R Z188 u72 72),Z3313,(R (R Z7495 u21 21) u85 85),(R Z188 u72 72)⟩,⟨Z1000,(R Z4322 u22 22),Z1000,Z1000⟩,⟨(R Z1763 u102 102),(R Z5376 u36 36),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2597,Z7015,Z2597,Z2597⟩⟩,⟨⟨(R u27 Z531 27),Z3589,(R (R Z7595 u21 21) u85 85),(R u27 Z531 27)⟩,⟨(R Z1196 u85 85),Z4684,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1996 101),Z5851,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 Z2780 120),(R (R Z7106 u21 21) u85 85),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z707,Z3789,Z7691,Z707⟩,⟨(R u91 Z1429 91),(R (R (R Z4812 u8 8) u22 22) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2313 101),Z6823,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7319,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3211,(R (R Z7427 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u65 Z872 65),(R (R Z4038 u8 8) u72 72),Z7809,(R u65 Z872 65)⟩,⟨Z1622,Z5140,Z1622,Z1622⟩,⟨Z2476,Z6950,Z2476,Z2476⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3380,Z7526,(R (R Z272 u22 22) u38 38)⟩,⟨Z1021,(R Z4382 u36 36),Z1021,Z1021⟩,⟨Z1847,(R Z5457 u22 22),Z1847,Z1847⟩,⟨(R Z2642 u123 123),Z7031,(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨(R Z590 u44 44),Z3639,(R (R Z7611 u21 21) u85 85),(R Z590 u44 44)⟩,⟨(R u120 Z1240 120),(R (R Z4755 u8 8) u72 72),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u57 Z2067 57),Z6728,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2830 u56 56),(R (R Z7138 u44 44) u108 108),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z728,Z3824,Z7720,Z728⟩,⟨Z1503,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1503,Z1503⟩,⟨(R Z2354 u38 38),Z6859,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2977 121),Z7339,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z3262 u123 123),Z7452,(R u74 (R u65 Z70 65) 74)⟩,⟨Z920,Z4124,(R (R Z7827 u44 44) u108 108),Z920⟩,⟨Z1646,Z5176,Z1646,Z1646⟩,⟨(R u121 Z2532 121),(R (R Z6967 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z352,Z3449,(R (R Z7551 u44 44) u108 108),Z352⟩,⟨Z1040,Z4536,Z1040,Z1040⟩,⟨(R u37 Z1879 37),(R Z5492 u22 22),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 Z2679 120),(R (R Z7069 u21 21) u85 85),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z647,Z3694,(R (R Z7627 u21 21) u85 85),Z647⟩,⟨(R u74 Z1353 74),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2150 74),Z6769,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u120 Z2889 120),(R (R Z7156 u44 44) u108 108),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z758,Z3868,Z7747,Z758⟩,⟨Z1533,(R (R Z4871 u8 8) u72 72),Z1533,Z1533⟩,⟨Z2382,Z6877,Z2382,Z2382⟩,⟨(R (R Z3102 u108 108) u123 123),Z7359,(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3289 u56 56),Z7474,(R u65 Z127 65)⟩,⟨(R u27 Z954 27),Z4184,Z7845,(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5287,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2579,Z6993,Z2579,Z2579⟩⟩,⟨⟨(R u74 Z496 74),Z3542,(R (R Z7576 u21 21) u85 85),(R u74 Z496 74)⟩,⟨(R Z1146 u85 85),Z4628,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1958,(R Z5710 u36 36),Z1958,Z1958⟩,⟨(R u37 Z2708 37),Z7090,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z680,Z3749,Z7663,Z680⟩,⟨(R u27 Z1397 27),(R (R Z4794 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2217 u108 108) u123 123),Z6801,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨(R u120 Z2905 120),Z7299,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z777,(R (R Z3974 u8 8) u72 72),Z7763,Z777⟩,⟨Z1550,(R (R Z4902 u8 8) u72 72),Z1550,Z1550⟩,⟨Z2420,Z6898,Z2420,Z2420⟩,⟨(R u121 Z3150 121),(R (R Z7381 u44 44) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3199,Z7410,(R u65 Z22 65)⟩,⟨Z815,(R (R (R Z4010 u8 8) u36 36) u72 72),(R (R Z7797 u44 44) u108 108),Z815⟩,⟨(R u91 Z1592 91),(R Z5101 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2455,Z6938,Z2455,Z2455⟩⟩,⟨⟨(R Z192 u72 72),Z3337,(R (R Z7499 u21 21) u85 85),(R Z192 u72 72)⟩,⟨Z1005,(R Z4340 u22 22),Z1005,Z1005⟩,⟨(R Z1788 u36 36),Z5401,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2613,(R (R Z7019 u44 44) u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u91 Z548 91),Z3602,(R (R Z7599 u21 21) u85 85),(R u91 Z548 91)⟩,⟨Z1201,Z4730,Z1201,Z1201⟩,⟨(R u101 Z2000 101),Z5862,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 Z2790 120),Z7113,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z711,Z3799,Z7696,Z711⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z4827 u8 8) u72 72),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R u101 Z2322 101),Z6835,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2949 57),(R (R Z7323 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3233 u59 59),Z7434,(R u1 Z39 1)⟩,⟨Z898,(R (R Z4046 u8 8) u72 72),Z7815,Z898⟩,⟨Z1629,(R Z5150 u36 36),Z1629,Z1629⟩,⟨(R Z2483 u108 108),Z6954,(R Z2483 u108 108),(R Z2483 u108 108)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3386,Z7537,(R (R Z297 u72 72) u102 102)⟩,⟨Z1027,Z4404,Z1027,Z1027⟩,⟨Z1854,(R Z5462 u22 22),Z1854,Z1854⟩,⟨Z2647,Z7036,Z2647,Z2647⟩⟩,⟨⟨(R u74 Z602 74),Z3645,(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),(R u74 Z602 74)⟩,⟨Z1307,(R (R Z4759 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u121 Z2096 121),(R (R Z6735 u21 21) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 Z2836 120),Z7143,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z739,Z3837,Z7724,Z739⟩,⟨Z1510,(R (R Z4856 u8 8) u72 72),Z1510,Z1510⟩,⟨Z2362,(R (R Z6863 u44 44) u108 108),Z2362,Z2362⟩,⟨(R u121 Z2981 121),Z7344,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3267,(R (R Z7461 u44 44) u108 108),(R u1 Z90 1)⟩,⟨Z925,Z4136,(R (R Z7831 u44 44) u108 108),Z925⟩,⟨Z1650,Z5190,Z1650,Z1650⟩,⟨Z2551,(R (R Z6975 u44 44) u108 108),Z2551,Z2551⟩⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z3469,Z7558,(R (R Z429 u10 10) u25 25)⟩,⟨Z1134,Z4548,Z1134,Z1134⟩,⟨(R u37 Z1885 37),(R Z5498 u22 22),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2684 120),Z7076,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z657,Z3710,(R (R Z7632 u21 21) u85 85),Z657⟩,⟨(R u27 Z1372 27),(R (R Z4778 u8 8) u72 72),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u74 Z2162 74),Z6774,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u120 Z2893 120),Z7160,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z763,Z3876,(R (R Z7751 u44 44) u108 108),Z763⟩,⟨Z1537,(R (R Z4878 u8 8) u72 72),Z1537,Z1537⟩,⟨Z2394,Z6883,Z2394,Z2394⟩,⟨(R u57 Z3110 57),Z7364,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨Z141,(R u120 Z3295 120),Z7478,Z141⟩,⟨(R u91 Z971 91),Z4210,Z7852,(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5322 u22 22),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2583,Z6997,Z2583,Z2583⟩⟩,⟨⟨(R u74 Z501 74),Z3550,(R (R Z7582 u21 21) u85 85),(R u74 Z501 74)⟩,⟨Z1156,Z4652,Z1156,Z1156⟩,⟨(R u37 Z1962 37),Z5735,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u101 Z2732 101),Z7094,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z687,Z3758,(R (R Z7670 u44 44) u108 108),Z687⟩,⟨(R u27 Z1401 27),(R (R (R Z4799 u8 8) u22 22) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2222 u123 123),(R (R Z6808 u21 21) u85 85),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u120 Z2909 120),Z7304,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z787,(R (R Z3980 u8 8) u72 72),(R (R Z7769 u44 44) u108 108),Z787⟩,⟨(R u27 Z1554 27),Z5065,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2429,Z6918,Z2429,Z2429⟩,⟨Z3166,Z7385,Z3166,Z3166⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3178,Z7390,(R u1 Z6 1)⟩,⟨(R Z798 u8 8),(R (R (R Z3990 u8 8) u22 22) u72 72),(R (R Z7776 u44 44) u108 108),(R Z798 u8 8)⟩,⟨(R u27 Z1565 27),(R Z5073 u22 22),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2434,Z6924,Z2434,Z2434⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),(R u120 Z3304 120),Z7488,(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z982 91),Z4252,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1737 u38 38),Z5354,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2588,Z7007,Z2588,Z2588⟩⟩,⟨⟨(R u74 Z509 74),Z3569,(R (R Z7588 u21 21) u85 85),(R u74 Z509 74)⟩,⟨(R Z1174 u21 21),Z4666,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1973 37),(R Z5776 u36 36),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2753,(R (R Z7099 u21 21) u85 85),Z2753,Z2753⟩⟩,⟨⟨Z700,Z3775,Z7675,Z700⟩,⟨(R u91 Z1422 91),(R (R (R Z4804 u8 8) u22 22) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2285 37),(R (R Z6813 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7309,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3204,(R (R Z7417 u21 21) u85 85),(R u65 Z27 65)⟩,⟨(R Z825 u72 72),(R (R Z4021 u8 8) u72 72),(R (R Z7802 u44 44) u108 108),(R Z825 u72 72)⟩,⟨Z1606,Z5127,Z1606,Z1606⟩,⟨Z2463,Z6943,Z2463,Z2463⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3353,Z7507,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1012,(R Z4352 u22 22),Z1012,Z1012⟩,⟨Z1811,(R Z5432 u22 22),Z1811,Z1811⟩,⟨Z2626,Z7024,Z2626,Z2626⟩⟩,⟨⟨(R u91 Z558 91),Z3616,(R (R Z7604 u21 21) u85 85),(R u91 Z558 91)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R Z4745 u8 8) u72 72),(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6719,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2806,Z7124,Z2806,Z2806⟩⟩,⟨⟨(R u74 Z716 74),Z3814,(R (R Z7713 u44 44) u108 108),(R u74 Z716 74)⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z4840 u8 8) u72 72),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2341,Z6844,Z2341,Z2341⟩,⟨(R u57 Z2954 57),(R (R Z7328 u21 21) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3245,Z7441,(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z909 u22 22),Z4078,(R (R Z7820 u44 44) u108 108),(R Z909 u22 22)⟩,⟨Z1636,Z5159,Z1636,Z1636⟩,⟨Z2488,(R (R Z6960 u21 21) u85 85),Z2488,Z2488⟩⟩,⟨⟨(R Z323 u8 8),Z3433,Z7544,(R Z323 u8 8)⟩,⟨Z1032,Z4478,Z1032,Z1032⟩,⟨(R Z1865 u108 108),(R (R Z5472 u22 22) u36 36),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7061 u44 44) u108 108),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨Z618,Z3665,(R (R Z7620 u21 21) u85 85),Z618⟩,⟨Z1344,(R (R Z4765 u8 8) u72 72),Z1344,Z1344⟩,⟨Z2112,Z6745,Z2112,Z2112⟩,⟨Z2845,Z7149,Z2845,Z2845⟩⟩,⟨⟨Z750,Z3859,Z7731,Z750⟩,⟨(R Z1524 u22 22),(R (R (R Z4861 u8 8) u36 36) u72 72),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2374,(R (R Z6868 u44 44) u108 108),Z2374,Z2374⟩,⟨(R Z3074 u59 59),Z7350,(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3276,Z7467,(R u1 Z101 1)⟩,⟨Z931,Z4160,Z7836,Z931⟩,⟨Z1655,(R Z5211 u22 22),Z1655,Z1655⟩,⟨Z2560,(R (R Z6985 u44 44) u108 108),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z447 65),Z3491,(R (R Z7568 u21 21) u85 85),(R u65 Z447 65)⟩,⟨Z1139,(R Z4561 u36 36),Z1139,Z1139⟩,⟨(R u101 Z1897 101),Z5601,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u120 Z2690 120),(R (R Z7082 u21 21) u85 85),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z669,Z3721,Z7647,Z669⟩,⟨(R u91 Z1387 91),(R (R Z4786 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2188,Z6792,Z2188,Z2188⟩,⟨(R u120 Z2898 120),Z7167,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z770,Z3883,Z7756,Z770⟩,⟨Z1543,(R (R Z4887 u8 8) u72 72),Z1543,Z1543⟩,⟨Z2406,Z6890,Z2406,Z2406⟩,⟨(R u121 Z3136 121),Z7374,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3188,Z7395,(R u1 Z10 1)⟩,⟨(R Z803 u8 8),(R (R Z3998 u8 8) u72 72),(R (R Z7780 u44 44) u108 108),(R Z803 u8 8)⟩,⟨(R u27 Z1572 27),(R Z5091 u22 22),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2439,Z6929,Z2439,Z2439⟩⟩,⟨⟨Z182,(R u120 Z3308 120),(R (R Z7492 u21 21) u85 85),Z182⟩,⟨Z992,Z4288,Z992,Z992⟩,⟨(R Z1760 u102 102),Z5370,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2592,Z7012,Z2592,Z2592⟩⟩,⟨⟨(R u27 Z518 27),Z3575,(R (R Z7592 u21 21) u85 85),(R u27 Z518 27)⟩,⟨Z1193,Z4671,Z1193,Z1193⟩,⟨(R u101 Z1987 101),Z5842,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R Z7103 u21 21) u85 85),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z704 74),Z3784,Z7682,(R u74 Z704 74)⟩,⟨(R u91 Z1426 91),(R (R (R Z4808 u8 8) u22 22) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2307 101),(R (R Z6817 u21 21) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2939 121),(R (R Z7313 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3208,(R (R Z7421 u21 21) u85 85),(R u65 Z31 65)⟩,⟨(R Z829 u72 72),(R (R Z4026 u8 8) u72 72),Z7806,(R Z829 u72 72)⟩,⟨Z1618,Z5135,Z1618,Z1618⟩,⟨Z2470,Z6947,Z2470,Z2470⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3375,Z7520,(R (R Z269 u8 8) u38 38)⟩,⟨Z1016,(R Z4366 u22 22),Z1016,Z1016⟩,⟨Z1815,(R Z5451 u22 22),Z1815,Z1815⟩,⟨Z2636,Z7028,Z2636,Z2636⟩⟩,⟨⟨Z582,Z3633,(R (R Z7608 u21 21) u85 85),Z582⟩,⟨Z1232,(R (R Z4752 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u120 Z2045 120),Z6725,(R u120 Z2045 120),(R u120 Z2045 120)⟩,⟨Z2824,Z7134,Z2824,Z2824⟩⟩,⟨⟨Z725,Z3820,(R (R Z7717 u44 44) u108 108),Z725⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z4846 u8 8) u72 72),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R Z2350 u38 38),Z6851,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2974 121),Z7334,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3258 u123 123),(R (R Z7446 u44 44) u108 108),(R u65 Z67 65)⟩,⟨Z914,Z4096,(R (R Z7824 u44 44) u108 108),Z914⟩,⟨Z1643,Z5171,Z1643,Z1643⟩,⟨(R u121 Z2523 121),(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z348 u72 72),Z3441,(R (R Z7548 u44 44) u108 108),(R Z348 u72 72)⟩,⟨Z1036,Z4524,Z1036,Z1036⟩,⟨(R Z1869 u108 108),(R Z5488 u22 22),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2676,Z7066,Z2676,Z2676⟩⟩,⟨⟨Z642,Z3690,(R (R Z7624 u21 21) u85 85),Z642⟩,⟨(R u74 Z1350 74),(R (R (R Z4769 u8 8) u22 22) u72 72),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z6766 u21 21) u85 85),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u120 Z2886 120),(R (R Z7153 u44 44) u108 108),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z754,Z3863,Z7737,Z754⟩,⟨Z1528,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1528,Z1528⟩,⟨(R Z2379 u102 102),Z6874,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R (R Z3099 u108 108) u123 123),Z7356,(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3285 u56 56),(R (R Z7471 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z935,Z4178,Z7842,Z935⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5248 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2573,Z6990,Z2573,Z2573⟩⟩,⟨⟨(R u74 Z491 74),Z3515,(R (R Z7573 u21 21) u85 85),(R u74 Z491 74)⟩,⟨(R Z1143 u85 85),(R Z4580 u36 36),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1902 101),Z5675,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2697,Z7086,Z2697,Z2697⟩⟩,⟨⟨Z674,Z3743,(R (R Z7653 u44 44) u108 108),Z674⟩,⟨Z1394,(R (R Z4791 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2207,Z6796,Z2207,Z2207⟩,⟨(R u120 Z2902 120),Z7172,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z774,Z3888,Z7760,Z774⟩,⟨Z1547,(R (R Z4896 u8 8) u72 72),Z1547,Z1547⟩,⟨Z2414,(R (R Z6894 u44 44) u108 108),Z2414,Z2414⟩,⟨(R u121 Z3143 121),(R (R Z7378 u44 44) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3196,(R (R Z7404 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z809,(R (R Z4006 u8 8) u72 72),Z7790,Z809⟩,⟨(R u91 Z1586 91),(R Z5097 u22 22),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2449,(R (R Z6933 u21 21) u85 85),Z2449,Z2449⟩⟩,⟨⟨(R Z189 u72 72),Z3319,(R (R Z7496 u21 21) u85 85),(R Z189 u72 72)⟩,⟨Z1001,(R Z4324 u22 22),Z1001,Z1001⟩,⟨Z1765,(R Z5377 u36 36),Z1765,Z1765⟩,⟨Z2600,(R (R Z7016 u44 44) u108 108),Z2600,Z2600⟩⟩,⟨⟨(R u91 Z541 91),Z3593,(R (R Z7596 u21 21) u85 85),(R u91 Z541 91)⟩,⟨(R Z1197 u85 85),Z4722,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1997 101),Z5852,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 Z2781 120),Z7108,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u74 Z708 74),Z3791,Z7692,(R u74 Z708 74)⟩,⟨(R u91 Z1430 91),(R (R Z4815 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2316 101),(R (R Z6832 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2946,(R (R Z7320 u21 21) u85 85),Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z35,Z3219,Z7428,Z35⟩,⟨(R (R Z878 u85 85) u89 89),(R (R Z4040 u8 8) u72 72),Z7810,(R (R Z878 u85 85) u89 89)⟩,⟨Z1624,Z5143,Z1624,Z1624⟩,⟨Z2477,Z6951,Z2477,Z2477⟩⟩,⟨⟨(R Z294 u72 72),Z3382,Z7528,(R Z294 u72 72)⟩,⟨Z1022,Z4392,Z1022,Z1022⟩,⟨Z1848,(R Z5458 u22 22),Z1848,Z1848⟩,⟨(R Z2644 u123 123),Z7032,(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨(R u74 Z592 74),Z3641,(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),(R u74 Z592 74)⟩,⟨(R u120 Z1242 120),(R (R Z4756 u8 8) u72 72),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u57 Z2070 57),Z6729,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2831 u56 56),Z7139,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z729,Z3830,Z7721,Z729⟩,⟨Z1504,(R (R Z4852 u8 8) u72 72),Z1504,Z1504⟩,⟨(R Z2355 u38 38),Z6860,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2978 121),Z7340,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3263 u123 123),Z7453,(R u65 Z71 65)⟩,⟨Z921,Z4126,(R (R Z7828 u44 44) u108 108),Z921⟩,⟨Z1647,Z5177,Z1647,Z1647⟩,⟨Z2537,(R (R Z6968 u21 21) u85 85),Z2537,Z2537⟩⟩,⟨⟨Z406,Z3456,Z7552,Z406⟩,⟨Z1041,Z4542,Z1041,Z1041⟩,⟨(R u37 Z1880 37),(R Z5493 u22 22),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 Z2680 120),Z7071,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z648,Z3696,(R (R Z7628 u21 21) u85 85),Z648⟩,⟨(R Z1355 u89 89),(R (R Z4775 u8 8) u72 72),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u74 Z2152 74),Z6771,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u120 Z2890 120),(R (R Z7157 u44 44) u108 108),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z759,Z3873,(R (R Z7748 u44 44) u108 108),Z759⟩,⟨Z1534,(R (R Z4874 u8 8) u72 72),Z1534,Z1534⟩,⟨Z2388,Z6878,Z2388,Z2388⟩,⟨(R (R Z3103 u108 108) u123 123),Z7360,(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3290 u56 56),Z7475,(R u65 Z129 65)⟩,⟨(R u91 Z964 91),Z4188,Z7846,(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z5317 u22 22) u36 36),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2580,(R (R Z6994 u44 44) u108 108),Z2580,Z2580⟩⟩,⟨⟨(R u74 Z497 74),Z3545,(R (R Z7578 u21 21) u85 85),(R u74 Z497 74)⟩,⟨Z1147,Z4632,Z1147,Z1147⟩,⟨(R u37 Z1959 37),(R Z5714 u36 36),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u37 Z2714 37),Z7091,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z681,Z3750,(R (R Z7667 u44 44) u108 108),Z681⟩,⟨(R u27 Z1398 27),(R (R Z4796 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2219 u108 108) u123 123),Z6803,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R u120 Z2906 120),(R (R Z7300 u44 44) u108 108),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z778,(R (R Z3976 u8 8) u72 72),Z7764,Z778⟩,⟨Z1551,(R (R Z4903 u8 8) u72 72),Z1551,Z1551⟩,⟨Z2421,Z6899,Z2421,Z2421⟩,⟨Z3155,(R (R Z7382 u44 44) u108 108),Z3155,Z3155⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3200,(R (R Z7412 u21 21) u85 85),(R u65 Z23 65)⟩,⟨Z816,(R (R (R Z4012 u8 8) u36 36) u72 72),(R (R Z7798 u44 44) u108 108),Z816⟩,⟨(R u91 Z1596 91),Z5115,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2456 u44 44),(R (R Z6939 u44 44) u108 108),(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨(R Z193 u72 72),Z3339,Z7502,(R Z193 u72 72)⟩,⟨Z1006,(R Z4341 u22 22),Z1006,Z1006⟩,⟨Z1798,Z5402,Z1798,Z1798⟩,⟨(R Z2616 u59 59),(R (R Z7020 u44 44) u108 108),(R Z2616 u59 59),(R Z2616 u59 59)⟩⟩,⟨⟨(R u91 Z550 91),Z3603,(R (R Z7600 u21 21) u85 85),(R u91 Z550 91)⟩,⟨Z1206,Z4732,Z1206,Z1206⟩,⟨Z2009,Z6713,Z2009,Z2009⟩,⟨(R u120 Z2792 120),Z7114,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z712,Z3805,(R (R Z7698 u44 44) u108 108),Z712⟩,⟨(R Z1470 u25 25),(R (R Z4831 u8 8) u72 72),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2325,Z6837,Z2325,Z2325⟩,⟨(R u57 Z2950 57),(R (R Z7324 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3234 u59 59),(R (R Z7437 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R Z904 u22 22),(R (R Z4048 u8 8) u72 72),Z7816,(R Z904 u22 22)⟩,⟨Z1630,(R Z5151 u36 36),Z1630,Z1630⟩,⟨(R Z2484 u108 108),Z6955,(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨(R Z298 u102 102),Z3388,(R (R Z7539 u44 44) u108 108),(R Z298 u102 102)⟩,⟨Z1028,(R Z4432 u36 36),Z1028,Z1028⟩,⟨Z1856,(R Z5463 u22 22),Z1856,Z1856⟩,⟨Z2649,Z7054,Z2649,Z2649⟩⟩,⟨⟨(R u74 Z603 74),Z3649,(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),(R u74 Z603 74)⟩,⟨(R (R Z1328 u10 10) u25 25),(R (R Z4760 u8 8) u72 72),(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u121 Z2100 121),Z6737,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 Z2837 120),Z7144,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z742,Z3840,Z7725,Z742⟩,⟨Z1512,(R (R Z4857 u8 8) u72 72),Z1512,Z1512⟩,⟨Z2365,(R (R Z6864 u44 44) u108 108),Z2365,Z2365⟩,⟨(R u121 Z2982 121),(R (R Z7346 u44 44) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3268,Z7462,(R u1 Z91 1)⟩,⟨Z926,Z4148,(R (R Z7832 u44 44) u108 108),Z926⟩,⟨Z1651,Z5191,Z1651,Z1651⟩,⟨Z2553,Z6976,Z2553,Z2553⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3470,Z7560,(R u74 (R u65 Z434 65) 74)⟩,⟨Z1135,Z4550,Z1135,Z1135⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5501 u22 22),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u120 Z2685 120),Z7077,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨Z660,Z3712,(R (R Z7636 u44 44) u108 108),Z660⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z4781 u8 8) u72 72),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u74 Z2163 74),Z6776,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u120 Z2894 120),Z7161,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z764,Z3879,(R (R Z7752 u44 44) u108 108),Z764⟩,⟨Z1538,(R (R Z4880 u8 8) u72 72),Z1538,Z1538⟩,⟨Z2398,Z6885,Z2398,Z2398⟩,⟨(R u57 Z3112 57),Z7366,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R u120 Z3298 120),Z7482,(R Z162 u8 8)⟩,⟨(R u91 Z973 91),(R Z4216 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1712,(R Z5324 u22 22),Z1712,Z1712⟩,⟨Z2584,Z6999,Z2584,Z2584⟩⟩,⟨⟨(R u74 Z504 74),Z3551,(R (R Z7584 u21 21) u85 85),(R u74 Z504 74)⟩,⟨Z1157,Z4653,Z1157,Z1157⟩,⟨(R u37 Z1969 37),Z5736,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 Z2734 101),(R (R Z7095 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z691,Z3760,(R (R Z7671 u44 44) u108 108),Z691⟩,⟨(R u27 Z1402 27),(R (R (R Z4800 u8 8) u22 22) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2276,(R (R Z6809 u21 21) u85 85),Z2276,Z2276⟩,⟨(R u120 Z2910 120),Z7305,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z789,(R (R Z3982 u8 8) u72 72),Z7770,Z789⟩,⟨(R u27 Z1558 27),Z5066,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2430,(R (R Z6919 u21 21) u85 85),Z2430,Z2430⟩,⟨Z3172,Z7386,Z3172,Z3172⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39234 ok39234)
